// Matched arrivals. Time in overlapping piece-loss episodes is counted once.
#include "swarm.hpp"
#include <array>
struct Window {
    double lo, hi;
    double unseen_area=0, area=0, gap_area=0, gap_time=0, peer_age_sum=0, gap_length_sum=0;
    int peers=0, old=0, losses=0;
    bool cohort(double birth) const { return birth>=lo && birth<hi-100; }
    void record_peer(double birth,double end) {
        if (!cohort(birth)) return;
        ++peers;
        double duration=std::min(100.,end-birth);
        if(duration>20) { ++old; peer_age_sum+=duration-20; }
    }
    void record_gap(double birth,double end) {
        if(cohort(birth)) { ++losses; gap_length_sum+=std::min(100.,end-birth); }
    }
    void interval(double start,double end,int n,bool gap,bool unseen) {
        double t=std::max(0.,std::min(end,hi)-std::max(start,lo));
        area+=t*n;
        if(unseen) unseen_area+=t*n;
        if(gap) { gap_time+=t; gap_area+=t*n; }
    }
};

void run(int k,int rep,const std::string& policy,bool holdout=false) {
    std::array<Window,3> windows = {{{100,300},{2000,22000},{22000,42000}}};
    const double horizon=holdout ? windows.front().hi : windows.back().hi;
    Engine ar(480000+rep), cr(590000+rep);
    Swarm swarm(k,false);
    std::vector<double> entered;
    std::vector<double> lost(k,-1);
    Mask gap=0, unseen=swarm.full;
    const std::string random_rule="Reference", latest_rule="Latest";
    double time=0, last=0, arrival=wait_time(ar,arrival_rate);
    int arrivals=0, departures=0;
    while(time<horizon) {
        int n=int(entered.size());
        double rate=seed_rate+peer_rate*n;
        time=std::min({horizon,arrival,time+wait_time(cr,rate)});
        Mask before=gap, unseen_before=unseen;
        if(time==horizon) {
            for(auto& w:windows) w.interval(last,time,n,gap!=0,unseen!=0);
            break;
        }
        if(time==arrival) {
            swarm.arrive(); entered.push_back(time); ++arrivals;
            arrival+=wait_time(ar,arrival_rate);
        } else {
            bool seed=uniform(cr)*rate<seed_rate;
            const std::string* rule=&policy;
            if(policy=="BeforeCoverage") rule=unseen ? &latest_rule : &random_rule;
            if(policy=="AfterCoverage") rule=unseen ? &random_rule : &latest_rule;
            if(policy=="GapOnly") rule=gap ? &latest_rule : &random_rule;
            if(policy=="OutsideOnly") rule=gap ? &random_rule : &latest_rule;
            auto event=swarm.contact(cr,*rule,0,seed);
            if(!event.piece) continue;
            if(int(swarm.peers.size())<n) {
                ++departures;
                for(auto& w:windows) w.record_peer(entered[event.recipient],time);
                entered[event.recipient]=entered.back(); entered.pop_back();
                // All pieces except the one just received left with this peer.
                for(Mask bits=swarm.full^event.piece;bits;bits&=bits-1) {
                    int i=__builtin_ctzll(bits);
                    if(swarm.copies[i]==0) {gap|=Mask(1)<<i;lost[i]=time;}
                }
            } else {
                unseen &= ~event.piece;
                if(gap & event.piece) {
                    assert(seed);
                    int i=__builtin_ctzll(event.piece);
                    for(auto& w:windows) w.record_gap(lost[i],time);
                    gap^=event.piece;lost[i]=-1;
                }
            }
        }
        if(int(entered.size())!=n || gap!=before || unseen!=unseen_before) {
            for(auto& w:windows) w.interval(last,time,n,before!=0,unseen_before!=0);
            last=time;
        }
    }
    assert(arrivals-departures==int(entered.size()));
    for(auto& w:windows) {
        if(w.hi>horizon) continue;
        for(double t:entered) w.record_peer(t,horizon);
        for(double t:lost) if(t>=0) w.record_gap(t,horizon);
        assert(w.gap_area<=w.area+1e-6 && w.gap_time<=w.hi-w.lo+1e-6);
        std::cout<<k<<','<<policy<<','<<rep<<','<<w.lo<<','<<w.hi<<','<<arrivals<<','<<departures
          <<','<<w.area<<','<<w.gap_area<<','<<w.gap_time<<','<<w.peers<<','<<w.old<<','
          <<w.peer_age_sum<<','<<w.losses<<','<<w.gap_length_sum<<','<<w.unseen_area<<'\n';
    }
}
int main(int argc,char** argv) {
    const bool holdout=argc==3 && std::string(argv[2])=="holdout";
    if(argc!=2 && !holdout) return 2;
    int rep=std::stoi(argv[1]);
    if(holdout ? (rep<100 || rep>=200) : (rep<0 || rep>=20)) return 2;
    if(rep==(holdout?100:0)) std::cout<<"k,rule,rep,left,right,arrivals,departures,area,gap_area,gap_time,peers,old,excess_wait,losses,gap_wait,unseen_area\n";
    std::cout<<std::setprecision(15);
    if(holdout) {
        for(auto rule:{"Reference","Latest","BeforeCoverage","AfterCoverage"}) run(50,rep,rule,true);
        return 0;
    }
    for(int k:{3,10,50}) for(auto rule:{"Reference","Latest"}) run(k,rep,rule);
    for(auto rule:{"GapOnly","OutsideOnly"}) run(3,rep,rule);
}
