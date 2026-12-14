// Matched arrival calendars; policy changes only the recipient of seed uploads.
#include "swarm.hpp"
#include <array>

struct ArrivalList {
    std::array<int,5> slots{{-1,-1,-1,-1,-1}};
    int next=0;
    void arrive(int index) {
        slots[next]=index;
        next=(next+1)%5;
    }
    void departed(int index,int last) {
        for(int& s:slots) {
            if(s==index) s=-1;
            else if(s==last) s=index;
        }
    }
    int newest() const {
        for(int j=0;j<5;++j) {
            int i=slots[(next+4-j)%5];
            if(i>=0) return i;
        }
        return -1;
    }
};

void run(int k,double lambda,int rep,const std::string& policy,bool club) {
    Swarm swarm(k,false);
    ArrivalList list;
    const double horizon=club?300:400;
    const int initial=club?1000:0;
    swarm.peers.assign(initial,swarm.full^Mask(1));
    std::fill(swarm.copies.begin()+1,swarm.copies.end(),initial);
    Engine arrivals(72000000+rep), contacts(73000000+rep);
    double now=0, next_arrival=wait_time(arrivals,lambda), area=0, wait_sum=0;
    std::vector<double> entry(initial,-1);
    int cohort=0, activated=0, proposals=0;
    auto record=[&](double birth,double end) {
        if(birth>=100 && birth<200) wait_sum+=std::min(100.,end-birth);
    };
    while(now<horizon) {
        int n=int(swarm.peers.size());
        double total=1+peer_rate*n;
        double t=std::min({horizon,next_arrival,now+wait_time(contacts,total)});
        area+=n*std::max(0.,std::min(t,300.)-std::max(now,100.));
        now=t;
        if(now==horizon) break;
        if(now==next_arrival) {
            swarm.arrive(); list.arrive(n);entry.push_back(now);
            if(now>=100 && now<200) ++cohort;
            next_arrival+=wait_time(arrivals,lambda);
            continue;
        }
        bool seed=uniform(contacts)*total<1;
        int target=-1;
        if(seed && n) {
            ++proposals;
            if(policy=="Five") target=list.newest();
            if(policy=="One") target=swarm.latest_arrival;
            if(policy=="Gated" && swarm.latest_arrival>=0 &&
               swarm.peers[swarm.latest_arrival]==0 &&
               std::find(swarm.copies.begin(),swarm.copies.end(),0)!=swarm.copies.end() &&
               uniform(contacts)<0.5) target=swarm.latest_arrival;
        }
        int to;
        if(target>=0) {
            ++activated;to=target;
            swarm.transfer(to,pick_piece(contacts,swarm.full^swarm.peers[to]));
        } else to=swarm.contact(contacts,"Reference",0,seed).recipient;
        if(int(swarm.peers.size())<n) {
            list.departed(to,n-1);record(entry[to],now);
            entry[to]=entry.back();entry.pop_back();
        }
        if(club && swarm.copies[0]>0) break;
    }
    for(double birth:entry) record(birth,horizon);
    std::cout<<k<<','<<lambda<<','<<rep<<','<<policy<<','<<(club?"club":"empty")<<','
             <<(club?now:0)<<','<<(club && swarm.copies[0]==0)<<','<<(club?0:area/200)<<','
             <<(club?0:cohort)<<','<<(club?0:wait_sum)<<','<<activated<<','<<proposals<<'\n';
}
int main() {
    std::cout<<"k,lambda,rep,policy,start,capped_onset,censored,mean_n,cohort,capped_wait_sum,priority,seed_calls\n"<<std::setprecision(15);
    for(int rep=0;rep<30;++rep)
        for(int k:{3,50}) for(double lambda:{1.0003,5.,20.})
            for(auto p:{"Random","One","Five","Gated"})
                for(bool club:{false,true}) run(k,lambda,rep,p,club);
}
