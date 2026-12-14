// Three-chunk, random-useful seed. Follow arriving peers by their entry times.
#include "swarm.hpp"
#include <array>
void trial(std::string design, int lambda, double mu, int rep, int club, int seed) {
    Engine rng(seed);
    Swarm swarm(3,false);
    swarm.peers.assign(club,6);
    swarm.copies={0,club,club};
    std::vector<double> entered(club,-1);
    bool long_run=design=="long" || design=="corner-long";
    double left=club ? 0 : (long_run ? 2000 : 100);
    double right=club ? 1 : (long_run ? 1000000 : 400);
    if (design=="corner-long") right=42000;
    double width=(right-left)/4;
    std::array<double,4> area{};
    long long contacts=0, nulls=0, probes=0, cohort=0, finished=0;
    double observed=0, total_sojourn=0, t=0;
    long long departed_cohort=0;
    int final_n=0;
    while (t<right || (design=="grid" && departed_cohort<cohort)) {
        int n=int(entered.size());
        double rate=lambda+1+mu*n;
        double end=t+wait_time(rng,rate);
        if (t<right) end=std::min(end,right);
        for (double lo=std::max(t,left); lo<std::min(end,right);) {
            int b=std::min(3,int((lo-left)/width));
            double hi=std::min(end,left+(b+1)*width);
            area[b]+=(hi-lo)*n; lo=hi;
        }
        t=end;
        if (t==right) { final_n=n; continue; }
        double kind=uniform(rng)*rate;
        if (kind<lambda) {
            swarm.arrive(); entered.push_back(t);
            if (t>=left && t<right-50) ++cohort;
            continue;
        }
        bool seed_contact=kind<lambda+1;
        if (!seed_contact && t>=left && t<right) {
            ++contacts; probes+=std::min(3,n-1);
        }
        if (!n) continue;
        int to=pick(rng,n);
        Mask allowed=swarm.full ^ swarm.peers[to];
        if (!seed_contact) {
            Sample sample=swarm.draw(rng,to,3);
            allowed &= sample.seen & ~sample.modes(swarm.full);
            if (!allowed && t>=left && t<right) ++nulls;
        }
        swarm.transfer(to,pick_piece(rng,allowed));
        if (int(swarm.peers.size())!=n) {
            double entry=entered[to];
            if (entry>=left && entry<right-50) {
                ++departed_cohort; total_sojourn+=t-entry;
                observed+=std::min(50.,t-entry);
                if (t-entry<=50) ++finished;
            }
            entered[to]=entered.back(); entered.pop_back();
        }
    }
    for (double t0:entered) if (t0>=left && t0<right-50) observed+=50;
    std::cout<<design<<','<<lambda<<','<<mu<<','<<rep<<','<<seed<<','<<club<<','<<left<<','<<right
             <<','<<final_n<<','<<contacts<<','<<nulls<<','<<probes<<','<<cohort<<','<<finished<<','<<observed;
    std::cout<<','<<departed_cohort<<','<<total_sojourn;
    for(double x:area) std::cout<<','<<x/width;
    std::cout<<'\n';
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    std::string design=argv[1];
    std::cout<<"design,lambda,mu,rep,seed,initial_n,start,end,final_n,peer_calls,null_calls,profiles,cohort,done_by_50,restricted_time_sum,departed_cohort,departed_sojourn_sum,block1,block2,block3,block4\n"<<std::setprecision(14);
    int seed=710000;
    if(design=="grid") {
        for(int l:{1,5,20,30}) for(double m:{2.,2.5,3.,3.5,4.,4.5,5.})
            for(int rep=0;rep<8;++rep) trial(design,l,m,rep,0,seed++);
    } else if(design=="long") {
        for(int rep=0;rep<8;++rep) trial(design,20,2,rep,0,720000+rep);
    } else if(design=="corner-long") {
        for(int rep=0;rep<20;++rep) trial(design,20,5,rep,0,820000+rep);
    } else if(design=="club") {
        for(int n:{1000,10000,100000,1000000}) for(int rep=0;rep<16;++rep)
            trial(design,20,5,rep,n,730000+seed++);
    } else return 2;
}
