// Empty-start comparison. Track every arrival in [100,200) until departure.
#include "swarm.hpp"
#include <array>

void run(int k, int lambda, int mu, int rep, const std::string& policy) {
    Engine arrivals(94000000+rep), contacts(95000000+rep);
    Swarm swarm(k,false);
    std::vector<double> entry;
    std::vector<double> durations;
    int pending=0;
    double now=0, arrival=wait_time(arrivals,lambda), area=0;
    while(now<300 || pending>0) {
        int n=int(entry.size());
        double rate=1.+mu*n;
        double t=std::min(arrival,now+wait_time(contacts,rate));
        area+=n*std::max(0.,std::min(300.,t)-std::max(100.,now));
        now=t;
        if(now==arrival) {
            swarm.arrive();
            bool track=now>=100 && now<200;
            entry.push_back(track?now:-1.);
            pending+=track;
            arrival+=wait_time(arrivals,lambda);
            continue;
        }
        bool seed=uniform(contacts)*rate<1;
        int to=-1;
        if(policy=="Global3" && n && (seed || n>1)) {
            to=pick(contacts,n);
            Mask source=seed?swarm.full:swarm.draw(contacts,to,3).seen;
            swarm.transfer(to,swarm.global_choice(contacts,source & ~swarm.peers[to],"MS"));
        } else if(policy!="Global3") {
            to=swarm.contact(contacts,policy,0,seed).recipient;
        }
        if(int(swarm.peers.size())==n) continue;
        if(entry[to]>=0) {
            durations.push_back(now-entry[to]);
            --pending;
        }
        entry[to]=entry.back();
        entry.pop_back();
    }
    std::sort(durations.begin(),durations.end());
    assert(!durations.empty());
    double sum=0;
    for(double d:durations) sum+=d;
    std::cout<<k<<','<<lambda<<','<<mu<<','<<rep<<','<<policy<<','<<durations.size()<<','
             <<sum/durations.size()<<','<<durations[(durations.size()-1)/2]<<','
             <<durations[(95*durations.size()+99)/100-1]<<','<<area/200<<'\n';
}
int main() {
    std::cout<<"k,lambda,mu,rep,policy,cohort,mean_wait,median_wait,p95_wait,mean_n\n"<<std::setprecision(15);
    for(int rep=0;rep<100;++rep) for(int k:{3,5})
        for(auto rates:{std::array<int,2>{5,1},std::array<int,2>{20,5}})
            for(auto policy:{"Local","MS","Global3"}) run(k,rates[0],rates[1],rep,policy);
}
