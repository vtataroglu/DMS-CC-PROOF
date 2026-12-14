// See README.md for build and replay instructions.
#include "swarm.hpp"
void run(const std::string& rule,int m,double gamma,int rep) {
    Engine arrival_rng(480000+rep), contact_rng(590000+rep);
    Swarm swarm(m,rule=="GS" || rule=="Hybrid");
    double t=0, next_arrival=wait_time(arrival_rng,arrival_rate), area=0;
    int arrivals=0, departures=0;
    while (t<finish) {
        int n=int(swarm.peers.size());
        double rate=seed_rate+peer_rate*n;
        double next_contact=t+wait_time(contact_rng,rate);
        double end=std::min({next_contact,next_arrival,finish});
        area+=n*std::max(0.0,end-std::max(t,start)); t=end;
        if (end==finish) break;
        if (end==next_arrival) {
            swarm.arrive(); ++arrivals;
            next_arrival+=wait_time(arrival_rng,arrival_rate);
        } else {
            swarm.contact(contact_rng,rule,gamma,uniform(contact_rng)*rate<seed_rate);
            departures+=n-int(swarm.peers.size());
        }
    }
    assert(arrivals-departures==int(swarm.peers.size()));
    std::cout<<rule<<','<<m<<','<<gamma<<','<<rep<<','<<480000+rep<<','<<590000+rep
             <<','<<arrivals<<','<<departures<<','<<swarm.peers.size()<<','<<area/(finish-start)<<'\n';
}
int main() {
    std::cout<<"policy,m,gamma,rep,arrival_seed,contact_seed,arrivals,departures,final_n,mean_n\n"<<std::setprecision(12);
    for (int rep=0; rep<10; ++rep) {
        for (int m: {3,5,10,50})
            for (auto rule: {"Reference","Local","RC","CC","MS","GS","RF","RFwPMS","EmptyFirst","Latest"}) run(rule,m,0,rep);
        for (double g: {.01,.05,.10,.25,.50}) run("Hybrid",3,g,rep);
    }
}
