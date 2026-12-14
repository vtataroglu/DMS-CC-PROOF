// Empty-start, paired arrivals; integrate residence times including all null contacts.
#include "swarm.hpp"
#include <array>
#include <numeric>

void measure(const std::string& policy, int rep) {
    const int arrival_seed = 36000000 + rep, contact_seed = 37000000 + rep;
    Engine arrivals_rng(arrival_seed), contacts_rng(contact_seed);
    Swarm swarm(3, false);
    constexpr double left = 2000, block = 10000, right = left + 4*block;
    std::array<double,4> area{};
    std::vector<double> residence(1);
    int arrivals = 0, departures = 0;
    double time = 0, next_arrival = wait_time(arrivals_rng, arrival_rate);
    while (time < right) {
        const int n = int(swarm.peers.size());
        const double rate = seed_rate + peer_rate * n;
        const double end = std::min({right, next_arrival, time + wait_time(contacts_rng, rate)});
        if (end > left) {
            if (n >= int(residence.size())) residence.resize(n+1);
            const double lo = std::max(left, time);
            residence[n] += end - lo;
            for (double edge = lo; edge < end;) {
                int b = std::min(3,int((edge-left)/block));
                double hi = std::min(end,left+(b+1)*block);
                area[b] += n*(hi-edge);
                edge = hi;
            }
        }
        time = end;
        if (end == right) break;
        if (end == next_arrival) {
            swarm.arrive();
            ++arrivals;
            next_arrival += wait_time(arrivals_rng,arrival_rate);
        } else {
            swarm.contact(contacts_rng,policy,0,uniform(contacts_rng)*rate < seed_rate);
            departures += n - int(swarm.peers.size());
        }
    }
    assert(arrivals-departures == int(swarm.peers.size()));
    assert(std::abs(std::accumulate(residence.begin(),residence.end(),0.)-(right-left))<1e-5);
    double cumulative = 0, weighted = 0;
    int q95 = -1;
    for (size_t n=0; n<residence.size(); ++n) {
        weighted += n*residence[n];
        cumulative += residence[n];
        if (q95<0 && cumulative>=.95*(right-left)) q95 = int(n);
    }
    assert(q95>=0 && std::abs(weighted-std::accumulate(area.begin(),area.end(),0.)) < 1e-7*(1+weighted));
    std::cout<<policy<<','<<rep<<','<<arrival_seed<<','<<contact_seed<<','<<arrivals<<','<<departures
             <<','<<swarm.peers.size()<<','<<weighted/(right-left)<<','<<q95;
    for (double a : area) std::cout<<','<<a/block;
    std::cout<<'\n';
}
int main(int argc, char** argv) {
    bool local_only = argc == 3 && std::string(argv[2]) == "Local";
    if (argc > 2 && !local_only) return 2;
    int first = argc>=2 ? std::stoi(argv[1]) : 0;
    int last = argc>=2 ? first+1 : 20;
    if (first<0 || last>20) return 2;
    if (first==0) std::cout<<"policy,rep,arrival_seed,contact_seed,arrivals,departures,final_n,mean_n,q95,block1,block2,block3,block4\n";
    std::cout<<std::setprecision(14);
    for (int rep = first; rep < last; ++rep) {
        if (local_only) measure("Local", rep);
        else for (auto rule : {"Reference", "EmptyFirst", "Latest"}) measure(rule, rep);
    }
}
