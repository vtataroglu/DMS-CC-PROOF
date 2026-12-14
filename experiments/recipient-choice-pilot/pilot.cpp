#include "swarm.hpp"
#include <array>
#include <limits>

// Pair the exogenous streams. Endogenous contact rates depend on population.
void run(int k, int lambda, int mu, int rep, int arm, bool followup) {
    const double begin=followup ? 200 : 50, end=begin+50, cap=followup ? 150 : 30;
    const int key = ((100*k+lambda)*100+mu)*1000+rep+(followup ? 100 : 0);
    Engine arrivals(key), uploads(key+1000000000ULL), peers(key+2000000000ULL),
           decisions(key+3000000000ULL);
    Swarm swarm(k,false);
    std::vector<double> joined;
    std::vector<double> waits;
    int cohort=0, redirected=0, seed_events=0, departed=0, entered=0;
    double t=0, arrival=wait_time(arrivals,lambda), seed=wait_time(uploads,1);
    while (t<end+cap) {
        int n=swarm.peers.size();
        double peer=n>1 ? t+wait_time(peers,mu*n) : std::numeric_limits<double>::infinity();
        t=std::min({peer,arrival,seed});
        if (t>end+cap) break;
        if (t==arrival) {
            swarm.arrive(); joined.push_back(t); ++entered;
            cohort+=(t>=begin && t<end);
            arrival+=wait_time(arrivals,lambda);
            continue;
        }
        int to=-1;
        if (t==seed) {
            seed+=wait_time(uploads,1); ++seed_events;
            if (!n) continue;
            to=pick(decisions,n);
            int other=to;
            if (n>1) { other=pick(decisions,n-1); other+=(other>=to); }
            // Arm 2: conventional sampled least-complete recipient comparator.
            if (arm==2 && bits(swarm.peers[other])<bits(swarm.peers[to])) {
                to=other; ++redirected;
            }
            Mask missing=swarm.full ^ swarm.peers[to];
            Mask piece=pick_piece(decisions,missing);
            if (arm==1 && bits(missing)==1 && !(swarm.peers[other]&piece)
                       && bits(swarm.full ^ swarm.peers[other])>=2) {
                to=other; ++redirected;
            }
            swarm.transfer(to,piece);
        } else {
            to=swarm.contact(peers,"Local",0,false).recipient;
        }
        if (int(swarm.peers.size())<n) {
            double birth=joined.at(to);
            if (birth>=begin && birth<end) waits.push_back(std::min(cap,t-birth));
            joined[to]=joined.back(); joined.pop_back(); ++departed;
        }
        assert(joined.size()==swarm.peers.size());
    }
    assert(entered-departed==int(joined.size()));
    for (double birth: joined) if (birth>=begin && birth<end) waits.push_back(cap);
    assert(int(waits.size())==cohort && cohort>0);
    double sum=0; for (double w:waits) sum+=w;
    std::cout<<k<<','<<lambda<<','<<mu<<','<<rep<<','<<arm<<','<<cohort<<','
             <<std::setprecision(14)<<sum/cohort<<','<<redirected<<','<<seed_events<<'\n';
}
int main(int argc, char** argv) {
    bool followup=argc==2 && std::string(argv[1])=="followup";
    std::cout<<"pieces,lambda,mu,rep,arm,cohort,mean_wait_capped,redirected,seed_events\n";
    for (int k:{3,10,50}) for (auto rates:{std::array<int,2>{5,1},{20,5}})
        for(int rep=0;rep<60;++rep) for(int arm=0;arm<3;++arm)
            run(k,rates[0],rates[1],rep,arm,followup);
}
