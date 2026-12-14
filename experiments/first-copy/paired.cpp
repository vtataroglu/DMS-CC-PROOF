#include "../swarm.hpp"
#include <array>

constexpr Mask rare = 4;
constexpr int cohort_size = 100;
struct PeerTag { bool cohort, lineage, original; };

void run(int lambda, int mu, int rep, bool keep, bool deadline_trial) {
    // Pair the exogenous calendars independently of the two state-dependent peer clocks.
    std::seed_seq seeds{20261201, lambda, mu, rep};
    std::array<unsigned,5> keys;
    seeds.generate(keys.begin(),keys.end());
    Engine arrivals(keys[0]), seeds_clock(keys[1]), peer_clock(keys[2]), marks(keys[3]), attribution(keys[4]);
    Swarm swarm(3,false);
    std::vector<PeerTag> tags;
    auto add = [&](Mask profile, bool cohort) {
        swarm.arrive();
        for (Mask bit : {1,2}) if (bit & profile) swarm.transfer(swarm.peers.size()-1,bit);
        tags.push_back({cohort,false,false});
    };
    for (int i=0;i<cohort_size;++i) add(3,true);
    add(1,false);

    int remaining=cohort_size, live=0, direct=0, total=0, to_cohort=0;
    double time=0, wait_sum=0;
    auto transfer = [&](int recipient,Mask piece,bool inherited,bool original) {
        Mask next=swarm.peers[recipient]|piece;
        auto &tag=tags[recipient];
        if (inherited || original) {
            assert(piece==rare && !tag.lineage);
            tag.lineage=true;
            tag.original=original;
            ++live;
        }
        if(next==swarm.full) {
            if(tag.cohort) { assert(piece==rare); --remaining; wait_sum+=time; }
            if(tag.lineage) --live;
            tag=tags.back();
            tags.pop_back();
        }
        swarm.transfer(recipient,piece);
        assert(tags.size()==swarm.peers.size());
    };
    transfer(keep?cohort_size:0,rare,false,true);
    assert(live==int(keep) && remaining==cohort_size-int(!keep));
    double arrival=wait_time(arrivals,lambda), seed=wait_time(seeds_clock,1);
    while(remaining || (!deadline_trial && live)) {
        int n=swarm.peers.size();
        assert(n>0);
        double peer=time+wait_time(peer_clock,mu*n);
        time=std::min({peer,arrival,seed});
        if(deadline_trial && time>10.0) break;
        if(time==arrival) {
            add(0,false); arrival+=wait_time(arrivals,lambda); continue;
        }
        bool at_seed=time==seed;
        if(at_seed) seed+=wait_time(seeds_clock,1);
        int recipient=pick(marks,n);
        std::array<int,3> sources{};
        Sample sample;
        int count=std::min(3,n-1);
        for(int i=0;i<count;++i) {
            int j;
            do {j=pick(marks,n);} while(j==recipient || std::find(sources.begin(),sources.begin()+i,j)!=sources.begin()+i);
            sources[i]=j; sample.add(swarm.peers[j]);
        }
        Mask allowed=(at_seed?swarm.full:sample.seen) & ~swarm.peers[recipient] & ~sample.modes(swarm.full);
        Mask piece=pick_piece(marks,allowed);
        if(!piece) continue;
        bool inherited=false;
        if(!at_seed && piece==rare) {
            std::array<int,3> donors{};
            int available=0;
            for(int i=0;i<count;++i) if(swarm.peers[sources[i]] & rare) donors[available++]=sources[i];
            int donor=donors[pick(attribution,available)];
            inherited=tags[donor].lineage;
            if(inherited) {++total; direct+=tags[donor].original; to_cohort+=tags[recipient].cohort;}
        }
        transfer(recipient,piece,inherited,false);
    }
    if(deadline_trial) {
        std::cout<<lambda<<','<<mu<<','<<rep<<','<<(keep?"stay":"finish")<<','<<cohort_size-remaining<<'\n';
        return;
    }
    assert(direct<=total && to_cohort<=cohort_size && (keep || total==0));
    std::cout<<lambda<<','<<mu<<','<<rep<<','<<(keep?"stay":"finish")<<','<<wait_sum<<','<<direct<<','<<total<<','<<to_cohort<<'\n';
}
int main(int argc,char**argv) {
    bool deadline_trial = argc==6 && std::string(argv[5])=="--deadline";
    if(argc!=5 && !deadline_trial) return 1;
    int lambda=std::stoi(argv[1]),mu=std::stoi(argv[2]),first=std::stoi(argv[3]),stop=std::stoi(argv[4]);
    std::cout<<std::setprecision(16);
    for(int rep=first;rep<stop;++rep) for(bool keep:{false,true}) run(lambda,mu,rep,keep,deadline_trial);
}
