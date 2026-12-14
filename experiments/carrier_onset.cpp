// First rare-piece events and club contraction from a pure club.
#include "swarm.hpp"

int group_size(const Swarm& swarm, Mask profile) {
    auto it = swarm.groups.find(profile);
    return it == swarm.groups.end() ? 0 : it->second;
}

void observe(int chunks, int initial, int rep, double lambda, int seed_base) {
    const int seed = seed_base + 100000 * chunks + 10 * initial + rep;
    Engine rng(seed);
    Swarm swarm(chunks, true);
    const Mask club = swarm.full ^ Mask(1);
    swarm.peers.assign(initial, club);
    swarm.change_group(club, initial);
    std::fill(swarm.copies.begin() + 1, swarm.copies.end(), initial);
    const double horizon = 10 * std::sqrt(initial);
    double t = 0, birth = -1, relay = -1, drop = -1;
    int eligible = -1, relays = 0;
    while (t < horizon && (drop < 0 || relay < 0)) {
        const int n = int(swarm.peers.size());
        const double total = lambda + seed_rate + peer_rate * n;
        t += wait_time(rng, total);
        if (t > horizon) break;
        const double event = uniform(rng) * total;
        if (event < lambda) {
            swarm.arrive();
            continue;
        }
        const bool seed_call = event < lambda + seed_rate;
        const int holders = swarm.copies[0];
        const int outsiders = n - group_size(swarm, club);
        swarm.contact(rng, "Reference", 0, seed_call);
        const int delta = swarm.copies[0] - holders;
        const bool completed = int(swarm.peers.size()) < n;
        if (birth < 0 && delta > 0) {
            assert(seed_call && holders == 0);
            birth = t;
            eligible = outsiders;
        }
        if (!seed_call && (delta > 0 || (completed && delta == 0))) {
            if (relay < 0) relay = t;
            if (drop < 0) ++relays;
        }
        if (drop < 0 && 10 * group_size(swarm, club) <= 9 * initial) drop = t;
    }
    std::cout << chunks << ',' << initial << ',' << rep << ',' << seed << ','
              << horizon << ',' << birth << ',' << eligible << ',' << relay << ','
              << drop << ',' << relays << '\n';
}

// Follow the original contact process up to the first surviving rare-piece recipient.
void compare_seeds() {
    std::cout << "rule,chunks,initial,rep,seed,horizon,first_carrier\n"
              << std::setprecision(15);
    const std::string policies[] = {"Reference", "Local", "EmptyFirst", "Latest"};
    for (int policy = 0; policy < 4; ++policy) {
        const std::string& rule = policies[policy];
        for (int initial : {250, 1000, 4000}) {
            for (int rep = 0; rep < 64; ++rep) {
                const int seed = 31000000 + policy * 1000000 + 100 * initial + rep;
                Engine rng(seed);
                Swarm swarm(4, false);
                swarm.peers.assign(initial, swarm.full ^ Mask(1));
                std::fill(swarm.copies.begin() + 1, swarm.copies.end(), initial);
                const double horizon = 10 * std::sqrt(initial);
                double t = 0, onset = -1;
                while (onset < 0) {
                    const double total = arrival_rate + seed_rate + peer_rate * swarm.peers.size();
                    t += wait_time(rng, total);
                    if (t > horizon) break;
                    const double event = uniform(rng) * total;
                    if (event < arrival_rate) swarm.arrive();
                    else swarm.contact(rng, rule, 0, event < arrival_rate + seed_rate);
                    if (swarm.copies[0] > 0) onset = t;
                }
                std::cout << rule << ',' << 4 << ',' << initial << ',' << rep << ','
                          << seed << ',' << horizon << ',' << onset << '\n';
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "seed-comparison") {
        compare_seeds();
        return 0;
    }
    const bool boundary = argc == 2 && std::string(argv[1]) == "near-capacity";
    if (argc > 1 && !boundary) return 1;
    std::cout << "chunks,initial,rep,seed,horizon,first_carrier,eligible_at_birth,"
                 "first_peer_rare_transfer,club_90pct,peer_rare_transfers_to_drop_or_horizon\n"
              << std::setprecision(12);
    if (boundary) {
        for (int rep = 0; rep < 20; ++rep) observe(4, 4000, rep, 1.005, 19100000);
        return 0;
    }
    for (int chunks : {3, 4, 5})
        for (int initial : {250, 1000, 4000})
            for (int rep = 0; rep < 20; ++rep) observe(chunks, initial, rep, arrival_rate, 9100000);
}
