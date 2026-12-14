#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Engine = std::mt19937_64;
constexpr double arrival_rate = 20, seed_rate = 1, peer_rate = 5;
constexpr double start = 100, finish = 300;
int bits(Mask s) { return __builtin_popcountll(s); }
double uniform(Engine& rng) { return (double(rng() >> 11) + 0.5) * 0x1p-53; }
int pick(Engine& rng, int n) {
    return std::uniform_int_distribution<int>(0, n - 1)(rng);
}
double wait_time(Engine& rng, double rate) { return -std::log(uniform(rng)) / rate; }
Mask pick_piece(Engine& rng, Mask set) {
    if (!set) return 0;
    int rank = pick(rng, bits(set));
    while (rank--) set &= set - 1;
    return set & -set;
}
struct Sample {
    Mask seen = 0, twice = 0, thrice = 0;
    void add(Mask profile) {
        thrice |= twice & profile;
        twice |= seen & profile;
        seen |= profile;
    }
    Mask modes(Mask full) const {
        Mask mode = thrice ? thrice : twice;
        return mode == full ? 0 : mode;
    }
};
struct Swarm {
    int m;
    Mask full;
    std::vector<Mask> peers;
    std::vector<int> copies;
    std::unordered_map<Mask,int> groups;
    std::map<int,int> multiplicities;
    int latest_arrival = -1;  // Vector index; invalidate on departure, adjust on swap.
    bool track_groups;
    Swarm(int chunks, bool gs): m(chunks), full((Mask(1)<<m)-1), copies(m), track_groups(gs) {}
    void change_group(Mask profile, int delta) {
        if (!track_groups) return;
        int old = groups[profile];
        if (old && --multiplicities[old] == 0) multiplicities.erase(old);
        int count = old + delta;
        if (count) { groups[profile] = count; ++multiplicities[count]; }
        else groups.erase(profile);
    }
    void arrive() { latest_arrival = int(peers.size()); peers.push_back(0); change_group(0,1); }
    void transfer(int to, Mask piece) {
        if (!piece) return;
        Mask old = peers[to], next = old | piece;
        assert((old & piece) == 0 && bits(piece) == 1);
        change_group(old,-1);
        if (next == full) {
            // Remove the old holdings. The new piece arrives and leaves together.
            for (Mask s=old; s; s &= s-1) --copies[__builtin_ctzll(s)];
            if (latest_arrival == to) latest_arrival = -1;
            else if (latest_arrival == int(peers.size())-1) latest_arrival = to;
            peers[to] = peers.back(); peers.pop_back();
        } else {
            ++copies[__builtin_ctzll(piece)];
            peers[to] = next; change_group(next,1);
        }
    }
    Sample draw(Engine& rng, int to, int count) const {
        int used[3], n = int(peers.size());
        Sample sample;
        for (int k=0; k<std::min(count,n-1); ++k) {
            int j;
            do { j=pick(rng,n); } while (j==to || std::find(used,used+k,j)!=used+k);
            used[k]=j; sample.add(peers[j]);
        }
        return sample;
    }
    int deprived(Engine& rng) const {
        int best=m, ties=0, chosen=-1;
        for (int i=0; i<int(peers.size()); ++i) {
            int held=bits(peers[i]);
            if (held<best) { best=held; ties=0; }
            if (held==best && pick(rng,++ties)==0) chosen=i;
        }
        return chosen;
    }
    Mask global_choice(Engine& rng, Mask useful, const std::string& rule) const {
        if (!useful) return 0;
        auto extrema=std::minmax_element(copies.begin(),copies.end());
        int high=*extrema.second, gap=high-*extrema.first;
        int least=int(peers.size())+1;
        Mask rarest=0, modes=0;
        for (Mask s=useful; s; s &= s-1) {
            Mask piece=s & -s; int f=copies[__builtin_ctzll(piece)];
            if (f==high) modes |= piece;
            if (f<least) { least=f; rarest=0; }
            if (f==least) rarest |= piece;
        }
        if (rule=="MS") return pick_piece(rng, gap>=2*m ? useful & ~modes : useful);
        if (rule=="RFwPMS" && least==high && gap &&
            uniform(rng)>std::exp(-double(gap)/m)) return 0;
        return pick_piece(rng,rarest);
    }
    struct Contact { int recipient; Mask piece; };
    Contact contact(Engine& rng, const std::string& rule, double gamma, bool seed) {
        int n=int(peers.size());
        if (!n || (!seed && n==1)) return {-1,0};
        int to=seed && rule=="GS" ? deprived(rng) : pick(rng,n);
        if (seed && rule=="EmptyFirst") {
            // Preserve uniform fallback when there are no empty recipients.
            std::vector<int> empty;
            for (int j=0; j<n; ++j) if (peers[j]==0) empty.push_back(j);
            if (!empty.empty()) to=empty[pick(rng,int(empty.size()))];
        }
        if (seed && rule=="Latest" && latest_arrival>=0) to=latest_arrival;
        Mask profile=peers[to], missing=full ^ profile, allowed=0;
        if (rule=="Local" || rule=="Hybrid" || rule=="Reference" || rule=="EmptyFirst" || rule=="Latest") {
            bool random_seed=seed && (rule=="Reference" || rule=="EmptyFirst" || rule=="Latest");
            if (seed && rule=="Hybrid") {
                int singletons=0;
                for (int i=0; i<m; ++i) singletons+=groups.count(Mask(1)<<i);
                random_seed=singletons<=1 || uniform(rng)<gamma;
            }
            if (random_seed) allowed=missing;
            else {
                Sample sample=draw(rng,to,3);
                allowed=missing & ~sample.modes(full) & (seed ? full : sample.seen);
            }
        } else if (rule=="RC" || rule=="CC") {
            if (seed) allowed=missing;
            else {
                bool middle=rule=="CC" && profile && bits(missing)>1;
                Sample sample=draw(rng,to,middle ? 1 : 3);
                allowed=missing & sample.seen;
                if (rule=="RC" || !profile) allowed &= ~sample.twice;
                else if (!middle && (profile & ~sample.twice)) allowed=0;
            }
        } else {
            Mask source=full;
            if (!seed) {
                int j=pick(rng,n-1); source=peers[j+(j>=to)];
            }
            allowed=source & missing;
            if (rule!="GS") {
                Mask piece = global_choice(rng,allowed,rule);
                transfer(to,piece);
                return {to,piece};
            }
            if (!seed && multiplicities.rbegin()->second==1 &&
                groups.at(source)==multiplicities.rbegin()->first && bits(profile)<=bits(source)) return {-1,0};
        }
        Mask piece = pick_piece(rng,allowed);
        transfer(to,piece);
        return {to,piece};
    }
};
