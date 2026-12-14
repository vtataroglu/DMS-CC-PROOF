# Python 3.12: python3 -m pip install -r requirements.txt
# make reports: recalculate summaries and plots from saved observations.
# make replay: repeat the paired first-copy experiments with C++17.
# make simulations: run the longer studies into a separate results directory.
PYTHON ?= python3
export MPLBACKEND := Agg
export SOURCE_DATE_EPOCH := 1704067200
export TZ := UTC
.PHONY: reports replay simulations
reports:
	mkdir -p verification
	$(PYTHON) experiments/tables.py
	$(PYTHON) experiments/rate_report.py
	$(PYTHON) experiments/piece_loss_report.py
	$(PYTHON) experiments/recipient_report.py
	$(PYTHON) experiments/local_global_report.py
	$(PYTHON) experiments/first-copy/summarize.py
	$(PYTHON) experiments/first-copy/deadline_report.py
	cd experiments/recipient-choice-pilot && $(PYTHON) summarize.py followup
	$(PYTHON) plots/plot_recovery.py
	$(PYTHON) plots/plot_occupancy.py

results/%: experiments/%.cpp experiments/swarm.hpp
	mkdir -p results
	$(CXX) -std=c++17 -O3 $< -o $@

replay:
	mkdir -p results
	$(CXX) -std=c++17 -O3 experiments/first-copy/paired.cpp -o results/paired
	head -1 experiments/first-copy/runs.csv > results/runs.csv
	head -1 experiments/first-copy/deadline.csv > results/deadline.csv
	for rates in "5 1" "20 5"; do results/paired $$rates 0 400 >> results/runs.csv && results/paired $$rates 400 800 --deadline >> results/deadline.csv || exit 1; done
	cmp experiments/first-copy/runs.csv results/runs.csv
	cmp experiments/first-copy/deadline.csv results/deadline.csv

simulations: results/matched_swarm results/priority_occupancy results/local_global results/piece_loss results/carrier_onset results/rate_study results/recipient_memory
	results/matched_swarm > results/matched_swarm.csv
	results/priority_occupancy > results/priority_occupancy.csv
	for i in $$(seq 0 19); do results/priority_occupancy $$i Local; done > results/local_occupancy.csv
	results/local_global > results/local_global.csv
	for i in $$(seq 0 19); do results/piece_loss $$i; done > results/piece_loss.csv
	for i in $$(seq 100 199); do results/piece_loss $$i holdout; done > results/coverage_holdout.csv
	results/carrier_onset > results/carrier_onset.csv
	results/carrier_onset seed-comparison > results/onset_seed_comparison.csv
	results/carrier_onset near-capacity > results/near_capacity_onset.csv
	results/recipient_memory > results/recipient_memory.csv
	for mode in grid long club corner-long; do results/rate_study $$mode > results/rate_$$mode.csv; done
	$(CXX) -std=c++17 -O3 experiments/recipient-choice-pilot/pilot.cpp -o results/pilot
	results/pilot followup > results/followup-runs.csv
	$(PYTHON) experiments/policy_comparison.py results/policy_comparison.csv
	$(PYTHON) experiments/occupancy.py original results/original
	$(PYTHON) experiments/occupancy.py additional results/additional
	for study in recovery_runs variant_recovery variant_occupancy; do $(PYTHON) experiments/replay.py $$study || exit 1; done

# Partial mathematical verification. See VERIFICATION.md for scope.
.PHONY: verify lean certificates
verify: lean certificates

lean:
	mkdir -p verification
	cd lean && lake build && lake env lean Axioms.lean > ../verification/lean-axioms.log

certificates:
	mkdir -p verification
	$(PYTHON) -c 'import sys; sys.exit("Enable Python assertions") if not __debug__ else None'
	$(PYTHON) certificates/input_bounds.py > verification/input-bounds.log
	$(PYTHON) certificates/corners.py > verification/corners.log
	$(PYTHON) certificates/regional.py > verification/regional.log
	$(PYTHON) certificates/local_seed.py > verification/local-seed.log
	$(PYTHON) certificates/near_capacity.py > verification/near-capacity.log
