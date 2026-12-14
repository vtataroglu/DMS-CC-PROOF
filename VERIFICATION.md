# Mathematical verification

The stability results are proved analytically. The full written proof is
available from the corresponding author on request. To request a copy, open
a [GitHub issue](https://github.com/vtataroglu/DMS-CC-PROOF/issues/new)
titled “Analytical proof request”, or contact the corresponding author
directly. Issues are public. Please do not post private contact details or
confidential review information there. Reviewers may request the proof
through the journal.

## What the code checks

- Lean checks selected transfer rules, polynomial identities and bounds
  on the simplex. Some finite calculations use `native_decide`, which
  relies on compiled evaluation. See `lean/Axioms.lean` for the list of
  results whose dependencies are printed.
- Python checks numerical inequalities and a finite cover of the rate
  rectangle 1 ≤ λ/U ≤ 30 and 1 ≤ μ/U ≤ 5. It also checks local seed
  estimates and selected near-capacity examples.

The numerical cover does not extend to all positive rates. The argument
for arbitrary fixed positive rates in the three-piece model uses
rate-dependent bounds. The fluid limit, stopping-time arguments and final
drift estimates are part of the written proof. Running the checks does
not formally verify the full stochastic stability theorem.

## Run the checks

Use Python 3.12, Make and Lean with Lake. The Lean version is pinned in
`lean/lean-toolchain`. With elan installed, run from the repository root:

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
make verify
```

Run `make lean` or `make certificates` for either part separately.
The commands write logs to `verification/`, including `lean-axioms.log`
and `regional.log`. The rate boxes are saved in `verification/rate_boxes.csv`.
Do not disable Python assertions. For simulation results, use `make reports`
to recompute summaries or `make replay` to rerun the paired trials with
a C++17 compiler.
