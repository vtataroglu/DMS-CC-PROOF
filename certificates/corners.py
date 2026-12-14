"""Check the near-club bound at the four illustrative rate triples."""

from regional import I, cell, stage_constants

POINTS = [
    (20, 1, 10**20, 2.059785212694906, 5503694070.545342),
    (20, 5, 10**21, 4.6058196684760215, 21751454367.879204),
    (1, 1, 10**21, 41.195704268185374, 110438410281.15327),
    (1, 5, 10**23, 92.11639335578187, 433311403829.9378),
]
for arrival, contact, threshold, t, t3 in POINTS:
    l, m = I(arrival), I(contact)
    constants = stage_constants(l, m, threshold, False)
    deadline = cell(l, m, constants, threshold, 600, t, t3)
    assert isinstance(deadline, int), deadline
    print(
        f"U point ({arrival},1,{contact}): entry >= {threshold}, 600 cells passed, deadline coefficient <= {deadline}"
    )
