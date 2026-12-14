namespace DMS.R1

def artanhLo (d m : Nat) : Rat :=
  (List.range (m + 1)).foldl (fun acc k => acc + 2 / (((2 * k + 1) * d ^ (2 * k + 1) : Nat) : Rat)) 0

def artanhHi (d m : Nat) : Rat :=
  artanhLo d m + 2 / ((((2 * m + 3) * d ^ (2 * m + 3) : Nat) : Rat) * (1 - 1 / ((d * d : Nat) : Rat)))

def M : Nat := 6

def gLo (V : Nat) : Rat := (V : Rat) * artanhLo (2 * V + 3) M

def hHi (V : Nat) : Rat := (V : Rat) * artanhHi (2 * V + 1) M

def gHi (V : Nat) : Rat := (V : Rat) * artanhHi (2 * V + 3) M
def hLo (V : Nat) : Rat := (V : Rat) * artanhLo (2 * V + 1) M

def V0 : Nat := 400

def phiCheck (a b k : Rat) : Bool :=
  decide (0 ≤ a) && decide (0 ≤ b) &&
  (List.range V0).all (fun i => decide (k ≤ a * gLo (i + 1) - b * hHi (i + 1))) &&
  decide (k ≤ a * (1 - 3 / (2 * ((V0 + 1 : Nat) : Rat))) - b)

def NR : Rat := 1000000

def aOf (r L : Rat) : Rat := (1 - r) ^ 3 * L - 9 / NR

def bSingle : Rat := 0
def bTwo (r : Rat) : Rat := 3 * r + 1 / NR
def bJK (r : Rat) : Rat := 4 / 9 * (1 + 10 / NR) + 3 * r + 1 / NR

theorem R1_phi :
    phiCheck (aOf (1/10) (23/9)) bSingle (7553/10000) = true ∧
    phiCheck (aOf (1/10) (3/2)) (bTwo (1/10)) (2354/10000) = true ∧
    phiCheck (aOf (1/10) (73/27)) (bJK (1/10)) (2831/10000) = true := by decide +kernel

theorem B_phi :
    phiCheck (aOf (1/100) (23/9)) bSingle (10054/10000) = true ∧
    phiCheck (aOf (1/100) (3/2)) (bTwo (1/100)) (5693/10000) = true ∧
    phiCheck (aOf (1/100) (73/27)) (bJK (1/100)) (7348/10000) = true := by decide +kernel

theorem A_phi : phiCheck (3 * (1 - 1/5) ^ 3 - 9 / NR) (3 * (1/5) + 1 / NR) (2069/10000) = true := by
  decide +kernel

theorem net_growth :
    7934/10000 ≤ aOf (1/10) (3/2) - bTwo (1/10) ∧
    aOf (1/10) (3/2) - bTwo (1/10) ≤ aOf (1/10) (73/27) - bJK (1/10) ∧
    aOf (1/10) (3/2) - bTwo (1/10) ≤ aOf (1/10) (23/9) - bSingle ∧
    14254/10000 ≤ aOf (1/100) (3/2) - bTwo (1/100) ∧
    9359/10000 ≤ (3 * (1 - 1/5) ^ 3 - 9 / NR) - (3 * (1/5) + 1 / NR) := by decide +kernel

theorem table_rounding :
    aOf (1/10) (23/9) * gHi 1 - bSingle * hLo 1 < 7554/10000 ∧
    aOf (1/10) (73/27) * gHi 1 - bJK (1/10) * hLo 1 < 2832/10000 ∧
    aOf (1/10) (23/9) < 18630/10000 ∧ aOf (1/10) (3/2) < 10935/10000 ∧
    aOf (1/10) (73/27) < 19710/10000 ∧ 3000/10000 < bTwo (1/10) ∧
    aOf (1/10) (3/2) - bTwo (1/10) < 7935/10000 ∧
    (3 * (1 - 1/5) ^ 3 - 9 / NR) - (3 * (1/5) + 1 / NR) < 9360/10000 := by decide +kernel

end DMS.R1
