import DMS.Fluid

open Lean.Grind.CommRing

namespace DMS

def pairs : List (Nat × Nat × Nat) := [(0, 2, 1), (0, 1, 2), (1, 2, 0)]

def nonV (i : Nat) : List Nat := [0, 1 <<< i]

def piE (S : Nat) : Expr := if S = 0 then .var 0 else .sub (.num 1) (.var 0)

def dl6 (j k S a b c : Nat) : Int :=
  let A := allowed S a b c
  if A.length = 0 then 0
  else 6 * ((A.filter fun c => c == j || c == k).length : Int) / (A.length : Int)

def QE (j k i t : Nat) : Expr :=
  sumE ((nonV i).flatMap fun S => (nonV i).flatMap fun x => (nonV i).map fun y =>
    .mul (.num (3 * dl6 j k S t x y)) (.mul (piE S) (.mul (piE x) (piE y))))

def Vtypes (j k : Nat) : List Nat := types.filter fun t => has t j || has t k

theorem Q_order_invariant : ∀ p ∈ pairs, ∀ t ∈ Vtypes p.1 p.2.1, ∀ S ∈ nonV p.2.2,
    ∀ x ∈ nonV p.2.2, ∀ y ∈ nonV p.2.2,
    dl6 p.1 p.2.1 S t x y = dl6 p.1 p.2.1 S x t y ∧
    dl6 p.1 p.2.1 S t x y = dl6 p.1 p.2.1 S x y t := by decide +kernel

def cat (j k t : Nat) : Nat :=
  if pc t = 1 then 1 else if t = (1 <<< j) ||| (1 <<< k) then 3 else 2

def s : Expr := .var 0
def sq (e : Expr) : Expr := .pow e 2

def bump : Expr := .mul (sq (.sub (.mul (.num 3) s) (.num 2))) (.add (.mul (.num 3) s) (.num 1))

def cubem1 : Expr := .mul (.sub s (.num 1)) (.add (.add (.pow s 2) s) (.num 1))

def Qform : Nat → Expr
  | 1 => .mul (.num 6) (.add (.sub (.mul (.num 3) (.pow s 3)) (.mul (.num 3) (.pow s 2))) (.num 3))
  | 2 => .sub (.num 18) (.mul (.num 9) (.pow s 3))
  | _ => .mul (.num 6) (.add (.sub (.mul (.num 2) (.pow s 3)) (.mul (.num 2) (.pow s 2))) (.num 3))

def Qmul : Nat → Int | 1 => 9 | 2 => 2 | _ => 27
def Qcert : Nat → Expr
  | 1 => .add (.num 138) (.mul (.num 6) bump)
  | 2 => .sub (.num 18) (.mul (.num 18) cubem1)
  | _ => .add (.num 438) (.mul (.num 12) bump)

theorem Q_forms : ∀ p ∈ pairs, ∀ t ∈ Vtypes p.1 p.2.1,
    (QE p.1 p.2.1 p.2.2 t).toPoly == (Qform (cat p.1 p.2.1 t)).toPoly := by decide +kernel

theorem Q_certs : ∀ p ∈ pairs, ∀ t ∈ Vtypes p.1 p.2.1,
    (Expr.mul (.num (Qmul (cat p.1 p.2.1 t))) (QE p.1 p.2.1 p.2.2 t)).toPoly ==
      (Qcert (cat p.1 p.2.1 t)).toPoly := by decide +kernel

theorem Vtypes_cats : ∀ p ∈ pairs,
    (Vtypes p.1 p.2.1).length = 5 ∧ ((Vtypes p.1 p.2.1).map (cat p.1 p.2.1)).count 1 = 2 ∧
    ((Vtypes p.1 p.2.1).map (cat p.1 p.2.1)).count 2 = 2 ∧ ((Vtypes p.1 p.2.1).map (cat p.1 p.2.1)).count 3 = 1 := by decide +kernel

def CE (j k i : Nat) : Expr :=
  let t := (1 <<< j) ||| (1 <<< k)
  sumE ((nonV i).flatMap fun x => (nonV i).flatMap fun y => (nonV i).map fun z =>
    .mul (.num (if i ∈ allowed t x y z then 6 else 0)) (.mul (piE x) (.mul (piE y) (piE z))))

theorem completion_cert : ∀ p ∈ pairs,
    (CE p.1 p.2.1 p.2.2).toPoly == (Expr.mul (.num 18) (.mul (.pow s 2) (.sub (.num 1) s))).toPoly ∧
    (Expr.mul (.num 9) (CE p.1 p.2.1 p.2.2)).toPoly == (Expr.sub (.num 24) (.mul (.num 6) bump)).toPoly := by
  decide +kernel

theorem bump_nonneg (x : Rat) (h : 0 ≤ x) : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) := by
  apply Rat.mul_nonneg
  · exact Lean.Grind.OrderedRing.sq_nonneg
  · have : (0 : Rat) ≤ 3 * x := Rat.mul_nonneg (by decide) h
    exact Rat.add_nonneg this (by decide)

@[simp] theorem leaf_var (x : Rat) (v : Nat) : Var.denote (Lean.RArray.leaf x) v = x := rfl

theorem cubem1_nonpos (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (x - 1) * (x ^ 2 + x + 1) ≤ 0 := by
  apply Lean.Grind.OrderedRing.mul_nonpos_of_nonpos_of_nonneg
  · grind
  · have : (0 : Rat) ≤ x ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
    grind

def Lval : Nat → Rat | 1 => 23/9 | 2 => 3/2 | _ => 73/27

theorem cat_range : ∀ p ∈ pairs, ∀ t ∈ Vtypes p.1 p.2.1,
    cat p.1 p.2.1 t = 1 ∨ cat p.1 p.2.1 t = 2 ∨ cat p.1 p.2.1 t = 3 := by decide +kernel

theorem Q_lower (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ p ∈ pairs, ∀ t ∈ Vtypes p.1 p.2.1,
    6 * Lval (cat p.1 p.2.1 t) ≤ (QE p.1 p.2.1 p.2.2 t).denote (.leaf x) := by
  intro p hp t ht
  have h := Expr.eq_of_toPoly_eq (.leaf x) _ _ (Q_certs p hp t ht)
  rcases cat_range p hp t ht with hc | hc | hc <;> rw [hc] at h ⊢ <;>
    simp [Expr.denote, Qmul, Qcert, bump, cubem1, sq, s, denoteInt_eq, Lval] at h ⊢
  · have := bump_nonneg x h0; grind
  · have := cubem1_nonpos x h0 h1; grind
  · have := bump_nonneg x h0; grind

theorem completion_le (x : Rat) (h0 : 0 ≤ x) : ∀ p ∈ pairs,
    (CE p.1 p.2.1 p.2.2).denote (.leaf x) ≤ 6 * (4 / 9) := by
  intro p hp
  have h := Expr.eq_of_toPoly_eq (.leaf x) _ _ (completion_cert p hp).2
  simp [Expr.denote, bump, sq, s, denoteInt_eq] at h ⊢
  have := bump_nonneg x h0; grind

end DMS
