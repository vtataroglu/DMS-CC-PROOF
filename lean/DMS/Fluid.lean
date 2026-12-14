import DMS.Rules

open Lean.Grind.CommRing

namespace DMS

def sumE (l : List Expr) : Expr := l.foldr Expr.add (.num 0)

def pc (t : Nat) : Nat := (if has t 0 then 1 else 0) + (if has t 1 then 1 else 0) + (if has t 2 then 1 else 0)

abbrev TransferRule := Nat → Nat → Nat → Nat → List Nat

def weightWith (rule : TransferRule) (S a b c X : Nat) : Int :=
  let A := rule S a b c
  if A.length = 0 then 0
  else ((A.filter fun j => (S ||| (1 <<< j)) == X).length : Int) * (6 / (A.length : Int))

def w6 := weightWith allowed

def PE (S X : Nat) : Expr :=
  sumE (triples.filterMap fun t =>
    let w := w6 S t.1 t.2.1 t.2.2 X
    if w = 0 then none else some (.mul (.num w) (.mul (.var t.1) (.mul (.var t.2.1) (.var t.2.2)))))

def FE (T : Nat) : Expr :=
  .sub (sumE (types.map fun S => .mul (.var S) (PE S T)))
       (.mul (.var T) (sumE ((List.range 8).map (PE T))))

def TrE : Expr := sumE (types.map fun S => .mul (.var S) (sumE ((List.range 8).map (PE S))))

def DE : Expr := sumE ([3, 5, 6].map fun S => .mul (.var S) (PE S 7))

def KG1E : Expr := .add (sumE (types.map fun T => .mul (.num (3 - (pc T : Int))) (FE T))) TrE

def massE : Expr := .add (sumE (types.map FE)) DE

theorem KG1_poly : KG1E.toPoly == (Expr.num 0).toPoly := by decide +kernel

theorem mass_poly : massE.toPoly == (Expr.num 0).toPoly := by decide +kernel

theorem KG1_identity {α : Type} [Lean.Grind.CommRing α] (q : Context α) : KG1E.denote q = 0 := by
  have h := Expr.eq_of_toPoly_eq q _ _ KG1_poly
  rw [h]; simp [Expr.denote, denoteInt_eq, Lean.Grind.Ring.intCast_zero]

theorem mass_identity {α : Type} [Lean.Grind.CommRing α] (q : Context α) : massE.denote q = 0 := by
  have h := Expr.eq_of_toPoly_eq q _ _ mass_poly
  rw [h]; simp [Expr.denote, denoteInt_eq, Lean.Grind.Ring.intCast_zero]

def Poly.terms : Poly → List (Int × Mon)
  | .num k => if k = 0 then [] else [(k, .unit)]
  | .add k m p => (k, m) :: Poly.terms p

def Mon.vars : Mon → List Nat
  | .unit => []
  | .mult pw m => pw.x :: Mon.vars m

def Mon.deg : Mon → Nat
  | .unit => 0
  | .mult pw m => pw.k + Mon.deg m

def TrP : Poly := TrE.toPoly

theorem Tr_structure :
    (Poly.terms TrP).length = 164 ∧
    (Poly.terms TrP).all (fun km => decide (km.1 ≥ 18) && km.1 % 6 == 0 && Mon.deg km.2 == 4) = true ∧
    ((Poly.terms TrP).map fun km => km.1 / 6).foldl min 1000 = 3 := by decide +kernel

theorem Tr_zero_set :
    (Poly.terms TrP).all (fun km => decide ((Mon.vars km.2).length ≥ 2)) = true ∧
    (∀ S S' : Fin 7, S ≠ S' → (Poly.terms TrP).any (fun km =>
        (Mon.vars km.2).all (fun v => v == S.val || v == S'.val) &&
        (Mon.vars km.2).contains S.val && (Mon.vars km.2).contains S'.val) = true) := by
  decide +kernel

end DMS
