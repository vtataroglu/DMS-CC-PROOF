import DMS.Fluid

open Lean.Grind.CommRing

namespace DMS

theorem rat_pow_nonneg {a : Rat} (h : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by rw [Lean.Grind.Semiring.pow_zero]; decide
  | n + 1 => by rw [Lean.Grind.Semiring.pow_succ]; exact Rat.mul_nonneg (rat_pow_nonneg h n) h

theorem mon_nonneg (ctx : Context Rat) (h : ∀ v, 0 ≤ Var.denote ctx v) : ∀ m : Mon, 0 ≤ m.denote ctx
  | .unit => by simp [Mon.denote]; decide
  | .mult ⟨x, k⟩ m => by
    apply Rat.mul_nonneg _ (mon_nonneg ctx h m)
    match k with
    | 0 => simp [Power.denote]; decide
    | 1 => simpa [Power.denote] using h x
    | k + 2 => simpa [Power.denote] using rat_pow_nonneg (h x) (k + 2)

def Poly.nonnegCoeffs : Poly → Bool
  | .num k => decide (0 ≤ k)
  | .add k _ p => decide (0 ≤ k) && Poly.nonnegCoeffs p

theorem poly_nonneg (ctx : Context Rat) (h : ∀ v, 0 ≤ Var.denote ctx v) :
    ∀ p : Poly, Poly.nonnegCoeffs p = true → 0 ≤ p.denote ctx
  | .num k, hp => by
    simp [Poly.nonnegCoeffs] at hp
    simp [Poly.denote]
    exact Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg k hp
  | .add k m p, hp => by
    simp [Poly.nonnegCoeffs] at hp
    simp only [Poly.denote]
    apply Rat.add_nonneg _ (poly_nonneg ctx h p hp.2)
    rw [Lean.Grind.Ring.zsmul_eq_intCast_mul]
    exact Rat.mul_nonneg (Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg k hp.1) (mon_nonneg ctx h m)

theorem TrP_nonnegCoeffs : Poly.nonnegCoeffs TrE.toPoly = true := by decide +kernel

theorem Tr_nonneg (q : Context Rat) (h : ∀ v, 0 ≤ Var.denote q v) : 0 ≤ TrE.denote q := by
  have h1 := poly_nonneg q h TrE.toPoly TrP_nonnegCoeffs
  rw [Expr.denote_toPoly] at h1
  exact h1

end DMS
