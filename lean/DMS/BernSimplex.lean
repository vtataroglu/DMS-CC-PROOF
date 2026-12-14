import DMS.Bernstein

namespace DMS.Bern

private theorem peak_ge_start {α : Type} (s : α → Rat) (xs : List α) (a : α) :
    s a ≤ s (peak s a xs) := by
  induction xs generalizing a with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [peak, List.foldl_cons]
    split <;> rename_i h
    · exact Rat.le_trans (Rat.le_of_lt h) (ih x)
    · exact ih a

private theorem peak_ge_mem {α : Type} (s : α → Rat) (xs : List α) (a x : α)
    (hx : x ∈ xs) : s x ≤ s (peak s a xs) := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp only [peak, List.foldl_cons]
      split <;> rename_i hlt
      · exact peak_ge_start s ys x
      · exact Rat.le_trans (by grind) (peak_ge_start s ys a)
    · exact ih _ h

theorem row_le_kBound (G : Nat → Nat → Array (Mono × Array Int)) (d n k l : Nat)
    (pair : (k,l) ∈ pairs) (g : Mono) (index : g ∈ monos 7 n) :
    rowScore (rowTotals (G k l) n (n-d) g) ≤ (kBound G d n).1 := by
  let row := rowTotals (G k l) n (n-d)
  let entry (p : Nat × Nat) := (rowScore (pairMax (G p.1 p.2) n (n-d)), p)
  have h₁ := peak_ge_mem rowScore ((monos 7 n).map row) (0,1) (row g)
    (List.mem_map.mpr ⟨g,index,rfl⟩)
  have h₂ := peak_ge_mem (fun x : Rat × (Nat × Nat) => x.1)
    (pairs.map entry) (0,(0,0)) (entry (k,l)) (List.mem_map.mpr ⟨(k,l),pair,rfl⟩)
  exact Rat.le_trans h₁ h₂

private def bins (w : List (Fin 7)) : List Nat :=
  [w.count 6, w.count 5, w.count 4, w.count 3, w.count 2, w.count 1, w.count 0]

def histogram (w : List (Fin 7)) : Mono := (bins w).reverse.toArray

private theorem bins_sum (w : List (Fin 7)) : (bins w).sum = w.length := by
  induction w with
  | nil => decide
  | cons i w ih =>
    have cases7 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by
      have h := i.isLt
      simp only [Fin.ext_iff]
      omega
    simp only [bins, List.sum_cons, List.sum_nil] at ih ⊢
    rcases cases7 with h|h|h|h|h|h|h <;> subst i <;>
      simp at * <;> omega

private theorem exponent_mem (es : List Nat) (hne : es ≠ []) :
    es.reverse.toArray ∈ monos es.length es.sum := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    cases es with
    | nil => simp [monos]
    | cons b rest =>
      simp only [List.length_cons, List.sum_cons, monos, List.mem_flatMap, List.mem_map]
      refine ⟨a, List.mem_range.mpr (by omega), (b :: rest).reverse.toArray, ?_, ?_⟩
      · simpa using ih (by simp)
      · simp [List.reverse_cons]

theorem histogram_mem (w : List (Fin 7)) : histogram w ∈ monos 7 w.length := by
  have h := exponent_mem (bins w) (by simp [bins])
  rw [bins_sum] at h
  exact h

open Lean.Grind

def project {A : Type} [Ring A] : List Bool → (Nat → A) → A
  | [], _ => 0
  | b :: bs, f => (if b then f 0 else -f 0) + project bs (fun i => f (i+1))

private def getInt (xs : List Int) (i : Nat) : Int := xs[i]?.getD 0

private theorem project_zero {A : Type} [Ring A] (bs : List Bool) :
    project bs (fun _ => (0:A)) = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [project, ih] <;> grind

private theorem signed_le (bs : List Bool) (xs : List Int) :
    project bs (getInt xs) ≤ ((xs.map Int.natAbs).sum : Nat) := by
  induction bs generalizing xs with
  | nil => change (0:Int) ≤ ↑_; omega
  | cons b bs ih =>
    cases xs with
    | nil =>
      have hz : getInt [] = fun _ => 0 := by funext i; simp [getInt]
      rw [hz, project_zero]; decide
    | cons x xs =>
      have h := ih xs
      change (if b then x else -x) + project bs (getInt xs) ≤ _
      simp only [List.map_cons, List.sum_cons, Int.natCast_add]
      apply Int.add_le_add _ h
      split <;> cases x <;> simp <;> omega

def signedControl (sup : Array (Mono × Array Int)) (n r : Nat) (bs : List Bool)
    (g : Mono) : Rat :=
  ((project bs (getInt (controlNumerators sup r g).toList) : Int) : Rat) /
    ((multinom n g : Rat) * 12)

private theorem signed_le_row (sup : Array (Mono × Array Int)) (n r : Nat)
    (s : List Bool) (g : Mono) :
    signedControl sup n r s g ≤ rowScore (rowTotals sup n r g) := by
  unfold signedControl rowScore rowTotals
  rw [Rat.div_def, Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right
  · simpa only [Rat.intCast_natCast] using
      Rat.intCast_le_intCast.mpr (signed_le s (controlNumerators sup r g).toList)
  · have h : (0 : Rat) ≤ (multinom n g : Rat) := by
      change ((0 : Nat) : Rat) ≤ _
      exact Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    by_cases hz : (multinom n g : Rat) * 12 = 0
    · rw [hz, Rat.inv_zero]; exact Rat.le_refl
    · apply Rat.le_of_lt (Rat.inv_pos.mpr _)
      grind

section Simplex
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def mix (q : List (Fin 7 × R)) (f : Fin 7 → R) : R :=
  q.foldr (fun x t => x.2 * f x.1 + t) 0

private theorem mix_bound (q : List (Fin 7 × R)) (f : Fin 7 → R) (M : R)
    (pos : ∀ x ∈ q, 0 ≤ x.2) (h : ∀ i, f i ≤ M) :
    mix q f ≤ mix q (fun _ => 1) * M := by
  induction q with
  | nil => simp [mix]; grind
  | cons x xs ih =>
    have ht := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    have hx := OrderedRing.mul_le_mul_of_nonneg_left (h x.1) (pos x (by simp))
    simp only [mix, List.foldr_cons] at *
    grind

def bernEval (q : List (Fin 7 × R)) (f : Mono → R) : Nat → List (Fin 7) → R
  | 0, path => f (histogram path)
  | n+1, path => mix q (fun i => bernEval q f n (i :: path))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in

theorem partition_of_unity (q : List (Fin 7 × R)) (unit : mix q (fun _ => 1) = 1)
    (n : Nat) (path : List (Fin 7)) : bernEval q (fun _ => 1) n path = 1 := by
  induction n generalizing path with
  | zero => rfl
  | succ n ih => simpa only [bernEval, ih] using unit

private theorem mix_nonneg (q : List (Fin 7 × R)) (f : Fin 7 → R)
    (pos : ∀ x ∈ q, 0 ≤ x.2) (h : ∀ i, 0 ≤ f i) : 0 ≤ mix q f := by
  induction q with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have ht := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    have hx := OrderedRing.mul_nonneg (pos x (by simp)) (h x.1)
    change 0 ≤ x.2 * f x.1 + mix xs f
    grind

theorem simplex_nonneg (q : List (Fin 7 × R)) (f : Mono → R)
    (pos : ∀ x ∈ q, 0 ≤ x.2) (h : ∀ g, 0 ≤ f g) (n : Nat) (path : List (Fin 7)) :
    0 ≤ bernEval q f n path := by
  induction n generalizing path with
  | zero => exact h _
  | succ n ih => exact mix_nonneg q _ pos (fun i => ih (i :: path))

theorem simplex_bound (q : List (Fin 7 × R)) (f : Mono → R) (M : R)
    (pos : ∀ x ∈ q, 0 ≤ x.2) (unit : mix q (fun _ => 1) = 1)
    (n : Nat) (path : List (Fin 7))
    (h : ∀ g ∈ monos 7 (n+path.length), f g ≤ M) :
    bernEval q f n path ≤ M := by
  induction n generalizing path with
  | zero => apply h; simpa using histogram_mem path
  | succ n ih =>
    apply Std.le_trans (mix_bound q _ M pos (fun i => ih (i::path) (by
      have eqn : n + (i::path).length = n+1+path.length := by simp only [List.length_cons]; omega
      rw [eqn]; exact h)))
    rw [unit]; grind

theorem certified_simplex_bound (G : Nat → Nat → Array (Mono × Array Int))
    (d n k l : Nat) (pair : (k,l) ∈ pairs) (q : List (Fin 7 × R))
    (pos : ∀ x ∈ q, 0 ≤ x.2) (unit : mix q (fun _ => 1) = 1)
    (lift : Rat → R) (mono : ∀ a b, a ≤ b → lift a ≤ lift b) (s : List Bool) :
    bernEval q (fun g => lift (signedControl (G k l) n (n-d) s g)) n [] ≤
      lift (kBound G d n).1 := by
  apply simplex_bound q _ _ pos unit
  intro g membership
  apply mono
  exact Rat.le_trans (signed_le_row _ _ _ _ _) (row_le_kBound G d n k l pair g (by simpa using membership))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem mix_linear (q : List (Fin 7 × R)) (A B : R) (f g : Fin 7 → R) :
    mix q (fun i => A * f i + B * g i) = A * mix q f + B * mix q g := by
  induction q with
  | nil => simp [mix]; grind
  | cons x xs ih => simp only [mix, List.foldr_cons] at *; grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem eval_linear (q : List (Fin 7 × R)) (A B : R) (f g : Mono → R)
    (n : Nat) (w : List (Fin 7)) :
    bernEval q (fun h => A * f h + B * g h) n w =
      A * bernEval q f n w + B * bernEval q g n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [bernEval, ih]; apply mix_linear

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem eval_project (q : List (Fin 7 × R)) (bs : List Bool) (f : Nat → Mono → R)
    (n : Nat) (w : List (Fin 7)) :
    bernEval q (fun g => project bs (fun i => f i g)) n w =
      project bs (fun i => bernEval q (f i) n w) := by
  induction bs generalizing f with
  | nil =>
    have h := eval_linear q 0 0 (f 0) (f 0) n w
    simpa only [project, Semiring.zero_mul, AddCommMonoid.zero_add] using h
  | cons b bs ih =>
    cases b <;>
      first
      | simpa only [project, Bool.false_eq_true, ite_false, Semiring.one_mul,
          Ring.neg_mul, ih] using
            eval_linear q (-1) 1 (f 0) (fun g => project bs (fun i => f (i+1) g)) n w
      | simpa only [project, ite_true, Semiring.one_mul, ih] using
            eval_linear q 1 1 (f 0) (fun g => project bs (fun i => f (i+1) g)) n w

structure ControlMap (R : Type) [CommRing R] [LE R] where
  val : Rat → R
  zero : val 0 = 0
  add : ∀ x y, val (x+y) = val x + val y
  neg : ∀ x, val (-x) = -val x
  mono : ∀ a b, a ≤ b → val a ≤ val b

private theorem project_map {A B : Type} [Ring A] [Ring B] (L : A → B)
    (z : L 0 = 0) (a : ∀ x y, L (x+y) = L x + L y)
    (m : ∀ x, L (-x) = -L x) (bs : List Bool) (f : Nat → A) :
    L (project bs f) = project bs (fun i => L (f i)) := by
  induction bs generalizing f with
  | nil => exact z
  | cons b bs ih => cases b <;> simp [project,a,m,ih]

def component (G : Nat → Nat → Array (Mono × Array Int)) (d n k l : Nat)
    (i : Nat) (g : Mono) : Rat :=
  ((getInt (controlNumerators (G k l) (n-d) g).toList i : Int) : Rat) /
    ((multinom n g : Rat) * 12)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem projection_identity (G : Nat → Nat → Array (Mono × Array Int)) (d n k l : Nat)
    (L : ControlMap R) (bs : List Bool) (g : Mono) :
    L.val (signedControl (G k l) n (n-d) bs g) =
      project bs (fun i => L.val (component G d n k l i g)) := by
  let den : Rat := (multinom n g : Rat) * 12
  let a (z : Int) := L.val ((z:Rat) * den⁻¹)
  apply project_map a _ _ _ bs
  · simp [a, Rat.zero_mul, L.zero]
  · intro x y; simp [a, Rat.intCast_add, Rat.add_mul, L.add]
  · intro x; simp [a, Rat.intCast_neg, Rat.neg_mul, L.neg]

def l1 [DecidableLT R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n+1, f => (if f 0 < 0 then -f 0 else f 0) + l1 n (fun i => f (i+1))

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem attaining_signs [DecidableLT R] (m : Nat) (f : Nat → R) :
    ∃ bs : List Bool, project bs f = l1 m f := by
  induction m generalizing f with
  | zero => exact ⟨[],rfl⟩
  | succ m ih =>
    obtain ⟨bs,h⟩ := ih (fun i => f (i+1))
    by_cases neg : f 0 < 0
    · exact ⟨false::bs, by simp [project, l1, neg, h]⟩
    · exact ⟨true::bs, by simp [project, l1, neg, h]⟩

theorem simplex_l1 [DecidableLT R] (G : Nat → Nat → Array (Mono × Array Int)) (d n k l : Nat)
    (pair : (k,l) ∈ pairs) (q : List (Fin 7 × R)) (pos : ∀ x ∈ q, 0 ≤ x.2)
    (unit : mix q (fun _ => 1) = 1) (L : ControlMap R) :
    l1 7 (fun i => bernEval q (fun g => L.val (component G d n k l i g)) n []) ≤
      L.val (kBound G d n).1 := by
  obtain ⟨bs,h⟩ := attaining_signs 7 (fun i => bernEval q
    (fun g => L.val (component G d n k l i g)) n [])
  rw [← h, ← eval_project]
  simpa only [projection_identity] using certified_simplex_bound G d n k l pair q pos unit L.val L.mono bs

theorem KF_simplex12 [DecidableLT R] (k l : Nat) (pair : (k,l) ∈ pairs)
    (q : List (Fin 7 × R)) (pos : ∀ x ∈ q, 0 ≤ x.2) (unit : mix q (fun _ => 1) = 1)
    (L : ControlMap R) :
    l1 7 (fun i => bernEval q (fun g => L.val (component GF 3 12 k l i g)) 12 []) ≤ L.val (42/11) := by
  simpa only [KF_deg12] using simplex_l1 GF 3 12 k l pair q pos unit L

theorem Kb_simplex12 [DecidableLT R] (k l : Nat) (pair : (k,l) ∈ pairs)
    (q : List (Fin 7 × R)) (pos : ∀ x ∈ q, 0 ≤ x.2) (unit : mix q (fun _ => 1) = 1)
    (L : ControlMap R) :
    l1 7 (fun i => bernEval q (fun g => L.val (component Gb 4 12 k l i g)) 12 []) ≤ L.val (42/11) := by
  simpa only [Kb_deg12] using simplex_l1 Gb 4 12 k l pair q pos unit L

end Simplex
end DMS.Bern
