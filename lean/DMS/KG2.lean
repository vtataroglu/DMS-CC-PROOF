import DMS.KG2Compute

namespace DMS.KG2

def ok (C : Nat) (r c : Rat) : Bool :=
  (certify C r c 0 0).1 && decide (0 < (certify C r c 0 0).2)

theorem baseRows : ok 0 (1/5) (1/2) = true ∧ ok 0 (1/10) 1 = true ∧
    ok 1 (1/10) (1/2) = true := by native_decide

theorem KG2_empty : ok 0 (1/5) (1/2) = true ∧ ok 0 (1/10) 1 = true :=
  ⟨baseRows.1, baseRows.2.1⟩

private theorem maskFacts : ∀ S a b c : Fin 7,
    maskOf (allowed S a b c) < 8 ∧ decode (maskOf (allowed S a b c)) = allowed S a b c := by
  decide +kernel

private theorem swapBack : ∀ m : Fin 8,
    permMask [1,0,2] (permMask [1,0,2] m) = m ∧
    permMask [2,1,0] (permMask [2,1,0] m) = m := by decide +kernel

theorem singleton_charts (C : Nat) : chartAllowed C = allowed := by
  funext S a b c
  unfold chartAllowed
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, hS⟩, ha⟩, hb⟩, hc⟩ := h
    let S' : Fin 7 := ⟨S,hS⟩
    let a' : Fin 7 := ⟨a,ha⟩
    let b' : Fin 7 := ⟨b,hb⟩
    let c' : Fin 7 := ⟨c,hc⟩
    have facts := maskFacts S' a' b' c'
    have back := swapBack ⟨_,facts.1⟩
    split
    · exact (congrArg (fun m => decode (permMask [1,0,2] m))
        (chunk_perm_symmetry [1,0,2] (by decide) S' a' b' c')).trans
          ((congrArg decode back.1).trans facts.2)
    · exact (congrArg (fun m => decode (permMask [2,1,0] m))
        (chunk_perm_symmetry [2,1,0] (by decide) S' a' b' c')).trans
          ((congrArg decode back.2).trans facts.2)
  · rfl

theorem singleton_certificates (r c : Rat) (ew es : Nat) :
    certify 2 r c ew es = certify 1 r c ew es ∧
    certify 4 r c ew es = certify 1 r c ew es := by
  simp only [certify, singleton_charts]
  exact ⟨rfl,rfl⟩

theorem KG2_singletons : ok 1 (1/10) (1/2) = true ∧ ok 2 (1/10) (1/2) = true ∧
    ok 4 (1/10) (1/2) = true := by
  have e := singleton_certificates (1/10) (1/2) 0 0
  have h := baseRows.2.2
  unfold ok at *
  rw [e.1,e.2]
  exact ⟨h,h,h⟩

theorem KG2_two_fine : ok 2 (1/50) 1 = true := by native_decide

theorem KG2_control :
    (certify 2 (1/50) (3/2) 0 0).2 < 0 ∧ (certify 2 (1/50) (3/2) 0 2).2 < 0 ∧
    (certify 2 (1/50) (3/2) 2 0).2 < 0 ∧ certify 2 (1/50) (3/2) 2 2 = (true, -3441243/15625000) := by
  native_decide

end DMS.KG2
