namespace DMS

def has (t i : Nat) : Bool := (t >>> i) % 2 == 1

def zc (a b c i : Nat) : Nat :=
  (if has a i then 1 else 0) + (if has b i then 1 else 0) + (if has c i then 1 else 0)

def inM (a b c i : Nat) : Bool :=
  let zm := max (max (zc a b c 0) (zc a b c 1)) (zc a b c 2)
  zc a b c i == zm && decide (zc a b c i > 1)

def inD (a b c i : Nat) : Bool :=
  let allM := inM a b c 0 && inM a b c 1 && inM a b c 2
  !allM && inM a b c i

def allowed (S a b c : Nat) : List Nat :=
  (List.range 3).filter fun i => has (a ||| b ||| c) i && !has S i && !inD a b c i

def types : List Nat := List.range 7

def triples : List (Nat × Nat × Nat) :=
  types.flatMap fun a => types.flatMap fun b => types.map fun c => (a, b, c)

def holder (t : Nat) : Bool := has t 0

def club : Nat := 6

theorem club_sample_frozen : ∀ S : Fin 7, allowed S.val 6 6 6 = [] := by decide +kernel

def tablo : Nat → Nat → List Nat
  | 0, 1 => [0] | 0, 2 => [2] | 0, 3 => [0, 2] | 0, 4 => [1] | 0, 5 => [0, 1]
  | 1, 2 => [2] | 1, 3 => [2] | 1, 4 => [1] | 1, 5 => [1]
  | 2, 1 => [0] | 2, 2 => [2] | 2, 3 => [0, 2] | 2, 5 => [0]
  | 3, 2 => [2] | 3, 3 => [2]
  | 4, 1 => [0] | 4, 3 => [0] | 4, 4 => [1] | 4, 5 => [0, 1]
  | 5, 4 => [1] | 5, 5 => [1]
  | 6, 1 => [0] | 6, 3 => [0] | 6, 5 => [0]
  | _, _ => []

theorem first_order_table : ∀ S x : Fin 7,
    allowed S.val 6 6 x.val = tablo S.val x.val ∧
    allowed S.val 6 x.val 6 = tablo S.val x.val ∧
    allowed S.val x.val 6 6 = tablo S.val x.val := by decide +kernel

theorem sample_order_invariant : ∀ S a b c : Fin 7,
    allowed S.val a.val b.val c.val = allowed S.val b.val a.val c.val ∧
    allowed S.val a.val b.val c.val = allowed S.val a.val c.val b.val := by decide +kernel

def permMask (p : List Nat) (t : Nat) : Nat :=
  (List.range 3).foldl (fun acc i => if has t i then acc ||| (1 <<< p.getD i 0) else acc) 0

def maskOf (l : List Nat) : Nat := l.foldl (fun acc i => acc ||| (1 <<< i)) 0

def perms3 : List (List Nat) :=
  [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]]

theorem chunk_perm_symmetry : ∀ p ∈ perms3, ∀ S a b c : Fin 7,
    maskOf (allowed (permMask p S.val) (permMask p a.val) (permMask p b.val) (permMask p c.val))
      = permMask p (maskOf (allowed S.val a.val b.val c.val)) := by decide +kernel

theorem allowed_new : ∀ S a b c : Fin 7, ∀ j ∈ allowed S.val a.val b.val c.val,
    has S.val j = false := by decide +kernel

theorem O1_i : ∀ S a b c : Fin 7, holder S.val = true →
    (∃ j ∈ allowed S.val a.val b.val c.val, (S.val ||| (1 <<< j)) = 7) →
    ¬ (a.val = 6 ∧ b.val = 6 ∧ c.val = 6) := by decide +kernel

def nHold (t : Nat × Nat × Nat) : Nat :=
  (if holder t.1 then 1 else 0) + (if holder t.2.1 then 1 else 0) + (if holder t.2.2 then 1 else 0)

theorem O1_ii_count : (triples.filter fun t => nHold t == 1).length = 144 := by decide +kernel

theorem O1_ii : ∀ t ∈ triples, nHold t = 1 → allowed 6 t.1 t.2.1 t.2.2 = [0] := by decide +kernel

theorem O1_ii_note :
    (triples.filter fun t => decide (nHold t ≥ 2)).length = 135 ∧
    (triples.filter fun t => decide (nHold t ≥ 2) && allowed 6 t.1 t.2.1 t.2.2 == []).length = 117 ∧
    (triples.filter fun t => decide (nHold t ≥ 2) && allowed 6 t.1 t.2.1 t.2.2 == [0]).length = 18 := by
  decide +kernel

theorem club_needs_holder : ∀ t ∈ triples, nHold t = 0 → allowed 6 t.1 t.2.1 t.2.2 = [] := by
  decide +kernel

theorem chunk1_needs_holder : ∀ S : Fin 7, holder S.val = false → ∀ t ∈ triples,
    0 ∈ allowed S.val t.1 t.2.1 t.2.2 → nHold t ≥ 1 := by decide +kernel

theorem K2_corner : ∀ C ∈ [0, 1, 2, 4], ∀ k : Fin 7, (k.val &&& (7 - C)) ≠ 0 →
    (allowed C C C k.val ≠ [] ∧ ∀ j ∈ allowed C C C k.val, has C j = false) ∧
    (allowed C C k.val C ≠ [] ∧ ∀ j ∈ allowed C C k.val C, has C j = false) ∧
    (allowed C k.val C C ≠ [] ∧ ∀ j ∈ allowed C k.val C C, has C j = false) := by decide +kernel

theorem empty_downloads : ∀ t : Fin 7, t.val ≠ 0 →
    allowed 0 t.val 0 0 ≠ [] ∧ allowed 0 0 t.val 0 ≠ [] ∧ allowed 0 0 0 t.val ≠ [] := by
  decide +kernel

theorem two_part_needs_missing : ∀ S ∈ [3, 5, 6], ∀ t ∈ triples, ∀ m : Fin 3,
    has S m.val = false → m.val ∈ allowed S t.1 t.2.1 t.2.2 →
    (has t.1 m.val || has t.2.1 m.val || has t.2.2 m.val) = true := by decide +kernel

end DMS
