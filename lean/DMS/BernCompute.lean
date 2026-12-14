import DMS.Fluid
import Std.Data.HashMap

namespace DMS.Bern

abbrev Mono := Array Nat

def mono4 (S a b c : Nat) : Mono :=
  ((((Array.replicate 7 0).modify S (· + 1)).modify a (· + 1)).modify b (· + 1)).modify c (· + 1)

def rawFWith (rule : TransferRule) (T : Nat) : List (Mono × Int) :=
  (types.flatMap fun S => triples.filterMap fun t =>
      let w := weightWith rule S t.1 t.2.1 t.2.2 T
      if w = 0 then none else some (mono4 S t.1 t.2.1 t.2.2, w)) ++
  ((List.range 8).flatMap fun X => triples.filterMap fun t =>
      let w := weightWith rule T t.1 t.2.1 t.2.2 X
      if w = 0 then none else some (mono4 T t.1 t.2.1 t.2.2, -w))

def rawQDWith (rule : TransferRule) (T : Nat) : List (Mono × Int) :=
  [3, 5, 6].flatMap fun S => triples.filterMap fun t =>
    let w := weightWith rule S t.1 t.2.1 t.2.2 7
    if w = 0 then none else some ((mono4 S t.1 t.2.1 t.2.2).modify T (· + 1), w)

def rawF := rawFWith allowed
def rawQD := rawQDWith allowed

def deriv (k : Nat) (l : List (Mono × Int)) : List (Mono × Int) :=
  l.filterMap fun (mc : Mono × Int) =>
    let e := mc.1[k]!
    if e = 0 then none else some (mc.1.modify k (· - 1), mc.2 * (e : Int))

def mulSq (l : List (Mono × Int)) : List (Mono × Int) :=
  l.flatMap fun (mc : Mono × Int) => (List.range 7).map fun i => (mc.1.modify i (· + 1), mc.2)

def neg (l : List (Mono × Int)) : List (Mono × Int) := l.map fun (mc : Mono × Int) => (mc.1, -mc.2)

def combine (G : Array (List (Mono × Int))) : Array (Mono × Array Int) := Id.run do
  let mut h : Std.HashMap Mono (Array Int) := {}
  for T in [0:7] do
    for mc in G[T]! do
      h := h.alter mc.1 fun o => some ((o.getD (Array.replicate 7 0)).modify T (· + mc.2))
  return (h.toArray.filter fun x => x.2.any (· != 0))

def monos : Nat → Nat → List Mono
  | 0, _ => []
  | 1, n => [#[n]]
  | v + 1, n => (List.range (n + 1)).flatMap fun e => (monos v (n - e)).map fun m => m.push e

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def multinom (n : Nat) (g : Mono) : Nat := g.foldl (fun acc e => acc / fact e) (fact n)

def controlNumerators (sup : Array (Mono × Array Int)) (r : Nat) (g : Mono) : Array Int := Id.run do
  let mut acc := Array.replicate 7 (0 : Int)
  for ac in sup do
    let a := ac.1
    if (List.range 7).all (fun i => a[i]! ≤ g[i]!) then
      let d := (List.range 7).toArray.map fun i => g[i]! - a[i]!
      let m : Int := multinom r d
      for t in [0:7] do
        acc := acc.modify t (· + ac.2[t]! * m)
  return acc

def rowTotals (sup : Array (Mono × Array Int)) (n r : Nat) (g : Mono) : Nat × Nat :=
  ((controlNumerators sup r g).toList.map Int.natAbs |>.sum, multinom n g)

def rowScore (v : Nat × Nat) : Rat := (v.1 : Rat) / ((v.2 : Rat) * 12)

def peak {α : Type} (score : α → Rat) (start : α) (xs : List α) : α :=
  xs.foldl (fun a b => if score a < score b then b else a) start

def pairMax (sup : Array (Mono × Array Int)) (n r : Nat) : Nat × Nat :=
  peak rowScore (0, 1) ((monos 7 n).map (rowTotals sup n r))

def pairs : List (Nat × Nat) :=
  (List.range 7).flatMap fun k => ((List.range 7).drop (k+1)).map fun l => (k,l)

def kBound (G : Nat → Nat → Array (Mono × Array Int)) (d n : Nat) : Rat × (Nat × Nat) :=
  peak Prod.fst (0, (0,0)) (pairs.map fun (k,l) =>
    (rowScore (pairMax (G k l) n (n-d)), (k,l)))

def rawFA : Array (List (Mono × Int)) := (List.range 7).toArray.map rawF
def rawQDA : Array (List (Mono × Int)) := (List.range 7).toArray.map rawQD

def GF (k l : Nat) : Array (Mono × Array Int) :=
  combine ((List.range 7).toArray.map fun T => deriv k rawFA[T]! ++ neg (deriv l rawFA[T]!))

def Gb (k l : Nat) : Array (Mono × Array Int) :=
  combine ((List.range 7).toArray.map fun T =>
    mulSq (deriv k rawFA[T]! ++ neg (deriv l rawFA[T]!)) ++ deriv k rawQDA[T]! ++ neg (deriv l rawQDA[T]!))

def homogDeg (G : Nat → Nat → Array (Mono × Array Int)) (d : Nat) : Bool :=
  (List.range 7).all fun k => (List.range 7).all fun l =>
    (G k l).all fun ac => ac.1.size == 7 && ac.1.foldl (· + ·) 0 == d

end DMS.Bern
