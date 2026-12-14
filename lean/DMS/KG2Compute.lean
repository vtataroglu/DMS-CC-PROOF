import DMS.BernCompute

namespace DMS.KG2
open DMS.Bern

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rawB (T : Nat) : List (Mono × Int) := rawFA[T]! ++ rawQDA[T]!

def vTermsWith (rows : Nat → List (Mono × Int)) (C : Nat) (c : Rat) : List (Mono × Rat) :=
  let absent := [0, 1, 2].filter fun j => !has C j
  absent.flatMap fun j => types.flatMap fun S =>
    if has S j then
      ((rows S).map fun mc => (mc.1, (mc.2 : Rat))) ++ [((Array.replicate 7 0).modify S (· + 1), -6 * c)]
    else []

def vTerms := vTermsWith rawB

def subst (C : Nat) (r : Rat) (e : Mono) (a : Rat) : List (Mono × Rat) :=
  let eC := e[C]!
  let d' := e.foldl (· + ·) 0 - eC
  let w : Mono := (e.set! C 0).push 0
  (List.range (eC + 1)).map fun m =>
    (w.set! 7 (m + d'), a * (binom eC m : Rat) * (-r) ^ m * r ^ d')

def collect (l : List (Mono × Rat)) : Array (Mono × Rat) := Id.run do
  let mut h : Std.HashMap Mono Rat := {}
  for mc in l do
    h := h.alter mc.1 fun o => some (o.getD 0 + mc.2)
  return h.toArray.filter fun x => x.2 != 0

def monosOn : List Nat → Nat → List Mono
  | [], 0 => [Array.replicate 8 0]
  | [], _ + 1 => []
  | i :: rest, n => (List.range (n + 1)).flatMap fun e => (monosOn rest (n - e)).map fun m => m.set! i e

def wdeg (m : Mono) : Nat := (List.range 7).foldl (fun acc i => acc + m[i]!) 0

def chartCorner (C : Nat) := if C == 2 || C == 4 then 1 else C

def decode (m : Nat) : List Nat := (List.range 3).filter (has m ·)

def chartAllowed (C : Nat) : TransferRule := fun S a b c =>
  if (C == 2 || C == 4) && S < 7 && a < 7 && b < 7 && c < 7 then
    let p := if C == 2 then [1,0,2] else [2,1,0]
    decode (permMask p (maskOf (allowed (permMask p S) (permMask p a)
      (permMask p b) (permMask p c))))
  else allowed S a b c

def certifyIn (rule : TransferRule) (C : Nat) (r c : Rat) (ew es : Nat) : Bool × Rat := Id.run do
  let rows := (List.range 7).toArray.map fun t => rawFWith rule t ++ rawQDWith rule t
  let E := collect ((vTermsWith (fun t => rows[t]!) C c).flatMap fun mc => subst C r mc.1 mc.2)
  let noConst := E.all fun x => x.1[7]! != 0

  let Q := E.map fun x => (x.1.set! 7 (x.1[7]! - 1), x.2)
  let ds := Q.foldl (fun acc x => max acc x.1[7]!) 0
  let dw := Q.foldl (fun acc x => max acc (wdeg x.1)) 0
  let ns := ds + es
  let nw := dw + ew
  let slots := (List.range 7).filter (· != C)
  let mut minc : Option Rat := none
  for j in [0:ns+1] do
    let mut acc : Std.HashMap Mono Rat := {}
    for x in Q do
      let i := x.1[7]!
      if i ≤ j then
        let f : Rat := (binom j i : Rat) / (binom ns i : Rat)
        let al := x.1.set! 7 0
        let e := nw - wdeg al
        for dl in monosOn slots e do
          let g : Mono := (List.range 8).toArray.map fun t => al[t]! + dl[t]!
          let mlt : Rat := (dl.foldl (fun a k => a / fact k) (fact e) : Nat)
          acc := acc.alter g fun o => some (o.getD 0 + f * x.2 * mlt)
      else pure ()
    for y in acc.toArray do
      minc := some (match minc with | none => y.2 | some m => min m y.2)
  return (noConst, minc.getD 0)

def certify (C : Nat) (r c : Rat) (ew es : Nat) : Bool × Rat :=
  certifyIn (chartAllowed C) (chartCorner C) r c ew es

end DMS.KG2
