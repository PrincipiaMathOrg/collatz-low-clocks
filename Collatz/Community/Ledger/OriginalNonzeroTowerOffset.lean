import Collatz.Community.Ledger.OriginalSharpTowerExitFork

/-! # Reverse transport of a nonzero displacement from an odd crest

The displacement is the distance between the physical plus-one coordinate
and its ternary main term. Reversing an odd letter contracts its signed
value by two thirds. Reversing an even letter sends it to twice itself
minus one. An integral nonzero displacement therefore stays nonzero.
-/
namespace CollatzConjecture.OriginalNonzeroTowerOffset

open Function
open TriplingPhysicalBitHorizonWords (Route odds odds_le itinerary)
open private route_append odds_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
open private take_suffix from Collatz.Community.Ledger.WidePaidShortPaths
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 250000

def gap (x v : ℕ) := (x-v)+(v-x)

private theorem even_move {z v : ℕ} (off : z+1≠v) :
    2*z+1≠2*v ∧ gap (2*z+1) (2*v)≤3*gap (z+1) v := by
  unfold gap
  omega

private theorem odd_move {x z v : ℕ} (step : 3*x+1=2*z) (off : z+1≠3*v) :
    x+1≠2*v ∧ 3*gap (x+1) (2*v)=2*gap (z+1) (3*v) := by
  unfold gap
  omega

/-- Every reversed letter uses only integer coordinates. Both signs of
the final displacement are included, without an assumption on the source size. -/
theorem backward {w : List Bool} {y z v : ℕ} (path : Route w y z) (off : z+1≠3^(odds w)*v) :
    y+1≠2^w.length*v ∧
    3^(odds w)*gap (y+1) (2^w.length*v) ≤
      (2^(odds w)*3^(w.length-odds w))*gap (z+1) (3^(odds w)*v) := by
  induction w using List.reverseRecOn generalizing z v with
  | nil =>
    change y=z at path
    subst z
    simpa [odds] using And.intro off (le_refl (gap (y+1) v))
  | append_singleton w b ih =>
    obtain ⟨x,pre,last⟩:=(route_append w [b] y z).mp path
    have len : (w++[b]).length=w.length+1 := by simp
    have avail:=odds_le w
    have twice : 3^(odds w)*(2*v)=2*(3^(odds w)*v) := by ring
    have source : 2^(w.length+1)*v=2^w.length*(2*v) := by rw [pow_succ,Nat.mul_assoc]
    cases b with
    | false =>
      obtain ⟨s,step,stop⟩:=last
      change s=z at stop
      subst s
      have num : odds (w++[false])=odds w := by rw [odds_append];rfl
      rw [num] at off
      have move:=even_move off
      rw [←step,←twice] at move
      obtain ⟨first,cap⟩:=ih pre move.1
      rw [num,len,source,show w.length+1-odds w=(w.length-odds w)+1 by omega,pow_succ 3]
      refine ⟨first,cap.trans ?_⟩
      calc
        _ ≤ (2^(odds w)*3^(w.length-odds w))*(3*gap (z+1) (3^(odds w)*v)) := Nat.mul_le_mul_left _ move.2
        _ = _ := by ring
    | true =>
      obtain ⟨s,step,stop⟩:=last
      change s=z at stop
      subst s
      have num : odds (w++[true])=odds w+1 := by rw [odds_append];rfl
      have triple : 3^(odds w+1)*v=3*(3^(odds w)*v) := by rw [pow_succ' 3,Nat.mul_assoc]
      rw [num,triple] at off
      have move:=odd_move step off
      rw [←twice] at move
      obtain ⟨first,cap⟩:=ih pre move.1
      rw [num,len,source,Nat.add_sub_add_right]
      refine ⟨first,?_⟩
      calc
        _ = 3*(3^(odds w)*gap (y+1) (2^w.length*(2*v))) := by rw [pow_succ' 3,Nat.mul_assoc]
        _ ≤ 3*((2^(odds w)*3^(w.length-odds w))*gap (x+1) (3^(odds w)*(2*v))) := Nat.mul_le_mul_left _ cap
        _ = (2^(odds w)*3^(w.length-odds w))*(3*gap (x+1) (3^(odds w)*(2*v))) := by ring
        _ = _ := by rw [move.2,triple,pow_succ 2];ring

/-- Three odd contractions cost more than one loss of a factor of three. -/
theorem contraction_bound {k e : ℕ} (cap : 3^k≤2^k*3^e) : k≤3*e := by
  by_contra! bad
  let n:=k-3*e
  have pos : 0<n := by dsimp only [n];omega
  have sum : k=3*e+n := by dsimp only [n];omega
  have strict : (24:ℕ)^e*2^n<27^e*3^n :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 24≤27) e)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide : 2<3) pos.ne') (by positivity))
  have l : 2^k*3^e=24^e*2^n := by
    rw [sum,pow_add,pow_mul,show (24:ℕ)=2^3*3 by decide,mul_pow];ring
  have r : 3^k=27^e*3^n := by rw [sum,pow_add,pow_mul];rfl
  exact cap.not_gt (l.trans_lt (strict.trans_eq r.symm))

/-- A nonzero offset of size at most 3^c limits how many ternary
digits any incoming trajectory can consume with its available even letters. -/
theorem suffix {j y K k w c : ℕ} (enough : k≤ shortcutOddCount j y) (precision : k≤K)
    (off : T^[j] y+1≠3^K*w) (small : gap (T^[j] y+1) (3^K*w)≤3^c) :
    k≤3*(j-shortcutOddCount j y+c) := by
  obtain ⟨e,s,clock,count⟩:=take_suffix k j y enough
  obtain ⟨v,len,path⟩:=words s (T^[e] y)
  rw [←iterate_add_apply,show s+e=j by omega] at path
  have num : odds v=k := by have c:=(itinerary path).2.symm;rwa [len,count] at c
  have base : 3^(odds v)*(3^(K-k)*w)=3^K*w := by rw [num,←Nat.mul_assoc,←pow_add,show k+(K-k)=K by omega]
  obtain ⟨nz,cap⟩:=backward (v:=3^(K-k)*w) path (base ▸ off)
  rw [base,num,len] at cap
  have lower : 0<gap (T^[e] y+1) (2^v.length*(3^(K-k)*w)) := by unfold gap;omega
  rw [len] at lower
  have more:=shortcutOddCount_add e s y
  rw [clock,count] at more
  have early:=shortcutOddCount_le e y
  have evens : s-k≤j-shortcutOddCount j y := by omega
  apply contraction_bound
  calc
    3^k ≤ _ := Nat.le_mul_of_pos_right _ lower
    _ ≤ _ := cap
    _ ≤ (2^k*3^(s-k))*3^c := Nat.mul_le_mul_left _ small
    _ ≤ (2^k*3^(j-shortcutOddCount j y))*3^c :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) evens))
    _ = _ := by rw [pow_add];ring

#print axioms backward
#print axioms suffix
end CollatzConjecture.OriginalNonzeroTowerOffset
