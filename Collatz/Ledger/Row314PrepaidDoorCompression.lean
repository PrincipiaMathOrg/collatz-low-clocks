import Collatz.Ledger.Row314PrepaidTernaryEdges
import Collatz.Community.Ledger.RebookedCrossedOverlap

namespace CollatzConjecture.Row314PrepaidDoorCompression
open Row314PrepaidFrontier (old)
open Row314BatchRationalReturns (Returns arm)
open Row314SmallerTransfers (Meets)
open Row314PaidCrossed (PaidCrossed)
open Row314CommonRank (parent)
open ThreeHeightSixGateCertificates (Form value)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private scaled from Collatz.Ledger.Row314PrepaidRay12
open private stopped from Collatz.Ledger.Row314Ray12UnitReentry
open private ray_data centers prices from Collatz.Ledger.Row314PrepaidTernaryEdges
set_option maxRecDepth 60000
set_option exponentiation.threshold 25000

/-- A prepaid comparison whose certificate uses a single cheaper paired
    donor yields a direct old-rank transfer, in either arm orientation. -/
theorem compress {W : ℕ → ℕ} {h c e : ℕ}
    (link : (Meets (parent h) c ∧ Meets (9*parent h-1) (9*c-1)) ∨
      (Meets (parent h) (9*c-1) ∧ Meets (9*parent h-1) c))
    (door : (Meets c e ∧ Meets (9*c-1) (9*e-1)) ∨
      (Meets c (9*e-1) ∧ Meets (9*c-1) e))
    (pos : 0<e) (unit : e%9=1) (cost : W e<W (parent h)) : PaidCrossed W h := by
  rcases link with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases door with ⟨s,t⟩ | ⟨s,t⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨e,pos,unit,cost,RebookedCrossedOverlap.trans a s,
      RebookedCrossedOverlap.trans b t⟩)))
  · exact Or.inr ⟨e,pos,unit,cost,RebookedCrossedOverlap.trans a s,RebookedCrossedOverlap.trans b t⟩
  · exact Or.inr ⟨e,pos,unit,cost,RebookedCrossedOverlap.trans a t,RebookedCrossedOverlap.trans b s⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨e,pos,unit,cost,RebookedCrossedOverlap.trans a t,
      RebookedCrossedOverlap.trans b s⟩)))

private theorem integer_door {W : ℕ → ℕ} {a s j n q : ℕ}
    (ap : 0<a) (sp : 0<s) (qp : 0<q)
    (unit : ∀ u,(a+s*u)%9=1) (fee : ∀ u,W (a+s*u)≤2^4096*(a+s*u))
    (room : 2^4096*a+2^4096*(2^j*3^n)<2^(j+2*n))
    (lo : Returns 1 (a:ℤ) j 2 1) (hi : Returns 1 (9*(a:ℤ)-1) j 2 1) :
    let x := a+s*(2^(j+2*n)*q)
    ∃ e, 0<e ∧ e%9=1 ∧ W e<x ∧ Meets x e ∧ Meets (9*x-1) (9*e-1) := by
  let x := a+s*(2^(j+2*n)*q)
  let e := a+s*((2^j*3^n)*q)
  have ep : 0<e := Nat.add_pos_left ap _
  have xp : 0<x := Nat.add_pos_left ap _
  have lower : Returns 1 (a:ℤ) j (2*n) n := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated lo n
  have upper : Returns 1 (9*(a:ℤ)-1) j (2*n) n := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated hi n
  refine ⟨e,ep,unit _,(fee _).trans_lt (scaled room sp qp),?_,?_⟩
  · exact arm (b:=x) (c:=e) (t:=(s:ℤ)*q) (by decide : (1:ℤ)%2=1) lower
      (by dsimp only [x]; push_cast; ring) (by dsimp only [e]; push_cast; ring)
  · exact arm (b:=9*x-1) (c:=9*e-1) (t:=9*(s:ℤ)*q) (by decide : (1:ℤ)%2=1) upper
      (by rw [Nat.cast_sub (by omega)]; dsimp only [x]; push_cast; ring)
      (by rw [Nat.cast_sub (by omega)]; dsimp only [e]; push_cast; ring)

open Row314PrepaidTernaryEdges (Ray buyer helper)

/-- Every member of the five explicit repricing progressions already has
    an affordable direct old-rank transfer through the final unit donor. -/
theorem ternary_paid (r : Ray) (z h : ℕ) (eqn : parent h=buyer r z) : PaidCrossed old h := by
  obtain ⟨ap,op,phase,_,_,_,_,_,_,_,_,_,_,_,_,room⟩ := ray_data r
  obtain ⟨lo,hi⟩ := centers r
  obtain ⟨_,bp,less,_⟩ := prices r z
  have h1 (u : ℕ) : (r.data.anchor+(64*3^20)*u)%576=82 := by omega
  have fee (u : ℕ) : old (r.data.anchor+(64*3^20)*u)≤2^4096*(r.data.anchor+(64*3^20)*u) :=
    (Row314BatchRationalDiscount.upper_price Extra (h1 u)).trans (Nat.mul_le_mul_right _ (by decide +kernel))
  have direct := integer_door (W:=old) (a:=r.data.anchor) (s:=64*3^20) (j:=r.data.clock) (n:=10000)
    (q:=r.data.offset+r.data.stride*z) ap (by decide) (by omega) (fun u => by have := h1 u; omega) fee room lo hi
  obtain ⟨e,ep,eu,cost,low,up⟩ := direct
  have form : helper r z = r.data.anchor+(64*3^20)*(2^(r.data.clock+20000)*(r.data.offset+r.data.stride*z)) :=
    by unfold helper Row314PrepaidTernaryEdges.mid; rw [Nat.mul_assoc]
  apply compress (c:=helper r z) (e:=e)
  · rw [eqn]; exact Or.inl (Row314PrepaidTernaryEdges.straight r z)
  · rw [form]; exact Or.inl ⟨low,up⟩
  · exact ep
  · exact eu
  · rw [eqn]; exact (cost.trans_eq form.symm).trans (less.trans_le (Row314BatchMixedPrice.physical Extra bp))

/-- The ray-12 repriced edge to row 303 likewise collapses to the older
    crossed rule on the full published progression and every accepted lap count. -/
theorem ray12_paid {n : ℕ} (ok : Row314PrepaidRay12.fits n=true) (z h : ℕ)
    (eqn : parent h=Row314PrepaidFrontier.buyer (2^(162+2*n)*(z+1))) : PaidCrossed old h := by
  let t := 2^(162+2*n)*(z+1)
  let x := Row314PrepaidFrontier.buyer t
  let c := Row314PrepaidFrontier.helper t
  obtain ⟨lo,hi⟩ := Row314SideRowLinearPrice.centers
  obtain ⟨e,ep,eu,cost,low,up⟩ := integer_door (W:=old) (a:=64900246699) (s:=36691771392)
    (j:=162) (n:=n) (q:=z+1) (by decide) (by decide) (by omega) (fun _ => by omega)
    (fun _ => Row314SideRowLinearPrice.crossed_price (by omega)) (of_decide_eq_true ok) lo hi
  have src := stopped (f:=Row314Ray12UnitReentry.source) (lo:=Row314Ray12UnitReentry.lowerStop)
    (hi:=Row314Ray12UnitReentry.upperStop) (k:=27) (by decide) (by decide) (by decide +kernel) (by decide +kernel) t
  have gate := stopped (f:=(⟨64900246699,36691771392⟩:Form)) (lo:=Row314Ray12UnitReentry.upperStop)
    (hi:=Row314Ray12UnitReentry.lowerStop) (k:=24) (by decide) (by decide) (by decide +kernel) (by decide +kernel) t
  have cross₁ : Meets x (9*c-1) := ⟨27,24,src.1.trans gate.2.symm⟩
  have cross₂ : Meets (9*x-1) c := ⟨27,24,src.2.trans gate.1.symm⟩
  apply compress (c:=c) (e:=e)
  · rw [eqn]; exact Or.inr ⟨cross₁,cross₂⟩
  · exact Or.inl ⟨low,up⟩
  · exact ep
  · exact eu
  · have small : c<x := by dsimp only [c,x,Row314PrepaidFrontier.buyer,Row314PrepaidFrontier.helper]; omega
    have phys : x≤old x := Row314BatchMixedPrice.physical Extra (by dsimp only [x,Row314PrepaidFrontier.buyer]; omega)
    rw [eqn]; exact cost.trans (small.trans_le phys)

#print axioms compress
#print axioms ternary_paid
#print axioms ray12_paid
end CollatzConjecture.Row314PrepaidDoorCompression
