import Collatz.Community.Ledger.EvenCoverActualParent
import Collatz.Community.Ledger.OriginalSinglePairReduction

namespace CollatzConjecture.Row224Height10SingleGate

open Function TriplingNineStackedThree EvenCoverActualParent
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def B (t : ℕ) : ℕ := 69652+73728*t

def C (t : ℕ) : ℕ := 7739+8192*t

theorem physical (t : ℕ) : B t=244+288*(241+256*t) ∧
    2^10∣56+72*(241+256*t) ∧ ¬2^11∣56+72*(241+256*t) := by
  unfold B
  refine ⟨by omega,⟨17+18*t,by omega⟩,?_⟩
  rintro ⟨u,eq⟩
  omega

private theorem sourcePrice (t : ℕ) : 81000*B t ≤ W (B t) := by
  have form := (physical t).1
  have low : ¬2^19∣56+72*(241+256*t) :=
    fun h => (physical t).2.2 ((by decide : (2:ℕ)^11∣2^19).trans h)
  have low39 : ¬2^39∣56+72*(241+256*t) :=
    fun h => low ((by decide : (2:ℕ)^19∣2^39).trans h)
  rw [form]
  change _ ≤ ThreeLow224RankWindow.W 1 _
  rw [scaled224 1 _ low39, low224 _ low, residueRank_224]
  split <;> omega

private theorem donorPrice (u : ℕ) : W (C (1+9*u))=81000*C (1+9*u) := by
  let c := C (1+9*u)
  have form : c=91+144*(110+512*u) := by dsimp [c,C]; omega
  have r303 : c%144=91 := by rw [form]; omega
  have off224 : c%288≠244 := by rw [form]; omega
  have off314 : c%288≠82 := by rw [form]; omega
  have no23 : ¬2^23∣3*c-1 := by
    intro h
    obtain ⟨m,hm⟩ := (by decide : (256:ℕ)∣2^23).trans h
    rw [form] at hm
    omega
  have bottom : Bottom c := Or.inr (Or.inl r303)
  have high : ¬ ((¬Bottom c) ∨
      (c%288=244 ∧ 2^19 ∣ 56+72*(c/288) ∧ ¬2^27 ∣ 56+72*(c/288)) ∨
      (c%144=91 ∧ 2^23 ∣ 3*c-1) ∨
      (c%288=82 ∧ 2^22 ∣ 46+162*(c/288))) := by
    rintro (h|h|h|h)
    · exact h bottom
    · exact off224 h.1
    · exact no23 h.2
    · exact off314 h.1
  have special : ¬(c%288=244 ∧ 2^39∣56+72*(c/288)) := fun h => off224 h.1
  have middle : ¬(c%288=82 ∧ 4∣46+162*(c/288) ∧ ¬8∣46+162*(c/288)) := fun h => off314 h.1
  change ThreeLow224RankWindow.W 1 c=81000*c
  unfold ThreeLow224RankWindow.W ThreeExtendedSkipRank.W
  rw [ite_eq_right special, ite_eq_left (Or.inl ⟨r303,no23⟩),
    ite_eq_right high, ite_eq_right middle, form, residueRank_303,
    ite_eq_right (show (110+512*u)%8≠5 by omega)]
  ring

/-- Verify simultaneous affine meetings with the low row-303 donor C=(B-1)/9.
The two alternatives record the direct and reversed orientations. -/
def check (d r : ℕ) : Bool :=
  let X := B (1+9*r)
  let Y := C (1+9*r)
  let j := 13+d
  decide
    ((shortcutStep^[j] X=shortcutStep^[j] Y ∧
      shortcutStep^[j] (9*X-1)=shortcutStep^[j] (9*Y-1) ∧
      9*shortcutSlope j X=shortcutSlope j Y ∧
      9*shortcutSlope j (9*X-1)=shortcutSlope j (9*Y-1)) ∨
     (shortcutStep^[j] X=shortcutStep^[j] (9*Y-1) ∧
      shortcutStep^[j] (9*X-1)=shortcutStep^[j] Y ∧
      shortcutSlope j X=shortcutSlope j (9*Y-1) ∧
      81*shortcutSlope j (9*X-1)=shortcutSlope j Y))

theorem callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (d r t : ℕ) (hit : t%(9*2^d)=1+9*r) (checked : check d r=true)
    (below : TriplingAgreementBelowWith W P (B t)) :
    P (B t) ↔ P (9*B t-1) := by
  let m := t/(9*2^d)
  let t0 := 1+9*r
  let j := 13+d
  have tform : t=t0+(9*2^d)*m := by
    simpa only [m,t0,hit] using (Nat.mod_add_div t (9*2^d)).symm
  have bform : B t=B t0+2^j*(81*m) := by
    rw [tform]
    simp only [B,j,pow_add]
    ring
  have cform : C t=C t0+2^j*(9*m) := by
    rw [tform]
    simp only [C,j,pow_add]
    ring
  have bu : 9*B t-1=(9*B t0-1)+2^j*(729*m) := by
    rw [bform,Nat.mul_add,show 9*(2^j*(81*m))=2^j*(729*m) by ring]
    have : 1≤9*B t0 := by unfold B; omega
    omega
  have cu : 9*C t-1=(9*C t0-1)+2^j*(81*m) := by
    rw [cform,Nat.mul_add,show 9*(2^j*(9*m))=2^j*(81*m) by ring]
    have : 1≤9*C t0 := by unfold C; omega
    omega
  have address : t=1+9*(r+2^d*m) := by rw [tform]; dsimp only [t0]; ring
  have affordable : W (C t)<W (B t) := by
    have rankC : W (C t)=81000*C t := by rw [address,donorPrice]
    rw [rankC]
    have smaller : C t<B t := by unfold C B; omega
    exact (Nat.mul_lt_mul_of_pos_left smaller (by decide)).trans_le (sourcePrice t)
  have donor := below (C t) (by unfold C; omega) (by unfold C; omega) affordable
  change P (C t) ↔ P (9*C t-1) at donor
  have facts := of_decide_eq_true checked
  rcases facts with ⟨l,r,ls,rs⟩ | ⟨l,r,ls,rs⟩
  · have lower : shortcutStep^[j] (B t)=shortcutStep^[j] (C t) := by
      rw [bform,cform,shortcutIterate_add_pow,shortcutIterate_add_pow]
      change shortcutStep^[j] (B t0)=shortcutStep^[j] (C t0) at l
      change 9*shortcutSlope j (B t0)=shortcutSlope j (C t0) at ls
      rw [l,←ls]
      ring
    have upper : shortcutStep^[j] (9*B t-1)=shortcutStep^[j] (9*C t-1) := by
      rw [bu,cu,shortcutIterate_add_pow,shortcutIterate_add_pow]
      change shortcutStep^[j] (9*B t0-1)=shortcutStep^[j] (9*C t0-1) at r
      change 9*shortcutSlope j (9*B t0-1)=shortcutSlope j (9*C t0-1) at rs
      rw [r,←rs]
      ring
    exact (of_meet hp ⟨j,j,lower⟩).trans (donor.trans (of_meet hp ⟨j,j,upper⟩).symm)
  · have lower : shortcutStep^[j] (B t)=shortcutStep^[j] (9*C t-1) := by
      rw [bform,cu,shortcutIterate_add_pow,shortcutIterate_add_pow]
      exact congrArg₂ (·+·) l (congrArg (·*(81*m)) ls)
    have upper : shortcutStep^[j] (9*B t-1)=shortcutStep^[j] (C t) := by
      rw [bu,cform,shortcutIterate_add_pow,shortcutIterate_add_pow]
      change shortcutStep^[j] (9*B t0-1)=shortcutStep^[j] (C t0) at r
      change 81*shortcutSlope j (9*B t0-1)=shortcutSlope j (C t0) at rs
      rw [r,←rs]
      ring
    exact (of_meet hp ⟨j,j,lower⟩).trans (donor.symm.trans (of_meet hp ⟨j,j,upper⟩).symm)

theorem callback19 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (t : ℕ) (hit : t%72=19) (below : TriplingAgreementBelowWith W P (B t)) :
    P (B t) ↔ P (9*B t-1) :=
  callback hp 3 2 t hit (by decide +kernel) below

/-- Disjoint shallow cylinders found for the same donor. -/
def shallow : List (ℕ × ℕ) :=
  [(3,2),(4,4),(5,16),(5,13),(6,24),(6,5),
    (7,8),(7,17),(7,21),(8,168),(8,49),(8,245),(8,7)]

theorem shallow_checked : shallow.all (fun p => check p.1 p.2) = true := by
  decide +kernel

#print axioms callback19
#print axioms shallow_checked

end CollatzConjecture.Row224Height10SingleGate
