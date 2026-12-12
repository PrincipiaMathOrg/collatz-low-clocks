import Collatz.Community.Ledger.MixedLateCrossing
import Collatz.Community.Ledger.SeparateWalletCriterion

namespace CollatzConjecture.MixedLateActualWallet
open Function TriplingNineStackedThree EvenCoverActualParent
open SeparateWalletCriterion (passes arm_iff)
open MixedLateSquare (exponent grade source)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def full (b x : ℕ) : Prop := 0 < x ∧ ∀ k : Fin (196609*x),
  10+288*k.val < 196609*x → W (10+288*k.val) < W b

def pair (b x y : ℕ) : Prop :=
  x=y ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) ∨ (full b x ∧ full b y)

def witness (b H : ℕ) : Prop := ∃ i j : Fin (H+1),
  pair b (shortcutStep^[i.val] b) (shortcutStep^[j.val] (9*b-1))

instance (b x : ℕ) : Decidable (full b x) := by unfold full;infer_instance
instance (b x y : ℕ) : Decidable (pair b x y) := by unfold pair;infer_instance
instance (b H : ℕ) : Decidable (witness b H) := by unfold witness;infer_instance

private theorem from_budget {x b : ℕ} (px : 0 < x) (cash : cost*x ≤ W b) : full b x := by
  refine ⟨px,?_⟩
  intro k h
  exact (cap _).trans_lt ((Nat.mul_lt_mul_of_pos_left h (by decide : 0 < multiplier)).trans_le
    ((Nat.mul_assoc multiplier 196609 x).symm.le.trans cash))

theorem includes {b : ℕ} (bot : Bottom b) (ok : passes b=true) :
    witness b (max 768 b.log2) := by
  rcases Bool.or_eq_true_iff.mp ok with old|both
  · rcases Bool.or_eq_true_iff.mp old with cheap|met
    · obtain ⟨j,mem,h⟩:=List.any_eq_true.mp cheap
      have lj:=List.mem_range.mp mem
      change j < max 768 b.log2+1 at lj
      obtain ⟨px,py,l,r⟩:=of_decide_eq_true h
      have eq : cost=CommonRankParentTail.budget := by decide +kernel
      exact ⟨⟨j,lj⟩,⟨j,lj⟩,Or.inr (Or.inr (Or.inr
        ⟨from_budget px (by rw [eq];exact l.le.trans (bottom_floor bot)),
         from_budget py (by rw [eq];exact r.le.trans (bottom_floor bot))⟩))⟩
    · obtain ⟨j,mem,h⟩:=List.any_eq_true.mp met
      have lj:=List.mem_range.mp mem
      change j < max 768 b.log2+1 at lj
      refine ⟨⟨j,lj⟩,⟨j,lj⟩,?_⟩
      rcases of_decide_eq_true h with eq|a|a
      · exact Or.inl eq
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
  · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
    obtain ⟨i,li,px,l⟩:=(arm_iff _ _).mp l
    obtain ⟨j,lj,py,r⟩:=(arm_iff _ _).mp r
    exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,Or.inr (Or.inr (Or.inr ⟨from_budget px l,from_budget py r⟩))⟩

theorem pays {b H : ℕ} {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P b) (proof : witness b H) : P b ↔ P (9*b-1) := by
  obtain ⟨i,j,h⟩:=proof
  have path (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have buy {x : ℕ} (h : full b x) : P x ↔ P 1 := by
    apply wallet inv below h.1
    intro k hk
    exact h.2 ⟨k,by omega⟩ hk
  apply (path i b).trans
  apply Iff.trans _ (path j (9*b-1)).symm
  have base : P 1 ↔ P 2 := inv 1
  rcases h with eq|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · rw [eq]
  · rwa [x,y]
  · rw [x,y];exact base.symm
  · exact (buy x).trans (buy y).symm

theorem fails (t R : ℕ) (fit : 24*R+192 ≤ grade t) :
    ¬witness (source t) (exponent t+R) := by
  obtain ⟨_,old⟩:=MixedLateSquare.origin t
  obtain ⟨k,row,_,_⟩:=CommonRankMixedCentre.previous_low t
  have shape:=old.trans row
  have bot : Bottom (source t) := Or.inl (by omega)
  have big : 100 < source t := by omega
  rintro ⟨i,j,h⟩
  let x:=shortcutStep^[i.val] (source t)
  have ci : i.val ≤ exponent t+R := Nat.lt_succ_iff.mp i.isLt
  have cj : j.val ≤ exponent t+R := Nat.lt_succ_iff.mp j.isLt
  have f:=MixedLateSquare.floor t R i.val fit ci
  have above : 2 < x := by dsimp only [x];omega
  rcases h with eq|⟨e,_⟩|⟨e,_⟩|⟨l,_⟩
  · exact MixedLateSquare.rectangle t R i j fit ci cj eq
  · change x=1 at e;omega
  · change x=2 at e;omega
  · have wall:=EvenCoverStrictPrice.blocked_helper (x:=x) bot (by omega)
        (f.trans (Nat.mul_le_mul_right _ (by decide : (32:ℕ) ≤ 2^28)))
    obtain ⟨_,_,inside,expensive⟩:=wall
    exact (Nat.not_lt_of_ge expensive.le) (l.2 ⟨x,by omega⟩ inside)

private theorem mono {b H G : ℕ} (room : H ≤ G) (h : witness b H) : witness b G := by
  obtain ⟨i,j,p⟩:=h
  have le:=Nat.add_le_add_right room 1
  exact ⟨⟨i.val,i.isLt.trans_le le⟩,⟨j.val,j.isLt.trans_le le⟩,p⟩

theorem cofinal (N : ℕ) : ∃ t k, N < source t ∧ source t=244+288*k ∧
    ¬2^19 ∣ 56+72*k ∧ ¬witness (source t) (max 768 (source t).log2+N) := by
  obtain ⟨t,wide,fit,_⟩:=MixedLateSquare.cofinal N
  obtain ⟨ea,eb⟩:=MixedLateSquare.origin t
  obtain ⟨k,row,miss,_⟩:=CommonRankMixedCentre.previous_low t
  have shape:=eb.trans row
  have lt : (source t).log2 < exponent t := by
    apply (Nat.log2_lt (by omega : source t≠0)).mpr
    rw [ea,eb];unfold CommonRankMixedCentre.B
    have :=Nat.two_pow_pos (CommonRankMixedCentre.a t);omega
  have base : 768 ≤ exponent t := by rw [ea];unfold CommonRankMixedCentre.a;omega
  have room:=max_le base lt.le
  refine ⟨t,k,wide,shape,miss,?_⟩
  exact fun h => fails t N fit (mono (Nat.add_le_add_right room N) h)
#print axioms includes
#print axioms pays
#print axioms fails
#print axioms cofinal
end CollatzConjecture.MixedLateActualWallet
