import Collatz.Community.Ledger.ScaledResidualRecursion
import Collatz.Community.Ledger.MixedNamedEvenHelper

namespace CollatzConjecture.ScaledPersistentGates
open Function Finset TriplingNineStackedThree EvenCoverActualParent EvenCoverParentDensity
open MixedNamedEvenHelper (a c)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

private theorem not_old (t : ℕ) : Accepted (c t)≠true := by
  intro yes
  rcases Bool.or_eq_true_iff.mp yes with ready|contacted
  · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp ready
    have lim:=List.mem_range.mp mem
    change j < max 768 (c t).log2+1 at lim
    have h:=(MixedNamedEvenHelper.residual t j (by omega)).2.1
    obtain ⟨_,_,small,_⟩:=of_decide_eq_true ok
    have cap:=Nat.mul_le_mul_right (shortcutStep^[j] (c t))
      (by decide +kernel : 196609≤ CommonRankParentTail.budget)
    omega
  obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp contacted
  have lim:=List.mem_range.mp mem
  change j < max 768 (c t).log2+1 at lim
  obtain ⟨big,_,ne⟩:=MixedNamedEvenHelper.residual t j (by omega)
  rcases of_decide_eq_true ok with eq|⟨e,_⟩|⟨e,_⟩
  · exact ne eq
  · omega
  · omega

private theorem not_smaller (t : ℕ) : ScaledResidualRecursion.smaller (c t)=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have lo:=(Bool.and_eq_true_iff.mp yes).1
  obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp lo
  have lim:=List.mem_range.mp mem
  change j < max 768 (c t).log2+1 at lim
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤a t by unfold a;omega)
  have cpos : 100000<c t := by unfold c;omega
  have log : (c t).log2<a t+7 := by
    apply (Nat.log2_lt (by omega : c t≠0)).mpr
    rw [pow_add];unfold c;omega
  have wide : 770≤a t := by unfold a;omega
  have f:=MixedNamedEvenHelper.lower_floor t j (by omega)
  obtain ⟨pos,cost⟩:=of_decide_eq_true ok
  unfold ExactEvenGatePrice.last at cost
  omega

/-- Every sufficiently large actual bottom caller requires these eleven
distinct even helpers after strict rank, old acceptance, contact and exact
physical-size recursion have all been used. -/
theorem member {B : ℕ} (bot : Bottom B) (large : (2:ℕ)^830≤B) (s : Fin 11) :
    let t:=(B.log2-830)/6+s.val
    c t∈ScaledResidualRecursion.frontier B := by
  let t:=(B.log2-830)/6+s.val
  change c t∈ScaledResidualRecursion.frontier B
  have pos : 0<B := by omega
  have lg:= (Nat.le_log2 pos.ne').mpr large
  have lo : a t≤B.log2 := by dsimp [a,t];omega
  have hi : B.log2+1≤a t+66 := by dsimp [a,t];omega
  have pl : (2:ℕ)^(a t)≤B := (Nat.le_log2 pos.ne').mp lo
  have ph : B<2^(a t)*2^66 := by
    rw [←pow_add];exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have seed:= Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 10≤a t by unfold a;omega)
  have cmin : 64*2^(a t)≤c t := by unfold c;omega
  have cmax : c t≤72*B := by unfold c;omega
  have wt : B<weight 5*c t := by
    have good:=Nat.mul_le_mul_right (c t) (by decide +kernel : (2:ℕ)^60≤weight 5)
    omega
  have fee:=cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom B bot] at fee
  have price : W (c t)=2097152000*(weight 5*c t) := by
    rw [MixedNamedEvenHelper.named,ExactEvenGatePrice.price]
    unfold ExactEvenGatePrice.rate
    ring
  have strict : W B≤ W (c t) := by rw [price];change W B≤(2097152000*1)*B at fee;omega
  have upper:=(ScaledOuterTrajectories.compact bot).2.1
  have row : c t%288=10 := by rw [MixedNamedEvenHelper.named];omega
  have inside : c t<196609*ScaledOuterTrajectories.top B := by omega
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr inside,row,strict,not_old t⟩,not_smaller t⟩

theorem count_lower {B : ℕ} (bot : Bottom B) (large : (2:ℕ)^830≤B) :
    11≤(ScaledResidualRecursion.frontier B).card := by
  let f:=fun s : Fin 11 => c ((B.log2-830)/6+s.val)
  have inj : Function.Injective f := by
    intro s u h
    dsimp [f,c] at h
    have high (n : ℕ) : 1024≤(2:ℕ)^(a n) :=
      Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 10≤a n by unfold a;omega)
    have p:=high ((B.log2-830)/6+s.val)
    have q:=high ((B.log2-830)/6+u.val)
    have e : (2:ℕ)^(a ((B.log2-830)/6+s.val))=2^(a ((B.log2-830)/6+u.val)) := by omega
    have ex:=(Nat.pow_right_injective (by decide : 2≤(2:ℕ))) e
    apply Fin.ext;unfold a at ex;omega
  have cover : (univ : Finset (Fin 11)).image f ⊆ ScaledResidualRecursion.frontier B := by
    intro d hd
    obtain ⟨s,_,rfl⟩:=mem_image.mp hd
    exact member bot large s
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card cover

#print axioms member
#print axioms count_lower
end CollatzConjecture.ScaledPersistentGates
