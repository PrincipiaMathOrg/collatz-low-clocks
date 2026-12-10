import Collatz.Community.Ledger.RegistryFiberCount

/-! Finite head/middle/tail counting. Sources with the same middle
inject into their admissible tails. Destination words from distinct
heads or middles remain distinct because all cut positions are fixed. -/
namespace CollatzConjecture.RegistrySpliceCounting
open Finset RegistryFiberCount

abbrev Word := List Bool

def middle (P q : ℕ) (w : Word) := (w.drop P).take q

theorem joined_middle {P q : ℕ} {h m t : Word} (hp : h.length=P) (mq : m.length=q) :
    middle P q (h++m++t)=m := by
  rw [middle,←hp,←mq,List.append_assoc,List.drop_left,List.take_left]

private theorem joined_head {P : ℕ} {h m t : Word} (hp : h.length=P) :
    (h++m++t).take P=h := by rw [←hp,List.append_assoc,List.take_left]

theorem upper_fiber (S U : Finset Word) (q : ℕ) (m : Word)
    (allowed : ∀ w ∈ S, w.take q=m → w.drop q ∈ U) :
    (S.filter fun w => w.take q=m).card ≤ U.card := by
  classical
  let F := S.filter fun w => w.take q=m
  let f := fun w : Word => w.drop q
  have inj : Set.InjOn f (F : Set Word) := by
    intro x hx y hy eq
    obtain ⟨_,ex⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,ey⟩ := Finset.mem_filter.mp hy
    change x.drop q=y.drop q at eq
    calc x = x.take q++x.drop q := (List.take_append_drop ..).symm
         _ = y.take q++y.drop q := by rw [ex,ey,eq]
         _ = y := List.take_append_drop ..
  have sub : F.image f ⊆ U := by
    rintro _ mem
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨hs,e⟩ := Finset.mem_filter.mp hx
    exact allowed x hs e
  simpa only [Finset.card_image_of_injOn inj] using Finset.card_le_card sub

theorem lower_fiber (D H : Finset Word) (T : Word → Finset Word)
    (P q : ℕ) (m : Word) (mq : m.length=q) (hlen : ∀ h ∈ H, h.length=P)
    (allowed : ∀ h ∈ H, ∀ t ∈ T h, h++m++t ∈ D) :
    ∑ h ∈ H, (T h).card ≤ (D.filter fun w => middle P q w=m).card := by
  classical
  let out := fun h : Word => (T h).image (fun t => h++m++t)
  have dis : (H : Set Word).PairwiseDisjoint out := by
    intro h hh z hz ne
    apply Finset.disjoint_left.mpr
    intro w hw wz
    obtain ⟨t,_,eg⟩ := Finset.mem_image.mp hw
    obtain ⟨u,_,ef⟩ := Finset.mem_image.mp wz
    apply ne
    have e := congrArg (List.take P) (eg.trans ef.symm)
    rwa [joined_head (hlen h hh),joined_head (hlen z hz)] at e
  have sub : H.biUnion out ⊆ D.filter fun w => middle P q w=m := by
    rintro w hw
    obtain ⟨h,hh,mem⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_filter.mpr ⟨allowed h hh t ht,joined_middle (hlen h hh) mq⟩
  have count (h : Word) : (out h).card=(T h).card := by
    apply Finset.card_image_of_injective
    intro x y eq
    exact List.append_cancel_left eq
  rw [←Finset.sum_congr rfl (fun h _ => count h),←Finset.card_biUnion dis]
  exact Finset.card_le_card sub

/-- A rational bound for each nonempty middle fiber, in the actual source
and destination sets, gives the same bound for the complete row. -/
theorem transfer (S D : Finset Word) (P q : ℕ) (price : ℚ) (pos : 0 ≤ price)
    (bounds : ∀ m ∈ S.image (List.take q), ∃ (U H : Finset Word) (T : Word → Finset Word),
      (∀ w ∈ S, w.take q=m → w.drop q ∈ U) ∧
      m.length=q ∧ (∀ h ∈ H, h.length=P) ∧
      (∀ h ∈ H, ∀ t ∈ T h, h++m++t ∈ D) ∧
      (U.card:ℚ) ≤ price*∑ h ∈ H, ((T h).card:ℚ)) :
    (S.card:ℚ) ≤ price*(D.card:ℚ) := by
  classical
  apply compare S D (List.take q) (middle P q) price pos
  intro m hm
  obtain ⟨U,H,T,upper,len,head,dest,fee⟩ := bounds m hm
  have u := upper_fiber S U q m upper
  have d := lower_fiber D H T P q m len head dest
  exact (show ((S.filter fun w => w.take q=m).card:ℚ) ≤ U.card by exact_mod_cast u).trans
    (fee.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast d) pos))

end CollatzConjecture.RegistrySpliceCounting
