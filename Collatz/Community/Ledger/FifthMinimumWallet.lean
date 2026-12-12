import Collatz.Community.Ledger.RepricingEquivalence
import Collatz.Community.Ledger.FifthUniversalPrice
namespace CollatzConjecture.FifthMinimumWallet
open FifthCarryAxis (b d)
open FifthRankReplacement (Hit hit_iff)
open FifthUniversalPrice (W)
open TwoHelperRankReplay (Q)
open TriplingRankWall (Uniform)

noncomputable def minimum (E : ℕ→Prop) (L x : ℕ) : ℕ :=
  if Hit x then W E L (d (x / 17846465180606059534306246656)) + 1 else W E L x

theorem outside (E : ℕ→Prop) (L : ℕ) {x : ℕ} (off : ¬Hit x) : minimum E L x=W E L x :=
  if_neg off

theorem caller (E : ℕ→Prop) (L t : ℕ) : minimum E L (b t)=W E L (d t)+1 := by
  have idx : b t/17846465180606059534306246656=t := by unfold b; omega
  simp only [minimum,if_pos (hit_iff.mpr ⟨t,rfl⟩),idx]

theorem donor (E : ℕ→Prop) (L t : ℕ) : minimum E L (d t)=W E L (d t) :=
  outside E L (FifthRankReplacement.donor_off t)

theorem least (E : ℕ→Prop) (L t y : ℕ) :
    minimum E L (d t)<y ↔ minimum E L (b t)≤y := by rw [donor,caller];omega

theorem ratio (E : ℕ→Prop) (L t : ℕ) :
    11352*minimum E L (b t)<W E L (b t) ∧ W E L (b t)<11353*minimum E L (b t) := by
  obtain ⟨bp,dp,_,_⟩:=FifthUniversalPrice.prices E L t
  obtain ⟨_,_,_,_,_,_,_,lo,hi⟩:=FifthCarryAxis.source t
  rw [caller,dp,bp]
  omega

theorem new_buy {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop) (L t : ℕ)
    (below : TriplingAgreementBelowWith (minimum E L) P (b t)) : Q P (b t) := by
  obtain ⟨_,_,_,_,_,pos,unit,_⟩:=FifthCarryAxis.source t
  apply FifthCarryAxis.purchase inv t
  apply below _ pos unit
  rw [donor,caller]
  omega

theorem old_marked (E : ℕ→Prop) (L : ℕ) {x : ℕ} (mark : Hit x) : Uniform (W E L) x := by
  obtain ⟨t,rfl⟩:=hit_iff.mp mark
  intro P inv
  exact FifthUniversalPrice.paid inv E L t

theorem new_marked (E : ℕ→Prop) (L : ℕ) {x : ℕ} (mark : Hit x) : Uniform (minimum E L) x := by
  obtain ⟨t,rfl⟩:=hit_iff.mp mark
  intro P inv
  exact new_buy inv E L t

theorem off_budget {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop)
    (L : ℕ) {x : ℕ} (off : ¬Hit x) :
    TriplingAgreementBelowWith (W E L) P x ↔ TriplingAgreementBelowWith (minimum E L) P x :=
  RepricingEquivalence.off_budget (fun _ h=>outside E L h)
    (fun _ h=>old_marked E L h P inv) (fun _ h=>new_marked E L h P inv) off

theorem callback {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop) (L x : ℕ) :
    (TriplingAgreementBelowWith (W E L) P x→Q P x) ↔
    (TriplingAgreementBelowWith (minimum E L) P x→Q P x) :=
  RepricingEquivalence.callback (fun _ h=>outside E L h)
    (fun _ h=>old_marked E L h P inv) (fun _ h=>new_marked E L h P inv) x

theorem uniform (E : ℕ→Prop) (L x : ℕ) : Uniform (W E L) x ↔ Uniform (minimum E L) x :=
  RepricingEquivalence.uniform (fun _ h=>outside E L h)
    (fun _ h=>old_marked E L h) (fun _ h=>new_marked E L h) x

theorem base_interval (E : ℕ→Prop) (L : ℕ) {x : ℕ} (base : x<b 0) : minimum E L x=W E L x := by
  apply outside
  rintro hit
  obtain ⟨t,rfl⟩:=hit_iff.mp hit
  unfold b at base
  omega

theorem other_rows (E : ℕ→Prop) (L : ℕ) {x : ℕ} (other : x%576≠82) : minimum E L x=W E L x := by
  apply outside
  rintro hit
  obtain ⟨t,rfl⟩:=hit_iff.mp hit
  exact other (FifthCarryAxis.edge_b t).2.2.2.2

#print axioms caller
#print axioms least
#print axioms ratio
#print axioms off_budget
#print axioms callback
#print axioms uniform
end CollatzConjecture.FifthMinimumWallet
