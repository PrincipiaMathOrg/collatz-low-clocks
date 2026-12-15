import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314FundedBasin
import Collatz.Community.Ledger.Row314OriginalWallet
import Collatz.Community.Ledger.Row314OriginalTariffShapes

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Relation
open Row314ResidualBuyerRank (Live rank)
open Row314ExternalBudget (previous)
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Row314CertifiedBudgetRank (Supports Discounted budget weight)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open private least attained from Collatz.Community.Ledger.Row314CertifiedBudgetRank

private theorem with_both_arms {P : ℕ → Prop} {b h j : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1)) (left : Q P h) (right : Q P j) : Q P b := by
  exact (meet_labels inv lowerH).trans (left.trans
    ((meet_labels inv upper).trans (right.symm.trans (meet_labels inv lowerJ).symm)))

private theorem swap_with_b {W : ℕ → ℕ} {T b h j : ℕ}
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1)) (buyer : Supports W b T) :
    Supports W h T ↔ Supports W j T := by
  constructor
  · intro cert P inv below
    have hPaid := cert P inv below
    have bPaid := buyer P inv below
    exact (meet_labels inv lowerJ).symm.trans (bPaid.symm.trans
      ((meet_labels inv lowerH).trans (hPaid.trans (meet_labels inv upper))))
  · intro cert P inv below
    have jPaid := cert P inv below
    have bPaid := buyer P inv below
    exact (meet_labels inv lowerH).symm.trans (bPaid.trans
      ((meet_labels inv lowerJ).trans (jPaid.trans (meet_labels inv upper).symm)))

theorem both_support_at_same_cut {b h j : ℕ} (bPos : 0 < b) (bUnit : b%9=1)
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (leftApart : ¬Path previous (previous b) b (9*h-1))
    (rightApart : ¬Path previous (previous b) (9*b-1) (9*h-1)) (T : ℕ) :
    Supports previous h T ↔ Supports previous j T := by
  by_cases high : previous b < T
  · exact swap_with_b lowerH lowerJ upper (fun _ _ below => below b bPos bUnit high)
  · have small : T ≤ previous b := Nat.le_of_not_gt high
    have leftNo : ¬Supports previous h T := by
      intro pay
      have hPath := (Row314FundedBasin.supports_iff_path ..).mp
        (Row314CertifiedBudgetRank.mono pay small)
      exact leftApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerH) hPath)
    have rightNo : ¬Supports previous j T := by
      intro pay
      have jPath := (Row314FundedBasin.supports_iff_path ..).mp
        (Row314CertifiedBudgetRank.mono pay small)
      exact rightApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerJ)
        (EqvGen.trans _ _ _ jPath (EqvGen.symm _ _ (Row314FundedBasin.of_meets upper))))
    exact iff_of_false leftNo rightNo

theorem adjacent_to_threshold {W : ℕ → ℕ} {M : ℕ → Prop} {c T : ℕ}
    (selected : M c) (pos : 0 < c) (unit : c%9=1)
    (atCut : ∀ k, Supports W c k ↔ T ≤ k) :
    weight W M c = 2*T ∨ weight W M c+1 = 2*T := by
  classical
  by_cases oldFits : T ≤ W c
  · have cap : budget W M c ≤ T := least (.inr ⟨selected,(atCut T).mpr le_rfl⟩)
    have capLower : T ≤ budget W M c := by
      have actual := attained W M c
      rcases actual with same|support
      · rwa [same]
      · exact (atCut _).mp support.2
    have eq : budget W M c=T := le_antisymm cap capLower
    have discounted : Discounted W M c := ⟨selected,(atCut _).mpr capLower⟩
    left
    simp only [weight,discounted,ite_true,eq]
  · have default : budget W M c ≤ W c := least (.inl rfl)
    have notDiscounted : ¬Discounted W M c := by
      intro d
      exact oldFits (((atCut _).mp d.2).trans default)
    have direct : Supports W c (W c+1) := fun _ _ allowed =>
      allowed c pos unit (Nat.lt_succ_self _)
    have limit := (atCut _).mp direct
    right
    simp only [weight,notDiscounted,ite_false]
    omega

theorem threshold_and_adjacent {b h j : ℕ} (bPos : 0 < b) (bUnit : b%9=1)
    (hExternal : ¬Live h) (hPos : 0 < h) (hUnit : h%9=1)
    (jExternal : ¬Live j) (jPos : 0 < j) (jUnit : j%9=1)
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (leftApart : ¬Path previous (previous b) b (9*h-1))
    (rightApart : ¬Path previous (previous b) (9*b-1) (9*h-1)) :
    ∃ T, previous b < T ∧ (∀ k, Supports previous h k ↔ T ≤ k) ∧
      (∀ k, Supports previous j k ↔ T ≤ k) ∧
      (rank h=2*T ∨ rank h+1=2*T) ∧ (rank j=2*T ∨ rank j+1=2*T) := by
  classical
  have someSupport : ∃ k, Supports previous h k :=
    ⟨previous h+1,fun _ _ allowed => allowed h hPos hUnit (Nat.lt_succ_self _)⟩
  let T := Nat.find someSupport
  have supportAt : Supports previous h T := Nat.find_spec someSupport
  have lower : previous b < T := by
    apply Nat.lt_of_not_ge
    intro small
    have path := (Row314FundedBasin.supports_iff_path ..).mp
      (Row314CertifiedBudgetRank.mono supportAt small)
    exact leftApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerH) path)
  have left (k : ℕ) : Supports previous h k ↔ T ≤ k :=
    ⟨fun h => Nat.find_min' someSupport h, Row314CertifiedBudgetRank.mono supportAt⟩
  have right (k : ℕ) : Supports previous j k ↔ T ≤ k :=
    (both_support_at_same_cut bPos bUnit lowerH lowerJ upper leftApart rightApart k).symm.trans
      (left k)
  exact ⟨T,lower,left,right,adjacent_to_threshold hExternal hPos hUnit left,
    adjacent_to_threshold jExternal jPos jUnit right⟩

def hide (W : ℕ → ℕ) (b T x : ℕ) : ℕ :=
  if x=b then T else W x

theorem one_helper_survives_deleting_b {W : ℕ → ℕ} {T b h j : ℕ}
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1)) (first : Supports W h T) :
    Supports (hide W b T) h T ∨ Supports (hide W b T) j T := by
  classical
  by_contra neither
  have leftNo : ¬Supports (hide W b T) h T := fun hit => neither (Or.inl hit)
  have rightNo : ¬Supports (hide W b T) j T := fun hit => neither (Or.inr hit)
  let C := Path (hide W b T) T (9*h-1)
  have labels {x y : ℕ} (path : Path (hide W b T) T x y) : C x ↔ C y :=
    ⟨fun p => EqvGen.trans _ _ _ p path,
      fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ path)⟩
  have port : C (9*h-1) := .refl _
  have rightPort : C (9*j-1) := (labels (Row314FundedBasin.of_meets upper)).mp port
  have hOff : ¬C h := fun hit => leftNo ((Row314FundedBasin.supports_iff_path ..).mpr
    (EqvGen.symm _ _ hit))
  have jOff : ¬C j := fun hit => rightNo ((Row314FundedBasin.supports_iff_path ..).mpr
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ hit) rightPort))
  have bOff : ¬C b := fun hit => hOff ((labels (Row314FundedBasin.of_meets lowerH)).mp hit)
  have uOff : ¬C (9*b-1) := fun hit => jOff ((labels (Row314FundedBasin.of_meets lowerJ)).mp hit)
  have inv : ∀ n, C n ↔ C (shortcutStep n) :=
    fun n => labels (Row314FundedBasin.of_meets ⟨1,0,rfl⟩)
  have oldBelow : ∀ x, 0 < x → x%9=1 → W x < T → Q C x := by
    intro x pos unit fee
    by_cases equal : x=b
    · subst x
      exact iff_of_false bOff uOff
    · apply labels
      apply (Row314FundedBasin.supports_iff_path ..).mp
      intro _ _ buy
      exact buy x pos unit (by simpa [hide,equal] using fee)
  exact hOff ((first C inv oldBelow).mpr port)

theorem both_survive_deleting_b_iff {W : ℕ → ℕ} {T b h j : ℕ}
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1)) (first : Supports W h T) :
    (Supports (hide W b T) h T ∧ Supports (hide W b T) j T) ↔
      Supports (hide W b T) b T := by
  constructor
  · intro pair P inv below
    exact with_both_arms inv lowerH lowerJ upper (pair.1 P inv below) (pair.2 P inv below)
  · intro buyer
    have transfer := swap_with_b lowerH lowerJ upper buyer
    rcases one_helper_survives_deleting_b lowerH lowerJ upper first with l|r
    · exact ⟨l,transfer.mp l⟩
    · exact ⟨transfer.mpr r,r⟩

#print axioms both_survive_deleting_b_iff
#print axioms both_support_at_same_cut
#print axioms adjacent_to_threshold
#print axioms threshold_and_adjacent
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Row314ResidualBuyerRank (Live)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Relation

theorem different_helper_at_tied_fee {b c : ℕ} (live : Live b)
    (retained : previous b=old b) (distinct : c ≠ b) (same : previous c=previous b) :
    Supports previous c (previous b) := by
  classical
  by_cases prepaid : c ≤ old c ∧ Row314PrepaidRank.Certificate old c
  · have eq : previous c=c := Row314PrepaidRank.at_prepaid prepaid.1 prepaid.2
    have amount : c=previous b := eq.symm.trans same
    apply Row314OriginalWallet.supports_iff.mpr
    rw [← amount]
    exact prepaid.2
  · have unchanged : previous c=old c := by
      change Row314PrepaidRank.weight old c=old c
      simp [Row314PrepaidRank.weight,prepaid]
    exact (distinct (Row314OriginalTariffShapes.live_price_isolated live
      (unchanged.symm.trans (same.trans retained)))).elim

theorem deleted_first_layer_iff {b x : ℕ} (live : Live b) (retained : previous b=old b) :
    Supports (hide previous b (previous b+1)) x (previous b+1) ↔
      Supports previous x (previous b) := by
  constructor
  · intro receipt P inv below
    apply receipt P inv
    intro c pos unit price
    by_cases sameAddr : c=b
    · subst c
      simp [hide] at price
    · have fee : previous c < previous b+1 := by simpa [hide,sameAddr] using price
      rcases (Nat.le_of_lt_succ fee).lt_or_eq with oldEdge|tie
      · exact below c pos unit oldEdge
      · exact different_helper_at_tied_fee live retained sameAddr tie P inv below
  · intro receipt P inv below
    apply receipt P inv
    intro c pos unit fee
    have other : c ≠ b := fun h => by subst c; exact (Nat.lt_irrefl _ fee)
    apply below c pos unit
    simpa [hide,other] using (Nat.lt_succ_of_lt fee)

theorem no_third_component_at_next_layer {b h j : ℕ} (live : Live b)
    (retained : previous b=old b) (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (leftApart : ¬Path previous (previous b) b (9*h-1))
    (rightApart : ¬Path previous (previous b) (9*b-1) (9*h-1)) :
    ¬Supports previous h (previous b+1) := by
  intro first
  rcases one_helper_survives_deleting_b lowerH lowerJ upper first with left|right
  · have support := (deleted_first_layer_iff live retained).mp left
    have paid := (Row314FundedBasin.supports_iff_path ..).mp support
    exact leftApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerH) paid)
  · have support := (deleted_first_layer_iff live retained).mp right
    have paid := (Row314FundedBasin.supports_iff_path ..).mp support
    exact rightApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerJ)
      (EqvGen.trans _ _ _ paid (EqvGen.symm _ _ (Row314FundedBasin.of_meets upper))))

#print axioms different_helper_at_tied_fee
#print axioms deleted_first_layer_iff
#print axioms no_third_component_at_next_layer
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Row314CertifiedBudgetRank (Supports Discounted budget weight)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Live rank)
open Row314SmallerTransfers (Meets)
open Row314FundedBasin (Path)
open private least attained from Collatz.Community.Ledger.Row314CertifiedBudgetRank

theorem support_at_tagged_budget {W : ℕ → ℕ} {M : ℕ → Prop} {x T tag : ℕ}
    (small : tag ≤ 1) :
    Supports (weight W M) x (2*T+tag) ↔ Supports W x T := by
  classical
  constructor
  · intro receipt P inv below
    apply receipt P inv
    intro c pos unit price
    by_cases discount : Discounted W M c
    · have cut : budget W M c ≤ T := by
        simp only [weight,discount,ite_true] at price
        omega
      apply discount.2 P inv
      exact fun y yp yu charge => below y yp yu (charge.trans_le cut)
    · have cheaper : W c < T := by
        simp only [weight,discount,ite_false] at price
        omega
      exact below c pos unit cheaper
  · intro receipt P inv below
    apply receipt P inv
    intro c pos unit price
    have cap := Row314CertifiedBudgetRank.ceiling W M c
    exact below c pos unit (by omega)

theorem even_at_own_support {W : ℕ → ℕ} {M : ℕ → Prop} {c T : ℕ}
    (selected : M c) (own : Supports W c (W c))
    (atCut : ∀ k, Supports W c k ↔ T ≤ k) :
    weight W M c=2*T := by
  classical
  have ownFits := (atCut _).mp own
  have cap : budget W M c ≤ T := least (.inr ⟨selected,(atCut T).mpr le_rfl⟩)
  have base : T ≤ budget W M c := by
    rcases attained W M c with exactOld|certificate
    · rwa [exactOld]
    · exact (atCut _).mp certificate.2
  have eq : budget W M c=T := le_antisymm cap base
  have discount : Discounted W M c := ⟨selected,(atCut _).mpr base⟩
  simp only [weight,discount,ite_true,eq]

theorem original_path_without_b_is_actual_receipt {b c T : ℕ}
    (rankC : rank c=2*T) (receipt : Supports (hide previous b T) c T) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ x, 0 < x → x%9=1 → x ≠ b → rank x < rank c → ThreeLowPairRank.Q P x) →
      ThreeLowPairRank.Q P c := by
  intro P inv below
  apply receipt P inv
  intro x pos unit fee
  by_cases addr : x=b
  · subst x
    simp [hide] at fee
  · have oldCost : previous x < T := by simpa [hide,addr] using fee
    have maxRank := Row314CertifiedBudgetRank.ceiling previous (fun y => ¬Live y) x
    apply below x pos unit addr
    rw [rankC]
    change Row314CertifiedBudgetRank.weight previous (fun y => ¬Live y) x < 2*T
    omega

theorem both_even_and_one_deleted_receipt {b h j : ℕ}
    (bPos : 0 < b) (bUnit : b%9=1) (hOutside : ¬Live h) (jOutside : ¬Live j)
    (hPos : 0 < h) (hUnit : h%9=1) (jPos : 0 < j) (jUnit : j%9=1)
    (ownH : Supports previous h (previous h)) (ownJ : Supports previous j (previous j))
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (leftApart : ¬Path previous (previous b) b (9*h-1))
    (rightApart : ¬Path previous (previous b) (9*b-1) (9*h-1)) :
    ∃ T, previous b < T ∧ rank h=2*T ∧ rank j=2*T ∧
      (Supports (hide previous b T) h T ∨ Supports (hide previous b T) j T) := by
  obtain ⟨T,firstCut,fromLeft,fromRight,_,_⟩ := threshold_and_adjacent
    bPos bUnit hOutside hPos hUnit jOutside jPos jUnit lowerH lowerJ upper leftApart rightApart
  have oldLeft := (fromLeft T).mpr le_rfl
  exact ⟨T,firstCut,even_at_own_support hOutside ownH fromLeft,
    even_at_own_support jOutside ownJ fromRight,
    one_helper_survives_deleting_b lowerH lowerJ upper oldLeft⟩

#print axioms both_even_and_one_deleted_receipt
#print axioms support_at_tagged_budget
#print axioms even_at_own_support
#print axioms original_path_without_b_is_actual_receipt
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Relation
open Row314CertifiedBudgetRank (Supports)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Live rank)
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Row314CostedPointed (K)

private def allowed_fee (fee : ℕ) : Prop :=
  fee%576=82 ∨ fee%576=370 ∨ 64 ∣ fee

private theorem scale_phase : K%576=1 := by decide +kernel

private theorem old_fee_allowed (c : ℕ) : allowed_fee (old c) := by
  rcases Row314OriginalTariffShapes.original_shape c with light|external|heavy|bulk
  · left
    rw [light.2]
    exact light.1
  · right
    left
    rw [external.2, Nat.mul_mod, scale_phase, external.1]
  · right
    right
    rw [heavy.2]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : (64:ℕ) ∣ 2^30) _) _
  · exact .inr (.inr ((by decide : (64:ℕ) ∣ 2^32).trans bulk))

private theorem above_heavy {a fee : ℕ} (phase : a%576=64)
    (lower : a < fee) (upper : fee < a+18) : ¬allowed_fee fee := by
  have mod64 : a%64=0 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 64 ∣ 576),phase]
  rintro (light|external|multiple)
  · omega
  · omega
  · obtain ⟨k,h⟩ := multiple
    omega

private theorem above_marked {a fee : ℕ} (phase : a%576=82)
    (lower : a < fee) (upper : fee < a+46) : ¬allowed_fee fee := by
  have mod64 : a%64=18 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 64 ∣ 576),phase]
  rintro (light|external|multiple)
  · omega
  · omega
  · obtain ⟨k,h⟩ := multiple
    omega

private theorem heavy_phase {b : ℕ} (address : b%576=82) :
    ((K*2^30)*b)%576=64 := by
  have inner : (2^30*b)%576=64 := by
    rw [Nat.mul_mod,address]
    decide
  rw [Nat.mul_assoc,Nat.mul_mod,scale_phase,inner]

private theorem no_support_without_new_original_fees {b h j T : ℕ}
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (leftApart : ¬Path previous (previous b) b (9*h-1))
    (rightApart : ¬Path previous (previous b) (9*b-1) (9*h-1))
    (noNew : ∀ d, d≠b → old d < T → old d < previous b) :
    ¬Supports previous h T := by
  intro first
  have back {x : ℕ} (receipt : Supports (hide old b T) x T) :
      Supports previous x (previous b) := by
    apply Row314OriginalWallet.supports_iff.mpr
    intro P inv below
    apply receipt P inv
    intro d pos unit fee
    by_cases same : d=b
    · subst d
      simp [hide] at fee
    · exact below d pos unit (noNew d same (by simpa [hide,same] using fee))
  have oldSupport : Supports old h T := Row314OriginalWallet.supports_iff.mp first
  rcases one_helper_survives_deleting_b lowerH lowerJ upper oldSupport with left|right
  · have paid := (Row314FundedBasin.supports_iff_path ..).mp (back left)
    exact leftApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerH) paid)
  · have paid := (Row314FundedBasin.supports_iff_path ..).mp (back right)
    exact rightApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerJ)
      (EqvGen.trans _ _ _ paid (EqvGen.symm _ _ (Row314FundedBasin.of_meets upper))))

/-- The first supported threshold lies beyond the numerical gap in the
    retained buyer's original fee stratum. -/
theorem threshold_tariff_gaps {b h j T : ℕ} (live : Live b)
    (retained : previous b=old b)
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (leftApart : ¬Path previous (previous b) b (9*h-1))
    (rightApart : ¬Path previous (previous b) (9*b-1) (9*h-1))
    (first : Supports previous h T) :
    (old b=(K*2^30)*b → previous b+19 ≤ T) ∧
      (old b=b → previous b+47 ≤ T) := by
  have noSupport (holes : ∀ fee, previous b < fee → fee < T → ¬allowed_fee fee) : False := by
    apply no_support_without_new_original_fees lowerH lowerJ upper leftApart rightApart _ first
    intro d distinct price
    have notAbove : ¬previous b < old d :=
      fun excess => holes (old d) excess price (old_fee_allowed d)
    rcases (Nat.le_of_not_gt notAbove).lt_or_eq with less|tie
    · exact less
    · exact (distinct (Row314OriginalTariffShapes.live_price_isolated live
        (tie.trans retained))).elim
  have phase := (Row314ResidualBuyerRank.live_facts live).1
  constructor
  · intro fee
    by_contra tooEarly
    have cut : T ≤ previous b+18 := by omega
    have residue : previous b%576=64 := by rw [retained,fee,heavy_phase phase]
    exact noSupport fun _ above inside => above_heavy residue above (inside.trans_le cut)
  · intro fee
    by_contra tooEarly
    have cut : T ≤ previous b+46 := by omega
    have residue : previous b%576=82 := by rw [retained,fee]; exact phase
    exact noSupport fun _ above inside => above_marked residue above (inside.trans_le cut)

/-- Translate an old absolute budget gap into a lower bound for either
    actual rank tag, using the protected buyer's exact rank. -/
theorem rank_excess_of_threshold {b c T gap : ℕ} (live : Live b) (positive : 0 < gap)
    (cut : previous b+gap ≤ T) (tag : rank c=2*T ∨ rank c+1=2*T) :
    rank b+(2*gap-2) ≤ rank c := by
  have buyerRank : rank b=2*previous b+1 :=
    Row314CertifiedBudgetRank.at_protected (not_not_intro live)
  rcases tag with even|odd <;> omega

/-- The actual absolute rank must reach the even tag to support a helper
    whose least old absolute budget is T. -/
theorem actual_support_at_threshold {c T N : ℕ}
    (atCut : ∀ k, Supports previous c k ↔ T ≤ k) :
    Supports rank c N ↔ 2*T ≤ N := by
  have decompose : 2*(N/2)+N%2=N := by omega
  have classified := support_at_tagged_budget (W:=previous) (M:=fun b => ¬Live b)
    (x:=c) (T:=N/2) (tag:=N%2) (by omega)
  rw [decompose] at classified
  exact classified.trans ((atCut _).trans (by omega))

theorem odd_tag_lacks_own_receipt {c T : ℕ}
    (atCut : ∀ k, Supports previous c k ↔ T ≤ k) (odd : rank c+1=2*T) :
    ¬Supports rank c (rank c) := by
  intro supports
  have cost := (actual_support_at_threshold atCut).mp supports
  omega

#print axioms threshold_tariff_gaps
#print axioms rank_excess_of_threshold
#print axioms actual_support_at_threshold
#print axioms odd_tag_lacks_own_receipt

end CollatzConjecture.Row314TwoGateCommonThreshold
