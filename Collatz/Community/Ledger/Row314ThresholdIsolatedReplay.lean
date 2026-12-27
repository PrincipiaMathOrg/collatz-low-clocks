import Collatz.Community.Ledger.Row314TwoGateCommonThreshold
import Collatz.Community.Ledger.Thin43Transport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Isolated first light fee replay. Proof by @kelvinleung, Principia
n-f2265c8c49. The tariff and certificate hypotheses below are at the
original cut. No existence of a prepaid crossing is assumed globally. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Relation
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

private def oneGateClass (W : ℕ → ℕ) (A e u x : ℕ) : Prop :=
  Path W A u x ∨
    (Path W A u e ∧ Path W A (9*e-1) x) ∨
    (Path W A u (9*e-1) ∧ Path W A e x)

private theorem oneGateClass_base {W : ℕ → ℕ} {A e u x y : ℕ}
    (path : Path W A x y) : oneGateClass W A e u x ↔ oneGateClass W A e u y := by
  have same (v : ℕ) : Path W A v x ↔ Path W A v y :=
    ⟨fun h => EqvGen.trans _ _ _ h path,
      fun h => EqvGen.trans _ _ _ h (EqvGen.symm _ _ path)⟩
  unfold oneGateClass
  simp only [same]

private theorem oneGateClass_edge {W : ℕ → ℕ} {A e u : ℕ} :
    Q (oneGateClass W A e u) e := by
  change oneGateClass W A e u e ↔ oneGateClass W A e u (9*e-1)
  unfold oneGateClass
  have r₁ : Path W A e e := .refl _
  have r₂ : Path W A (9*e-1) (9*e-1) := .refl _
  tauto

/-- If exactly one other gate can appear at the cut, retaining both
    first receipts after deleting B would join three old components with
    a single edge. The surviving receipt must join one buyer arm to the
    common upper component through that gate. -/
theorem unique_new_gate_classifies_survivor {W : ℕ → ℕ} {A T b h j e : ℕ}
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (buyerApart : ¬Path W A b (9*b-1))
    (leftApart : ¬Path W A b (9*h-1))
    (rightApart : ¬Path W A (9*b-1) (9*h-1))
    (cut : ∀ c, c≠b → W c < T → W c < A ∨ c=e)
    (original : Supports W h T) :
    (Supports (hide W b T) h T ∧ ¬Supports (hide W b T) j T ∧
      ((Path W A (9*h-1) e ∧ Path W A (9*e-1) b) ∨
        (Path W A (9*h-1) (9*e-1) ∧ Path W A e b))) ∨
    (Supports (hide W b T) j T ∧ ¬Supports (hide W b T) h T ∧
      ((Path W A (9*h-1) e ∧ Path W A (9*e-1) (9*b-1)) ∨
        (Path W A (9*h-1) (9*e-1) ∧ Path W A e (9*b-1)))) := by
  let C := oneGateClass W A e (9*h-1)
  have inv : ∀ n, C n ↔ C (shortcutStep n) :=
    fun _ => oneGateClass_base (Row314FundedBasin.of_meets ⟨1,0,rfl⟩)
  have buy : ∀ c, 0 < c → c%9=1 → hide W b T c < T → Q C c := by
    intro c pos unit fee
    by_cases same : c=b
    · subst c
      simp [hide] at fee
    rcases cut c same (by simpa [hide,same] using fee) with oldFee|newGate
    · apply oneGateClass_base
      exact (Row314FundedBasin.supports_iff_path W c A).mp
        (fun _ _ below => below c pos unit oldFee)
    · subst c
      exact oneGateClass_edge
  have port : C (9*h-1) := .inl (.refl _)
  have fromLeft (s : Supports (hide W b T) h T) :
      ((Path W A (9*h-1) e ∧ Path W A (9*e-1) b) ∨
        (Path W A (9*h-1) (9*e-1) ∧ Path W A e b)) := by
    have inClass : C b := (oneGateClass_base (Row314FundedBasin.of_meets lowerH)).mpr
      ((s C inv buy).mpr port)
    rcases inClass with connected|bridges
    · exact (leftApart (EqvGen.symm _ _ connected)).elim
    · exact bridges
  have fromRight (s : Supports (hide W b T) j T) :
      ((Path W A (9*h-1) e ∧ Path W A (9*e-1) (9*b-1)) ∨
        (Path W A (9*h-1) (9*e-1) ∧ Path W A e (9*b-1))) := by
    have rightPort : C (9*j-1) :=
      (oneGateClass_base (Row314FundedBasin.of_meets upper)).mp port
    have inClass : C (9*b-1) :=
      (oneGateClass_base (Row314FundedBasin.of_meets lowerJ)).mpr ((s C inv buy).mpr rightPort)
    rcases inClass with connected|bridges
    · exact (rightApart (EqvGen.symm _ _ connected)).elim
    · exact bridges
  have disjoint (sl : Supports (hide W b T) h T) (sr : Supports (hide W b T) j T) : False := by
    rcases fromLeft sl with ⟨u₁,l⟩|⟨u₂,l⟩ <;>
      rcases fromRight sr with ⟨u₁',r⟩|⟨u₂',r⟩
    · exact buyerApart (EqvGen.trans _ _ _ (EqvGen.symm _ _ l) r)
    · exact leftApart (EqvGen.trans _ _ _ (EqvGen.symm _ _ l) (EqvGen.symm _ _ u₂'))
    · exact leftApart (EqvGen.trans _ _ _ (EqvGen.symm _ _ l) (EqvGen.symm _ _ u₁'))
    · exact buyerApart (EqvGen.trans _ _ _ (EqvGen.symm _ _ l) r)
  rcases one_helper_survives_deleting_b lowerH lowerJ upper original with sl | sr
  · exact .inl ⟨sl,disjoint sl,fromLeft sl⟩
  · exact .inr ⟨sr,fun sl => disjoint sl sr,fromRight sr⟩

#print axioms unique_new_gate_classifies_survivor
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Relation
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

private theorem admits_gate_in_deleted_graph {W : ℕ → ℕ} {T b e : ℕ}
    (distinct : e≠b) (fee : W e < T) (pos : 0 < e) (unit : e%9=1) :
    Path (hide W b T) T e (9*e-1) := by
  apply (Row314FundedBasin.supports_iff_path ..).mp
  intro _ _ buy
  exact buy e pos unit (by simpa [hide,distinct] using fee)

private theorem to_deleted_graph {W : ℕ → ℕ} {A T b x y : ℕ}
    (fit : A ≤ T) (owned : W b=A) (path : Path W A x y) :
    Path (hide W b T) T x y := by
  let C := Path (hide W b T) T x
  have same {a z : ℕ} (edge : Path (hide W b T) T a z) : C a ↔ C z :=
    ⟨fun p => EqvGen.trans _ _ _ p edge,
      fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ edge)⟩
  have inv : ∀ n, C n ↔ C (shortcutStep n) :=
    fun _ => same (Row314FundedBasin.of_meets ⟨1,0,rfl⟩)
  have buy : ∀ c, 0 < c → c%9=1 → W c < A → Q C c := by
    intro c pos unit price
    have distinct : c≠b := fun eq => by subst c; omega
    exact same (admits_gate_in_deleted_graph distinct (price.trans_le fit) pos unit)
  exact (Row314FundedBasin.label inv buy path).mp (.refl _)

theorem gate_attachment_gives_deleted_receipt {W : ℕ → ℕ} {A T b h j e : ℕ}
    (fit : A ≤ T) (owned : W b=A)
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (distinct : e≠b) (fee : W e < T) (pos : 0 < e) (unit : e%9=1) :
    (((Path W A (9*h-1) e ∧ Path W A (9*e-1) b) ∨
        (Path W A (9*h-1) (9*e-1) ∧ Path W A e b)) →
      Supports (hide W b T) h T) ∧
    (((Path W A (9*h-1) e ∧ Path W A (9*e-1) (9*b-1)) ∨
        (Path W A (9*h-1) (9*e-1) ∧ Path W A e (9*b-1))) →
      Supports (hide W b T) j T) := by
  let R := Row314FundedBasin.Path (hide W b T) T
  have bridge : R e (9*e-1) := admits_gate_in_deleted_graph distinct fee pos unit
  have extend {x y : ℕ} (base : Path W A x y) : R x y :=
    to_deleted_graph fit owned base
  have lift {x : ℕ} (attach :
      (Path W A (9*h-1) e ∧ Path W A (9*e-1) x) ∨
        (Path W A (9*h-1) (9*e-1) ∧ Path W A e x)) : R (9*h-1) x := by
    rcases attach with ⟨lo,hi⟩|⟨lo,hi⟩
    · exact EqvGen.trans _ _ _ (extend lo) (EqvGen.trans _ _ _ bridge (extend hi))
    · exact EqvGen.trans _ _ _ (extend lo)
        (EqvGen.trans _ _ _ (EqvGen.symm _ _ bridge) (extend hi))
  constructor
  · intro connected
    apply (Row314FundedBasin.supports_iff_path ..).mpr
    exact EqvGen.symm _ _ (EqvGen.trans _ _ _ (lift connected) (Row314FundedBasin.of_meets lowerH))
  · intro connected
    apply (Row314FundedBasin.supports_iff_path ..).mpr
    exact EqvGen.trans _ _ _
      (EqvGen.symm _ _ (EqvGen.trans _ _ _ (lift connected) (Row314FundedBasin.of_meets lowerJ)))
      (Row314FundedBasin.of_meets upper)

#print axioms gate_attachment_gives_deleted_receipt
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Relation
open Row314FundedBasin (Path)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

theorem original_path_iff_previous {W : ℕ → ℕ} {x y A : ℕ} :
    Path W A x y ↔ Path (Row314PrepaidRank.weight W) A x y := by
  have lift {V U : ℕ → ℕ} (route : Path V A x y)
      (replay : ∀ c, Supports V c A → Supports U c A) : Path U A x y := by
    let C := Path U A x
    have same {p q : ℕ} (move : Path U A p q) : C p ↔ C q :=
      ⟨fun old => EqvGen.trans _ _ _ old move,
        fun old => EqvGen.trans _ _ _ old (EqvGen.symm _ _ move)⟩
    have inv : ∀ n, C n ↔ C (shortcutStep n) :=
      fun _ => same (Row314FundedBasin.of_meets ⟨1,0,rfl⟩)
    have buy : ∀ c, 0 < c → c%9=1 → V c < A → Q C c := by
      intro c pos unit fee
      have oldSupport : Supports V c A := fun _ _ allowed => allowed c pos unit fee
      exact same ((Row314FundedBasin.supports_iff_path U c A).mp (replay c oldSupport))
    exact (Row314FundedBasin.label inv buy route).mp (.refl _)
  exact ⟨fun h => lift h (fun _ => Row314OriginalWallet.supports_iff.mpr),
    fun h => lift h (fun _ => Row314OriginalWallet.supports_iff.mp)⟩

#print axioms original_path_iff_previous
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Row314CostedPointed (K)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Live)
open private retained from Collatz.Community.Ledger.Thin43Transport

/-- When every intermediate light amount is unmarked, the first remaining
    light amount can contribute at most one original comparison. -/
theorem single_new_original_light_fee {b e c : ℕ} (live : Live b)
    (retainedPrice : previous b=old b) (heavy : old b=(K*2^30)*b)
    (eBeforeK : e < previous b+K) (eBeforeDyadic : e < previous b+2^31)
    (unmarkedStrip : ∀ d, previous b < d → d < e → d%576=82 → ¬Thin43Transport.Mark d)
    (different : c≠b) (fee : old c < e+1) :
    old c < previous b ∨ (c=e ∧ old c=e ∧ Thin43Transport.Mark e) := by
  by_cases cheap : old c < previous b
  · exact .inl cheap
  have above : previous b < old c := by
    have le := Nat.le_of_not_gt cheap
    rcases le.lt_or_eq with lt|eq
    · exact lt
    · exact (different (Row314OriginalTariffShapes.live_price_isolated live
        (eq.symm.trans retainedPrice))).elim
  have atK : K ∣ previous b := by
    rw [retainedPrice,heavy,Nat.mul_assoc]
    exact dvd_mul_right _ _
  have even : b%2=0 := by
    have address := (Row314ResidualBuyerRank.live_facts live).1
    rw [←Nat.mod_mod_of_dvd b (by decide : (2:ℕ) ∣ 576),address]
  obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero even
  have atTwo : (2:ℕ)^31 ∣ previous b := by
    refine ⟨K*z,?_⟩
    rw [retainedPrice,heavy,hz]
    ring
  have notK : ¬K ∣ old c := fun multiple =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < old c-previous b)
      (by omega : old c-previous b < K) (Nat.dvd_sub multiple atK)
  have notDyadic : ¬(2:ℕ)^31 ∣ old c := fun multiple =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < old c-previous b)
      (by omega : old c-previous b < 2^31) (Nat.dvd_sub multiple atTwo)
  rcases Row314OriginalTariffShapes.original_shape c with light | external | thick | bulk
  · have marked : Thin43Transport.Mark c := by
      by_contra off
      exact notK ⟨_,retained off⟩
    have nu : ¬c < e := fun lt =>
      unmarkedStrip c (light.2 ▸ above) lt light.1 marked
    have le : c ≤ e := Nat.le_of_lt_succ (light.2 ▸ fee)
    have eq : c=e := Nat.le_antisymm le (Nat.le_of_not_gt nu)
    exact .inr ⟨eq,light.2.trans eq,eq ▸ marked⟩
  · exact (notK (external.2 ▸ (dvd_mul_right K c))).elim
  · exact (notK (by rw [thick.2,Nat.mul_assoc]; exact dvd_mul_right _ _)).elim
  · exact (notDyadic ((by decide : (2:ℕ)^31 ∣ 2^32).trans bulk)).elim

#print axioms single_new_original_light_fee
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Relation
open Row314FundedBasin (Path)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
open Row314PrepaidRank (Certificate)

private theorem prepaid_class_before_new_fee {W : ℕ → ℕ} {A b e c : ℕ}
    (feeE : W e=e) (limit : ∀ d, d≠b → W d < e+1 → W d < A ∨ d=e)
    (size : c ≤ e) (cert : Certificate W c) :
    oneGateClass W A b c (9*c-1) := by
  let C := oneGateClass W A b c
  have inv : ∀ n, C n ↔ C (shortcutStep n) :=
    fun _ => oneGateClass_base (Row314FundedBasin.of_meets ⟨1,0,rfl⟩)
  have buy : ∀ d, 0 < d → d%9=1 → W d < c → Q C d := by
    intro d pos unit price
    by_cases same : d=b
    · subst d
      exact oneGateClass_edge
    rcases limit d same (price.trans_le (size.trans (Nat.le_succ _))) with baseFee|newGate
    · apply oneGateClass_base
      exact (Row314FundedBasin.supports_iff_path W d A).mp
        (fun _ _ available => available d pos unit baseFee)
    · subst d
      omega
  exact (cert C inv buy).mp (.inl (.refl _))

/-- At the first cut with a single new original fee, a deleted buyer can
    reappear through a prepaid comparison exactly when the two endpoints of
    that archived comparison lie in the two old buyer components. -/
theorem deleted_prepaid_buyer_iff {W : ℕ → ℕ} {A b e : ℕ}
    (feeB : W b=A) (feeE : W e=e)
    (retains : Row314PrepaidRank.weight W b=A)
    (limit : ∀ d, d≠b → W d < e+1 → W d < A ∨ d=e)
    (fit : A ≤ e+1) (rawNo : ¬Supports (hide W b (e+1)) b (e+1)) :
    Supports (hide (Row314PrepaidRank.weight W) b (e+1)) b (e+1) ↔
      ∃ c, c≠b ∧ 0 < c ∧ c%9=1 ∧ A < c ∧ c ≤ e ∧ c ≤ W c ∧ Certificate W c ∧
        ((Path W A c b ∧ Path W A (9*b-1) (9*c-1)) ∨
          (Path W A c (9*b-1) ∧ Path W A b (9*c-1))) := by
  classical
  constructor
  · intro available
    by_contra noBridge
    apply rawNo
    intro P inv raw
    apply available P inv
    intro c pos unit after
    have distinct : c≠b := fun eq => by subst c; simp [hide] at after
    have existing : Row314PrepaidRank.weight W c < e+1 := by
      simpa [hide,distinct] using after
    by_cases prepaid : c ≤ W c ∧ Certificate W c
    · rw [Row314PrepaidRank.at_prepaid prepaid.1 prepaid.2] at existing
      have small : c ≤ e := Nat.le_of_lt_succ existing
      rcases prepaid_class_before_new_fee feeE limit small prepaid.2 with base | crossing
      · exact Row314FundedBasin.label inv raw (to_deleted_graph fit feeB base)
      · have above : A < c := by
          by_contra notAbove
          have base : Path W A c (9*c-1) := (Row314FundedBasin.supports_iff_path ..).mp
            (fun Q move buy => prepaid.2 Q move
              (fun d dp du fee => buy d dp du (fee.trans_le (Nat.le_of_not_gt notAbove))))
          have buyer : Path W A b (9*b-1) := by
            rcases crossing with ⟨left,right⟩|⟨right,left⟩
            · exact EqvGen.trans _ _ _ (EqvGen.symm _ _ left)
                (EqvGen.trans _ _ _ base (EqvGen.symm _ _ right))
            · exact EqvGen.trans _ _ _ left
                (EqvGen.trans _ _ _ (EqvGen.symm _ _ base) right)
          exact rawNo ((Row314FundedBasin.supports_iff_path ..).mpr
            (to_deleted_graph fit feeB buyer))
        exact (noBridge ⟨c,distinct,pos,unit,above,small,prepaid.1,prepaid.2,crossing⟩).elim
    · have fullFee : W c < e+1 := by
        simpa [Row314PrepaidRank.weight,prepaid] using existing
      exact raw c pos unit (by simpa [hide,distinct] using fullFee)
  · rintro ⟨c,distinct,pos,unit,_,small,fits,cert,orient⟩
    apply (Row314FundedBasin.supports_iff_path ..).mpr
    have fee : Row314PrepaidRank.weight W c < e+1 := by
      rw [Row314PrepaidRank.at_prepaid fits cert]
      exact Nat.lt_succ_of_le small
    have compare := admits_gate_in_deleted_graph distinct fee pos unit
    have transfer {x y : ℕ} (path : Path W A x y) :
        Path (hide (Row314PrepaidRank.weight W) b (e+1)) (e+1) x y :=
      to_deleted_graph fit retains (original_path_iff_previous.mp path)
    rcases orient with ⟨left,right⟩|⟨right,left⟩
    · exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (transfer left))
        (EqvGen.trans _ _ _ compare (EqvGen.symm _ _ (transfer right)))
    · exact EqvGen.trans _ _ _ (transfer left)
        (EqvGen.trans _ _ _ (EqvGen.symm _ _ compare) (transfer right))

#print axioms deleted_prepaid_buyer_iff
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

open Relation
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Row314CertifiedBudgetRank (Supports)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Live)
open Row314CostedPointed (K)
open Row314PrepaidRank (Certificate)

set_option maxRecDepth 4000 in
theorem isolated_light_fee_replay_iff {b h j e : ℕ}
    (live : Live b) (retainedPrice : previous b=old b) (heavy : old b=(K*2^30)*b)
    (eFits : previous b ≤ e+1) (eBeforeK : e < previous b+K)
    (eBeforeDyadic : e < previous b+2^31)
    (unmarkedStrip : ∀ d, previous b < d → d < e → d%576=82 → ¬Thin43Transport.Mark d)
    (lowerH : Meets b h) (lowerJ : Meets (9*b-1) j)
    (upper : Meets (9*h-1) (9*j-1))
    (buyerApart : ¬Path old (previous b) b (9*b-1))
    (leftApart : ¬Path old (previous b) b (9*h-1))
    (rightApart : ¬Path old (previous b) (9*b-1) (9*h-1))
    (first : Supports previous h (e+1)) :
    Thin43Transport.Mark e ∧
      ((Supports (hide previous b (e+1)) h (e+1) ∧
        Supports (hide previous b (e+1)) j (e+1)) ↔
        ∃ c, c≠b ∧ 0 < c ∧ c%9=1 ∧ previous b < c ∧ c < e ∧ c < old c ∧ Certificate old c ∧
          ((Path old (previous b) c b ∧ Path old (previous b) (9*b-1) (9*c-1)) ∨
            (Path old (previous b) c (9*b-1) ∧ Path old (previous b) b (9*c-1)))) := by
  have possible (c : ℕ) (different : c≠b) (price : old c < e+1) :=
    single_new_original_light_fee live retainedPrice heavy eBeforeK eBeforeDyadic
      unmarkedStrip different price
  have original : Supports old h (e+1) := Row314OriginalWallet.supports_iff.mp first
  have rawChoice := one_helper_survives_deleting_b lowerH lowerJ upper original
  have eMarked : Thin43Transport.Mark e := by
    by_contra noMark
    have replay {c : ℕ} (s : Supports (hide old b (e+1)) c (e+1)) :
        Supports old c (previous b) := by
      intro P inv lower
      apply s P inv
      intro v pos unit cut
      have diff : v≠b := fun eq => by subst v; simp [hide] at cut
      rcases possible v diff (by simpa [hide,diff] using cut) with fee|claimed
      · exact lower v pos unit fee
      · exact (noMark claimed.2.2).elim
    rcases rawChoice with hSurvives | jSurvives
    · exact leftApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerH)
        ((Row314FundedBasin.supports_iff_path ..).mp (replay hSurvives)))
    · exact rightApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerJ)
        (EqvGen.trans _ _ _ ((Row314FundedBasin.supports_iff_path ..).mp (replay jSurvives))
          (EqvGen.symm _ _ (Row314FundedBasin.of_meets upper))))
  have limit (c : ℕ) (different : c≠b) (price : old c < e+1) : old c < previous b ∨ c=e :=
    (possible c different price).imp_right And.left
  have originalExclusive :=
    unique_new_gate_classifies_survivor lowerH lowerJ upper buyerApart leftApart rightApart
      limit original
  have rawNo : ¬Supports (hide old b (e+1)) b (e+1) := by
    intro buyer
    have both := (both_survive_deleting_b_iff lowerH lowerJ upper original).mpr buyer
    rcases originalExclusive with lt | rt
    · exact lt.2.1 both.2
    · exact rt.2.1 both.1
  have bridge := deleted_prepaid_buyer_iff retainedPrice.symm (Thin43Transport.marked eMarked)
    (show Row314PrepaidRank.weight old b=previous b from rfl) limit eFits rawNo
  have replay := (both_survive_deleting_b_iff lowerH lowerJ upper first).trans bridge
  refine ⟨eMarked,?_,?_⟩
  · intro both
    obtain ⟨c,diff,pos,unit,above,ce,charge,cert,crossing⟩ := replay.mp both
    have upToGate : Path old (previous b) (9*h-1) e ∨
        Path old (previous b) (9*h-1) (9*e-1) := by
      rcases originalExclusive with ⟨_,_,oriented⟩|⟨_,_,oriented⟩ <;>
        rcases oriented with ⟨lo,_⟩|⟨hi,_⟩
      · exact .inl lo
      · exact .inr hi
      · exact .inl lo
      · exact .inr hi
    have neq : c≠e := by
      intro fe
      subst c
      rcases upToGate with lower|upper <;>
        rcases crossing with ⟨left,right⟩|⟨right,left⟩
      · exact leftApart (EqvGen.symm _ _ (EqvGen.trans _ _ _ lower left))
      · exact rightApart (EqvGen.symm _ _ (EqvGen.trans _ _ _ lower right))
      · exact rightApart (EqvGen.trans _ _ _ right (EqvGen.symm _ _ upper))
      · exact leftApart (EqvGen.trans _ _ _ left (EqvGen.symm _ _ upper))
    have properCharge : c < old c := by
      by_contra notLt
      have inside : old c < e+1 := (Nat.le_of_not_gt notLt).trans_lt (Nat.lt_succ_of_le ce)
      rcases possible c diff inside with prior|second
      · omega
      · exact neq second.1
    exact ⟨c,diff,pos,unit,above,lt_of_le_of_ne ce neq,properCharge,cert,crossing⟩
  · rintro ⟨c,diff,pos,unit,above,ce,charge,cert,crossing⟩
    exact replay.mpr ⟨c,diff,pos,unit,above,ce.le,charge.le,cert,crossing⟩

#print axioms isolated_light_fee_replay_iff
end CollatzConjecture.Row314TwoGateCommonThreshold

namespace CollatzConjecture.Row314TwoGateCommonThreshold

theorem address_in_24210_strip {A c : ℕ} (phase : A%9=1) (unit : c%9=1)
    (after : A < c) (before : c < A+24210) :
    ∃ r, 0 < r ∧ r < 2690 ∧ c=A+9*r := by
  exact ⟨(c-A)/9,by omega,by omega,by omega⟩

#print axioms address_in_24210_strip
end CollatzConjecture.Row314TwoGateCommonThreshold
