import Collatz.Community.Ledger.LargestPurchaseLiveMerger
import Collatz.Community.Ledger.TriplingProfile214UniformCofactor
import Collatz.Community.Ledger.PhysicalBinaryRank

/-! # The physical comparison with no earlier gate purchases

The checked table executor of Michael Cole and the ordinary cofactor
analysis in the ledger give a price-free test for gate-free rows. -/
namespace CollatzConjecture.TowerPurchaseCore
open OneFamilyReduction OneFamilySparseIndexedChecker OneFamilyPaperCanon

theorem run_sound_empty {P : ℕ → Prop} (L : Laws P) {sA sS Ba Bs t : ℕ}
    : ∀ f w a s out, run sA sS Ba Bs f w [] a s = some out →
      (P (a + s * t) ↔ P (out.1 + out.2 * t))
  | 0, _, _, _, _, h => by simp [run] at h
  | f+1, w, a, s, out, h => by
    simp only [run] at h
    split at h
    · cases h
      exact Iff.rfl
    · rename_i h0
      split at h
      · rename_i h8
        split at h
        · cases h
        · rename_i y hy
          split at h
          · cases h
          · rename_i hg
            exact (app_at_exact_parent L ⟨by omega, h8⟩ hy t (fun h' => absurd h' hg)).trans
              (run_sound_empty L f _ _ _ _ h)
      · cases h

/-- Empty prior-request lists remove all lower-price hypotheses from the checked comparison. -/
theorem row_sound_empty {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {e : Row} (c : rowOK e = true)
    (pre : e.preIds = []) (suf : e.sufIds = []) (t : ℕ) :
    TriplingOneFamilySparseRequests.Q P (e.Ba + e.Bs * t) ↔
      (P ((e.za + e.zs * t + 1) - 1) ↔ P (e.m * (e.za + e.zs * t + 1) - 1)) := by
  unfold rowOK at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hm⟩, hpre⟩, rest⟩ := c
  rw [pre] at hpre
  rw [suf] at rest
  split at rest
  · cases rest
  · rename_i en hen
    split at rest
    · rename_i u v hu hv
      have L := laws_of_invariant hp
      have a := run_sound_empty L (t:=t) 200 _ _ _ _ hpre
      have b := run_sound_empty L (t:=t) 200 _ _ _ _ hen
      have gate : (P (e.xF.1 + e.xF.2 * t) ↔ P (e.yF.1 + e.yF.2 * t)) ↔
          TriplingOneFamilySparseRequests.Q P (e.Ba + e.Bs * t) := by
        have e9 : 9 * e.Ba - 1 + 9 * e.Bs * t = 9 * (e.Ba + e.Bs * t) - 1 := by
          rw [show 9 * e.Bs * t = 9 * (e.Bs * t) by ring]
          omega
        unfold Row.xF Row.yF
        show _ ↔ (P (e.Ba + e.Bs * t) ↔ P (9 * (e.Ba + e.Bs * t) - 1))
        cases e.gt
        · simp only [Bool.false_eq_true, ite_false, e9]
          exact Iff.comm
        · simp only [ite_true, e9]
      have side := (iff_split a b).trans gate
      have us := strip_sound _ _ _ _ hu t
      have vs := strip_sound _ _ _ _ hv t
      have hmz : ∀ m za zs : ℕ, 1 ≤ m → m * za + (m - 1) + m * zs * t = m * (za + zs * t) + (m - 1) := by
        intro m za zs _
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
      have huv : (u.1 + u.2 * t = e.za + e.zs * t ∧ v.1 + v.2 * t = e.m * (e.za + e.zs * t) + (e.m - 1)) ∨
          (u.1 + u.2 * t = e.m * (e.za + e.zs * t) + (e.m - 1) ∧ v.1 + v.2 * t = e.za + e.zs * t) := by
        unfold pairOK at rest
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at rest
        rcases rest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, hmz _ _ _ hm⟩
        · exact Or.inr ⟨hmz _ _ _ hm, rfl⟩
      exact side.symm.trans (WordSplitAtLargestGate.stripped_iff hp hm us vs huv)
    · cases rest

end CollatzConjecture.TowerPurchaseCore

namespace CollatzConjecture.LargestPurchaseLiveMerger

open Function TowerPurchaseCore
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V label_iterate)

/-- The row 15651 label comparison has a direct transport through its two
certificate words for every parameter. -/
theorem physical_iff_crest {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) : Q P (purchase t) ↔ (P (crest t-1) ↔ P (3*crest t-1)) := by
  have checked : rowOK selected=true := List.all_eq_true.mp TowerPurchaseRows0.rows_ok _
    (List.mem_of_getElem? (rfl : TowerPurchaseRows0.rows[0]?=some selected))
  have comparison := row_sound_empty hp checked rfl rfl t
  have crest_eq : selected.za + selected.zs*t + 1 = crest t := by
    change 2148742 + 1594323*t + 1 = 2148743 + 1594323*t
    omega
  rw [crest_eq] at comparison
  exact comparison

/-- Every parameter in the favorable exact valuation phase pays the
original physical comparison without any earlier purchase. -/
theorem physical_of_favorable_phase {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t h w : ℕ} (wp : 0< w) (form : crest t=2^h*w) (phase : (3^h*w)%4=3) :
    Q P (purchase t) := by
  apply (physical_iff_crest hp t).mpr
  have top : 3*crest t-1=2^h*(3*w)-1 := by rw [form,show 3*(2^h*w)=2^h*(3*w) by ring]
  have lo : crest t-1=2^h*w-1 := by rw [form]
  have pair := ShortCanonicalTowerChart.finish
    (x:=3*crest t-1) (y:=crest t-1) (p:=0) wp top lo phase
  have u := label_iterate hp (h+0+2) (3*crest t-1)
  have l := label_iterate hp (h+0+2) (crest t-1)
  rw [pair.lower] at u
  rw [pair.upper] at l
  exact l.trans u.symm

/-- On the complementary exact valuation phase, the original physical
obligation is the single complementary cofactor pair. -/
theorem physical_iff_complementary_phase {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t h w x : ℕ} (wp : 0< w) (form : crest t=2^h*w) (phase : 3^h*w-1=4*x) :
    Q P (purchase t) ↔ (P x ↔ P (9*x+2)) := by
  have cp : 0 < crest t := by unfold crest;omega
  have next : shortcutStep (2^(h+1)*w-1) = 3*crest t-1 := by
    rw [show (2:ℕ)^(h+1)*w = 2*crest t by rw [form,pow_succ];ring,
      TowerPurchaseCore.step_mod,ite_eq_right (by omega)]
    omega
  have upper := hp (2^(h+1)*w-1)
  rw [next] at upper
  calc
    Q P (purchase t) ↔ (P (crest t-1) ↔ P (3*crest t-1)) := physical_iff_crest hp t
    _ ↔ (P (2^h*w-1) ↔ P (2^(h+1)*w-1)) := iff_congr (by rw [form]) upper.symm
    _ ↔ (P x ↔ P (9*x+2)) := TriplingProfile214UniformCofactor.complementary_pair
      (TriplingProfile214LowFive.ordinary_of_hp hp) h w x wp phase

/-- The entire original row is equivalent to testing its complementary
cofactor pairs, at the same live sources and the very same ranks. -/
theorem physical_line_iff_complementary_test {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ t, Live (source t) → TriplingAgreementBelowWith V P (purchase t) → Q P (purchase t)) ↔
    (∀ t h w x, Live (source t) → TriplingAgreementBelowWith V P (purchase t) →
      Odd w → crest t=2^h*w → 3^h*w-1=4*x → (P x ↔ P (9*x+2))) := by
  constructor
  · intro full t h w x live below odd form phase
    have wp : 0< w := by obtain ⟨k,hk⟩ := odd;omega
    exact (physical_iff_complementary_phase hp wp form phase).mp (full t live below)
  · intro residual t live below
    obtain ⟨h,w,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd
      (show crest t≠0 by unfold crest;omega)
    have wp : 0< w := by obtain ⟨k,hk⟩ := odd;omega
    have dop : Odd ((3:ℕ)^h*w) := (show Odd ((3:ℕ)^h) from (by decide : Odd (3:ℕ)).pow).mul odd
    rcases (show (3^h*w)%4=1 ∨ (3^h*w)%4=3 by have := Nat.odd_iff.mp dop;omega) with bad|good
    · have phase : 3^h*w-1=4*((3^h*w)/4) := by omega
      exact (physical_iff_complementary_phase hp wp form phase).mpr
        (residual t h w _ live below odd form phase)
    · exact physical_of_favorable_phase hp wp form good

#print axioms TowerPurchaseCore.row_sound_empty
#print axioms physical_iff_crest
#print axioms physical_line_iff_complementary_test
end CollatzConjecture.LargestPurchaseLiveMerger

namespace CollatzConjecture.TowerPurchaseCore

open Function
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q)
open TriplingProfile214ThickOriginalS (odd_run_endpoint)
open PhysicalBinaryRank (Tower UnitWindow EarlierSparse)
open PhysicalBinaryWindow (Edge Window)
open private fill_units sparse_paid profile_of_double easy
  from Collatz.Community.Ledger.PhysicalBinaryRank

/-- The literal sparse unit window at B fills the whole physical edge window
using the original cash and strict earlier-sparse recovery at B. -/
theorem original_window_of_unit_window {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (hit : S B) (below : TriplingAgreementBelowWith V P B)
    (unit : UnitWindow P 2 B (fun u => 196609*(8*u-1)≤ B ∨ EarlierSparse B u)) :
    Window P 2 B := by
  have recover (u : ℕ) (up : 0< u) (_ : 2*u≤ B)
      (marked : 196609*(8*u-1)≤ B ∨ EarlierSparse B u)
      (smaller : SparseBinaryDiagonal.Earlier P u) : Edge P u := by
    rcases marked with cash|⟨earlier,lt⟩
    · exact sparse_paid hp hit below up (Or.inl cash)
    · have rC : V (2*u)=2*u := TriplingOneFamilySparseRequests.rank_at_sparse earlier
      have rB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse hit
      have profile := profile_of_double earlier
      have gate : Q P (2*u) := below _ (by omega) (by omega) (by rwa [rC,rB])
      exact (PhysicalBinaryRank.physical_substitution hp profile smaller).mp gate
  exact fill_units hp recover unit

/-- The unchanged UnitWindow pays a canonical unit tower at its literal
price. Marked indices use the original window recovery. -/
theorem original_unit_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B s w : ℕ} (hit : S B) (below : TriplingAgreementBelowWith V P B)
    (test : UnitWindow P 2 B (fun u => 196609*(8*u-1)≤ B ∨ EarlierSparse B u))
    (odd : Odd w) (ternary : w%3≠0) (fee : 2*(2^s*w)≤ B) : Tower P s w := by
  classical
  by_cases nonfree : (3^s*w)%4=1
  · by_cases marked : 196609*(8*(2^s*w)-1)≤ B ∨ EarlierSparse B (2^s*w)
    · have wp : 0< w := by obtain ⟨k,hk⟩ := odd;omega
      have bank := original_window_of_unit_window hp hit below test
      exact (PhysicalBinaryRank.edge_iff_tower hp wp rfl).mp
        (bank _ (Nat.mul_pos (by positivity) wp) fee)
    · exact test s w odd ternary nonfree fee marked
  · have dop : Odd ((3:ℕ)^s*w) := (show Odd ((3:ℕ)^s) from (by decide : Odd (3:ℕ)).pow).mul odd
    exact easy hp (by have := Nat.odd_iff.mp dop;omega)

/-- When the crest is four times its physical binary index, the two actual
odd runs reach exactly the adjacent towers at that index. -/
theorem crest_pair_iff_unit_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {c s w : ℕ} (wp : 0< w) (form : c=2^(s+2)*w) :
    (P (c-1) ↔ P (3*c-1)) ↔ Tower P s w := by
  have lo := label_iterate hp (s+2) (c-1)
  have hi := label_iterate hp (s+2) (3*c-1)
  rw [form,odd_run_endpoint (s+2) w wp] at lo
  rw [form,show 3*(2^(s+2)*w)=2^(s+2)*(3*w) by ring,
    odd_run_endpoint (s+2) (3*w) (by positivity),
    show (3:ℕ)^(s+2)*(3*w)=3^(s+3)*w by rw [show s+3=(s+2)+1 by omega,pow_succ];ring] at hi
  rw [←form] at lo
  rw [←show 3*c=2^(s+2)*(3*w) by rw [form];ring] at hi
  exact iff_congr lo hi

/-- The binary price of any gate-free checked adjacent-crest row is the
crest divided by four, when two powers of two are available. -/
theorem row_three_iff_unit_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {e : Row} (checked : rowOK e=true) (pre : e.preIds=[]) (suf : e.sufIds=[])
    (three : e.m=3) {t s w : ℕ} (wp : 0< w) (form : e.za+e.zs*t+1=2^(s+2)*w) :
    Q P (e.Ba+e.Bs*t) ↔ Tower P s w := by
  have paper := row_sound_empty hp checked pre suf t
  rw [three] at paper
  exact paper.trans (crest_pair_iff_unit_tower hp wp form)

end CollatzConjecture.TowerPurchaseCore

namespace CollatzConjecture.LargestPurchaseLiveMerger

open TowerPurchaseCore
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q)
open PhysicalBinaryRank (Tower UnitWindow EarlierSparse)
open private selected_checked sparse_of_checked
  from Collatz.Community.Ledger.LargestPurchaseLiveMerger

theorem crest_ternary_unit (t : ℕ) : (crest t)%3=2 := by
  unfold crest
  rw [Nat.add_mod,Nat.mul_mod]
  norm_num

theorem crest_price (t : ℕ) : 2*crest t≤ purchase t := by
  unfold crest purchase
  omega

/-- The exact odd cofactor of every crest in row 15651 is a ternary unit. -/
theorem crest_cofactor_unit {t h w : ℕ} (form : crest t=2^h*w) : w%3≠0 := by
  intro zero
  have dvd : 3 ∣ crest t := by
    rw [form]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero zero) _
  have mod := Nat.mod_eq_zero_of_dvd dvd
  rw [crest_ternary_unit] at mod
  omega

/-- The canonical binary index is the crest divided by four, and its
literal UnitWindow price fits the original table purchase. -/
theorem original_tower_price {t s w : ℕ} (form : crest t=2^(s+2)*w) :
    2^s*w=crest t/4 ∧ 2*(2^s*w)≤ purchase t := by
  have eq : crest t=4*(2^s*w) := by rw [form,pow_add];norm_num;ring
  have price := crest_price t
  rw [eq] at price ⊢
  omega

/-- The original callback has exactly the canonical tower form whenever the
crest has at least two factors of two. Its price remains at purchase t. -/
theorem physical_iff_original_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t s w : ℕ} (wp : 0< w) (form : crest t=2^(s+2)*w) :
    Q P (purchase t) ↔ Tower P s w :=
  (physical_iff_crest hp t).trans (crest_pair_iff_unit_tower hp wp form)

/-- The literal UnitWindow at the actual sparse purchase settles all high
valuations of its crest. The queried index is exactly 2^s*w. -/
theorem physical_of_original_unit_window {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t s w : ℕ} (odd : Odd w) (form : crest t=2^(s+2)*w)
    (live : Live (source t)) (below : TriplingAgreementBelowWith V P (purchase t))
    (unit : UnitWindow P 2 (purchase t)
      (fun u => 196609*(8*u-1)≤ purchase t ∨ EarlierSparse (purchase t) u)) :
    Q P (purchase t) := by
  have hit : S (purchase t) := sparse_of_checked selected_checked live
  have fee := (original_tower_price form).2
  have wp : 0< w := by obtain ⟨k,hk⟩ := odd;omega
  exact (physical_iff_original_tower hp wp form).mpr
    (original_unit_tower hp hit below unit odd (crest_cofactor_unit form) fee)

/-- Only complementary crests of valuation zero or one remain in the
original line after supplying the canonical high-valuation payments. -/
def LowComplementaryTest (P : ℕ → Prop) : Prop :=
  ∀ t h w x, Live (source t) → TriplingAgreementBelowWith V P (purchase t) →
    h< 2 → Odd w → crest t=2^h*w → 3^h*w-1=4*x → (P x ↔ P (9*x+2))

/-- The original row is equivalent to one shallow test when the unchanged
sparse unit window is supplied at each live purchase with four dividing its
crest. No unit-window input is needed at the shallow purchases. -/
theorem physical_line_iff_low_complementary_test {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (unit : ∀ t, Live (source t) → TriplingAgreementBelowWith V P (purchase t) →
      4 ∣ crest t → UnitWindow P 2 (purchase t)
        (fun u => 196609*(8*u-1)≤ purchase t ∨ EarlierSparse (purchase t) u)) :
    (∀ t, Live (source t) → TriplingAgreementBelowWith V P (purchase t) → Q P (purchase t)) ↔
      LowComplementaryTest P := by
  rw [physical_line_iff_complementary_test hp]
  constructor
  · intro full t h w x live below _ odd form phase
    exact full t h w x live below odd form phase
  · intro low t h w x live below odd form phase
    by_cases shallow : h< 2
    · exact low t h w x live below shallow odd form phase
    · have wp : 0< w := by obtain ⟨k,hk⟩ := odd;omega
      have deepForm : crest t=2^(h-2+2)*w := by rwa [Nat.sub_add_cancel (show 2≤ h by omega)]
      have dvd : 4 ∣ crest t := ⟨2^(h-2)*w,by rw [deepForm,pow_add];norm_num;ring⟩
      have paid := physical_of_original_unit_window hp odd deepForm live below (unit t live below dvd)
      exact (physical_iff_complementary_phase hp wp form phase).mp paid

#print axioms TowerPurchaseCore.original_window_of_unit_window
#print axioms TowerPurchaseCore.row_three_iff_unit_tower
#print axioms physical_line_iff_low_complementary_test
end CollatzConjecture.LargestPurchaseLiveMerger
