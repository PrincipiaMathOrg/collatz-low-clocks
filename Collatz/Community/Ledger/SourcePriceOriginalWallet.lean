import Collatz.Community.Ledger.SourcePriceReduction
import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.SymmetricShareRow
import Mathlib.Data.Nat.ModEq

/-! A two-arm forward payment on the old-only source-price family.
    The class already passes the original forward policy. -/

namespace CollatzConjecture.SourcePriceOriginalWallet

open Function TriplingOneFamilySparseRequests

abbrev modulus : ℕ := 2^117
abbrev residue : ℕ := 144878488075524733952713910171705258

/-- The 2-adic residue of -246518 / 531441. -/
def PaidCylinder (B : ℕ) : Prop := B ≡ residue [MOD modulus]

theorem cylinder_of_coordinates {B h : ℕ} (large : 101 ≤ h)
    (coord : 531441 * B + 246518 = 91379400704 * 2^h) : PaidCylinder B := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le large
  have div : modulus ∣ 531441 * B + 246518 := by
    rw [coord, pow_add]
    refine ⟨1394339 * 2^t, ?_⟩
    change (91379400704 : ℕ) * (2^101 * 2^t) = 2^117 * (1394339 * 2^t)
    ring
  apply Nat.ModEq.cancel_left_of_coprime (c := 531441) (by decide)
  apply Nat.ModEq.add_right_cancel' 246518
  exact (Nat.modEq_zero_iff_dvd.mpr div).trans
    (by decide : 0 ≡ 531441 * residue + 246518 [MOD modulus])

private theorem coordinates {B : ℕ} (member : PaidCylinder B) :
    B = residue + modulus * (B / modulus) := by
  have rep : B % modulus = residue :=
    (show B % modulus = residue % modulus from member).trans (by decide)
  exact (Nat.mod_add_div B modulus).symm.trans (congrArg (· + modulus * (B / modulus)) rep)

private theorem orbit_data :
    shortcutStep^[117] residue = 1369007828026710480115275700 ∧
    shortcutSlope 117 residue = 1570042899082081611640534563 ∧
    shortcutStep^[117] (9*residue-1) = 332668902210490646668011994858 ∧
    shortcutSlope 117 (9*residue-1) = 42391158275216203514294433201 := by
  decide +kernel

theorem endpoints (t : ℕ) :
    shortcutStep^[117] (residue + modulus*t) =
        1369007828026710480115275700 + 1570042899082081611640534563*t ∧
    shortcutStep^[117] (9*(residue + modulus*t)-1) =
        332668902210490646668011994858 + 381520424476945831628649898809*t := by
  obtain ⟨lo, ls, hi, hs⟩ := orbit_data
  constructor
  · rw [shortcutIterate_add_pow, lo, ls]
  · have e : 9*(residue+modulus*t)-1 = (9*residue-1)+modulus*(9*t) := by
      change 9*(144878488075524733952713910171705258+166153499473114484112975882535043072*t)-1 =
        (9*144878488075524733952713910171705258-1)+166153499473114484112975882535043072*(9*t)
      omega
    rw [e, shortcutIterate_add_pow, hi, hs]
    omega

theorem wallet_at_117 {B : ℕ} (member : PaidCylinder B) :
    (0 < shortcutStep^[117] B ∧ 196609 * shortcutStep^[117] B ≤ B) ∧
    (0 < shortcutStep^[117] (9*B-1) ∧ 196609 * shortcutStep^[117] (9*B-1) ≤ B) := by
  obtain ⟨t, rfl⟩ : ∃ t, B = residue + modulus*t := ⟨_, coordinates member⟩
  rw [(endpoints t).1, (endpoints t).2]
  change (0 < _ ∧ _ ≤ 144878488075524733952713910171705258+166153499473114484112975882535043072*t) ∧
    (0 < _ ∧ _ ≤ 144878488075524733952713910171705258+166153499473114484112975882535043072*t)
  omega

theorem original_callback {B : ℕ} (live : TriplingMersenneSupport.S B) (member : PaidCylinder B)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) : Q P B := by
  obtain ⟨lo, hi⟩ := wallet_at_117 member
  have rankB : OneFamilyChainEndToEnd.V B = B := rank_at_sparse live
  have paid (n : ℕ) (pos : 0 < n) (price : 196609*n ≤ B) : P n ↔ P 1 := by
    exact interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pos
      (show 196609*n ≤ OneFamilyChainEndToEnd.V B by rwa [rankB])
  have a := (OneFamilyChainEndToEnd.label_iterate hp 117 B).trans (paid _ lo.1 lo.2)
  have b := (OneFamilyChainEndToEnd.label_iterate hp 117 (9*B-1)).trans (paid _ hi.1 hi.2)
  exact a.trans b.symm

/-- Preserve the old rank and omit paid parents in the deleted support. -/
def Remaining (B : ℕ) : Prop :=
  TriplingMersenneSupport.S B ∧ (SourcePriceReduction.Support B ∨ ¬PaidCylinder B)

def RemainingStep : Prop :=
  ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) → ∀ B, 0 < B → Remaining B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B → Q P B

theorem collatz_iff_remaining_step : (∀ n, 0 < n → ReachesOne n) ↔ RemainingStep := by
  rw [OneFamilyPaperSourceRule.collatz_iff_stepOnS]
  constructor
  · intro all P hp B pb rem below
    exact all P hp B pb rem.1 below
  · intro active P hp B pb live below
    by_cases member : PaidCylinder B
    · exact original_callback live member hp below
    · exact active P hp B pb ⟨live, Or.inr member⟩ below

theorem excluded_of_coordinates {B h : ℕ} (large : 101 ≤ h)
    (coord : 531441 * B + 246518 = 91379400704 * 2^h)
    (deleted : ¬SourcePriceReduction.Support B) : ¬Remaining B :=
  fun rest => rest.2.elim deleted (fun no => no (cylinder_of_coordinates large coord))

/-- The old two-arm forward policy already pays this entire progression. -/
theorem previous_forward_test {B : ℕ} (live : TriplingMersenneSupport.S B)
    (member : PaidCylinder B) :
    TriplingExactWordDecision.improved (B/144) = true ∧
    TriplingSymmetricResidual.test (B/144) = true := by
  have floor : residue ≤ B := by
    obtain ⟨t, rfl⟩ : ∃ t, B = residue + modulus*t := ⟨_, coordinates member⟩
    exact Nat.le_add_right ..
  have lower : 2^116 ≤ B := Nat.le_trans (by decide : 2^116 ≤ residue) floor
  have positive : 0 < B := Nat.lt_of_lt_of_le (by decide : 0 < residue) floor
  have logFloor : 116 ≤ B.log2 := (Nat.le_log2 (Nat.ne_of_gt positive)).mpr lower
  have fw {x : ℕ} (hit : 0 < shortcutStep^[117] x ∧ 196609*shortcutStep^[117] x ≤ B) :
      ResistantTwoBlockNative.forwardCheck B x = true := by
    simp only [ResistantTwoBlockNative.forwardCheck, List.any_eq_true, List.mem_range,
      decide_eq_true_eq]
    exact ⟨117, by omega, hit⟩
  obtain ⟨lo, hi⟩ := wallet_at_117 member
  have shape : B = 10+144*(B/144) := TriplingSparsePivotWallet.sparse_index live
  have h : TriplingExactWordDecision.improved (B/144) = true := by
    simp only [TriplingExactWordDecision.improved, ← shape, fw lo, fw hi,
      Bool.true_or, Bool.true_and]
  exact ⟨h, by simp [TriplingSymmetricResidual.test, TriplingShortAncestorResidual.retains_original h]⟩

private theorem iterate_bound (i x : ℕ) :
    2^i * (shortcutStep^[i] x+1) ≤ 3^i * (x+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step (a : ℕ) : 2*(shortcutStep a+1) ≤ 3*(a+1) := by
      rw [shortcutStep]
      split <;> omega
    rw [iterate_succ_apply', pow_succ, pow_succ]
    calc
      _ ≤ 2^i * (3*(shortcutStep^[i] x+1)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (step _)
      _ = 3 * (2^i * (shortcutStep^[i] x+1)) := by ring
      _ ≤ 3 * (3^i * (x+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private theorem prefix_scale (i : Fin 118) : 9*3^i.val ≤ 2^i.val*residue := by
  exact (by decide +kernel : ∀ k : Fin 118, 9*3^k.val ≤ 2^k.val*residue) i

theorem previous_forward_band {B : ℕ} (member : PaidCylinder B) :
    TriplingForwardBandResidual.bandPair B = true := by
  have floor : residue ≤ B := by
    obtain ⟨t, rfl⟩ : ∃ t, B = residue + modulus*t := ⟨_, coordinates member⟩
    exact Nat.le_add_right ..
  have pos : 0 < B := Nat.lt_of_lt_of_le (by decide : 0 < residue) floor
  have visit {x : ℕ} (size : x+1 ≤ 9*B)
      (hit : 0 < shortcutStep^[117] x ∧ 196609 * shortcutStep^[117] x ≤ B) :
      TriplingForwardBandResidual.forwardBand B (B^2) x = true := by
    apply (TriplingForwardBandResidual.forwardBand_iff _ _ _).mpr
    refine ⟨117, ?_, hit⟩
    intro i hi
    have cap : 9*3^i ≤ 2^i*B := Nat.le_trans (prefix_scale ⟨i, by omega⟩) (Nat.mul_le_mul_left _ floor)
    have bound : 2^i * shortcutStep^[i] x ≤ 2^i * B^2 := by
      calc
        _ ≤ 2^i * (shortcutStep^[i] x+1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 3^i * (x+1) := iterate_bound i x
        _ ≤ 3^i * (9*B) := Nat.mul_le_mul_left _ size
        _ = (9*3^i)*B := by ring
        _ ≤ (2^i*B)*B := Nat.mul_le_mul_right _ cap
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  obtain ⟨lo, hi⟩ := wallet_at_117 member
  exact Bool.and_eq_true_iff.mpr ⟨visit (by omega) lo, visit (by omega) hi⟩

#print axioms cylinder_of_coordinates
#print axioms endpoints
#print axioms original_callback
#print axioms collatz_iff_remaining_step
#print axioms previous_forward_test
#print axioms previous_forward_band

end CollatzConjecture.SourcePriceOriginalWallet
