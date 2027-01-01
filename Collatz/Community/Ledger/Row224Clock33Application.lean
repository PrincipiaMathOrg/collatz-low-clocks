import Collatz.Community.Ledger.OriginalRankVariableArmBridge
import Collatz.Community.Ledger.Row224AnalyticEntrance
import Collatz.Community.Ledger.Row224InverseTerminal

namespace CollatzConjecture.Row224Clock33Application

open Function
open OriginalSinglePairReduction (Invariant upper)
open OriginalRankVariableArmBridge (Arms)
open TriplingNineStackedThree (rank)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def B (k : ℕ) := 111149076 + 2^30*k
def Y (k : ℕ) := 3907585 + 9*2^22*k

theorem pay {k v : ℕ} (row : B k % 288 = 244) (vp : 0 < v)
    (mass : 3^186*v=2^33*Y k+1) (ad : (2^186*v-1)%9=1)
    {P : ℕ → Prop} (hp : Invariant P) (below : TriplingAgreementBelowWith rank P (B k)) :
    P (B k) ↔ P (upper (B k)) := by
  have a := Row224AnalyticEntrance.arms19 k
  change shortcutStep^[8] (B k) = Y k ∧
      shortcutStep^[30] (upper (B k)) = shortcutStep^[22] (3^7*Y k+1) at a
  have arm : Arms 3 (B k) (Y k) := .inl ⟨⟨8, 0, a.1⟩, ⟨30, 22, a.2⟩⟩
  have budget : Y k ≤ rank (B k) := by
    rw [ThreeOriginalPrices.rank_bottom (B k) (.inl row)]
    unfold B Y
    omega
  exact OriginalRankVariableArmBridge.close_clock33_height62 arm vp mass ad budget hp below

def k₀ : ℕ := 212801371299772862091874705731348923842123914119293666493528670185144849460990611347157451268261
def stride : ℕ := 232923486645645633190749899098229286438687180995307129952994397480335455019109542909870358921216
def v₀ : ℕ := 1242548402517730004919257
def vstride : ℕ := 1360041547066457821544448
def index (q : ℕ) := k₀+stride*q
def donor (q : ℕ) := v₀+vstride*q

theorem progression (q : ℕ) : B (index q) % 288 = 244 ∧
    B (index q) % 729 = 433 ∧ 0 < donor q ∧
    3^186*donor q = 2^33*Y (index q)+1 ∧ (2^186*donor q-1)%9 = 1 := by
  have rb : B k₀ % 288 = 244 := by decide +kernel
  have rs : (2^30*stride) % 288 = 0 := by decide +kernel
  have tb : B k₀ % 729 = 433 := by decide +kernel
  have ts : (2^30*stride) % 729 = 0 := by decide +kernel
  have bform : B (index q) = B k₀+(2^30*stride)*q := by
    simp only [B, index, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have yform : Y (index q) = Y k₀+(9*2^22*stride)*q := by
    simp only [Y, index, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have vpos : 0 < v₀ := by decide
  have vbig : 1 ≤ 2^186*v₀ := by decide +kernel
  have mb : 3^186*v₀ = 2^33*Y k₀+1 := by decide +kernel
  have ms : 3^186*vstride = 2^33*(9*2^22*stride) := by decide +kernel
  have ab : (2^186*v₀-1)%9 = 1 := by decide +kernel
  have aS : (2^186*vstride)%9 = 0 := by decide +kernel
  refine ⟨?_, ?_, vpos.trans_le (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [bform, Nat.add_mod, Nat.mul_mod, rb, rs]
    simp
  · rw [bform, Nat.add_mod, Nat.mul_mod, tb, ts]
    simp
  · calc
      3^186*donor q = (2^33*Y k₀+1)+(2^33*(9*2^22*stride))*q := by
        rw [donor, Nat.mul_add, ← Nat.mul_assoc, mb, ms]
      _ = 2^33*Y (index q)+1 := by
        rw [yform, Nat.mul_add, ← Nat.mul_assoc]
        ac_rfl
  · rw [donor, Nat.mul_add, ← Nat.mul_assoc,
      show 2^186*v₀+2^186*vstride*q-1=(2^186*v₀-1)+2^186*vstride*q by
        rw [Nat.add_comm (2^186*v₀), Nat.add_sub_assoc vbig, Nat.add_comm],
      Nat.add_mod, Nat.mul_mod, ab, aS]
    simp

theorem paid_progression (q : ℕ) {P : ℕ → Prop} (hp : Invariant P)
    (below : TriplingAgreementBelowWith rank P (B (index q))) :
    P (B (index q)) ↔ P (upper (B (index q))) := by
  obtain ⟨row, _, pos, mass, ad⟩ := progression q
  exact pay row pos mass ad hp below

theorem outside_common (q : ℕ) : B (index q) % 729 ≠ 514 := by
  rw [(progression q).2.1]
  decide

/-- The first parent is at height 19 and belongs to the input residual. -/
theorem witness : ThreeRowsTwoDonorPhysicalTest.Remaining [] (B (index 0)) ∧
    56+72*((B (index 0)-244)/288)=2^19*((B (index 0)-20)/2^21) ∧
    ((B (index 0)-20)/2^21)%2=1 := by
  decide +kernel

/-- Executable physical admission to the 33-halving bridge. -/
def Test (b : ℕ) : Prop :=
  let k := b/2^30
  let v := (2^33*Y k+1)/3^186
  b = B k ∧ b % 288 = 244 ∧ 0 < v ∧
    3^186*v = 2^33*Y k+1 ∧ (2^186*v-1)%9 = 1

instance (b : ℕ) : Decidable (Test b) := by unfold Test; infer_instance

theorem test_paid {b : ℕ} (hit : Test b) {P : ℕ → Prop} (hp : Invariant P)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (upper b) := by
  obtain ⟨form, row, pos, mass, ad⟩ := hit
  have row' : B (b/2^30) % 288 = 244 := form ▸ row
  have below' : TriplingAgreementBelowWith rank P (B (b/2^30)) := form ▸ below
  exact form.symm ▸ pay row' pos mass ad hp below'

def Remaining (extra : List ℕ) (b : ℕ) : Prop :=
  Row224InverseTerminal.Remaining extra b ∧ ¬Test b

instance (extra : List ℕ) (b : ℕ) : Decidable (Remaining extra b) := by
  unfold Remaining
  infer_instance

theorem strict_witness :
    Row224InverseTerminal.Remaining [] (B (index 0)) ∧ Test (B (index 0)) :=
  ⟨⟨witness.1, fun hit => outside_common 0 (Row224InverseTerminal.test_phase hit)⟩,
    by decide +kernel⟩

theorem collatz_of_remaining (extra : List ℕ)
    (cb : ∀ b, Remaining extra b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n > 0, ∃ m : ℕ, collatzStep^[m] n = 1 := by
  apply Row224InverseTerminal.collatz_of_remaining extra
  intro b prior below
  by_cases hit : Test b
  · have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
      (reachesOne_iff_shortcut x).trans
        ((shortcutReachesOne_step_iff x).symm.trans
          (reachesOne_iff_shortcut (shortcutStep x)).symm)
    exact test_paid hit hp below
  · exact cb b ⟨prior, hit⟩ below

#print axioms collatz_of_remaining
#print axioms strict_witness
#print axioms paid_progression
#print axioms outside_common
#print axioms witness
end CollatzConjecture.Row224Clock33Application
