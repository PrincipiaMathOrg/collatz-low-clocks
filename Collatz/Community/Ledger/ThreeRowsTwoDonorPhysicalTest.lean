import Collatz.Community.Ledger.ThreeRowsTwoDonorApplication
import Collatz.Community.Ledger.Row224FiveMoreRootsIntegration

namespace CollatzConjecture.ThreeRowsTwoDonorPhysicalTest

open Function
open OriginalSinglePairReduction (Invariant upper)
open OriginalSignedWallExitIteration (Run grade A Q G centered)
open ThreeRowsTwoDonorApplication (Entrance Paid Aligned)
open TriplingNineStackedThree (rank)

set_option maxHeartbeats 1000000

def depth (B : ℕ) : ℕ := padicValNat 3 (centered B) / 19

theorem depth_eq (B : ℕ) : depth B = grade B / 19 := by
  unfold depth OriginalSignedWallExitIteration.grade
  rw [Nat.factorization_def _ (by decide : Nat.Prime 3), Nat.padicValNat_def]

def terminal (B : ℕ) : ℕ :=
  (A^(depth B)*centered B / Q^(depth B) - G) / 88519643

def mass (B : ℕ) : ℕ := 2^27*terminal B+1

def donor (B : ℕ) : ℕ := mass B / 3^177

def Test (B : ℕ) : Prop :=
  0 < depth B ∧ 0 < donor B ∧ 3^177 ∣ mass B ∧ (2^177*donor B-1)%9=1

instance (B : ℕ) : Decidable (Test B) := by unfold Test; infer_instance

theorem depth_run {r B Y : ℕ} (run : Run r B Y) (small : grade Y < 19) :
    depth B = r := by
  rw [depth_eq]
  have hb := run.grade_balance
  omega

theorem terminal_of_run {B Y : ℕ} (run : Run (depth B) B Y) : terminal B = Y := by
  have hq : 0 < Q^(depth B) := pow_pos (by decide) _
  unfold terminal
  rw [← run.balance, Nat.mul_comm (Q^(depth B)), Nat.mul_div_cancel _ hq]
  simp [centered]

theorem test_of_run {r B Y v : ℕ} (run : Run (r+1) B Y) (small : grade Y < 19)
    (vp : 0 < v) (hm : 3^177*v = 2^27*Y+1) (ha : (2^177*v-1)%9=1) : Test B := by
  have hd := depth_run run small
  have hy := terminal_of_run (hd.symm ▸ run)
  have hmass : mass B = 3^177*v := by rw [mass, hy, hm]
  have hv : donor B = v := by
    rw [donor, hmass, Nat.mul_comm, Nat.mul_div_cancel]
    decide
  exact ⟨hd.symm ▸ Nat.succ_pos _, hv.symm ▸ vp, ⟨v, hmass⟩, hv.symm ▸ ha⟩

theorem test_of_selected_run {r B Y v : ℕ} (run : Run (r+1) B Y) (grade2 : grade Y = 2)
    (vp : 0 < v) (hm : 3^177*v = 2^27*Y+1) (ha : (2^177*v-1)%9=1) : Test B :=
  test_of_run run (by omega) vp hm ha

theorem pay {B : ℕ} (ent : Entrance B) (ok : Test B) : Paid B := by
  obtain ⟨pos, vp, div, ha⟩ := ok
  obtain ⟨r, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have bound : 19 * depth B ≤ grade B := by
    rw [depth_eq]
    omega
  obtain ⟨Y, run⟩ := OriginalSignedWallExitIteration.time.mpr bound
  have hy := terminal_of_run run
  have hm : 3^177*donor B = 2^27*Y+1 := by
    rw [donor, Nat.mul_comm, Nat.div_mul_cancel div, mass, hy]
  have positiveRun : Run (r+1) B Y := by simpa only [hd] using run
  obtain ⟨coupled, caller⟩ := ThreeRowsTwoDonorApplication.entrance_run ent positiveRun
  exact fun _ hp below =>
    OriginalRankShortTwoDonor303.close_coupled positiveRun coupled caller vp hm ha hp below

/-- The tested dyadic clocks may be augmented with any caller-selected list. -/
def SelectedEntrance (extra : List ℕ) (B : ℕ) : Prop :=
  B%144=91 ∨ B%288=82 ∨
    (B%288=244 ∧ ∃ s ∈ [11,32,33] ++ extra, Aligned s (B%2^s))

instance (extra : List ℕ) (B : ℕ) : Decidable (SelectedEntrance extra B) := by
  unfold SelectedEntrance
  infer_instance

theorem selected_entrance {extra : List ℕ} {B : ℕ} (h : SelectedEntrance extra B) : Entrance B := by
  rcases h with h | h | ⟨row, s, _, aligned⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨row, s, aligned⟩)

abbrev Prior := Row224FiveMoreRootsIntegration.Remaining (fun _ _ => False)

private def NewRoot (j D : ℕ) (roots : List ℕ) (B : ℕ) : Prop :=
  let x := 56+72*(B/288)
  let n := x/2^j
  B%288=244 ∧ x=2^j*n ∧ n%D ∈ roots

private instance (j D : ℕ) (roots : List ℕ) (B : ℕ) : Decidable (NewRoot j D roots B) := by
  unfold NewRoot
  infer_instance

private theorem newRoot_iff (j D : ℕ) (roots : List ℕ) (B : ℕ) :
    NewRoot j D roots B ↔ ∃ k n, B=244+288*k ∧ 56+72*k=2^j*n ∧ n%D ∈ roots := by
  constructor
  · intro h
    obtain ⟨bin, fac, root⟩ := h
    exact ⟨B/288, (56+72*(B/288))/2^j, by omega, fac, root⟩
  · rintro ⟨k, n, rfl, fac, root⟩
    unfold NewRoot
    have hk : (244+288*k)/288=k := by omega
    have hn : (56+72*k)/2^j=n := by
      rw [fac, Nat.mul_comm, Nat.mul_div_cancel _ (pow_pos (by decide) _)]
    simp only [hk, hn]
    exact ⟨by omega, fac, root⟩

private instance (B : ℕ) : Decidable (Row224FiveMoreRootsIntegration.New19 B) :=
  decidable_of_iff _ (newRoot_iff 19 75497472 Row224FiveMoreRootsIntegration.newRoots19 B)

private instance (B : ℕ) : Decidable (Row224FiveMoreRootsIntegration.New21 B) :=
  decidable_of_iff _ (newRoot_iff 21 9663676416 Row224FiveMoreRootsIntegration.newRoots21 B)

private instance (B : ℕ) :
    Decidable (Row224FiveMoreRootsIntegration.Extra303 (fun _ _ => False) B) :=
  isFalse (by rintro ⟨_, _, _, _, _, _, h⟩; exact h)

instance (B : ℕ) : Decidable (Prior B) := by
  unfold Prior Row224FiveMoreRootsIntegration.Remaining
  infer_instance

def Remaining (extra : List ℕ) (B : ℕ) : Prop :=
  Prior B ∧ ¬ (SelectedEntrance extra B ∧ Test B)

instance (extra : List ℕ) (B : ℕ) : Decidable (Remaining extra B) := by
  unfold Remaining
  infer_instance

theorem collatz_of_remaining (extra : List ℕ)
    (cb : ∀ b, Remaining extra b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n > 0, ∃ m : ℕ, collatzStep^[m] n = 1 := by
  classical
  apply Row224FiveMoreRootsIntegration.collatz_of_remaining (fun _ _ => False)
  · intros
    contradiction
  · intro B prior below
    by_cases h : SelectedEntrance extra B ∧ Test B
    · have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
        (reachesOne_iff_shortcut x).trans
          ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
      exact pay (selected_entrance h.1) h.2 ReachesOne hp below
    · exact cb B ⟨prior, h⟩ below

def depthOne303 : ℕ :=
  345283322568065711092708893044800901165484842352720375260528988675782991352672861417825798501051

theorem depthOne303_witness :
    depth depthOne303 = 1 ∧ Prior depthOne303 ∧
      SelectedEntrance [] depthOne303 ∧ Test depthOne303 := by
  decide +kernel

def depthOne314 : ℕ :=
  1732378597808745062084122463676094507940370650653780520905531566646599332726139817055168115730834

theorem depthOne314_witness :
    depth depthOne314 = 1 ∧ Prior depthOne314 ∧
      SelectedEntrance [] depthOne314 ∧ Test depthOne314 := by
  decide +kernel

def depthOne224 : ℕ :=
  44761844795700457694966696633472394054276189980503688868786675368379582858737093462145489360858996

theorem depthOne224_witness :
    depth depthOne224 = 1 ∧ Prior depthOne224 ∧
      SelectedEntrance [] depthOne224 ∧ Test depthOne224 := by
  decide +kernel

#print axioms depthOne303_witness
#print axioms depthOne314_witness
#print axioms depthOne224_witness
#print axioms test_of_run
#print axioms pay
#print axioms collatz_of_remaining

end CollatzConjecture.ThreeRowsTwoDonorPhysicalTest
