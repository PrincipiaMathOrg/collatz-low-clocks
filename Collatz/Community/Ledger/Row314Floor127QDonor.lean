import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Ledger.MixedResiduesMore

/-!
# Fee-one Q-form donors for the 127-image callers

For `t = 3777 + 4096 i` the 127-image caller `C = parent (127+288 t) = 313316146 + 339738624 i`
satisfies `T^14 C = D` and `T^14 (9 C - 1) = 9 D - 1` with `D = parent (16135+17496 i)`,
a companion-five parent about 67 times smaller. Whenever `D` is a `LowDonors` point, its joint
price is 1, so `joint L D = D < C ≤ joint L C`, and the label `Q P C` follows from `Q P D`.
This pays the `Goal` of those callers at `Row314ShieldFloor.joint L` whether or not their two
arms merge (a price route, disjoint in mechanism from `Row314Floor127PairRenewal.Good`).
-/

namespace CollatzConjecture.Row314Floor127QDonor
open Function
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TariffBottom (parent Goal)
set_option maxHeartbeats 4000000

theorem iter_inv {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    ∀ x, P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => intro x; exact Iff.rfl
  | succ k ih => intro x; rw [Function.iterate_succ_apply]; exact (inv x).trans (ih _)

/-- A Q-form donor strictly cheaper at the joint weight pays the caller. -/
theorem goal_of_qdonor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h d k : ℕ}
    (arm : shortcutStep^[k] (parent h) = d) (arm9 : shortcutStep^[k] (9*parent h-1) = 9*d-1)
    (pos : 0 < d) (unit : d%9=1)
    (lt : Row314ShieldFloor.joint L d < Row314ShieldFloor.joint L (parent h)) :
    Goal (Row314ShieldFloor.joint L) P h := by
  intro below
  have qd : Q P d := below d pos unit lt
  show P (parent h) ↔ P (9*parent h-1)
  rw [iter_inv inv k (parent h), iter_inv inv k (9*parent h-1), arm, arm9]
  exact qd

/-- A live companion-five `LowDonors` point has joint weight equal to itself. -/
theorem joint_low {L d : ℕ} (live : Live d) (row : d%288=82) (five : d%2304=2098)
    (nr : ¬Row314OwnThreeFourFive.Raised d) (low : LowDonors d) :
    Row314ShieldFloor.joint L d = d := by
  have hp : Row314ShieldFloor.price' Row314MiddleFootprints.Allowed d = 1 := by
    rw [Row314ShieldFloor.at_floor (Or.inl low), Row314MiddleRaise.old,
      Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five nr low
  show ThreeRow314Price.weight L (Row314ShieldFloor.price' Row314MiddleFootprints.Allowed)
    (Row314TariffBottom.ceiling Row314FootRank.high) d = d
  rw [ThreeRow314Price.at_open314 live row, hp, Nat.one_mul]

/-- Every live row-314 point weighs at least itself at the joint rank. -/
theorem joint_ge {L b : ℕ} (live : Live b) (row : b%288=82) : b ≤ Row314ShieldFloor.joint L b := by
  show b ≤ ThreeRow314Price.weight L (Row314ShieldFloor.price' Row314MiddleFootprints.Allowed)
    (Row314TariffBottom.ceiling Row314FootRank.high) b
  rw [ThreeRow314Price.at_open314 live row]
  exact Nat.le_mul_of_pos_left _ (Row314ShieldFloor.positive _ b)

def C (i : ℕ) : ℕ := 313316146+339738624*i
def D (i : ℕ) : ℕ := 4646962+5038848*i

theorem caller_eq (i : ℕ) : parent (127+288*(3777+4096*i)) = C i := by
  unfold parent C; ring
theorem donor_eq (i : ℕ) : parent (16135+17496*i) = D i := by
  unfold parent D; ring

theorem arm (i : ℕ) : shortcutStep^[14] (C i) = D i := by
  have e : C i = 313316146 + 2^14*(20736*i) := by unfold C; ring
  rw [e, shortcutIterate_add_pow]
  have h1 : shortcutStep^[14] 313316146 = 4646962 := by decide +kernel
  have h2 : shortcutSlope 14 313316146 = 243 := by decide +kernel
  rw [h1, h2]; unfold D; ring

theorem arm9 (i : ℕ) : shortcutStep^[14] (9*C i-1) = 9*D i-1 := by
  have e : 9*C i-1 = 2819845313 + 2^14*(186624*i) := by unfold C; omega
  rw [e, shortcutIterate_add_pow]
  have h1 : shortcutStep^[14] 2819845313 = 41822657 := by decide +kernel
  have h2 : shortcutSlope 14 2819845313 = 243 := by decide +kernel
  rw [h1, h2]; unfold D; omega

theorem live_C (i : ℕ) : Live (C i) := by
  have e : C i = Row314Floor127PromotionAudit.caller (3777+4096*i) := by
    rw [Row314Floor127PromotionAudit.caller_chart]; unfold C; ring
  let chart : ThreeHeightSixGateCertificates.Form := ⟨36658,82944⟩
  have eq : C i=ThreeHeightSixGateCertificates.value chart (3777+4096*i) := by
    rw [e, Row314Floor127PromotionAudit.caller_chart]; rfl
  have safe : ThreeHeightSixGateCertificates.Safe chart := by decide +kernel
  rw [eq]
  exact ThreeRow224Price.live_of_cheap (ThreeHeightSixGateCertificates.safe_at safe _).1
    (Or.inr (by rw [←eq]; unfold C; omega))

theorem live_D (i : ℕ) : Live (D i) := by
  refine ⟨Or.inr (Or.inr ⟨16135+17496*i, (donor_eq i).symm, ?_⟩), Or.inr (by unfold D; omega)⟩
  rintro (⟨c,hc⟩|⟨c,hc⟩|⟨g,w,eq,_⟩)
  · omega
  · omega
  · have d : (4:ℕ)^11 ∣ 4^(g+11) := Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨a,ha⟩ := d
    rw [ha, Nat.mul_assoc] at eq
    unfold D at eq
    omega

/-- **Main.** For every `i` whose donor `D i` is a `LowDonors` point outside the special class,
the 127-image caller at `t = 3777+4096 i` is paid at the joint rank, with no merge. -/
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L i : ℕ}
    (nr : ¬Row314OwnThreeFourFive.Raised (D i)) (low : LowDonors (D i)) :
    Goal (Row314ShieldFloor.joint L) P (127+288*(3777+4096*i)) := by
  apply goal_of_qdonor inv (d := D i) (k := 14)
  · rw [caller_eq]; exact arm i
  · rw [caller_eq]; exact arm9 i
  · unfold D; omega
  · unfold D; omega
  · rw [caller_eq, joint_low (live_D i) (by unfold D; omega) (by unfold D; omega) nr low]
    refine lt_of_lt_of_le ?_ (joint_ge (live_C i) (by unfold C; omega))
    unfold C D; omega

theorem not_raised {i : ℕ} (off : i%4096≠240) : ¬Row314OwnThreeFourFive.Raised (D i) := by
  unfold Row314OwnThreeFourFive.Raised D
  omega

/-- Instance: the interior gate `b41472_37042` (`571723570 mod 301989888`). -/
theorem interior_37042 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L u : ℕ} :
    Goal (Row314ShieldFloor.joint L) P (127+288*(3777+4096*(123693+131072*u))) := by
  apply goal inv (not_raised (by omega))
  refine Or.inr (Or.inl ⟨_, .b41472_37042Path, _, List.mem_singleton_self _, ?_⟩)
  show D (123693+131072*u) % 301989888 = 571723570 % 301989888
  unfold D; omega

#print axioms goal
#print axioms interior_37042
end CollatzConjecture.Row314Floor127QDonor
