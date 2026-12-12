/-
Instantiate `Floor127ClockMerge.progression` at each of the five pure ternary
odd-period 226-buyer Foot gates (`b19683_12894[7]`, `b2187_674[6]`, `b243_203[4]`,
`b6561_858[12]`, `b729_54[16]`), yielding unbounded 127-image helper families that
pay arbitrary paired incoming contacts rank-independently and restrict paired-contact
witnesses in `Row314ShieldFloor.open_steps_iff_remaining'` outside every `Window`.
-/
import Collatz.Community.Ledger.Floor127ClockMerge
import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.Row314ExceptionalBatchFloor
import Collatz.Community.Ledger.Row314ShieldFloor

namespace CollatzConjecture.Row314Floor127FiveFootGates
open Function
open Floor127ClockMerge (C Window pay progression)
open Row314Floor127PromotionAudit (caller buyer)
open Row314TariffBottom (parent Goal)
open ThreeHeightSixGateCertificates (Gate)
open ThreeLowPairRank (Q)
open private selectedBook selected_book selected_gate from Collatz.Community.Ledger.Row314ExceptionalBatchFloor
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Base `t` parameter for each of the five pure ternary odd-period Foot gates. -/
def gateSeed : Fin 5 → ℕ
  | ⟨0, _⟩ => 88087904
  | ⟨1, _⟩ => 6760608
  | ⟨2, _⟩ => 4082501
  | ⟨3, _⟩ => 3629481
  | ⟨4, _⟩ => 95159

/-- Odd ternary period for each of the five pure ternary Foot gates. -/
def gatePeriod : Fin 5 → ℕ
  | ⟨0, _⟩ => 129140163
  | ⟨1, _⟩ => 14348907
  | ⟨2, _⟩ => 14348907
  | ⟨3, _⟩ => 4782969
  | ⟨4, _⟩ => 177147

def gateGate (i : Fin 5) : Gate :=
  (Row314ExceptionalBatchFloor.cells 0 i).gate

theorem gate_period_odd (i : Fin 5) : gatePeriod i % 2 = 1 := by
  fin_cases i <;> decide

private theorem gate_mod_ok : ∀ i : Fin 5,
    (65170 + 147456 * gateSeed i) % (gateGate i).form.slope =
      (gateGate i).form.constant % (gateGate i).form.slope ∧
    (gateGate i).form.slope ∣ 147456 * gatePeriod i := by
  decide +kernel

theorem caller_eq_C (t : ℕ) : caller t = C t :=
  Row314Floor127PromotionAudit.caller_chart t

/-- Every parameter `t = gateSeed i + gatePeriod i * v` places `buyer t` on
the Foot gate `gateGate i ∈ selectedBook i`. -/
theorem gate_foot (i : Fin 5) (v : ℕ) :
    Row314FootRank.Foot (buyer (gateSeed i + gatePeriod i * v)) := by
  refine ⟨selectedBook i, selected_book i, gateGate i, selected_gate 0 i, ?_⟩
  rw [Row314Floor127PromotionAudit.buyer_chart]
  obtain ⟨base, ⟨m, hm⟩⟩ := gate_mod_ok i
  have eq : 65170 + 147456 * (gateSeed i + gatePeriod i * v) =
      65170 + 147456 * gateSeed i + (gateGate i).form.slope * (m * v) := by
    calc
      65170 + 147456 * (gateSeed i + gatePeriod i * v)
          = 65170 + 147456 * gateSeed i + (147456 * gatePeriod i) * v := by ring
      _ = 65170 + 147456 * gateSeed i + (gateGate i).form.slope * (m * v) := by
          rw [hm, Nat.mul_assoc]
  rw [eq, Nat.add_mul_mod_self_left, base]

/-- For every depth `n` and each of the five Foot gates, `progression` yields a
binary-strided progression inside `Window _ n` and on `Foot (buyer _)`. -/
theorem gate_progression (i : Fin 5) (n : ℕ) :
    ∃ b, ∀ v, Window (gateSeed i + gatePeriod i * (b + 1024 * 4 ^ n * v)) n ∧
      Row314FootRank.Foot (buyer (gateSeed i + gatePeriod i * (b + 1024 * 4 ^ n * v))) := by
  obtain ⟨b, hb⟩ := progression n (gateSeed i) (gatePeriod i) (gate_period_odd i)
  exact ⟨b, fun v => ⟨hb v, gate_foot i (b + 1024 * 4 ^ n * v)⟩⟩

/-- Rank-independent paired-contact closure across all five Foot gates at every depth `n`. -/
theorem gate_pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (i : Fin 5) (n : ℕ) :
    ∃ b, ∀ v, Row314FootRank.Foot (buyer (gateSeed i + gatePeriod i * (b + 1024 * 4 ^ n * v))) ∧
      ∀ {B : ℕ},
        (∃ p q, shortcutStep^[p] B = shortcutStep^[q] (caller (gateSeed i + gatePeriod i * (b + 1024 * 4 ^ n * v)))) →
        (∃ r s, shortcutStep^[r] (9 * B - 1) =
          shortcutStep^[s] (9 * caller (gateSeed i + gatePeriod i * (b + 1024 * 4 ^ n * v)) - 1)) →
        Q P B := by
  obtain ⟨b, hb⟩ := gate_progression i n
  refine ⟨b, fun v => ⟨(hb v).2, fun {B} lo hi => ?_⟩⟩
  rw [caller_eq_C] at lo hi
  exact pay inv (hb v).1 lo hi

/-- A caller `B` has an asynchronous paired-contact witness inside some `Window t n`. -/
def HasPairedWindowContact (B : ℕ) : Prop :=
  ∃ t n, Window t n ∧
    (∃ p q, shortcutStep^[p] B = shortcutStep^[q] (caller t)) ∧
    (∃ r s, shortcutStep^[r] (9 * B - 1) = shortcutStep^[s] (9 * caller t - 1))

theorem paid_of_paired_window_contact {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {B : ℕ} (hit : HasPairedWindowContact B) : Q P B := by
  obtain ⟨t, n, hw, lo, hi⟩ := hit
  rw [caller_eq_C] at lo hi
  exact pay inv hw lo hi

/-- Any residual paired-contact risk argument at a caller `B` with a `caller t`
witness must exclude every `Window t n`. -/
theorem paired_contact_outside_windows {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {B t : ℕ} (fail : ¬Q P B)
    (lo : ∃ p q, shortcutStep^[p] B = shortcutStep^[q] (caller t))
    (hi : ∃ r s, shortcutStep^[r] (9 * B - 1) = shortcutStep^[s] (9 * caller t - 1)) :
    ∀ n, ¬Window t n := by
  intro n hw
  exact fail (paid_of_paired_window_contact inv ⟨t, n, hw, lo, hi⟩)

/-- Guarded `Row314ShieldFloor` residual obligation restricted to callers
outside `HasPairedWindowContact`. -/
def OutsideWindowRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield Row314ShieldFloor.Kept' h →
    h % 32768 ≠ 20871 → ¬Row314CompSixCuts.Six h →
    ¬Row314CommonRank.Paid (Row314ShieldFloor.joint L) h →
    ¬Row314TwoFamilyIndependentFootprints.Checked h →
    ¬HasPairedWindowContact (parent h) →
    Goal (Row314ShieldFloor.joint L) P h

theorem shield_floor_outside_window_iff {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OutsideWindowRemaining L ReachesOne := by
  apply (Row314ShieldFloor.open_steps_iff_remaining' big).trans
  constructor
  · intro prev h tight ns six unpaid checked _ below
    exact prev h tight ns six unpaid checked below
  · intro rest h tight ns six unpaid checked below
    by_cases win : HasPairedWindowContact (parent h)
    · exact paid_of_paired_window_contact invariant win
    · exact rest h tight ns six unpaid checked win below

#print axioms gate_foot
#print axioms gate_progression
#print axioms gate_pay
#print axioms paid_of_paired_window_contact
#print axioms paired_contact_outside_windows
#print axioms shield_floor_outside_window_iff

end CollatzConjecture.Row314Floor127FiveFootGates
