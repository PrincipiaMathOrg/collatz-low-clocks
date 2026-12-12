import Collatz.Community.Ledger.CollatzSingleHeightReduction

namespace CollatzConjecture.Row224HeightThreeDirectMerge
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open CollatzSingleHeightReduction (SingleHeight weight)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def caller (t : ℕ) : ℕ := 244 + 576 * t
def chart (d t : ℕ) : Form := ⟨caller (t % 2 ^ d), 576 * 2 ^ d⟩

def covered (d t : ℕ) : Bool :=
  decide (endpoint (chart d t) (d+6) = endpoint (upper (chart d t)) (d+6))

theorem period (d t : ℕ) : covered d (t % 2 ^ d) = covered d t := by
  have same : chart d (t % 2 ^ d) = chart d t := by
    unfold chart
    rw [Nat.mod_mod]
  unfold covered
  rw [same]

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {d t : ℕ} (h : covered d t = true) : Q P (caller t) := by
  let f := chart d t
  have shape : value f (t / 2 ^ d) = caller t := by
    change 244 + 576 * (t % 2 ^ d) + (576 * 2 ^ d) * (t / 2 ^ d) = 244 + 576 * t
    calc
      _ = 244 + 576 * (t % 2 ^ d + 2 ^ d * (t / 2 ^ d)) := by ring
      _ = _ := by rw [Nat.mod_add_div]
  have agree : endpoint f (d+6) = endpoint (upper f) (d+6) := of_decide_eq_true h
  have pos : 0 < f.constant := by change 0 < 244 + 576 * (t % 2 ^ d); omega
  have precise : (2 : ℕ) ^ (d+6) ∣ f.slope := by
    change (2 : ℕ) ^ (d+6) ∣ 576 * 2 ^ d
    refine ⟨9, ?_⟩
    rw [pow_add]
    ring
  have ⟨lo,hi⟩ := endpoints_labels inv (j:=d+6) (k:=t / 2 ^ d) pos precise
  rw [agree,shape] at lo
  rw [shape] at hi
  exact lo.trans hi.symm

def Remaining (d L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t, covered d t = false → TriplingAgreementBelowWith (weight L) P (caller t) → Q P (caller t)

theorem single_height_iff_remaining {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (d L : ℕ) :
    SingleHeight L P ↔ Remaining d L P := by
  constructor
  · intro all t _ below
    exact all t below
  · intro remaining t below
    change Q P (caller t)
    cases hit : covered d t with
    | false => exact remaining t hit below
    | true => exact paid inv hit

theorem open_steps_iff_remaining {L : ℕ} (big : 2 ^ 31 < L) (d : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining d L ReachesOne := by
  exact (CollatzSingleHeightReduction.open_steps_iff_single_height big).trans
    (single_height_iff_remaining invariant d L)

theorem depth21_a : covered 26 18040604 = true := by decide +kernel
theorem depth21_b : covered 26 55723804 = true := by decide +kernel
theorem new_class_92 : covered 16 92 = true := by decide +kernel

#print axioms paid
#print axioms single_height_iff_remaining
#print axioms open_steps_iff_remaining
#print axioms depth21_a
#print axioms depth21_b
end CollatzConjecture.Row224HeightThreeDirectMerge
