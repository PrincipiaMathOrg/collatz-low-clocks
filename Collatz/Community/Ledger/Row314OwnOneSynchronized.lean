import Collatz.Community.Ledger.Row314OwnOneSwaps

/-! The first six clocks put the two arms in the forms `107 + 729*t` and
`935 + 6561*t`. The same further clock count on both caller arms can reach the two six-clock arms of a cheaper helper in reverse
order. The executable checker builds these receipts without a table. -/

namespace CollatzConjecture.Row314OwnOneSynchronized
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneSwaps (Receipt FlatOnBoth)
open private Checked live_at receipt_step flat_landed from Collatz.Community.Ledger.Row314OwnOneSwaps
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def callerForm (clocks residue : ℕ) : Form :=
  ⟨82+576*residue, 576*2^clocks⟩

private def helperForm (clocks residue : ℕ) : Form :=
  let upperEnd := endpoint (upper (callerForm clocks residue)) (6+clocks)
  ⟨82+576*((upperEnd.constant-107)/729), 576*(upperEnd.slope/729)⟩

private def receipt (clocks residue : ℕ) : Receipt :=
  ⟨callerForm clocks residue, helperForm clocks residue, 6+clocks, 6, 6+clocks, 6⟩

def checkAt (clocks residue : ℕ) : Bool := decide (Checked (receipt clocks residue))

/-- A bounded search over binary prefixes. Every successful bit test constructs
both opposite-arm meetings and a strictly cheaper helper. -/
def Covered (h : ℕ) : Prop := h%2=0 ∧
  ∃ clocks ≤ 28, checkAt clocks ((h/2)%2^clocks) = true

private theorem caller_phase (clocks residue t : ℕ) :
    value (callerForm clocks residue) t % 576 = 82 := by
  apply mod_val
  · change (82+576*residue)%576=82
    omega
  · change (576*2^clocks)%576=0
    omega

private theorem helper_phase (clocks residue t : ℕ) :
    value (helperForm clocks residue) t % 576 = 82 := by
  let endForm := endpoint (upper (callerForm clocks residue)) (6+clocks)
  apply mod_val
  · change (82+576*((endForm.constant-107)/729))%576=82
    omega
  · change (576*(endForm.slope/729))%576=0
    omega

private theorem no_raise {c : ℕ} (phase : c%576=82) : ¬ Row314OwnThreeFourFive.Raised c := by
  rintro (h|h|h|h) <;> omega

private theorem affordable {W : ℕ → ℕ} (flat : FlatOnBoth W)
    {clocks residue : ℕ} (ok : Checked (receipt clocks residue)) (t : ℕ) :
    W (value (receipt clocks residue).helper t) < W (value (receipt clocks residue).caller t) := by
  obtain ⟨caller,helper,_,_,_,_,_,small,rate,_⟩ := ok
  have bp := caller_phase clocks residue t
  have cp := helper_phase clocks residue t
  have wb := flat _ (live_at caller t).1 (Or.inl bp) (no_raise bp)
  have wc := flat _ (live_at helper t).1 (Or.inl cp) (no_raise cp)
  rw [wb,wc]
  exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t rate)

/-- Use the actual caller's own cofactor and its original smaller-rank premise. -/
theorem covered_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (flat : FlatOnBoth W) {h : ℕ} (hit : Covered h)
    (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  obtain ⟨parity,clocks,_,flag⟩ := hit
  let residue := (h/2)%2^clocks
  let cofactor := (h/2)/2^clocks
  have parts : h = 2*(residue + 2^clocks * cofactor) := by
    have decompose := Nat.div_add_mod (h/2) (2^clocks)
    change 2^clocks * cofactor + residue = h/2 at decompose
    omega
  have form : value (receipt clocks residue).caller cofactor = 82+288*h := by
    change 82+576*residue+(576*2^clocks)*cofactor = 82+288*h
    rw [parts]
    ring
  have ok : Checked (receipt clocks residue) := of_decide_eq_true flag
  rw [←form] at below ⊢
  exact receipt_step inv ok cofactor (affordable flat ok cofactor) below

theorem first_family (z : ℕ) : Covered (73842 + 262144*z) := by
  refine ⟨by omega,17,by decide,?_⟩
  have parameter : ((73842+262144*z)/2)%2^17 = 36921 := by
    norm_num
    omega
  rw [parameter]
  decide +kernel

theorem second_family (z : ℕ) : Covered (90994 + 262144*z) := by
  refine ⟨by omega,17,by decide,?_⟩
  have parameter : ((90994+262144*z)/2)%2^17 = 45497 := by
    norm_num
    omega
  rw [parameter]
  decide +kernel

/-- The filter composes with all existing guard predicates at the same rank. -/
theorem callback_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (flat : FlatOnBoth W) (guard : ℕ → Prop) :
    (∀ h, guard h → TriplingAgreementBelowWith W P (82+288*h) → Q P (82+288*h)) ↔
    (∀ h, guard h → ¬ Covered h → TriplingAgreementBelowWith W P (82+288*h) → Q P (82+288*h)) := by
  constructor
  · intro known h scope _ below
    exact known h scope below
  · intro remaining h scope below
    by_cases hit : Covered h
    · exact covered_step inv flat hit below
    · exact remaining h scope hit below

theorem hosted_callback_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) (guard : ℕ → Prop) :
    (∀ h, guard h → TriplingAgreementBelowWith (Row314OwnThreeFourFive.weight L) P (82+288*h) → Q P (82+288*h)) ↔
    (∀ h, guard h → ¬ Covered h → TriplingAgreementBelowWith (Row314OwnThreeFourFive.weight L) P (82+288*h) → Q P (82+288*h)) :=
  callback_iff inv (flat_landed L) guard

#print axioms covered_step
#print axioms first_family
#print axioms second_family
#print axioms callback_iff
#print axioms hosted_callback_iff
end CollatzConjecture.Row314OwnOneSynchronized
