import Collatz.Community.Ledger.Row224HeightThreeMerged

/-!
# Clock-16 direct meetings B ≡ 20242, 51346 (mod 589824)

For every t, B = 20242 + 589824 t and B = 51346 + 589824 t satisfy
shortcutStep^[16] B = shortcutStep^[16] (9 B - 1), with common value 2027 + 59049 t and
5141 + 59049 t (8 odd steps on B, 6 on 9B - 1).  Hence Q P B for every shortcut-invariant P,
with zero helpers.  Both families lie in the parent row B ≡ 82 (mod 576).  `cut_iff` lets any
obligation family (such as `Row314ResidualBuyerRank.Remaining`, whose parents are B ≡ 82 mod 576)
drop these classes whatever its overlap with them.  The direct `Row314ResidualBuyerRank` cut is
not landed here: importing `Collatz.Ledger.Row314ResidualBuyerRank` into `Collatz.Community`
currently clashes with `Collatz.Community.Ledger.Row314BatchSiblingCircuits`.
-/

namespace CollatzConjecture.Row314ClockSixteenMeetings

open Function
open ThreeHeightSixGateCertificates (Form endpoint upper value)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ih.trans (inv _)

def formA : Form := ⟨20242, 589824⟩
def formB : Form := ⟨51346, 589824⟩

theorem endpointA : endpoint formA 16 = ⟨2027, 59049⟩ ∧
    endpoint (upper formA) 16 = ⟨2027, 59049⟩ := by decide +kernel

theorem endpointB : endpoint formB 16 = ⟨5141, 59049⟩ ∧
    endpoint (upper formB) 16 = ⟨5141, 59049⟩ := by decide +kernel

theorem meet_of_endpoint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {f : Form}
    (pos : 0 < f.constant) (dvd : 2 ^ 16 ∣ f.slope) (eq : endpoint f 16 = endpoint (upper f) 16)
    (k : ℕ) : Q P (value f k) := by
  have hds : 2 ^ 16 ∣ (upper f).slope := dvd_mul_of_dvd_right dvd 9
  have hmeet : shortcutStep^[16] (value f k) = shortcutStep^[16] (9 * value f k - 1) := by
    rw [endpoint_value f 16 k dvd, ← upper_value f k pos, endpoint_value (upper f) 16 k hds, eq]
  refine (label inv 16 _).trans ?_
  rw [hmeet]
  exact (label inv 16 _).symm

/-- The two meetings as identities on whole progressions. -/
theorem iterate_A (t : ℕ) : shortcutStep^[16] (20242 + 589824 * t) =
    shortcutStep^[16] (9 * (20242 + 589824 * t) - 1) := by
  have dvd : 2 ^ 16 ∣ formA.slope := ⟨9, by norm_num [formA]⟩
  have hds : 2 ^ 16 ∣ (upper formA).slope := dvd_mul_of_dvd_right dvd 9
  have e := upper_value formA t (by norm_num [formA])
  change shortcutStep^[16] (value formA t) = shortcutStep^[16] (9 * value formA t - 1)
  rw [endpoint_value formA 16 t dvd, ← e, endpoint_value (upper formA) 16 t hds,
    endpointA.1, endpointA.2]

theorem iterate_B (t : ℕ) : shortcutStep^[16] (51346 + 589824 * t) =
    shortcutStep^[16] (9 * (51346 + 589824 * t) - 1) := by
  have dvd : 2 ^ 16 ∣ formB.slope := ⟨9, by norm_num [formB]⟩
  have hds : 2 ^ 16 ∣ (upper formB).slope := dvd_mul_of_dvd_right dvd 9
  have e := upper_value formB t (by norm_num [formB])
  change shortcutStep^[16] (value formB t) = shortcutStep^[16] (9 * value formB t - 1)
  rw [endpoint_value formB 16 t dvd, ← e, endpoint_value (upper formB) 16 t hds,
    endpointB.1, endpointB.2]

theorem meet_A {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (20242 + 589824 * t) :=
  meet_of_endpoint inv (f := formA) (by norm_num [formA]) ⟨9, by norm_num [formA]⟩
    (endpointA.1.trans endpointA.2.symm) t

theorem meet_B {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (51346 + 589824 * t) :=
  meet_of_endpoint inv (f := formB) (by norm_num [formB]) ⟨9, by norm_num [formB]⟩
    (endpointB.1.trans endpointB.2.symm) t

def Meet16 (b : ℕ) : Prop := b % 589824 = 20242 ∨ b % 589824 = 51346

theorem meet16_row {b : ℕ} (h : Meet16 b) : b % 576 = 82 := by
  rcases h with h | h <;> omega

theorem meet16_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (h : Meet16 b) : Q P b := by
  rcases h with h | h
  · have e : b = 20242 + 589824 * (b / 589824) := by omega
    rw [e]
    exact meet_A inv _
  · have e : b = 51346 + 589824 * (b / 589824) := by omega
    rw [e]
    exact meet_B inv _

/-- Any obligation family can drop the clock-16 meeting classes. -/
theorem cut_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (R : ℕ → Prop) :
    (∀ b, R b → Q P b) ↔ (∀ b, R b → ¬Meet16 b → Q P b) := by
  constructor
  · intro r b hb _
    exact r b hb
  · intro r b hb
    by_cases m : Meet16 b
    · exact meet16_pay inv m
    · exact r b hb m

#print axioms endpointA
#print axioms endpointB
#print axioms iterate_A
#print axioms iterate_B
#print axioms meet16_pay
#print axioms cut_iff

end CollatzConjecture.Row314ClockSixteenMeetings
