import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Explicit transport family contacts and Q equivalence

Formalization of jackrichardson's findings note `n-6c993aefb2`.
This is verification/formalization of a known argument, not a new
mechanism. For

* `h1 u = 79714 + 147456 * u`,
* `h2 u = 358714 + 663552 * u`,
* `B1 u = 22957714 + 42467328 * u`,
* `B2 u = 103309714 + 191102976 * u`,

both arms transport from `B2 u` to `B1 u`:
`T^[14] (B2 u) = T^[15] (B1 u)` and
`T^[18] (9 * B2 u - 1) = T^[19] (9 * B1 u - 1)`.
Hence `Q P (B1 u) ↔ Q P (B2 u)` for every predicate `P` invariant
under the shortcut step.

This is one explicit partial-coverage edge only. It does not prove
`Q P (B1 u)`, a rank inequality at
`Row314ResidualBuyerRank.rank`, the Purchased clauses, or that any
`B2 u` is Source/new coverage. Neither row-314 callback is
discharged; Collatz is not proved. The shortcut step and `Q` are
defined in-file; identification with the canonical ledger
`shortcutStep` and `ThreeLowPairRank.Q` is the explicit remaining
link.
-/

namespace Row314TransportFamily

/-- The shortcut Collatz step on naturals. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd states among `x, T x, …, T^[j-1] x`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => (if Odd x then 1 else 0) + oddCount j (T x)

/-- The comparison predicate `P b ↔ P (9b - 1)`. -/
def Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9 * b - 1)

def h1 (u : ℕ) : ℕ := 79714 + 147456 * u

def h2 (u : ℕ) : ℕ := 358714 + 663552 * u

def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u

def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

theorem T_even {n : ℕ} (h : Even n) : T n = n / 2 := by
  unfold T
  rw [if_pos (Nat.even_iff.mp h)]

theorem T_odd {n : ℕ} (h : Odd n) : T n = (3 * n + 1) / 2 := by
  unfold T
  rw [if_neg (by rw [Nat.odd_iff] at h; omega)]

/-- Dyadic transport: shifting the start by a multiple of `2^j`
preserves the first `j` parities and shifts the `j`-th iterate by
`3^(odd count)` times the shift quotient. -/
theorem transport (j x k : ℕ) :
    T^[j] (x + 2 ^ j * k) = T^[j] x + 3 ^ oddCount j x * k := by
  induction j generalizing x k with
  | zero => simp [oddCount]
  | succ j ih =>
    have hpar : (x + 2 ^ (j + 1) * k) % 2 = x % 2 := by
      have h2 : (2 : ℕ) ∣ 2 ^ (j + 1) * k :=
        Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero j)) k
      omega
    have hpow : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by
      rw [pow_succ]; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases he : x % 2 = 0
    · have hT : T (x + 2 ^ (j + 1) * k) = T x + 2 ^ j * k := by
        obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r := ⟨x / 2, by omega⟩
        have e1 : 2 * r + 2 ^ (j + 1) * k = 2 * (r + 2 ^ j * k) := by
          rw [hpow]; ring
        rw [e1, T_even ⟨r + 2 ^ j * k, by ring⟩, T_even ⟨r, by ring⟩]
        omega
      have hodd : ¬ Odd x := by
        rw [Nat.odd_iff]; omega
      have hoc : oddCount (j + 1) x = oddCount j (T x) := by
        simp [oddCount, hodd]
      rw [hT, ih, hoc]
    · have ho : x % 2 = 1 := by omega
      have hT : T (x + 2 ^ (j + 1) * k) = T x + 2 ^ j * (3 * k) := by
        obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r + 1 := ⟨x / 2, by omega⟩
        have e1 : 2 * r + 1 + 2 ^ (j + 1) * k = 2 * (r + 2 ^ j * k) + 1 := by
          rw [hpow]; ring
        rw [e1, T_odd ⟨r + 2 ^ j * k, rfl⟩, T_odd ⟨r, rfl⟩]
        have h3 : 2 ^ j * (3 * k) = 3 * (2 ^ j * k) := by ring
        omega
      have hodd : Odd x := Nat.odd_iff.mpr ho
      have hoc : oddCount (j + 1) x = oddCount j (T x) + 1 := by
        simp [oddCount, hodd]
        omega
      rw [hT, ih, hoc, pow_succ]
      ring

theorem B1_eq (u : ℕ) : B1 u = 82 + 288 * h1 u := by
  unfold B1 h1; ring

theorem B2_eq (u : ℕ) : B2 u = 82 + 288 * h2 u := by
  unfold B2 h2; ring

theorem h1_lt_h2 (u : ℕ) : h1 u < h2 u := by
  unfold h1 h2; omega

theorem h_mod_nine (u : ℕ) : h1 u % 9 = 1 ∧ h2 u % 9 = 1 := by
  unfold h1 h2; omega

theorem h_even (u : ℕ) : Even (h1 u) ∧ Even (h2 u) := by
  constructor
  · exact ⟨39857 + 73728 * u, by unfold h1; ring⟩
  · exact ⟨179357 + 331776 * u, by unfold h2; ring⟩

theorem B_mod_576 (u : ℕ) : B1 u % 576 = 82 ∧ B2 u % 576 = 82 := by
  unfold B1 B2; omega

theorem two_B2 (u : ℕ) : 2 * B2 u = 9 * B1 u + 2 := by
  unfold B1 B2; ring

/-- Base lower-arm contacts and odd counts at `u = 0`. -/
theorem base_lower :
    T^[14] (B2 0) = 1532243 ∧ oddCount 14 (B2 0) = 5 ∧
    T^[15] (B1 0) = 1532243 ∧ oddCount 15 (B1 0) = 7 := by
  decide

/-- Base upper-arm contacts and odd counts at `u = 0`. -/
theorem base_upper :
    T^[18] (9 * B2 0 - 1) = 23270933 ∧
    oddCount 18 (9 * B2 0 - 1) = 8 ∧
    T^[19] (9 * B1 0 - 1) = 23270933 ∧
    oddCount 19 (9 * B1 0 - 1) = 10 := by
  decide

theorem endpoint_B2 (u : ℕ) :
    T^[14] (B2 u) = 1532243 + 2834352 * u := by
  have hB : B2 u = B2 0 + 2 ^ 14 * (11664 * u) := by
    unfold B2; ring
  rw [hB, transport, base_lower.1, base_lower.2.1]
  ring

theorem endpoint_B1 (u : ℕ) :
    T^[15] (B1 u) = 1532243 + 2834352 * u := by
  have hB : B1 u = B1 0 + 2 ^ 15 * (1296 * u) := by
    unfold B1; ring
  rw [hB, transport, base_lower.2.2.1, base_lower.2.2.2]
  ring

theorem endpoint_upper_B2 (u : ℕ) :
    T^[18] (9 * B2 u - 1) = 23270933 + 43046721 * u := by
  have hB : 9 * B2 u - 1 = (9 * B2 0 - 1) + 2 ^ 18 * (6561 * u) := by
    unfold B2; omega
  rw [hB, transport, base_upper.1, base_upper.2.1]
  ring

theorem endpoint_upper_B1 (u : ℕ) :
    T^[19] (9 * B1 u - 1) = 23270933 + 43046721 * u := by
  have hB : 9 * B1 u - 1 = (9 * B1 0 - 1) + 2 ^ 19 * (729 * u) := by
    unfold B1; omega
  rw [hB, transport, base_upper.2.2.1, base_upper.2.2.2]
  ring

/-- Lower-arm contact, uniformly in `u`. -/
theorem contact_lower (u : ℕ) : T^[14] (B2 u) = T^[15] (B1 u) := by
  rw [endpoint_B2, endpoint_B1]

/-- Upper-arm contact, uniformly in `u`. -/
theorem contact_upper (u : ℕ) :
    T^[18] (9 * B2 u - 1) = T^[19] (9 * B1 u - 1) := by
  rw [endpoint_upper_B2, endpoint_upper_B1]

theorem invariant_iterate {P : ℕ → Prop}
    (hP : ∀ n, P n ↔ P (T n)) (j n : ℕ) : P n ↔ P (T^[j] n) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (hP n).trans (ih (n := T n))

/-- Q-transport along the explicit family: for every shortcut-invariant
predicate `P`, `Q P (B1 u) ↔ Q P (B2 u)`. -/
theorem q_iff {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (T n)) (u : ℕ) :
    Q P (B1 u) ↔ Q P (B2 u) := by
  unfold Q
  have hlower : P (B1 u) ↔ P (B2 u) := by
    calc
      P (B1 u) ↔ P (T^[15] (B1 u)) := invariant_iterate hP 15 _
      _ ↔ P (T^[14] (B2 u)) := by rw [contact_lower]
      _ ↔ P (B2 u) := (invariant_iterate hP 14 _).symm
  have hupper : P (9 * B1 u - 1) ↔ P (9 * B2 u - 1) := by
    calc
      P (9 * B1 u - 1) ↔ P (T^[19] (9 * B1 u - 1)) :=
        invariant_iterate hP 19 _
      _ ↔ P (T^[18] (9 * B2 u - 1)) := by rw [contact_upper]
      _ ↔ P (9 * B2 u - 1) := (invariant_iterate hP 18 _).symm
  constructor
  · intro h
    exact hlower.symm.trans (h.trans hupper)
  · intro h
    exact hlower.trans (h.trans hupper.symm)

#print axioms contact_lower
#print axioms contact_upper
#print axioms q_iff

end Row314TransportFamily
