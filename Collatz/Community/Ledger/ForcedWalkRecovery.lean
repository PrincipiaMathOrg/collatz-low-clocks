import Mathlib

/-!
# Forced-walk recovery of the exponents (n-31ae88007f setup)

For a word `e : ℕ → ℕ` with `e_{j+1} ≥ e_j + 1`, put
`S = ∑_{i<k} 3^{k-1-i} 2^{e_i} mod 2^k`, `Pres_i = ∑_{j<i} 3^{k-1-j} 2^{e_j}` and
`d_i = (S - Pres_i) mod 2^k` (in `ℤ`).
* `d_eq`: `d_i = (∑_{i≤j<k} 3^{k-1-j} 2^{e_j}) mod 2^k` (the tail, as a natural number).
* `recover`, `recover_dvd`: for `i < k` with `d_i ≠ 0`, `d_i = 2^{e_i} · r` with `r` odd,
  i.e. `2^{e_i} ∣ d_i` and `2^{e_i+1} ∤ d_i`, so `e_i = v₂(d_i)`.
The bound `e_i ≤ log₂ 3^i` is not needed for recovery. The defmin characterization
(item (ii)) is not formalized here.
-/

namespace ForcedWalkRecovery

open Finset

variable (e : ℕ → ℕ)

/-- Tail `∑_{i≤j<k} 3^{k-1-j} 2^{e_j}`. -/
def R (k i : ℕ) : ℕ := ∑ j ∈ Ico i k, 3 ^ (k - 1 - j) * 2 ^ e j

/-- Prefix `Pres_i = ∑_{j<i} 3^{k-1-j} 2^{e_j}`. -/
def Pres (k i : ℕ) : ℕ := ∑ j ∈ range i, 3 ^ (k - 1 - j) * 2 ^ e j

/-- `S(e) = ∑_{i<k} 3^{k-1-i} 2^{e_i} mod 2^k`. -/
def S (k : ℕ) : ℕ := (∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ e j) % 2 ^ k

/-- `d_i = (S - Pres_i) mod 2^k`. -/
def d (k i : ℕ) : ℤ := ((S e k : ℤ) - (Pres e k i : ℤ)) % 2 ^ k

theorem d_eq (k i : ℕ) (hi : i ≤ k) : d e k i = ((R e k i % 2 ^ k : ℕ) : ℤ) := by
  have hsplit : Pres e k i + R e k i = ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ e j :=
    Finset.sum_range_add_sum_Ico _ hi
  unfold d S
  rw [Int.natCast_mod, Int.natCast_mod, ← hsplit]
  push_cast
  rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]
  congr 1
  ring

theorem e_lt (hinc : ∀ j, e j + 1 ≤ e (j + 1)) (a b : ℕ) (h : a < b) : e a + 1 ≤ e b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have := ih h'; have := hinc b; omega
    · subst h'; exact hinc a

theorem tail_dvd (hinc : ∀ j, e j + 1 ≤ e (j + 1)) (k i : ℕ) :
    2 ^ (e i + 1) ∣ R e k (i + 1) := by
  apply Finset.dvd_sum
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).1
  exact Dvd.dvd.mul_left (pow_dvd_pow 2 (e_lt e hinc i j (by omega))) _

theorem recover (hinc : ∀ j, e j + 1 ≤ e (j + 1)) (k i : ℕ) (hi : i < k)
    (hd : d e k i ≠ 0) :
    ∃ r, r % 2 = 1 ∧ R e k i % 2 ^ k = 2 ^ e i * r := by
  rw [d_eq e k i hi.le] at hd
  have hd' : R e k i % 2 ^ k ≠ 0 := by exact_mod_cast hd
  obtain ⟨c, hc⟩ := tail_dvd e hinc k i
  have hsplit : R e k i = 3 ^ (k - 1 - i) * 2 ^ e i + R e k (i + 1) := by
    unfold R
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  set m := 3 ^ (k - 1 - i) + 2 * c with hm
  have hR : R e k i = 2 ^ e i * m := by
    rw [hsplit, hc, hm, pow_succ]; ring
  have hmodd : m % 2 = 1 := by
    have h3 : (3 ^ (k - 1 - i)) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    omega
  -- e i < k, else 2^k divides R
  have hek : e i < k := by
    by_contra hge
    push_neg at hge
    apply hd'
    rw [hR]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (pow_dvd_pow 2 hge) _)
  have hpow : 2 ^ k = 2 ^ e i * 2 ^ (k - e i) := by
    rw [← pow_add]; congr 1; omega
  have hmod : R e k i % 2 ^ k = 2 ^ e i * (m % 2 ^ (k - e i)) := by
    rw [hR, hpow, Nat.mul_mod_mul_left]
  have hr : (m % 2 ^ (k - e i)) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (k - e i) := dvd_pow_self 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ h2]
    exact hmodd
  exact ⟨_, hr, hmod⟩

/-- The 2-adic valuation form: `2^{e_i} ∣ d_i` and `2^{e_i+1} ∤ d_i`. -/
theorem recover_dvd (hinc : ∀ j, e j + 1 ≤ e (j + 1)) (k i : ℕ) (hi : i < k)
    (hd : d e k i ≠ 0) :
    2 ^ e i ∣ R e k i % 2 ^ k ∧ ¬ 2 ^ (e i + 1) ∣ R e k i % 2 ^ k := by
  obtain ⟨r, hr, h⟩ := recover e hinc k i hi hd
  rw [h]
  refine ⟨dvd_mul_right _ _, fun h2 => ?_⟩
  rw [pow_succ] at h2
  have h3 := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ e i)).mp h2
  omega

end ForcedWalkRecovery
