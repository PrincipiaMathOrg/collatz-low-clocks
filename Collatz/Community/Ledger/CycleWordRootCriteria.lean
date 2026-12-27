import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Cycle-word numerator/denominator/root-1 criteria
   (lean-e7fbe9ee2858).

   Formalization of the explicit small template delegated by tcejvan19
   (cycle route; integral long words toward `noNontrivialCycle`).
   This is verification/formalization of a stated arithmetic core, not
   a new mechanism, and it discharges no callback.

   A word `w = [a₀, …, a_{k-1}]` (gaps `aᵢ ≥ 1` in the application)
   has numerator
     `N = ∑_{t<k} 3^(k-1-t) · 2^(a₀+…+a_{t-1})`,
   total clock `s = ∑ aᵢ`, denominator `D = 2^s - 3^k`, and formal
   cycle root `N / D`.  The recursive definition below is that sum:
   peeling the first letter gives `N(a::w) = 3^(len w) + 2^a · N(w)`.

   Proved: `N > 0` for nonempty words; the root is an integer iff
   `D ∣ N` (in `ℤ`, and in `ℕ` when `D > 0`, i.e. denominator 1 in
   lowest terms); the root equals `1` iff `N = D` (when `D > 0`);
   and among constant words of positive length the root is `1`
   exactly for the all-2 word (all-1 gives root `-1`, constant
   `a ≥ 3` gives `0 < root < 1`, all-0 gives a negative root).

   Explicit remaining links, not proved here: identification of
   `root` with the landed cycle-root definition at actual Collatz
   cycles, integrality of the root for long words (the
   `cycleRoot_eq_one_of_integral_long_word` bridge), and any
   composition toward `noNontrivialCycle`/`noDivergentOrbit`. -/

namespace CycleWordRootCriteria

/-- Numerator of a cycle word: `N(a::w) = 3^(len w) + 2^a · N(w)`,
    i.e. `∑_{t<k} 3^(k-1-t) · 2^(prefix sum before t)`. -/
def wordN : List ℕ → ℕ
  | [] => 0
  | a :: w => 3 ^ w.length + 2 ^ a * wordN w

/-- Integer denominator `2^s - 3^k`. -/
def denInt (w : List ℕ) : ℤ := 2 ^ w.sum - 3 ^ w.length

/-- Natural denominator `2^s - 3^k` (meaningful when positive). -/
def denNat (w : List ℕ) : ℕ := 2 ^ w.sum - 3 ^ w.length

/-- Formal cycle root `N / D`. -/
def root (w : List ℕ) : ℚ := (wordN w : ℚ) / (denInt w : ℚ)

theorem wordN_pos {w : List ℕ} (hw : w ≠ []) : 0 < wordN w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w => simp [wordN]

theorem denNat_cast {w : List ℕ} (h : 3 ^ w.length ≤ 2 ^ w.sum) :
    (denNat w : ℤ) = denInt w := by
  simp [denNat, denInt, Int.ofNat_sub h]

/-- Denominator-1 criterion over `ℤ`: the root is an integer iff
    `D ∣ N`. -/
theorem root_eq_int_iff {w : List ℕ} (hD : denInt w ≠ 0) :
    (∃ m : ℤ, root w = m) ↔ denInt w ∣ (wordN w : ℤ) := by
  have hDq : (denInt w : ℚ) ≠ 0 := by exact_mod_cast hD
  constructor
  · rintro ⟨m, hm⟩
    have h : (wordN w : ℚ) = m * denInt w := by
      have := (div_eq_iff hDq).mp hm
      simpa [root] using this
    have h' : (wordN w : ℤ) = m * denInt w := by exact_mod_cast h
    exact ⟨m, by rw [h']; ring⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [root, div_eq_iff hDq]
    have h' : (wordN w : ℚ) = denInt w * m := by exact_mod_cast hm
    rw [h']; ring

/-- Denominator-1 criterion over `ℕ` when `D > 0`: the root is a
    natural number iff `Dnat ∣ N`. -/
theorem root_eq_nat_iff {w : List ℕ} (h : 3 ^ w.length < 2 ^ w.sum) :
    (∃ m : ℕ, root w = m) ↔ denNat w ∣ wordN w := by
  have hD : denInt w ≠ 0 := by
    simp only [denInt, ne_eq, sub_eq_zero]
    exact_mod_cast (ne_of_lt h).symm
  constructor
  · rintro ⟨m, hm⟩
    have hdvd := (root_eq_int_iff hD).mp ⟨m, by exact_mod_cast hm⟩
    rw [← denNat_cast h.le] at hdvd
    exact Int.ofNat_dvd.mp hdvd
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hDq : (denInt w : ℚ) ≠ 0 := by exact_mod_cast hD
    rw [root, div_eq_iff hDq]
    have h' : (wordN w : ℚ) = denNat w * m := by exact_mod_cast hm
    rw [h', ← denNat_cast h.le]
    push_cast
    ring

/-- Root-1 criterion when `D > 0`: `root = 1 ↔ N = Dnat`. -/
theorem root_eq_one_iff {w : List ℕ} (h : 3 ^ w.length < 2 ^ w.sum) :
    root w = 1 ↔ wordN w = denNat w := by
  have hD : denInt w ≠ 0 := by
    simp only [denInt, ne_eq, sub_eq_zero]
    exact_mod_cast (ne_of_lt h).symm
  have hDq : (denInt w : ℚ) ≠ 0 := by exact_mod_cast hD
  rw [root, div_eq_one_iff_eq hDq]
  constructor
  · intro h'
    have h'' : (wordN w : ℤ) = denInt w := by exact_mod_cast h'
    rw [← denNat_cast h.le] at h''
    exact_mod_cast h''
  · intro h'
    have h'' : (wordN w : ℤ) = denInt w := by
      rw [← denNat_cast h.le]; exact_mod_cast h'
    exact_mod_cast h''

theorem wordN_replicate_two (k : ℕ) :
    wordN (List.replicate k 2) + 3 ^ k = 4 ^ k := by
  induction k with
  | zero => simp [wordN]
  | succ k ih =>
    have hlen : (List.replicate k 2).length = k := List.length_replicate
    simp only [List.replicate_succ, wordN, hlen]
    have h4 : (4 : ℕ) ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
    have h3 : (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    omega

theorem wordN_replicate_one (k : ℕ) :
    wordN (List.replicate k 1) + 2 ^ k = 3 ^ k := by
  induction k with
  | zero => simp [wordN]
  | succ k ih =>
    have hlen : (List.replicate k 1).length = k := List.length_replicate
    simp only [List.replicate_succ, wordN, hlen]
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have h3 : (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    omega

theorem wordN_replicate_ge_three {a : ℕ} (ha : 3 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    wordN (List.replicate k a) + 3 ^ k < 2 ^ (a * k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [List.replicate_one, wordN, List.length_nil, pow_zero,
]
    have h8 : (8 : ℕ) ≤ 2 ^ a := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    simp only [mul_one]
    omega
  | succ k hk ih =>
    have hlen : (List.replicate k a).length = k := List.length_replicate
    have hstep : wordN (List.replicate (k + 1) a)
        = 3 ^ k + 2 ^ a * wordN (List.replicate k a) := by
      simp [List.replicate_succ, wordN, hlen]
    have hmul : 2 ^ a * (wordN (List.replicate k a) + 3 ^ k)
        < 2 ^ a * 2 ^ (a * k) :=
      (Nat.mul_lt_mul_left (pow_pos (by norm_num : (0:ℕ) < 2) a)).mpr ih
    rw [mul_add] at hmul
    have hexp : 2 ^ a * 2 ^ (a * k) = 2 ^ (a * (k + 1)) := by
      rw [← pow_add]; congr 1; ring
    have h8 : (8 : ℕ) ≤ 2 ^ a := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have h4 : 4 * 3 ^ k ≤ 2 ^ a * 3 ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    omega

/-- The all-2 word has root `1`. -/
theorem root_replicate_two {k : ℕ} (hk : 1 ≤ k) :
    root (List.replicate k 2) = 1 := by
  have hsum : (List.replicate k 2).sum = 2 * k := by
    rw [List.sum_replicate]; ring
  have hlen : (List.replicate k 2).length = k := List.length_replicate
  have hlt : 3 ^ (List.replicate k 2).length
      < 2 ^ (List.replicate k 2).sum := by
    rw [hlen, hsum, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  rw [root_eq_one_iff hlt]
  have hN := wordN_replicate_two k
  simp only [denNat, hlen, hsum, pow_mul]
  norm_num
  omega

/-- Among constant words of positive length, root `1` holds exactly
    for the all-2 word. -/
theorem root_replicate_eq_one_iff {a k : ℕ} (hk : 1 ≤ k) :
    root (List.replicate k a) = 1 ↔ a = 2 := by
  have hsum : (List.replicate k a).sum = a * k := by
    simp [List.sum_replicate, mul_comm]
  have hlen : (List.replicate k a).length = k := List.length_replicate
  have hne : List.replicate k a ≠ [] := by
    cases k with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  constructor
  · intro hroot
    by_cases ha0 : a = 0
    · subst ha0
      have hD : denInt (List.replicate k 0) < 0 := by
        simp [denInt, hsum, hlen]
        have h1 : (1 : ℤ) < 3 ^ k := by
          exact_mod_cast Nat.one_lt_pow (by omega) (by norm_num)
        omega
      have hN : 0 < wordN (List.replicate k 0) := wordN_pos hne
      have hDne : denInt (List.replicate k 0) ≠ 0 := ne_of_lt hD
      have hDq : (denInt (List.replicate k 0) : ℚ) ≠ 0 := by
        exact_mod_cast hDne
      rw [root, div_eq_one_iff_eq hDq] at hroot
      have h' : (wordN (List.replicate k 0) : ℤ)
          = denInt (List.replicate k 0) := by exact_mod_cast hroot
      omega
    by_cases ha1 : a = 1
    · subst ha1
      have hN := wordN_replicate_one k
      have hD : denInt (List.replicate k 1)
          = -(wordN (List.replicate k 1) : ℤ) := by
        simp only [denInt, hsum, hlen, one_mul]
        have h' : (wordN (List.replicate k 1) : ℤ) + 2 ^ k = 3 ^ k := by
          exact_mod_cast hN
        omega
      have hNpos : (wordN (List.replicate k 1) : ℚ) ≠ 0 := by
        exact_mod_cast ne_of_gt (wordN_pos hne)
      have hneg : root (List.replicate k 1) = -1 := by
        rw [root, hD, Int.cast_neg, Int.cast_natCast]
        exact div_neg_self hNpos
      rw [hneg] at hroot; norm_num at hroot
    by_cases ha2 : a = 2
    · exact ha2
    · have ha3 : 3 ≤ a := by omega
      have hlt : 3 ^ (List.replicate k a).length
          < 2 ^ (List.replicate k a).sum := by
        rw [hlen, hsum, pow_mul]
        calc (3 : ℕ) ^ k < 8 ^ k :=
              Nat.pow_lt_pow_left (by norm_num) (by omega)
        _ ≤ (2 ^ a) ^ k :=
              Nat.pow_le_pow_left (by
                calc (8 : ℕ) = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3) k
      rw [root_eq_one_iff hlt] at hroot
      have hbound := wordN_replicate_ge_three ha3 hk
      simp only [denNat, hlen, hsum] at hroot
      omega
  · intro ha
    rw [ha]
    exact root_replicate_two hk

end CycleWordRootCriteria
