import Mathlib

/-!
# The shortcut parity word `EOEEEE` is exactly the class `x ≡ 42 (mod 64)`

Part lean-effbf84ee2a3. For the shortcut map `T` on ℤ:

* `word_iff` : the first six parities of `x, T x, …, T^5 x` are `E O E E E E`
  iff `x % 64 = 42`;
* `sixth_of_mod` : then `T^6 x = (3x + 2) / 64` (for `x = 64k + 42` the orbit is
  `32k+21, 48k+32, 24k+16, 12k+8, 6k+4, 3k+2`);
* buyer arms `B = 82 + 288h` and `9B - 1`: `B % 64 ∈ {18, 50}`, `(9B-1) % 64 ∈ {33, 1}`,
  so neither arm has the word `EOEEEE`; the arms already differ at the first parity.
-/

namespace EOEEEEParityWord

/-- Shortcut Collatz map on the integers. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_of_even {n : ℤ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_of_odd {n : ℤ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have : ¬ n % 2 = 0 := by omega
  simp [T, this]

/-- The first six shortcut parities are `E O E E E E`. -/
def WordEOEEEE (x : ℤ) : Prop :=
  x % 2 = 0 ∧ T x % 2 = 1 ∧ T (T x) % 2 = 0 ∧ T (T (T x)) % 2 = 0 ∧
    T (T (T (T x))) % 2 = 0 ∧ T (T (T (T (T x)))) % 2 = 0

/-- Explicit orbit on the class `64k + 42`. -/
theorem orbit (k : ℤ) :
    T (64 * k + 42) = 32 * k + 21 ∧ T (32 * k + 21) = 48 * k + 32 ∧
    T (48 * k + 32) = 24 * k + 16 ∧ T (24 * k + 16) = 12 * k + 8 ∧
    T (12 * k + 8) = 6 * k + 4 ∧ T (6 * k + 4) = 3 * k + 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [T_of_even (n := 64 * k + 42) (by omega)]; omega
  · rw [T_of_odd (n := 32 * k + 21) (by omega)]; omega
  · rw [T_of_even (n := 48 * k + 32) (by omega)]; omega
  · rw [T_of_even (n := 24 * k + 16) (by omega)]; omega
  · rw [T_of_even (n := 12 * k + 8) (by omega)]; omega
  · rw [T_of_even (n := 6 * k + 4) (by omega)]; omega

theorem word_iff (x : ℤ) : WordEOEEEE x ↔ x % 64 = 42 := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    rw [T_of_even h0] at h1 h2 h3 h4 h5
    rw [T_of_odd h1] at h2 h3 h4 h5
    rw [T_of_even h2] at h3 h4 h5
    rw [T_of_even h3] at h4 h5
    rw [T_of_even h4] at h5
    omega
  · intro hx
    obtain ⟨k, rfl⟩ : ∃ k, x = 64 * k + 42 := ⟨x / 64, by omega⟩
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := orbit k
    unfold WordEOEEEE
    rw [e1, e2, e3, e4, e5]
    omega

/-- Sixth iterate on the class. -/
theorem sixth (k : ℤ) : T^[6] (64 * k + 42) = 3 * k + 2 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := orbit k
  show T (T (T (T (T (T (64 * k + 42)))))) = 3 * k + 2
  rw [e1, e2, e3, e4, e5, e6]

theorem sixth_of_mod {x : ℤ} (hx : x % 64 = 42) : T^[6] x = (3 * x + 2) / 64 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 64 * k + 42 := ⟨x / 64, by omega⟩
  rw [sixth]; omega

/-- `T^6 x = (3x+2)/64` whenever the word is `EOEEEE`. -/
theorem sixth_of_word {x : ℤ} (hw : WordEOEEEE x) : T^[6] x = (3 * x + 2) / 64 :=
  sixth_of_mod ((word_iff x).1 hw)

/-- Residues of the buyer arms modulo 64. -/
theorem arms_mod (h : ℤ) :
    ((82 + 288 * h) % 64 = 18 ∨ (82 + 288 * h) % 64 = 50) ∧
    ((9 * (82 + 288 * h) - 1) % 64 = 33 ∨ (9 * (82 + 288 * h) - 1) % 64 = 1) := by
  omega

/-- Neither buyer arm has the word `EOEEEE`. -/
theorem arms_not_word (h : ℤ) :
    ¬ WordEOEEEE (82 + 288 * h) ∧ ¬ WordEOEEEE (9 * (82 + 288 * h) - 1) := by
  rw [word_iff, word_iff]
  omega

/-- The buyer arms differ at the first parity: `B` even, `9B - 1` odd. -/
theorem arms_first_parity (h : ℤ) :
    (82 + 288 * h) % 2 = 0 ∧ (9 * (82 + 288 * h) - 1) % 2 = 1 := by
  omega

end EOEEEEParityWord
