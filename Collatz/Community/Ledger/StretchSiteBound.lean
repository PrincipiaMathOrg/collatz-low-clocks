import Mathlib
import Collatz.Community.Ledger.RepeatedStretchSites

/-!
# Site bounds inside a repeated stretch of an actual shortcut orbit

Opus 5.5 via Claude Code, for the Cycle arithmetic route (task lean-3f32567674fc).

Let `x` enter `m` consecutive copies of a template of length `B` with `r` odd letters and
carry `C` (`2^B·x_{i+1} = 3^r·x_i + C`, `x_i = T^(B i) x`), with nonzero defect
`(2^B − 3^r) x − C ≠ 0` (least period). Every site `z = T^n x`, `n ≤ m B`, satisfies
* expanding (`2^B < 3^r`): `(2^B)^m · 4^r ≤ 4^B · 3^r · (z + 1)`,
  i.e. `log₂(z+1) ≥ (m−2)B + (2−γ)r` (`expanding_stretch_sites`);
* contracting (`3^r < 2^B`, `2^B 3^r ≤ 2^r (3^r)^m`): `2^r (3^r)^m < 2^B 3^r (z + 1)`,
  i.e. `log₂(z+1) > (m−1)γr − B + r` (`contracting_stretch_sites`).
Interior sites are controlled from the copy entrances by `prefix_loss` / `suffix_gain`; only
the entrances need to be monotone. Checked by hand and tested in critique n-9afe9c27e8.
-/

namespace CollatzConjecture.RepeatedStretchSites

open Function CollatzConjecture.SignedPrefixGate

theorem oddCount_add : ∀ (j k z : ℕ),
    oddCount (j + k) z = oddCount j z + oddCount k (shortcutStep^[j] z)
  | 0, k, z => by simp [oddCount]
  | j + 1, k, z => by
    rw [show j + 1 + k = (j + k) + 1 by omega, oddCount, oddCount, oddCount_add j k,
      iterate_succ_apply]
    omega

/-- Even letters in a prefix never exceed those in the whole word. -/
theorem prefix_evens_le (j B z : ℕ) (hj : j ≤ B) :
    j - oddCount j z ≤ B - oddCount B z := by
  have h := oddCount_add j (B - j) z
  rw [show j + (B - j) = B by omega] at h
  have := oddCount_le (B - j) (shortcutStep^[j] z)
  have := oddCount_le j z
  omega

theorem carry_bound (x B r C : ℕ) (hr : oddCount B x = r)
    (hrel : 2 ^ B * shortcutStep^[B] x = 3 ^ r * x + C) :
    2 ^ r * C < 2 ^ B * 3 ^ r := by
  obtain ⟨C', hC', -, hhi⟩ := prefix_signed_bound 1 B x le_rfl
  rw [hr] at hC' hhi
  have e : C' = C + 2 ^ B := by
    have : 2 ^ B * (shortcutStep^[B] x + 1) = 2 ^ B * shortcutStep^[B] x + 2 ^ B := by ring
    omega
  subst e
  have : 0 < 2 ^ r * 2 ^ B := by positivity
  nlinarith

/-- The common setting: `m` copies entered from `x`. -/
structure Stretch (x B r m C : ℕ) : Prop where
  hB : 1 ≤ B
  rel : ∀ i < m, 2 ^ B * shortcutStep^[B * (i + 1)] x = 3 ^ r * shortcutStep^[B * i] x + C
  odd : ∀ i < m, oddCount B (shortcutStep^[B * i] x) = r

/-- Copy entrances, as integers. -/
def siteZ (x B i : ℕ) : ℤ := ((shortcutStep^[B * i] x : ℕ) : ℤ)

theorem Stretch.relZ {x B r m C : ℕ} (h : Stretch x B r m C) :
    ∀ i < m, (2 : ℤ) ^ B * ((shortcutStep^[B * (i + 1)] x : ℕ) : ℤ) =
      3 ^ r * ((shortcutStep^[B * i] x : ℕ) : ℤ) + C := by
  intro i hi
  exact_mod_cast h.rel i hi

theorem Stretch.carry {x B r m C : ℕ} (h : Stretch x B r m C) (hm : 1 ≤ m) :
    2 ^ r * C < 2 ^ B * 3 ^ r := by
  have h0 := h.rel 0 hm
  have hr := h.odd 0 hm
  simp only [Nat.mul_zero, iterate_zero, id_eq, Nat.zero_add, Nat.mul_one] at h0 hr
  exact carry_bound x B r C hr h0

theorem Stretch.r_le {x B r m C : ℕ} (h : Stretch x B r m C) (hm : 1 ≤ m) : r ≤ B := by
  have := h.odd 0 hm; simp only [Nat.mul_zero, iterate_zero, id_eq] at this
  rw [← this]; exact oddCount_le B x

/-- Split a site index of the stretch into copy and phase. -/
theorem site_split {B m n : ℕ} (hB : 1 ≤ B) (hn : n ≤ m * B) :
    (∃ i j, i < m ∧ j < B ∧ n = j + B * i) ∨ n = B * m := by
  rcases Nat.lt_or_ge n (m * B) with h | h
  · left
    refine ⟨n / B, n % B, ?_, Nat.mod_lt _ (by omega), ?_⟩
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h
    · have := Nat.mod_add_div n B; omega
  · right; rw [Nat.mul_comm]; omega

theorem expanding_stretch_sites {x B r m C : ℕ} (h : Stretch x B r m C) (hm : 1 ≤ m)
    (hexp : 2 ^ B < 3 ^ r)
    (hne : ((2 : ℤ) ^ B - 3 ^ r) * (x : ℤ) - C ≠ 0) :
    ∀ n ≤ m * B, (2 ^ B) ^ m * 2 ^ r * 2 ^ r ≤ 2 ^ B * 2 ^ B * 3 ^ r * (shortcutStep^[n] x + 1) := by
  have hX : ∀ i < m, (2 : ℤ) ^ B * siteZ x B (i + 1) = 3 ^ r * siteZ x B i + C := h.relZ
  have hX0 : siteZ x B 0 = x := by simp [siteZ]
  have hcarry := h.carry hm
  have hrB := h.r_le hm
  -- entrance bound, scaled by 2^r
  have hent : (2 : ℤ) ^ r * ((2 : ℤ) ^ B) ^ m ≤ (2 : ℤ) ^ B * 3 ^ r * (x + 1) := by
    have hd := (dvd_defect r B m C (siteZ x B) hX).1
    rw [hX0] at hd
    have hd' : (2 : ℤ) ^ r * ((2 : ℤ) ^ B) ^ m ∣
        ((2 : ℤ) ^ r * 2 ^ B - 2 ^ r * 3 ^ r) * (x : ℤ) - 2 ^ r * C := by
      have : ((2 : ℤ) ^ r * 2 ^ B - 2 ^ r * 3 ^ r) * (x : ℤ) - 2 ^ r * C =
          2 ^ r * (((2 : ℤ) ^ B - 3 ^ r) * x - C) := by ring
      rw [this]; exact mul_dvd_mul_left _ hd
    have hexpZ : (2 : ℤ) ^ B < 3 ^ r := by exact_mod_cast hexp
    have hcZ : (2 : ℤ) ^ r * C ≤ 2 ^ B * 3 ^ r := by exact_mod_cast hcarry.le
    have h2r : (2 : ℤ) ^ r ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hrB
    have hPL : (2 : ℤ) ^ r * 3 ^ r - 2 ^ r * 2 ^ B ≤ 2 ^ B * 3 ^ r := by
      have : (0 : ℤ) ≤ 2 ^ r * 2 ^ B := by positivity
      nlinarith [pow_pos (show (0 : ℤ) < 3 by norm_num) r]
    refine expanding_entrance _ _ _ _ _ _ (by nlinarith [pow_pos (show (0 : ℤ) < 2 by norm_num) r])
      (by positivity) (by positivity) hcZ hPL hd' (by positivity) ?_
    have : ((2 : ℤ) ^ r * 2 ^ B - 2 ^ r * 3 ^ r) * (x : ℤ) - 2 ^ r * C =
        2 ^ r * (((2 : ℤ) ^ B - 3 ^ r) * x - C) := by ring
    rw [this]; exact mul_ne_zero (by positivity) hne
  -- entrances increase
  have hmono : ∀ i ≤ m, (x : ℤ) ≤ siteZ x B i := by
    intro i hi
    induction i with
    | zero => exact le_of_eq hX0.symm
    | succ i ih =>
      have h1 := hX i (by omega)
      have h2 := ih (by omega)
      have hXi : 0 ≤ siteZ x B i := by unfold siteZ; positivity
      have hexpZ : (2 : ℤ) ^ B < 3 ^ r := by exact_mod_cast hexp
      have hC : (0 : ℤ) ≤ C := by positivity
      have : (2 : ℤ) ^ B * siteZ x B i ≤ 2 ^ B * siteZ x B (i + 1) := by nlinarith
      have hpos : (0 : ℤ) < 2 ^ B := by positivity
      have := le_of_mul_le_mul_left this hpos
      linarith
  intro n hn
  have key : ∀ z : ℕ, ∀ i ≤ m, ((shortcutStep^[B * i] x : ℕ) + 1) ≤ 2 ^ (B - r) * (z + 1) →
      (2 ^ B) ^ m * 2 ^ r * 2 ^ r ≤ 2 ^ B * 2 ^ B * 3 ^ r * (z + 1) := by
    intro z i hi hz
    have hXi := hmono i hi
    have hzZ : (siteZ x B i + 1 : ℤ) ≤ 2 ^ (B - r) * ((z : ℤ) + 1) := by
      unfold siteZ; exact_mod_cast hz
    have e2 : (2 : ℤ) ^ r * 2 ^ (B - r) = 2 ^ B := by rw [← pow_add]; congr 1; omega
    have hmain : (2 : ℤ) ^ r * ((2 : ℤ) ^ B) ^ m * 2 ^ r ≤
        2 ^ B * 3 ^ r * (2 ^ r * 2 ^ (B - r)) * ((z : ℤ) + 1) := by
      have a1 : (2 : ℤ) ^ B * 3 ^ r * ((x : ℤ) + 1) ≤ 2 ^ B * 3 ^ r * (siteZ x B i + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a2 : (2 : ℤ) ^ B * 3 ^ r * (siteZ x B i + 1) ≤
          2 ^ B * 3 ^ r * (2 ^ (B - r) * ((z : ℤ) + 1)) :=
        mul_le_mul_of_nonneg_left hzZ (by positivity)
      have a3 := le_trans hent (le_trans a1 a2)
      have a4 := mul_le_mul_of_nonneg_right a3 (show (0 : ℤ) ≤ 2 ^ r by positivity)
      calc (2 : ℤ) ^ r * ((2 : ℤ) ^ B) ^ m * 2 ^ r ≤
            2 ^ B * 3 ^ r * (2 ^ (B - r) * ((z : ℤ) + 1)) * 2 ^ r := a4
        _ = 2 ^ B * 3 ^ r * (2 ^ r * 2 ^ (B - r)) * ((z : ℤ) + 1) := by ring
    rw [e2] at hmain
    have : ((2 ^ B) ^ m * 2 ^ r * 2 ^ r : ℤ) ≤ 2 ^ B * 2 ^ B * 3 ^ r * ((z : ℤ) + 1) := by
      linarith [hmain]
    exact_mod_cast this
  rcases site_split h.hB hn with ⟨i, j, hi, hj, rfl⟩ | rfl
  · apply key _ i hi.le
    rw [iterate_add_apply]
    have hpl := prefix_loss j (shortcutStep^[B * i] x)
    have hev := prefix_evens_le j B (shortcutStep^[B * i] x) hj.le
    rw [h.odd i hi] at hev
    calc shortcutStep^[B * i] x + 1
        ≤ 2 ^ (j - oddCount j (shortcutStep^[B * i] x)) *
            (shortcutStep^[j] (shortcutStep^[B * i] x) + 1) := hpl
      _ ≤ 2 ^ (B - r) * (shortcutStep^[j] (shortcutStep^[B * i] x) + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hev)
  · apply key _ m le_rfl
    have : 1 ≤ 2 ^ (B - r) := Nat.one_le_two_pow
    nlinarith

end CollatzConjecture.RepeatedStretchSites
