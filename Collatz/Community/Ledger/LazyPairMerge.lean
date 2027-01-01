import Collatz.Ledger.MixedResiduesMore
import Collatz.Reduction
import Collatz.Ledger.BasinDensityBridge

/-! # Lemma A (deterministic form) for the `(j,d)` pair chain, and merges keep the fate

notes/swarm/t4-powers.md L4.1 (Lemma A), lemma-j.md §1, transform.md C1.
In `y = x+1` coordinates the shortcut map is `Ty y = 3y/2` (`y` even), `(y+1)/2` (`y` odd), and
a pair `y' = 3^j y + d` is the chain state `(j,d)`. The chain makes no `j`-move at a date exactly
when the two orbits have the same parity there (`Δj = b - b'`).

* `sameParity_iff` (Terras in `y`-coordinates): same parities at the first `m` dates
  `↔ y ≡ y' (mod 2^m)`;
* **Lemma A**, `lazy_iff`: for `y' = 3^j y + d`, no move for `m` steps `↔ 2^m ∣ (3^j-1)·y + d`;
  `lazy_class`: if `3^j - 1 = 2^v·w` with `w` odd, two such `y` agree mod `2^(m-v)`
  (so at most `2^v` classes mod `2^m`); `lazy_j0`: at `j = 0`, no move for `m` steps `↔ 2^m ∣ d`;
* `Ty_iter_shift`: `Ty^[n] (x+1) = T^[n] x + 1` (shortcut map);
* **merge ⇒ same fate**: `reachesOne_iff_of_merge` (official map, any two meeting times),
  `shortcut_merge_fate`, `Ty_merge_fate` (equal-time merge in `y`-coordinates). -/

namespace CollatzConjecture.LazyPairMerge

/-- The shortcut map in `y = x+1` coordinates. -/
def Ty (y : ℤ) : ℤ := if y % 2 = 0 then 3 * y / 2 else (y + 1) / 2

theorem Ty_even (z : ℤ) : Ty (2 * z) = 3 * z := by
  unfold Ty; rw [if_pos (by omega)]; omega

theorem Ty_odd (z : ℤ) : Ty (2 * z + 1) = z + 1 := by
  unfold Ty; rw [if_neg (by omega)]; omega

theorem coprime_two_pow_odd (k : ℕ) {w : ℤ} (hw : w % 2 = 1) : IsCoprime ((2 : ℤ) ^ k) w := by
  apply IsCoprime.pow_left
  obtain ⟨k, hk⟩ : ∃ k, w = 2 * k + 1 := ⟨w / 2, by omega⟩
  exact ⟨-k, 1, by rw [hk]; ring⟩

theorem Ty_congr (y y' : ℤ) (m : ℕ) (hp : y % 2 = y' % 2) :
    (2 : ℤ) ^ m ∣ Ty y - Ty y' ↔ (2 : ℤ) ^ (m + 1) ∣ y - y' := by
  rcases Int.emod_two_eq_zero_or_one y with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, y = 2 * a := ⟨y / 2, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a', y' = 2 * a' := ⟨y' / 2, by omega⟩
    rw [Ty_even, Ty_even, show 3 * a - 3 * a' = 3 * (a - a') by ring,
      show 2 * a - 2 * a' = 2 * (a - a') by ring, pow_succ, mul_comm _ (2 : ℤ),
      mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)]
    constructor
    · intro hd
      exact (coprime_two_pow_odd m (show (3 : ℤ) % 2 = 1 by norm_num)).dvd_of_dvd_mul_left hd
    · intro hd
      exact Dvd.dvd.mul_left hd 3
  · obtain ⟨a, rfl⟩ : ∃ a, y = 2 * a + 1 := ⟨y / 2, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a', y' = 2 * a' + 1 := ⟨y' / 2, by omega⟩
    rw [Ty_odd, Ty_odd, show a + 1 - (a' + 1) = a - a' by ring,
      show 2 * a + 1 - (2 * a' + 1) = 2 * (a - a') by ring, pow_succ, mul_comm _ (2 : ℤ)]
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).symm

/-- **Terras in `y`-coordinates.** -/
theorem sameParity_iff (m : ℕ) : ∀ y y' : ℤ,
    (∀ i < m, Ty^[i] y % 2 = Ty^[i] y' % 2) ↔ (2 : ℤ) ^ m ∣ y - y' := by
  induction m with
  | zero => intro y y'; simp
  | succ m ih =>
    intro y y'
    constructor
    · intro h
      have h0 := h 0 (by omega)
      simp only [Function.iterate_zero, id] at h0
      rw [← Ty_congr y y' m h0, ← ih]
      intro i hi
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this
    · intro hd
      have h0 : y % 2 = y' % 2 := by
        have : (2 : ℤ) ∣ y - y' := (dvd_pow_self 2 (by omega)).trans hd
        omega
      have hT := (Ty_congr y y' m h0).mpr hd
      rw [← ih] at hT
      intro i hi
      rcases i with _ | i
      · simpa using h0
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact hT i (by omega)

/-- **Lemma A.** For `y' = 3^j y + d`: equal parities of the two orbits at the first `m` dates
(no `j`-move for `m` steps) `↔ 2^m ∣ (3^j - 1)·y + d`. -/
theorem lazy_iff (y : ℤ) (j : ℕ) (d : ℤ) (m : ℕ) :
    (∀ i < m, Ty^[i] y % 2 = Ty^[i] (3 ^ j * y + d) % 2) ↔
      (2 : ℤ) ^ m ∣ (3 ^ j - 1) * y + d := by
  rw [sameParity_iff, ← dvd_neg, show -(y - (3 ^ j * y + d)) = (3 ^ j - 1) * y + d by ring]

/-- At `j = 0` the chain stays lazy for `m` steps iff `2^m ∣ d`. -/
theorem lazy_j0 (y d : ℤ) (m : ℕ) :
    (∀ i < m, Ty^[i] y % 2 = Ty^[i] (y + d) % 2) ↔ (2 : ℤ) ^ m ∣ d := by
  have := lazy_iff y 0 d m
  simpa using this

/-- **Lemma A, residue class.** If `3^j - 1 = 2^v·w` with `w` odd, two starts that are lazy for
`m` steps agree mod `2^(m-v)`. -/
theorem lazy_class {y₁ y₂ : ℤ} {j : ℕ} {d : ℤ} {m v : ℕ} {w : ℤ}
    (hw : (3 : ℤ) ^ j - 1 = 2 ^ v * w) (hodd : w % 2 = 1)
    (h₁ : ∀ i < m, Ty^[i] y₁ % 2 = Ty^[i] (3 ^ j * y₁ + d) % 2)
    (h₂ : ∀ i < m, Ty^[i] y₂ % 2 = Ty^[i] (3 ^ j * y₂ + d) % 2) :
    (2 : ℤ) ^ (m - v) ∣ y₁ - y₂ := by
  rw [lazy_iff] at h₁ h₂
  have h : (2 : ℤ) ^ m ∣ 2 ^ v * (w * (y₁ - y₂)) := by
    have := dvd_sub h₁ h₂
    rwa [show (3 ^ j - 1) * y₁ + d - ((3 ^ j - 1) * y₂ + d) = 2 ^ v * (w * (y₁ - y₂)) by
      rw [hw]; ring] at this
  rcases le_or_gt m v with hmv | hmv
  · rw [Nat.sub_eq_zero_of_le hmv, pow_zero]; exact one_dvd _
  · have e : (2 : ℤ) ^ m = 2 ^ v * 2 ^ (m - v) := by rw [← pow_add]; congr 1; omega
    rw [e] at h
    have h' := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ v ≠ 0)).mp h
    exact (coprime_two_pow_odd (m - v) hodd).dvd_of_dvd_mul_left h'

/-! ## Merges keep the fate -/

theorem shortcutStep_def (x : ℕ) :
    shortcutStep x = if Even x then x / 2 else (3 * x + 1) / 2 := rfl

theorem Ty_shift (x : ℕ) : Ty ((x : ℤ) + 1) = ((shortcutStep x : ℕ) : ℤ) + 1 := by
  rw [shortcutStep_def]
  by_cases h : Even x
  · obtain ⟨r, rfl⟩ := h
    rw [if_pos ⟨r, rfl⟩, show ((r + r : ℕ) : ℤ) + 1 = 2 * (r : ℤ) + 1 by push_cast; ring, Ty_odd]
    push_cast; omega
  · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp h
    rw [if_neg h, show ((2 * r + 1 : ℕ) : ℤ) + 1 = 2 * ((r : ℤ) + 1) by push_cast; ring, Ty_even]
    have : (3 * (2 * r + 1) + 1) / 2 = 3 * r + 2 := by omega
    rw [this]; push_cast; ring

theorem Ty_iter_shift (x n : ℕ) : Ty^[n] ((x : ℤ) + 1) = ((shortcutStep^[n] x : ℕ) : ℤ) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Ty_shift, Function.iterate_succ_apply']

/-- **Merges keep the fate** (official map, any two meeting times). -/
theorem reachesOne_iff_of_merge {x x' s t : ℕ} (h : collatzStep^[s] x = collatzStep^[t] x') :
    ReachesOne x ↔ ReachesOne x' := by
  rw [← reachesOne_iff_iterate s x, ← reachesOne_iff_iterate t x', h]

/-- Shortcut version: `T^s x = T^t x'` forces the same fate. -/
theorem shortcut_merge_fate {x x' s t : ℕ} (h : shortcutStep^[s] x = shortcutStep^[t] x') :
    ReachesOne x ↔ ReachesOne x' := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate s x
  obtain ⟨i', hi'⟩ := exists_collatzIterate_eq_shortcutIterate t x'
  exact reachesOne_iff_of_merge (s := i) (t := i') (by rw [hi, hi', h])

/-- **Equal-time merge in `y`-coordinates forces the same fate.** -/
theorem Ty_merge_fate {x x' n : ℕ} (h : Ty^[n] ((x : ℤ) + 1) = Ty^[n] ((x' : ℤ) + 1)) :
    ReachesOne x ↔ ReachesOne x' := by
  rw [Ty_iter_shift, Ty_iter_shift] at h
  exact shortcut_merge_fate (s := n) (t := n) (by exact_mod_cast (by linarith : _ = _))

#print axioms lazy_iff
#print axioms lazy_class
#print axioms lazy_j0
#print axioms Ty_merge_fate
#print axioms reachesOne_iff_of_merge

end CollatzConjecture.LazyPairMerge
