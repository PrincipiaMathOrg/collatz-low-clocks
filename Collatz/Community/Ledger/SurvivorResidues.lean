import Collatz.Community.Ledger.TerrasDensityZero

/-!
# Which residues mod `2^m` can survive `m` shortcut steps: an exact, checkable criterion

`iter_exact`: for `i ≤ m`, `T^[i] (r + 2^m t) = T^[i] r + 2^(m-i) 3^(oc i r) t`, where `oc i r`
counts the odd steps among the first `i` steps of `r` (Terras's affine form, exact).

`Drops m r` (decidable) says that some `i ≤ m` has `2^(m-i) 3^(oc i r) ≤ 2^m` and
`T^[i] r + 2^(m-i) 3^(oc i r) < r + 2^m`. Then every `n ≡ r (mod 2^m)` with `n ≥ 2^m` drops
below itself within `m` steps (`drop_of_drops`). So a survivor `n ≥ 2^m` has `¬ Drops m (n % 2^m)`
(`not_drops_of_survives`), a finite check.

Instance `m = 8`: a start `n ≥ 256` that stays at or above itself for 8 steps is one of the 19
residues `27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255`
mod 256. This applies to the least element of a nontrivial cycle and to the least start of a
divergent orbit.
-/

namespace CollatzConjecture.SurvivorResidues

open Finset CollatzConjecture.ParityWordCount CollatzConjecture.IntegerDropDensity
  CollatzConjecture.TerrasStopping

theorem iter_exact (m t : ℕ) : ∀ i r, i ≤ m →
    T^[i] (r + 2 ^ m * t) = T^[i] r + 2 ^ (m - i) * (3 ^ oc i r * t) := by
  intro i
  induction i with
  | zero => intro r _; simp [oc]
  | succ i ih =>
    intro r hi
    have hc := ih r (by omega)
    have hpos : m - i = (m - (i + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc, hpos, pow_succ]
    simp only [oc]
    set a := T^[i] r
    set q := 2 ^ (m - (i + 1))
    unfold T
    by_cases ha : a % 2 = 0
    · have : ¬ (a % 2 = 1) := by omega
      rw [if_neg this, add_zero]
      rw [show q * 2 * (3 ^ oc i r * t) = 2 * (q * (3 ^ oc i r * t)) by ring]
      generalize q * (3 ^ oc i r * t) = z
      rw [if_pos (by omega), if_pos ha]; omega
    · have : a % 2 = 1 := by omega
      rw [if_pos this, pow_succ]
      rw [show q * 2 * (3 ^ oc i r * t) = 2 * (q * (3 ^ oc i r * t)) by ring,
        show q * (3 ^ oc i r * 3 * t) = 3 * (q * (3 ^ oc i r * t)) by ring]
      generalize q * (3 ^ oc i r * t) = z
      rw [if_neg (by omega), if_neg ha]; omega

/-- Some step `i ≤ m` of the residue class `r + 2^m t` (`t ≥ 1`) is provably below its start. -/
def Drops (m r : ℕ) : Prop :=
  ∃ i ∈ range (m + 1), 2 ^ (m - i) * 3 ^ oc i r ≤ 2 ^ m ∧
    T^[i] r + 2 ^ (m - i) * 3 ^ oc i r < r + 2 ^ m

instance (m r : ℕ) : Decidable (Drops m r) := by unfold Drops; infer_instance

theorem drop_of_drops {m r t : ℕ} (h : Drops m r) (ht : 1 ≤ t) :
    ∃ i ≤ m, T^[i] (r + 2 ^ m * t) < r + 2 ^ m * t := by
  obtain ⟨i, hi, hs, hlt⟩ := h
  have him : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  refine ⟨i, him, ?_⟩
  rw [iter_exact m t i r him]
  obtain ⟨u, rfl⟩ : ∃ u, t = 1 + u := ⟨t - 1, by omega⟩
  rw [← mul_assoc]
  generalize 2 ^ (m - i) * 3 ^ oc i r = s at hs hlt ⊢
  have h1 : s * u ≤ 2 ^ m * u := Nat.mul_le_mul_right u hs
  have e1 : s * (1 + u) = s + s * u := by ring
  have e2 : 2 ^ m * (1 + u) = 2 ^ m + 2 ^ m * u := by ring
  rw [e1, e2]
  omega

theorem not_drops_of_survives {m n : ℕ} (hn : 2 ^ m ≤ n) (hs : Survives m n) :
    ¬ Drops m (n % 2 ^ m) := by
  intro hd
  have ht : 1 ≤ n / 2 ^ m := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hn)
  obtain ⟨i, hi, hlt⟩ := drop_of_drops hd ht
  rw [Nat.mod_add_div n (2 ^ m)] at hlt
  exact absurd (hs i hi) (not_le.mpr hlt)

theorem survivors_256 :
    (range 256).filter (fun r => ¬ Drops 8 r) =
      {27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255} := by
  decide +kernel

/-- A start `n ≥ 256` that stays at or above itself for 8 shortcut steps lies in one of 19
residue classes mod 256. -/
theorem survives_eight {n : ℕ} (hn : 256 ≤ n) (hs : Survives 8 n) :
    n % 256 ∈ ({27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239,
      251, 255} : Finset ℕ) := by
  rw [← survivors_256, mem_filter]
  exact ⟨mem_range.2 (Nat.mod_lt _ (by norm_num)), not_drops_of_survives (m := 8) hn hs⟩

/-- Only 226 of the 4096 residues mod `2^12` can hold a start `n ≥ 2^12` surviving 12 steps. -/
theorem card_survivors_4096 : ((range 4096).filter (fun r => ¬ Drops 12 r)).card = 226 := by
  decide +kernel

/-- The least element `m ≥ 256` of a shortcut cycle (or least start of an orbit never going
below it) lies in one of the 19 surviving residue classes mod 256. -/
theorem least_mod_256 {m : ℕ} (hm : 256 ≤ m) (hmin : ∀ j, m ≤ T^[j] m) :
    m % 256 ∈ ({27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239,
      251, 255} : Finset ℕ) :=
  survives_eight hm (fun j _ => hmin j)

end CollatzConjecture.SurvivorResidues
