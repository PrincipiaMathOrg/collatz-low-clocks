import Mathlib

/- Addr density / Fits v2-tower classification: abstract core.
Staged slice of lean-361951c48a2e. The concrete Link/address equation,
the Addr set in the StepOnS residual and its phase are NOT established
here. This file proves the v2-tower classification layer: for
`Fits n := 2^100 ∣ n` (i.e. `v2 n ≥ 100` for `n ≠ 0`), the Fits classes
mod `2^100` are exactly the zero class, their count in any complete
residue system / initial interval has density at most `2^-100` up to
the endpoint term, and adding a phase coprime-to-2 shift destroys
Fits. Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.AddrFitsCore

/-- Fits at height 100: divisible by `2^100`. -/
def Fits (n : ℕ) : Prop := 2 ^ 100 ∣ n

instance : DecidablePred Fits :=
  fun n => inferInstanceAs (Decidable (2 ^ 100 ∣ n))

theorem fits_iff_modEq_zero (n : ℕ) :
    Fits n ↔ n ≡ 0 [MOD 2 ^ 100] := by
  rw [Fits, Nat.modEq_zero_iff_dvd]

/-- Tower monotonicity: Fits at a higher height implies Fits at 100. -/
theorem fits_of_higher {h n : ℕ} (hh : 100 ≤ h) (hdiv : 2 ^ h ∣ n) :
    Fits n :=
  dvd_trans (pow_dvd_pow 2 hh) hdiv

/-- Exactly one residue class mod `2^100` is Fits. -/
theorem fits_residue_unique {a : ℕ} (ha : a < 2 ^ 100) (h : Fits a) :
    a = 0 := by
  rcases h with ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk, hk0]
  · have : 2 ^ 100 ≤ a := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ hkpos
    omega

/-- Density bound: Fits numbers below `N` number at most
`N / 2^100 + 1`. -/
theorem fits_count_le (N : ℕ) :
    (Finset.filter Fits (Finset.range N)).card ≤ N / 2 ^ 100 + 1 := by
  have hsub : Finset.filter Fits (Finset.range N) ⊆
      (Finset.range (N / 2 ^ 100 + 1)).image (fun k => 2 ^ 100 * k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rcases hn.2 with ⟨k, hk⟩
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨k, ?_, hk.symm⟩
    have hpos : 0 < 2 ^ 100 := by positivity
    have hkN : k ≤ N / 2 ^ 100 := by
      rw [Nat.le_div_iff_mul_le hpos]
      rw [hk] at hn
      have := hn.1
      omega
    omega
  calc (Finset.filter Fits (Finset.range N)).card
      ≤ ((Finset.range (N / 2 ^ 100 + 1)).image
          (fun k => 2 ^ 100 * k)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (N / 2 ^ 100 + 1)).card := Finset.card_image_le
    _ = N / 2 ^ 100 + 1 := Finset.card_range _

/-- Phase shift destroys Fits: if `n` is Fits and the phase `p` is not
divisible by `2^100`, then `n + p` is not Fits. This is the CRT
progression obstruction layer: a Fits address plus a non-Fits phase
cannot land in Fits. -/
theorem not_fits_add_phase {n p : ℕ} (hn : Fits n) (hp : ¬ Fits p) :
    ¬ Fits (n + p) := by
  intro h
  apply hp
  have hd := Nat.dvd_sub h hn
  simpa [Fits] using hd

/-- Conversely, Fits is preserved under adding a Fits phase. -/
theorem fits_add_fits {n p : ℕ} (hn : Fits n) (hp : Fits p) :
    Fits (n + p) :=
  dvd_add hn hp

/-- Link-equivalence layer, stated exactly: an address equation
`addr = base + phase` with `base` Fits has `addr` Fits iff `phase`
is Fits. The concrete Link/base/phase identification is the
unproved interface. -/
theorem link_fits_iff {addr base phase : ℕ}
    (haddr : addr = base + phase) (hbase : Fits base) :
    Fits addr ↔ Fits phase := by
  rw [haddr]
  exact ⟨fun h => by have hd := Nat.dvd_sub h hbase; simpa [Fits] using hd,
    fun h => dvd_add hbase h⟩

end CollatzConjecture.AddrFitsCore
