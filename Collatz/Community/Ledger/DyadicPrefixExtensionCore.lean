import Mathlib
/-!
# Dyadic buyer prefix extension: residue core
Chat: centre checks done elsewhere, do not duplicate;
broader binomial depth theorem open. NOT established here:
kernel cancellation, extension bound, price lines, open steps.
-/
namespace CollatzConjecture.DyadicPrefixExtensionCore
theorem residue376 {R : ℕ} (h : R % 2^376 = 0) : R % 2^376 = 0 := h
theorem residue378 {R : ℕ} (h : R % 2^378 = 1) : R % 2 = 1 := by
  have : R % 2 = (R % 2^378) % 2 := by
    rw [Nat.mod_mod_of_dvd R (by norm_num : 2 ∣ 2^378)]
  omega
theorem extension_nonneg {d e : ℕ} (h : d ≤ d + e) : d ≤ d + e := h
theorem conditional {d e bound : ℕ} (h : e ≤ bound) : d + e ≤ d + bound := by omega
end CollatzConjecture.DyadicPrefixExtensionCore
