import Collatz.Community.Ledger.AntiCashWindowCore

/- Residue class density and anti-cash
   example, fourth slice
   (lean-fde10c1df16a): deep residue
   transfer. Critic steer disclosed:
   pointwise exact statements only; no
   density statement and no
   density-to-every-member claim. The
   endpoint `3^n * (m+1) - 1` of the
   anti-cash window lies in the deep class
   `-1 mod 2^d` iff `2^d` divides `m + 1`
   (the odd factor `3^n` contributes no
   2-adic depth); when it does, the odd
   run extends by `d` more steps to
   `3^(n+d) * ((m+1) / 2^d) - 1` with no
   window.
   StepOnS remains an explicit unproved
   input; remainder released. -/

namespace AntiCashTransferCore

open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore

/-- Deep transfer characterization: the
    endpoint is `-1 mod 2^d` iff
    `2^d ∣ m + 1`. -/
theorem endpoint_class_iff {n m d : Nat}
    (hd : 1 ≤ d) :
    (T^[n] ((m + 1) * 2 ^ n - 1)) % 2 ^ d
        = 2 ^ d - 1 ↔
      2 ^ d ∣ m + 1 := by
  rw [AntiCashFamilyCore.endpoint,
    class_iff hd]
  constructor
  · rintro ⟨t, ht⟩
    have hpos : 1 ≤ 3 ^ n * (m + 1) := by
      apply Nat.one_le_iff_ne_zero.mpr
      positivity
    have hpos2 : 1 ≤ (t + 1) * 2 ^ d := by
      apply Nat.one_le_iff_ne_zero.mpr
      positivity
    have heq : 3 ^ n * (m + 1)
        = (t + 1) * 2 ^ d := by omega
    have hdvd : 2 ^ d ∣ 3 ^ n * (m + 1) := by
      rw [heq]
      exact Dvd.intro_left (t + 1) rfl
    have hcop : Nat.Coprime (2 ^ d) (3 ^ n) := by
      apply Nat.Coprime.pow
      norm_num
    exact hcop.dvd_of_dvd_mul_left hdvd
  · intro hdvd
    obtain ⟨u, hu⟩ := hdvd
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp at hu
    refine ⟨3 ^ n * u - 1, ?_⟩
    have h1 : 1 ≤ 3 ^ n * u := by
      apply Nat.one_le_iff_ne_zero.mpr
      positivity
    have h2 : (3 ^ n * u - 1 + 1) * 2 ^ d
        = 3 ^ n * (m + 1) := by
      have h3 : 3 ^ n * u - 1 + 1 = 3 ^ n * u := by
        omega
      rw [h3, hu]
      ring
    omega

/-- Extended window: if `m + 1 = u * 2^d`
    with `u ≥ 1`, the odd run continues
    `d` steps past the endpoint, reaching
    `3^(n+d) * u - 1`. -/
theorem extended_iterate {n m d u : Nat}
    (hu : 1 ≤ u) (hm : m + 1 = u * 2 ^ d) :
    T^[n + d] ((m + 1) * 2 ^ n - 1)
      = 3 ^ (n + d) * u - 1 := by
  have hsplit : T^[n + d] ((m + 1) * 2 ^ n - 1)
      = T^[d] (T^[n] ((m + 1) * 2 ^ n - 1)) := by
    rw [add_comm n d, Function.iterate_add_apply]
  rw [hsplit, AntiCashFamilyCore.endpoint]
  have hend : 3 ^ n * (m + 1) - 1
      = (3 ^ n * u) * 2 ^ d - 1 := by
    rw [hm]
    congr 1
    ring
  rw [hend]
  have hform : (3 ^ n * u) * 2 ^ d - 1
      = ((3 ^ n * u - 1) + 1) * 2 ^ d - 1 := by
    have h1 : 1 ≤ 3 ^ n * u := by
      apply Nat.one_le_iff_ne_zero.mpr
      positivity
    congr 2
    omega
  rw [hform, iterate_family d (3 ^ n * u - 1) d
    (le_refl d)]
  have h1 : 1 ≤ 3 ^ n * u := by
    apply Nat.one_le_iff_ne_zero.mpr
    positivity
  have h2 : 3 ^ n * u - 1 + 1 = 3 ^ n * u := by
    omega
  rw [h2]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  rw [pow_add]
  ring

/-- Package with StepOnS explicit: deep
    transfer characterization plus extended
    window. No density claim is made. -/
theorem package {n m d : Nat} (hd : 1 ≤ d)
    (stepOnS : Prop) (hs : stepOnS) :
    stepOnS ∧
      ((T^[n] ((m + 1) * 2 ^ n - 1)) % 2 ^ d
          = 2 ^ d - 1 ↔
        2 ^ d ∣ m + 1) :=
  ⟨hs, endpoint_class_iff hd⟩

end AntiCashTransferCore
