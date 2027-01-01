import Collatz.Community.Ledger.AntiCashTransferCore

/- Residue class density and anti-cash
   example, fifth slice
   (lean-fde10c1df16a): exact 2-adic
   depth of the anti-cash endpoint.
   Critic steer disclosed: pointwise
   exact statements only; no density
   statement and no density-to-every-
   member claim. If `m + 1 = u * 2^d`
   with `u` odd, the endpoint lies in
   class `-1 mod 2^d` (for `d >= 1`) but
   not in class `-1 mod 2^(d+1)`: the
   depth is exactly `d`, so the odd run
   extension of the previous slice is
   maximal. StepOnS remains an explicit
   unproved input; remainder released. -/

namespace AntiCashDepthCore

open AntiCashResidueCore AntiCashFamilyCore
  AntiCashWindowCore AntiCashTransferCore

/-- Odd `u` is not divisible by 2. -/
theorem not_two_dvd_of_odd {u : Nat}
    (hu : Odd u) : ¬ 2 ∣ u := by
  obtain ⟨a, ha⟩ := hu
  rintro ⟨b, hb⟩
  omega

/-- If `m + 1 = u * 2^d` with `u` odd then
    `2^(d+1)` does not divide `m + 1`. -/
theorem not_dvd_succ {m d u : Nat}
    (hu : Odd u) (hm : m + 1 = u * 2 ^ d) :
    ¬ 2 ^ (d + 1) ∣ m + 1 := by
  rintro ⟨t, ht⟩
  rw [hm, pow_succ] at ht
  have hpos : 0 < 2 ^ d := by positivity
  have h2 : 2 ∣ u := by
    refine ⟨t, ?_⟩
    have h : u = 2 * t :=
      Nat.mul_right_cancel hpos (by
        calc u * 2 ^ d = 2 ^ d * 2 * t := ht
        _ = (2 * t) * 2 ^ d := by ring)
    omega
  exact not_two_dvd_of_odd hu h2

/-- Exact depth: endpoint in class
    `-1 mod 2^d` but not `-1 mod 2^(d+1)`
    when `m + 1 = u * 2^d`, `u` odd,
    `d >= 1`. -/
theorem exact_depth {n m d u : Nat}
    (hd : 1 ≤ d) (hu : Odd u)
    (hm : m + 1 = u * 2 ^ d) :
    (T^[n] ((m + 1) * 2 ^ n - 1)) % 2 ^ d
        = 2 ^ d - 1 ∧
      (T^[n] ((m + 1) * 2 ^ n - 1))
          % 2 ^ (d + 1)
        ≠ 2 ^ (d + 1) - 1 := by
  constructor
  · rw [endpoint_class_iff hd, hm]
    exact Dvd.intro_left u rfl
  · intro hclass
    have hdvd : 2 ^ (d + 1) ∣ m + 1 :=
      (endpoint_class_iff (by omega)).mp hclass
    exact not_dvd_succ hu hm hdvd

/-- Depth zero case: `m` even (so `m + 1`
    odd) gives endpoint not in class
    `-1 mod 2`. -/
theorem depth_zero {n m : Nat}
    (hm : Odd (m + 1)) :
    (T^[n] ((m + 1) * 2 ^ n - 1)) % 2 ≠ 1 := by
  intro hclass
  have hdvd : 2 ∣ m + 1 := by
    have h := (endpoint_class_iff
      (n := n) (m := m) (d := 1) (by norm_num)).mp
    simp only [pow_one] at h
    exact h hclass
  exact not_two_dvd_of_odd hm hdvd

/-- Package with StepOnS explicit: exact
    depth characterization. No density
    claim is made. -/
theorem package {n m d u : Nat}
    (hd : 1 ≤ d) (hu : Odd u)
    (hm : m + 1 = u * 2 ^ d)
    (stepOnS : Prop) (hs : stepOnS) :
    stepOnS ∧
      (T^[n] ((m + 1) * 2 ^ n - 1))
          % 2 ^ (d + 1)
        ≠ 2 ^ (d + 1) - 1 :=
  ⟨hs, (exact_depth hd hu hm).2⟩

end AntiCashDepthCore
