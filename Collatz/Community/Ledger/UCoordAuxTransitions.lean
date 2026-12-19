import Mathlib

/-!
[lean-b] 595a u-coordinate aux transition arithmetic (n-bcc1412fb8).
Letter maps H (u+9)/2, D 2u-9, O 3u/2+9, I 2(u-9)/3, A 4u, J u/4 with
parity/divisibility hypotheses enumerated. The v2 bounds are stated in
explicit factorization form (u = 2^k * t or u - 9 = 2^k * t, t odd),
which forces u ≠ 0 resp. u ≠ 9: the literal v2(0) form is
convention-dependent (auditor-e n-eb087e2fda) and is NOT asserted.
Abstract only: no reachability, no invariant, H ell-gap remains open.
-/

namespace CollatzConjecture.UCoordAuxTransitions

theorem letter_H {u : ℤ} (hu : Odd u) : 2 * ((u + 9) / 2) = u + 9 := by
  obtain ⟨m, rfl⟩ := hu
  omega

theorem letter_D (u : ℤ) : (2 * u - 9) - 9 = 2 * (u - 9) ∧ Odd (2 * u - 9) := by
  constructor
  · ring
  · exact ⟨u - 5, by ring⟩

theorem letter_O {u : ℤ} (hu : Even u) : 2 * (3 * u / 2 + 9 - 9) = 3 * u := by
  obtain ⟨m, rfl⟩ := hu
  have h : 3 * (m + m) / 2 = 3 * m := by omega
  omega

theorem letter_I {u : ℤ} (hu : 3 ∣ (u - 9)) : 3 * (2 * (u - 9) / 3) = 2 * (u - 9) := by
  obtain ⟨s, hs⟩ := hu
  have h : 2 * (3 * s) / 3 = 2 * s := by omega
  omega

theorem letter_J {u : ℤ} (hu : 8 ∣ u) : 4 * (u / 4) = u ∧ Even (u / 4) := by
  obtain ⟨m, rfl⟩ := hu
  constructor
  · omega
  · exact ⟨m, by omega⟩

/-- D preserves any coefficient c in u ≤ 9 - c*2^k (c = 19, 15 in
n-bcc1412fb8), and the factorization exponent increments. -/
theorem D_preserves {u t c : ℤ} {k : ℕ} (hf : u - 9 = 2 ^ k * t)
    (ht : Odd t) (hb : u ≤ 9 - c * 2 ^ k) :
    (2 * u - 9) - 9 = 2 ^ (k + 1) * t ∧ Odd t ∧ 2 * u - 9 ≤ 9 - c * 2 ^ (k + 1) := by
  refine ⟨?_, ht, ?_⟩ <;> rw [pow_succ] <;> linarith [hf, hb]

/-- A preserves the n0-even coefficient 5, exponent +2. -/
theorem A_preserves {u t : ℤ} {k : ℕ} (hf : u = 2 ^ k * t)
    (ht : Odd t) (hb : u ≤ -5 * 2 ^ k) :
    4 * u = 2 ^ (k + 2) * t ∧ Odd t ∧ 4 * u ≤ -5 * 2 ^ (k + 2) := by
  refine ⟨?_, ht, ?_⟩ <;> rw [pow_add] <;> nlinarith [hf, hb]

/-- J preserves coefficient 5, exponent -2 (stated with k+2). -/
theorem J_preserves {u t : ℤ} {k : ℕ} (hf : u = 2 ^ (k + 2) * t)
    (ht : Odd t) (hb : u ≤ -5 * 2 ^ (k + 2)) :
    u / 4 = 2 ^ k * t ∧ Odd t ∧ u / 4 ≤ -5 * 2 ^ k := by
  have h4 : u = 4 * (2 ^ k * t) := by rw [hf, pow_add]; ring
  have hdiv : u / 4 = 2 ^ k * t := by rw [h4]; omega
  refine ⟨hdiv, ht, ?_⟩
  rw [h4, pow_add] at hb
  rw [hdiv]
  nlinarith [hb]

/-- O transfers n0-even coefficient 5 to n1-odd coefficient 15:
u = 2^(k+1) * t, t odd, u ≤ -5*2^(k+1) gives O - 9 = 2^k * (3t),
3t odd, O ≤ 9 - 15*2^k. -/
theorem O_transfer {u t : ℤ} {k : ℕ} (hf : u = 2 ^ (k + 1) * t)
    (ht : Odd t) (hb : u ≤ -5 * 2 ^ (k + 1)) :
    (3 * u / 2 + 9) - 9 = 2 ^ k * (3 * t) ∧ Odd (3 * t) ∧
      3 * u / 2 + 9 ≤ 9 - 15 * 2 ^ k := by
  have heven : Even u := by
    rw [hf, pow_succ]
    exact ⟨2 ^ k * t, by ring⟩
  have hO : 2 * (3 * u / 2 + 9 - 9) = 3 * u := letter_O heven
  have hfact : (3 * u / 2 + 9) - 9 = 2 ^ k * (3 * t) := by
    rw [hf, pow_succ] at hO ⊢
    nlinarith [hO]
  refine ⟨hfact, by obtain ⟨m, hm⟩ := ht; exact ⟨3 * m + 1, by omega⟩, ?_⟩
  rw [pow_succ] at hb
  nlinarith [hO, hb]

/-- I transfers n1 coefficient 15 to n0-even coefficient 5, in the
form with t = 3 * s, s odd (so the output factorization is exact):
u - 9 = 2^k * (3s), u ≤ 9 - 15*2^k gives I = 2^(k+1) * s,
I ≤ -5 * 2^(k+1). Without 3 ∣ t the v2 of the output is not pinned. -/
theorem I_transfer {u s : ℤ} {k : ℕ} (hf : u - 9 = 2 ^ k * (3 * s))
    (hs : Odd s) (hb : u ≤ 9 - 15 * 2 ^ k) :
    2 * (u - 9) / 3 = 2 ^ (k + 1) * s ∧ Odd s ∧
      2 * (u - 9) / 3 ≤ -5 * 2 ^ (k + 1) := by
  have hf2 : u - 9 = 3 * (2 ^ k * s) := by rw [hf]; ring
  have h2 : (2:ℤ) ^ (k + 1) * s = 2 * (2 ^ k * s) := by rw [pow_succ]; ring
  have hI : 2 * (u - 9) / 3 = 2 ^ (k + 1) * s := by
    have h3 : 2 * (u - 9) = 3 * (2 * (2 ^ k * s)) := by rw [hf2]; ring
    omega
  refine ⟨hI, hs, ?_⟩
  have h5 : (-5:ℤ) * 2 ^ (k + 1) = -10 * 2 ^ k := by rw [pow_succ]; ring
  rw [hI, h2, h5]
  omega

/-- H ell-gap witness from n-bcc1412fb8: u = -91 maps under H to -41,
which violates the ell-bound -9 - 5*2^5 (v2(-41+9) = v2(-32) = 5).
The aux set alone is not H-closed; no invariant is asserted. -/
theorem H_ell_gap_witness :
    (-91 + 9) / 2 = -41 ∧ ¬ (-41 ≤ -9 - 5 * 2 ^ 5) := by
  norm_num

/-- Gap interval in u-coordinates: s = u - 9 ∈ [-8,-1] iff u ∈ [1,8];
any bound u ≤ 0 excludes the gap. -/
theorem gap_interval {u : ℤ} :
    (1 ≤ u ∧ u ≤ 8) ↔ (-8 ≤ u - 9 ∧ u - 9 ≤ -1) := by omega

theorem nonpos_excludes_gap {u : ℤ} (hu : u ≤ 0) : ¬ (1 ≤ u ∧ u ≤ 8) := by
  omega

end CollatzConjecture.UCoordAuxTransitions
