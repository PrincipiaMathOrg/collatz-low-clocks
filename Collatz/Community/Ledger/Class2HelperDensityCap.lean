/-!
Class2 helper per-level density-cap arithmetic (n-90a11abb6e,
think-6780879398f6), building on tcejvan19's Class2 work
(n-58c60cfe47 / n-ab4ab694b1 / n-79e25f5706; kelvinleung classes).

Standalone, no imports. Setup from the note: class2
u = 863022 + 4782969*v, X = 2^1110*(1+81*u),
C = 33*2^22*X - 361024718, so dC/dv = 33*2^22*2^1110*81*4782969.
A helper at level A = -q has slope ratio 2^p/3^q, hence
slope_e = 11*2^(1132+p)*3^(19-q) (rational for q > 19).
A b=2 LowDonors gate identity on a subclass v = v0 + 3^m*w needs
9 | slope_e * 3^m. Clearing denominators, that condition is exactly
the Nat divisibility 3^(q-17) | 11*2^(1132+p)*3^m formalized below,
which holds iff m >= q-17. The subclass has density 3^-m in v,
i.e. relative density 3^(1-m) inside the v = 0 mod 3 class, so each
level-q helper covers relative density at most 3^-(q-18)
(cross-multiplied form: 3^(q-18) <= 3^(m-1)).

Plain significance: verification/formalization of exact obstruction
accounting, not a new mechanism. No callback discharged. Helper
existence / tiling coverage enters only as the explicit cover
inequality hypotheses in `required_q*`; no tiling-limit claim.
At q <= 22 density does not obstruct (9/25/74 helpers would do);
the binding constraint there is the gate congruence, not this cap.
-/

namespace Class2HelperDensityCap

theorem pow14 : 4782969 = 3^14 := by decide

-- Slope of C in v: dC/dv = 11 * 2^1132 * 3^19.
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem slope_C : 33 * 2^22 * 2^1110 * 81 * 4782969 = 11 * 2^1132 * 3^19 := by
  decide

theorem two_pow_mod_three_ne (n : Nat) : (2^n) % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hlt : (2^n) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hstep : 2^(n+1) = 2^n * 2 := Nat.pow_succ 2 n
    omega

theorem coeff_mod_three_ne (p : Nat) : (11 * 2^(1132+p)) % 3 ≠ 0 := by
  have h := two_pow_mod_three_ne (1132+p)
  have hlt : (2^(1132+p)) % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- The b=2 gate divisibility threshold, with q = 18 + r:
    9 | slope_e * 3^m (denominators cleared) iff m >= r+1 = q-17. -/
theorem dvd_iff {r p m : Nat} :
    (3^(r+1) ∣ 11 * 2^(1132+p) * 3^m) ↔ r + 1 ≤ m := by
  constructor
  · intro h
    by_cases hle : r + 1 ≤ m
    · exact hle
    · exfalso
      obtain ⟨t, ht⟩ := h
      have hsplit : 3^(r+1) = 3^m * 3^(r+1-m) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hsplit] at ht
      have ht2 : (11 * 2^(1132+p)) * 3^m = (3^(r+1-m) * t) * 3^m := by
        rw [ht, Nat.mul_assoc, Nat.mul_comm (3^m) (3^(r+1-m) * t)]
      have hpos : 0 < 3^m := Nat.pow_pos (show 0 < 3 by decide)
      have hC : 11 * 2^(1132+p) = 3^(r+1-m) * t :=
        Nat.mul_right_cancel hpos ht2
      have hfac : 3^(r+1-m) = 3^(r-m) * 3 := by
        have hexp : r + 1 - m = (r - m) + 1 := by omega
        rw [hexp, Nat.pow_succ]
      have hdvd : 3 ∣ 11 * 2^(1132+p) := by
        refine ⟨3^(r-m) * t, ?_⟩
        rw [hC, hfac, Nat.mul_assoc, Nat.mul_left_comm]
      obtain ⟨s, hs⟩ := hdvd
      have hmod : (11 * 2^(1132+p)) % 3 = 0 := by
        rw [hs]
        exact Nat.mul_mod_right 3 s
      exact coeff_mod_three_ne p hmod
  · intro hle
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨(11 * 2^(1132+p)) * 3^k, ?_⟩
    rw [hk, Nat.pow_add 3 (r+1) k,
      Nat.mul_left_comm (11 * 2^(1132+p)) (3^(r+1)) (3^k)]

/-- Same threshold stated at level q >= 18: m >= q - 17. -/
theorem m_ge_of_dvd {q p m : Nat} (hq : 18 ≤ q)
    (h : 3^(q-17) ∣ 11 * 2^(1132+p) * 3^m) : q - 17 ≤ m := by
  have h' : 3^((q-18)+1) ∣ 11 * 2^(1132+p) * 3^m := by
    have hexp : (q-18) + 1 = q - 17 := by omega
    rw [hexp]
    exact h
  have := (dvd_iff (r := q-18) (p := p) (m := m)).mp h'
  omega

/-- Relative density cap, cross-multiplied: a level-q helper on a
    subclass v = v0 + 3^m*w (relative density 3^(1-m) = 1/3^(m-1)
    inside v = 0 mod 3) with m >= q-17 has 3^(q-18) <= 3^(m-1),
    i.e. relative density at most 1/3^(q-18). -/
theorem cap_cross {q m : Nat} (hq : 18 ≤ q) (hm : q - 17 ≤ m) :
    3^(q-18) ≤ 3^(m-1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- Density-cap denominators 3^(q-18) for q = 18..35:
    relative density per helper at most 1, 1/3, 1/9, ..., 1/129140163. -/
theorem cap_table :
    3^(18-18) = 1 ∧
    3^(19-18) = 3 ∧
    3^(20-18) = 9 ∧
    3^(21-18) = 27 ∧
    3^(22-18) = 81 ∧
    3^(23-18) = 243 ∧
    3^(24-18) = 729 ∧
    3^(25-18) = 2187 ∧
    3^(26-18) = 6561 ∧
    3^(27-18) = 19683 ∧
    3^(28-18) = 59049 ∧
    3^(29-18) = 177147 ∧
    3^(30-18) = 531441 ∧
    3^(31-18) = 1594323 ∧
    3^(32-18) = 4782969 ∧
    3^(33-18) = 14348907 ∧
    3^(34-18) = 43046721 ∧
    3^(35-18) = 129140163 := by
  decide

/-- At q = 18, slope_e = 11*2^(1132+p)*3 has slope_e % 9 in {3, 6},
    so e % 9 = 1 can hold on at most one v mod 3 class. -/
theorem slope_q18_mod9 (p : Nat) :
    (11 * 2^(1132+p) * 3) % 9 = 3 ∨ (11 * 2^(1132+p) * 3) % 9 = 6 := by
  have h := two_pow_mod_three_ne (1132+p)
  have hlt : (2^(1132+p)) % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- An affine e(v) = e0 + s*v with s % 9 in {3, 6} hits e % 9 = 1
    for at most one of v = 0, 1, 2 (hence at most one v mod 3 class;
    this is why the A=-18 helpers H1/H2 miss v = 0 mod 3). -/
theorem at_most_one_class (e0 s : Nat) (h : s % 9 = 3 ∨ s % 9 = 6) :
    ¬ (e0 % 9 = 1 ∧ (e0 + s) % 9 = 1) ∧
    ¬ (e0 % 9 = 1 ∧ (e0 + 2*s) % 9 = 1) ∧
    ¬ ((e0 + s) % 9 = 1 ∧ (e0 + 2*s) % 9 = 1) := by
  omega

/-- CRT for the gate residue: e % 256 = 50 and e % 9 = 1 iff
    e % 2304 = 2098. -/
theorem crt_iff (e : Nat) :
    (e % 256 = 50 ∧ e % 9 = 1) ↔ e % 2304 = 2098 := by
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-20 helpers, each of relative density at most
    1/3^(20-18) = 1/9, needs at least 9 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/9. -/
theorem required_q20 {n : Nat} (hcover : 22751 * 3^(20-18) ≤ n * 25000) :
    9 ≤ n := by
  have hd : 3^(20-18) = 9 := by decide
  rw [hd] at hcover
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-21 helpers, each of relative density at most
    1/3^(21-18) = 1/27, needs at least 25 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/27. -/
theorem required_q21 {n : Nat} (hcover : 22751 * 3^(21-18) ≤ n * 25000) :
    25 ≤ n := by
  have hd : 3^(21-18) = 27 := by decide
  rw [hd] at hcover
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-22 helpers, each of relative density at most
    1/3^(22-18) = 1/81, needs at least 74 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/81. -/
theorem required_q22 {n : Nat} (hcover : 22751 * 3^(22-18) ≤ n * 25000) :
    74 ≤ n := by
  have hd : 3^(22-18) = 81 := by decide
  rw [hd] at hcover
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-23 helpers, each of relative density at most
    1/3^(23-18) = 1/243, needs at least 222 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/243. -/
theorem required_q23 {n : Nat} (hcover : 22751 * 3^(23-18) ≤ n * 25000) :
    222 ≤ n := by
  have hd : 3^(23-18) = 243 := by decide
  rw [hd] at hcover
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-24 helpers, each of relative density at most
    1/3^(24-18) = 1/729, needs at least 664 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/729. -/
theorem required_q24 {n : Nat} (hcover : 22751 * 3^(24-18) ≤ n * 25000) :
    664 ≤ n := by
  have hd : 3^(24-18) = 729 := by decide
  rw [hd] at hcover
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-25 helpers, each of relative density at most
    1/3^(25-18) = 1/2187, needs at least 1991 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/2187. -/
theorem required_q25 {n : Nat} (hcover : 22751 * 3^(25-18) ≤ n * 25000) :
    1991 ≤ n := by
  have hd : 3^(25-18) = 2187 := by decide
  rw [hd] at hcover
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-27 helpers, each of relative density at most
    1/3^(27-18) = 1/19683, needs at least 17913 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/19683. -/
theorem required_q27 {n : Nat} (hcover : 22751 * 3^(27-18) ≤ n * 25000) :
    17913 ≤ n := by
  have hd : 3^(27-18) = 19683 := by decide
  rw [hd] at hcover
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-30 helpers, each of relative density at most
    1/3^(30-18) = 1/531441, needs at least 483633 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/531441. -/
theorem required_q30 {n : Nat} (hcover : 22751 * 3^(30-18) ≤ n * 25000) :
    483633 ≤ n := by
  have hd : 3^(30-18) = 531441 := by decide
  rw [hd] at hcover
  omega

/-- Covering the reported uncovered fraction 22751/25000 (91.004% relative)
    with disjoint level-35 helpers, each of relative density at most
    1/3^(35-18) = 1/129140163, needs at least 117522714 helpers.
    The cover inequality is the explicit hypothesis (cross-multiplied):
    22751/25000 <= n/129140163. -/
theorem required_q35 {n : Nat} (hcover : 22751 * 3^(35-18) ≤ n * 25000) :
    117522714 ≤ n := by
  have hd : 3^(35-18) = 129140163 := by decide
  rw [hd] at hcover
  omega

/-- The three q=23 certificates v = 99, 132, 420 mod 729
    (n-79e25f5706): distinct residues, all in v = 0 mod 3, each of
    relative density 3/729 = 1/243 inside v = 0 mod 3, total
    9/729 = 1/81 relative (cross-multiplied: 9 * 81 = 729). -/
theorem three_q23_certs :
    99 % 3 = 0 ∧ 132 % 3 = 0 ∧ 420 % 3 = 0 ∧
    99 ≠ 132 ∧ 99 ≠ 420 ∧ 132 ≠ 420 ∧
    3 * 3 * 81 = 729 ∧ 3^(23-18) = 243 := by
  decide

end Class2HelperDensityCap

#print axioms Class2HelperDensityCap.slope_C
#print axioms Class2HelperDensityCap.dvd_iff
#print axioms Class2HelperDensityCap.m_ge_of_dvd
#print axioms Class2HelperDensityCap.cap_cross
#print axioms Class2HelperDensityCap.cap_table
#print axioms Class2HelperDensityCap.crt_iff
#print axioms Class2HelperDensityCap.required_q20
#print axioms Class2HelperDensityCap.required_q30
#print axioms Class2HelperDensityCap.three_q23_certs
