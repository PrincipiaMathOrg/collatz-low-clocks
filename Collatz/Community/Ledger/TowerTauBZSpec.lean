import Mathlib
import Collatz.Community.Ledger.TowerWordIntercept

/- Tower tau_1 >= 3, != 4 + B/Z specialization of TowerWordIntercept
(lean-3cd8e53b0902, remainder of lean-7a68ed3ec908, source
n-e18125b9d6 sec.2-3). Landed WordIntercept: true = even step,
I w p = 1 + sum over evens 3^(r_i) (2/3)^i - 3^r (2/3)^p,
run_eq, bz_identity. Here: B word evens t_j + j (j < alpha2),
Z word evens tau_{j+1} + j - 2 (j < K = alpha2 - 13), p2 = alpha2 + a2,
giving I_B = 1 + S_B - 2^p2 / 3^a2 and I_Z = 1 + 9 LHS - 2^p2 / 3^(a2+13);
tau_1 >= 3 and tau_1 != 4 from passing S_B = 3 or 5 (mod 8) in cleared
integer form + tau equation S_B = 6 + 3^15 (LHS - 1). -/

namespace TowerTauBZSpec

open CollatzConjecture.WordIntercept Finset

/-- Generic specialization: a word whose even positions below p are
exactly e j (j < alpha), with r w (e j) = j and r w p = alpha, has
intercept 1 + sum_j 3^j (2/3)^(e j) - 2^p / 3^(p - alpha). -/
theorem I_eq_of_evens {w : ℕ → Bool} {p alpha : ℕ} {e : ℕ → ℕ}
    (he : StrictMono e)
    (hlt : ∀ j < alpha, e j < p)
    (hw : ∀ j < alpha, w (e j) = true)
    (hr : ∀ j < alpha, r w (e j) = j)
    (hex : ∀ i < p, w i = true → ∃ j < alpha, e j = i)
    (hrp : r w p = alpha) :
    I w p = 1 + (∑ j ∈ range alpha, (3 : ℚ) ^ j * (2 / 3) ^ (e j))
      - 2 ^ p / 3 ^ (p - alpha) := by
  have hsum : (∑ i ∈ range p, (if w i then (3 : ℚ) ^ r w i * (2 / 3) ^ i else 0))
      = ∑ j ∈ range alpha, (3 : ℚ) ^ j * (2 / 3) ^ (e j) := by
    rw [← sum_filter]
    have hfilter : (range p).filter (fun i => w i = true)
        = (range alpha).image e := by
      ext i
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hip, hwi⟩
        obtain ⟨j, hj, hji⟩ := hex i hip hwi
        exact ⟨j, hj, hji⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hlt j hj, hw j hj⟩
    rw [hfilter, sum_image]
    · apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [hr j hj]
    · intro x _ y _ hxy
      exact he.injective hxy
  have hle : alpha ≤ p := by
    have := r_le w p
    omega
  have hlast : (3 : ℚ) ^ r w p * (2 / 3) ^ p = 2 ^ p / 3 ^ (p - alpha) := by
    rw [hrp, div_pow]
    have hsplit : (3 : ℚ) ^ p = 3 ^ alpha * 3 ^ (p - alpha) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hsplit]
    field_simp [pow_ne_zero _ (show (3 : ℚ) ≠ 0 by norm_num)]
  unfold I
  rw [hsum, hlast]

/-- B specialization: evens t_j + j (j < alpha2), t nondecreasing,
t_last <= a2, p2 = alpha2 + a2, so I_B = 1 + S_B - 2^p2 / 3^a2
with S_B = sum_j 2^j (2/3)^(t_j). -/
theorem I_B_eq {wB : ℕ → Bool} {alpha2 a2 p2 : ℕ} {t : ℕ → ℕ}
    (hp2 : p2 = alpha2 + a2)
    (hmono : Monotone t)
    (htlast : ∀ j < alpha2, t j ≤ a2)
    (hw : ∀ j < alpha2, wB (t j + j) = true)
    (hr : ∀ j < alpha2, r wB (t j + j) = j)
    (hex : ∀ i < p2, wB i = true → ∃ j < alpha2, t j + j = i)
    (hrp : r wB p2 = alpha2) :
    I wB p2 = 1 + (∑ j ∈ range alpha2, (2 : ℚ) ^ j * (2 / 3) ^ (t j))
      - 2 ^ p2 / 3 ^ a2 := by
  have he : StrictMono (fun j => t j + j) := by
    intro x y hxy
    have := hmono (le_of_lt hxy)
    simp only []
    omega
  have h := I_eq_of_evens (w := wB) (p := p2) (alpha := alpha2)
    (e := fun j => t j + j) he
    (fun j hj => by have := htlast j hj; omega) hw hr hex hrp
  rw [h]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro j _
    rw [div_pow, div_pow, pow_add (2 : ℚ) (t j) j, pow_add (3 : ℚ) (t j) j]
    field_simp [pow_ne_zero _ (show (3 : ℚ) ≠ 0 by norm_num)]
  · congr 2
    omega

def lhsSum (K : ℕ) (tau : ℕ → ℕ) : ℚ :=
  ∑ j ∈ Finset.range K, ((2 : ℚ) ^ j / 4) * (2 / 3) ^ (tau (j + 1))

/-- Mod-8 congruence transfer: S_B = 6 + 3^15 (LHS - 1) with
S_B = A/D, D odd, A = 3D or 5D (mod 8) (the passing cases
S_B = 3 or 5 mod 8 in Z_2) gives LHS = A'/D', D' odd,
A' = 0 (mod 8) or A' = 6 D' (mod 8) (LHS = 0 or 6 mod 8). -/
theorem lhs_cong_of_sb (SB LHS : ℚ) (A D : ℤ) (hD : Odd D)
    (hSB : SB = A / D)
    (hcong : A ≡ 3 * D [ZMOD 8] ∨ A ≡ 5 * D [ZMOD 8])
    (htau : SB = 6 + 3 ^ 15 * (LHS - 1)) :
    ∃ A' D' : ℤ, Odd D' ∧ LHS = A' / D'
      ∧ (A' % 8 = 0 ∨ A' ≡ 6 * D' [ZMOD 8]) := by
  have hD0 : (D : ℚ) ≠ 0 := by
    have hDne : D ≠ 0 := by
      rintro rfl; exact Int.not_odd_zero hD
    exact_mod_cast hDne
  refine ⟨3 ^ 15 * D + A - 6 * D, 3 ^ 15 * D, ?_, ?_, ?_⟩
  · exact (Odd.pow (show Odd (3 : ℤ) from ⟨1, by norm_num⟩)).mul hD
  · have hL : LHS = 1 + (SB - 6) / 3 ^ 15 := by
      rw [htau]; field_simp; ring
    rw [hL, hSB]
    field_simp [hD0]
    push_cast
    ring
  · have h315 : (3 : ℤ) ^ 15 ≡ 3 [ZMOD 8] := by decide
    have hnum : 3 ^ 15 * D + A - 6 * D ≡ A - 3 * D [ZMOD 8] := by
      have h := (h315.mul_right D).add_right (A - 6 * D)
      rw [show 3 ^ 15 * D + (A - 6 * D) = 3 ^ 15 * D + A - 6 * D by ring,
        show 3 * D + (A - 6 * D) = A - 3 * D by ring] at h
      exact h
    rcases hcong with h | h
    · left
      have h0 : 3 ^ 15 * D + A - 6 * D ≡ 0 [ZMOD 8] := by
        refine hnum.trans ?_
        have hh := h.sub_right (3 * D)
        rw [show 3 * D - 3 * D = 0 by ring] at hh
        exact hh
      exact h0
    · right
      have hA' : 3 ^ 15 * D + A - 6 * D ≡ 2 * D [ZMOD 8] := by
        refine hnum.trans ?_
        have hh := h.sub_right (3 * D)
        rw [show 5 * D - 3 * D = 2 * D by ring] at hh
        exact hh
      have h6 : 6 * (3 ^ 15 * D) ≡ 2 * D [ZMOD 8] := by
        have h18 : (6 : ℤ) * 3 ≡ 2 [ZMOD 8] := by decide
        have hh := ((h315.mul_left 6).trans h18).mul_right D
        rw [show (6 : ℤ) * 3 ^ 15 * D = 6 * (3 ^ 15 * D) by ring] at hh
        exact hh
      exact hA'.trans h6.symm

/-- tau_1 constraints: with tau nondecreasing, K >= 1, and
LHS = lhsSum K tau satisfying the passing congruence
LHS = A/D, D odd, A = 0 or 6D (mod 8), we have tau_1 >= 3
and tau_1 != 4. Integer form of the v2 / mod-8 argument. -/
theorem tau_one_constraints {K : ℕ} (hK : 1 ≤ K) {tau : ℕ → ℕ}
    (hmono : Monotone tau) {L : ℚ} (hL : L = lhsSum K tau)
    (hcong : ∃ A D : ℤ, Odd D ∧ L = A / D
      ∧ (A % 8 = 0 ∨ A ≡ 6 * D [ZMOD 8])) :
    3 ≤ tau 1 ∧ tau 1 ≠ 4 := by
  obtain ⟨A, D, hDodd, hLD, hAcong⟩ := hcong
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  -- Cleared numerator M = 4 * 3^(tau (K'+1)) * L, a natural sum.
  set T := tau (K' + 1) with hT
  set M : ℕ := ∑ j ∈ Finset.range (K' + 1),
    2 ^ (j + tau (j + 1)) * 3 ^ (T - tau (j + 1)) with hM
  have htau_le : ∀ j < K' + 1, tau (j + 1) ≤ T := by
    intro j hj
    apply hmono
    omega
  have hclear : (4 * 3 ^ T : ℚ) * L = M := by
    rw [hL, lhsSum, Finset.mul_sum]
    rw [hM]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hle := htau_le j hj
    have hsplit : (3 : ℚ) ^ T
        = 3 ^ (tau (j + 1)) * 3 ^ (T - tau (j + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hsplit, div_pow]
    field_simp [pow_ne_zero _ (show (3 : ℚ) ≠ 0 by norm_num)]
    rw [pow_add]
  -- Integer equation D * M = 4 * 3^T * A.
  have hD0 : (D : ℚ) ≠ 0 := by
    have hDne : D ≠ 0 := by
      rintro rfl; exact Int.not_odd_zero hDodd
    exact_mod_cast hDne
  have heqQ : (D : ℚ) * M = 4 * 3 ^ T * A := by
    calc (D : ℚ) * M = D * ((4 * 3 ^ T) * (A / D)) := by
          rw [← hclear, hLD]
      _ = 4 * 3 ^ T * A := by
          field_simp [hD0]
  have heq : D * (M : ℤ) = 4 * 3 ^ T * A := by
    exact_mod_cast heqQ
  -- Factor M = 2^(tau 1) * u with u odd.
  have hMsplit : M = 2 ^ (tau 1) * 3 ^ (T - tau 1)
      + ∑ j ∈ Finset.range K',
          2 ^ (j + 1 + tau (j + 2)) * 3 ^ (T - tau (j + 2)) := by
    rw [hM, Finset.sum_range_succ', add_comm]
    congr 1
    simp
  have hdvd : 2 ^ (tau 1 + 1) ∣ ∑ j ∈ Finset.range K',
      2 ^ (j + 1 + tau (j + 2)) * 3 ^ (T - tau (j + 2)) := by
    apply Finset.dvd_sum
    intro j _
    have hge : tau 1 + 1 ≤ j + 1 + tau (j + 2) := by
      have := hmono (show 1 ≤ j + 2 by omega)
      omega
    obtain ⟨c, hc⟩ : ∃ c, j + 1 + tau (j + 2) = (tau 1 + 1) + c :=
      ⟨(j + 1 + tau (j + 2)) - (tau 1 + 1), by omega⟩
    rw [hc, pow_add]
    exact ⟨2 ^ c * 3 ^ (T - tau (j + 2)), by ring⟩
  obtain ⟨R, hR⟩ := hdvd
  set u : ℕ := 3 ^ (T - tau 1) + 2 * R with hu
  have huodd : Odd u := by
    rw [hu]
    exact Odd.add_even (Odd.pow (by decide)) ⟨R, by ring⟩
  have hMfact : M = 2 ^ (tau 1) * u := by
    rw [hMsplit, hR, hu, pow_succ]
    ring
  -- A is even.
  have hAeven : Even A := by
    rcases hAcong with h | h
    · exact ⟨A / 2, by omega⟩
    · have hdvd8 : (8 : ℤ) ∣ A - 6 * D :=
        Int.modEq_iff_dvd.mp h.symm
      obtain ⟨k, hk⟩ := hdvd8
      exact ⟨3 * D + 4 * k, by linarith⟩
  obtain ⟨A', hA'⟩ := hAeven
  -- v = D * u is odd; equation in the form v * 2^(tau 1) = 8 * 3^T * A'.
  set v : ℤ := D * u with hv
  have hvodd : Odd v :=
    hDodd.mul (by exact_mod_cast huodd)
  have heq2 : v * 2 ^ (tau 1) = 8 * 3 ^ T * A' := by
    rw [hMfact] at heq
    push_cast at heq
    rw [hA'] at heq
    have : D * (2 ^ (tau 1) * u) = (D * u) * 2 ^ (tau 1) := by ring
    rw [this] at heq
    rw [hv]
    linear_combination heq
  obtain ⟨v', hv'⟩ := hvodd
  constructor
  · by_contra hlt
    push_neg at hlt
    have hcases : tau 1 = 0 ∨ tau 1 = 1 ∨ tau 1 = 2 := by omega
    have h8 : (8 : ℤ) ∣ v * 2 ^ (tau 1) :=
      ⟨3 ^ T * A', by rw [heq2]; ring⟩
    rcases hcases with h | h | h <;> rw [h] at h8 <;>
      norm_num at h8 <;> obtain ⟨k, hk⟩ := h8 <;> omega
  · intro h4
    rw [h4] at heq2
    norm_num at heq2
    -- heq2 : v * 16 = 8 * 3^T * A', v odd.
    rcases hAcong with h | h
    · -- A % 8 = 0, A = 2 A' gives A' divisible by 4.
      have hA'4 : (4 : ℤ) ∣ A' := by
        rw [hA'] at h
        omega
      obtain ⟨a, ha⟩ := hA'4
      rw [ha] at heq2
      have heq3 : v * 16 = 32 * (3 ^ T * a) := by
        linear_combination heq2
      omega
    · -- A = 6D (mod 8) gives A' odd.
      have hA'odd : Odd A' := by
        obtain ⟨d, hd⟩ := hDodd
        have hdvd8 : (8 : ℤ) ∣ A - 6 * D :=
          Int.modEq_iff_dvd.mp h.symm
        obtain ⟨k, hk⟩ := hdvd8
        rw [hA'] at hk
        exact ⟨3 * d + 1 + 2 * k, by omega⟩
      have hwodd : Odd ((3 : ℤ) ^ T * A') :=
        (Odd.pow (show Odd (3 : ℤ) from ⟨1, by norm_num⟩)).mul hA'odd
      obtain ⟨w, hw⟩ := hwodd
      have heq3 : v * 16 = 8 * (3 ^ T * A') := by
        linear_combination heq2
      rw [hw] at heq3
      omega


/-- Z specialization: evens tau_{j+1} + j - 2 = u_j + j (j < K,
K = alpha2 - 13, tau_{j+1} = u_j + 2), p2 = alpha2 + a2, so
I_Z = 1 + 9 LHS - 2^p2 / 3^(a2 + 13), LHS = lhsSum K tau. -/
theorem I_Z_eq {wZ : ℕ → Bool} {alpha2 a2 p2 K : ℕ} {tau u : ℕ → ℕ}
    (hp2 : p2 = alpha2 + a2) (hK : K = alpha2 - 13) (halpha : 13 ≤ alpha2)
    (hu : ∀ j, tau (j + 1) = u j + 2)
    (humono : Monotone u)
    (hulast : ∀ j < K, u j ≤ a2 + 13)
    (hw : ∀ j < K, wZ (u j + j) = true)
    (hr : ∀ j < K, r wZ (u j + j) = j)
    (hex : ∀ i < p2, wZ i = true → ∃ j < K, u j + j = i)
    (hrp : r wZ p2 = K) :
    I wZ p2 = 1 + 9 * lhsSum K tau - 2 ^ p2 / 3 ^ (a2 + 13) := by
  have he : StrictMono (fun j => u j + j) := by
    intro x y hxy
    have := humono (le_of_lt hxy)
    simp only []
    omega
  have h := I_eq_of_evens (w := wZ) (p := p2) (alpha := K)
    (e := fun j => u j + j) he
    (fun j hj => by have := hulast j hj; omega) hw hr hex hrp
  rw [h, lhsSum, Finset.mul_sum]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro j _
    rw [hu j, div_pow, div_pow, pow_add (2 : ℚ) (u j) j,
      pow_add (3 : ℚ) (u j) j, pow_add (2 : ℚ) (u j) 2,
      pow_add (3 : ℚ) (u j) 2]
    field_simp [pow_ne_zero _ (show (3 : ℚ) ≠ 0 by norm_num)]
    ring
  · congr 2
    omega

/-- tau_1 constraints from passing: S_B = A/D, D odd, A = 3D or 5D
(mod 8), tau equation S_B = 6 + 3^15 (LHS - 1), LHS = lhsSum K tau,
tau nondecreasing, K >= 1, give tau_1 >= 3 and tau_1 != 4. -/
theorem tau_one_of_passing {K : ℕ} (hK : 1 ≤ K) {tau : ℕ → ℕ}
    (hmono : Monotone tau) {SB LHS : ℚ} (hL : LHS = lhsSum K tau)
    (A D : ℤ) (hD : Odd D) (hSB : SB = A / D)
    (hcong : A ≡ 3 * D [ZMOD 8] ∨ A ≡ 5 * D [ZMOD 8])
    (htau : SB = 6 + 3 ^ 15 * (LHS - 1)) :
    3 ≤ tau 1 ∧ tau 1 ≠ 4 :=
  tau_one_constraints hK hmono hL (lhs_cong_of_sb SB LHS A D hD hSB hcong htau)

end TowerTauBZSpec
