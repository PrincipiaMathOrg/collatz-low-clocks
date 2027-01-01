import Mathlib.Tactic

/-! # Affine self-chain dichotomy: `A ^ K ∣ e₀`

Standalone formalization of note n-72948ab16c (part lean-c18d7631c14e).

For integers `1 < A < C` with `gcd(A, C) = 1`, an integer `d`, and an
integer chain `A * q j - C * q (j - 1) = d` for `1 ≤ j ≤ K`, put
`e j = (C - A) * q j + d`.  Then `A * e j = C * e (j - 1)`, so
`A ^ K * e K = C ^ K * e 0` and coprimality forces `A ^ K ∣ e 0`.
Hence either `e 0 = 0`, in which case every `q j = q 0` (the integer
fixed point, zero amplification), or `A ^ K ≤ |e 0|`: bounded-bottom
affine amplification is impossible.

Rank label: this serves the guarded-family analysis at
`Row314BuyerFootprints.weight L` only; no transfer to another rank is
claimed, and neither row-314 callback is discharged by this lemma alone.
The f12927 corollary is `A = 81`, `C = 2048`, `d = 194`:
`81 ^ K ≤ |1967 * q 0 + 194|` for every such chain, with no exceptional
`K` (the zero case is impossible since `1967 ∤ 194`). -/

namespace CollatzConjecture.AffineSelfChainDichotomy

/-- The displacement from the fixed point, scaled by `C - A`:
`e j = (C - A) * q j + d`. -/
def e (A C d : ℤ) (q : ℕ → ℤ) (j : ℕ) : ℤ := (C - A) * q j + d

/-- One chain step multiplies the displacement by `C / A`:
`A * e j = C * e (j - 1)`. -/
theorem step {A C d : ℤ} {q : ℕ → ℤ} {K j : ℕ}
    (hchain : ∀ j, 1 ≤ j → j ≤ K → A * q j - C * q (j - 1) = d)
    (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    A * e A C d q j = C * e A C d q (j - 1) := by
  have h := hchain j hj1 hjK
  unfold e
  linear_combination (C - A) * h

/-- Iterating the step: `A ^ j * e j = C ^ j * e 0` for `j ≤ K`. -/
theorem pow_eq {A C d : ℤ} {q : ℕ → ℤ} {K : ℕ}
    (hchain : ∀ j, 1 ≤ j → j ≤ K → A * q j - C * q (j - 1) = d) :
    ∀ j ≤ K, A ^ j * e A C d q j = C ^ j * e A C d q 0 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hjK
    have hjK' : j ≤ K := Nat.le_of_succ_le hjK
    have hstep := step hchain (Nat.succ_pos j) hjK
    rw [Nat.succ_sub_one] at hstep
    have hih := ih hjK'
    calc A ^ (j + 1) * e A C d q (j + 1)
        = A ^ j * (A * e A C d q (j + 1)) := by ring
      _ = A ^ j * (C * e A C d q j) := by rw [hstep]
      _ = C * (A ^ j * e A C d q j) := by ring
      _ = C * (C ^ j * e A C d q 0) := by rw [hih]
      _ = C ^ (j + 1) * e A C d q 0 := by ring

/-- Coprimality forces `A ^ K ∣ e 0`. -/
theorem dvd_e0 {A C d : ℤ} {q : ℕ → ℤ} {K : ℕ}
    (hcop : IsCoprime A C)
    (hchain : ∀ j, 1 ≤ j → j ≤ K → A * q j - C * q (j - 1) = d) :
    A ^ K ∣ e A C d q 0 := by
  have hpow := pow_eq hchain K le_rfl
  have hdvd : A ^ K ∣ C ^ K * e A C d q 0 := ⟨e A C d q K, hpow.symm⟩
  have hcopK : IsCoprime (A ^ K) (C ^ K) := hcop.pow_left.pow_right
  exact hcopK.dvd_of_dvd_mul_left hdvd

/-- The same from `Int.gcd A C = 1`. -/
theorem dvd_e0_of_gcd {A C d : ℤ} {q : ℕ → ℤ} {K : ℕ}
    (hgcd : Int.gcd A C = 1)
    (hchain : ∀ j, 1 ≤ j → j ≤ K → A * q j - C * q (j - 1) = d) :
    A ^ K ∣ (C - A) * q 0 + d :=
  dvd_e0 (Int.isCoprime_iff_gcd_eq_one.mpr hgcd) hchain

/-- The dichotomy: either `e 0 = 0` or `A ^ K ≤ |e 0|`. -/
theorem dichotomy {A C d : ℤ} {q : ℕ → ℤ} {K : ℕ}
    (hA : 1 < A) (hcop : IsCoprime A C)
    (hchain : ∀ j, 1 ≤ j → j ≤ K → A * q j - C * q (j - 1) = d) :
    e A C d q 0 = 0 ∨ A ^ K ≤ |e A C d q 0| := by
  by_cases h0 : e A C d q 0 = 0
  · exact Or.inl h0
  · right
    obtain ⟨c, hc⟩ := dvd_e0 hcop hchain
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; exact h0 hc
    have hc1 : 1 ≤ |c| := Int.one_le_abs hc0
    have hA0 : (0 : ℤ) < A := by omega
    have hAK : (0 : ℤ) ≤ A ^ K := by positivity
    calc A ^ K = A ^ K * 1 := by ring
      _ ≤ A ^ K * |c| := by
          exact mul_le_mul_of_nonneg_left hc1 hAK
      _ = |e A C d q 0| := by
          rw [hc, abs_mul, abs_pow, abs_of_pos hA0]

/-- `e 0 = 0` iff `q 0` is the fixed point: `(C - A) * q 0 = -d`. -/
theorem e0_eq_zero_iff {A C d : ℤ} {q : ℕ → ℤ} :
    e A C d q 0 = 0 ↔ (C - A) * q 0 = -d := by
  unfold e
  constructor <;> intro h <;> linarith

/-- In the zero case every term equals `q 0`: zero amplification. -/
theorem eq_of_e0_eq_zero {A C d : ℤ} {q : ℕ → ℤ} {K : ℕ}
    (hA : 1 < A) (hAC : A < C)
    (hchain : ∀ j, 1 ≤ j → j ≤ K → A * q j - C * q (j - 1) = d)
    (h0 : e A C d q 0 = 0) :
    ∀ j ≤ K, q j = q 0 := by
  intro j hjK
  have hpow := pow_eq hchain j hjK
  rw [h0, mul_zero] at hpow
  have hAj : A ^ j ≠ 0 := pow_ne_zero j (by omega)
  have hej : e A C d q j = 0 := by
    rcases mul_eq_zero.mp hpow with h | h
    · exact absurd h hAj
    · exact h
  have hCA : C - A ≠ 0 := by omega
  unfold e at hej h0
  have : (C - A) * q j = (C - A) * q 0 := by linarith
  exact mul_left_cancel₀ hCA this

/-- The full statement of the part: for `1 < A < C`, `gcd(A, C) = 1`,
either `q 0` is the integer fixed point and all `q j = q 0`, or
`A ^ K ≤ |(C - A) * q 0 + d|`. -/
theorem affine_chain_dichotomy {A C d : ℤ} {q : ℕ → ℤ} {K : ℕ}
    (hA : 1 < A) (hAC : A < C) (hgcd : Int.gcd A C = 1)
    (hchain : ∀ j, 1 ≤ j → j ≤ K → A * q j - C * q (j - 1) = d) :
    A ^ K ∣ (C - A) * q 0 + d ∧
      ((∀ j ≤ K, q j = q 0) ∨ A ^ K ≤ |(C - A) * q 0 + d|) := by
  have hcop : IsCoprime A C := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  refine ⟨dvd_e0_of_gcd hgcd hchain, ?_⟩
  rcases dichotomy hA hcop hchain with h0 | hbound
  · exact Or.inl (eq_of_e0_eq_zero hA hAC hchain h0)
  · exact Or.inr hbound

/-- The f12927 corollary: every chain `81 * q j - 2048 * q (j - 1) = 194`
has exponential bottom `81 ^ K ≤ |1967 * q 0 + 194|`, for every `K`;
the fixed-point case is impossible since `1967 ∤ 194`. -/
theorem f12927_bottom {q : ℕ → ℤ} {K : ℕ}
    (hchain : ∀ j, 1 ≤ j → j ≤ K → 81 * q j - 2048 * q (j - 1) = 194) :
    81 ^ K ≤ |1967 * q 0 + 194| := by
  have hcop : IsCoprime (81 : ℤ) 2048 := by
    rw [Int.isCoprime_iff_gcd_eq_one]; decide
  rcases dichotomy (by norm_num) hcop hchain with h0 | hbound
  · unfold e at h0
    omega
  · exact hbound

#print axioms step
#print axioms pow_eq
#print axioms dvd_e0
#print axioms dvd_e0_of_gcd
#print axioms dichotomy
#print axioms e0_eq_zero_iff
#print axioms eq_of_e0_eq_zero
#print axioms affine_chain_dichotomy
#print axioms f12927_bottom

end CollatzConjecture.AffineSelfChainDichotomy
