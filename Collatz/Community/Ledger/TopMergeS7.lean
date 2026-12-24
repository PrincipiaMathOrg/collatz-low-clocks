import Mathlib

namespace CollatzConjecture.TopMergeS7

/-- Odd part of a natural number, via its 2-adic factorization.
Identification with any concrete census tower is a caller hypothesis. -/
noncomputable def oddPart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

theorem factorization_two_two_mul {x : ℕ} (hx : x ≠ 0) :
    (2 * x).factorization 2 = x.factorization 2 + 1 := by
  have h2 : (2 : ℕ).factorization 2 = 1 := by
    rw [Nat.Prime.factorization_self (by norm_num : Nat.Prime 2)]
  rw [Nat.factorization_mul (by norm_num) hx, Finsupp.add_apply, h2]
  exact add_comm 1 _

theorem oddPart_two_mul {x : ℕ} (hx : x ≠ 0) :
    oddPart (2 * x) = oddPart x := by
  unfold oddPart
  rw [factorization_two_two_mul hx, pow_succ, mul_comm (2 ^ x.factorization 2) 2]
  simp [Nat.mul_div_mul_left]

theorem oddPart_pow_two_mul {x : ℕ} (hx : x ≠ 0) :
    ∀ k : ℕ, oddPart (2 ^ k * x) = oddPart x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hne : 2 ^ k * x ≠ 0 := by positivity
      calc oddPart (2 ^ (k + 1) * x)
          = oddPart (2 * (2 ^ k * x)) := by rw [pow_succ]; ring_nf
        _ = oddPart (2 ^ k * x) := oddPart_two_mul hne
        _ = oddPart x := ih

theorem oddPart_of_odd {x : ℕ} (hx : Odd x) : oddPart x = x := by
  unfold oddPart
  have hf : x.factorization 2 = 0 := by
    by_contra hne
    have hdvd_pow : 2 ^ x.factorization 2 ∣ x := by
      rw [Nat.factorization_def]
      · exact pow_multiplicity_dvd (a := 2) (b := x)
      · norm_num
    have h2dvd : 2 ∣ x :=
      dvd_trans (dvd_pow_self 2 hne) hdvd_pow
    obtain ⟨k, hk⟩ := hx
    obtain ⟨m, hm⟩ := h2dvd
    omega
  rw [hf]
  simp

/-- Top-merge algebra at `s = 7`, abstract tower form.

The caller supplies two towers `B` (level `d`) and `B'` (level `d+2`)
satisfying the displayed top equations and the deterministic downward peel
below level `d`.  The hypothesis `3^d = 128*b+1` packages the LTE input
`v2(3^d-1)=7` with `b` the odd part; no LTE, census, segment, or
`noDivergentOrbit` identification is proved here.  Under those explicit
hypotheses the `d+2` top values are `144*b+1`, `120*b+1`, `124*b+1`, the
towers agree at level `d-1`, and peel determinism propagates the agreement
(and the peel exponents) to every level `i ≤ d-1`. -/
theorem top_merge_s7 {d b : ℕ} {B B' : ℕ → ℕ}
    (hd : 1 ≤ d) (hb : Odd b) (h3 : 3 ^ d = 128 * b + 1)
    (hBd : B d = b)
    (hBpred : B (d - 1) = oddPart (3 ^ (d - 1) - b))
    (hB'top : B' (d + 2) = oddPart (3 ^ (d + 2) - 1))
    (hB'1 : B' (d + 1) = oddPart (3 ^ (d + 1) - B' (d + 2)))
    (hB'd : B' d = (B' (d + 1) + 3 ^ d) / 2)
    (hB'pred : B' (d - 1) = oddPart (B' d + 3 ^ (d - 1)))
    (hpeel : ∀ i, 1 ≤ i → i ≤ d - 1 →
      B (i - 1) = oddPart (B i + 3 ^ (i - 1)))
    (hpeel' : ∀ i, 1 ≤ i → i ≤ d - 1 →
      B' (i - 1) = oddPart (B' i + 3 ^ (i - 1))) :
    B' (d + 2) = 144 * b + 1 ∧
    B' (d + 1) = 120 * b + 1 ∧
    B' d = 124 * b + 1 ∧
    (∀ i ≤ d - 1, B i = B' i) ∧
    (∀ i, 1 ≤ i → i ≤ d - 1 →
      (B i + 3 ^ (i - 1)).factorization 2 =
        (B' i + 3 ^ (i - 1)).factorization 2) := by
  have ht : 3 * 3 ^ (d - 1) = 128 * b + 1 := by
    have hsucc : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hd).symm
    calc 3 * 3 ^ (d - 1) = 3 ^ ((d - 1) + 1) := by rw [pow_succ]; ring
      _ = 3 ^ d := by rw [← hsucc]
      _ = 128 * b + 1 := h3
  have hbpos : 1 ≤ b := by obtain ⟨k, hk⟩ := hb; omega
  have htop : B' (d + 2) = 144 * b + 1 := by
    rw [hB'top]
    have harg : 3 ^ (d + 2) - 1 = 2 ^ 3 * (144 * b + 1) := by
      have hpow : 3 ^ (d + 2) = 9 * 3 ^ d := by rw [pow_add]; norm_num; ring
      rw [hpow, h3]; norm_num; omega
    rw [harg, oddPart_pow_two_mul (by simp) 3]
    exact oddPart_of_odd ⟨72 * b, by ring⟩
  have h1 : B' (d + 1) = 120 * b + 1 := by
    rw [hB'1, htop]
    have harg : 3 ^ (d + 1) - (144 * b + 1) = 2 * (120 * b + 1) := by
      have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
      rw [hpow, h3]; omega
    rw [harg, oddPart_two_mul (by simp)]
    exact oddPart_of_odd ⟨60 * b, by ring⟩
  have hdval : B' d = 124 * b + 1 := by
    rw [hB'd, h1, h3]
    have hnum : 120 * b + 1 + (128 * b + 1) = 2 * (124 * b + 1) := by ring
    rw [hnum, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hagree_pred : B (d - 1) = B' (d - 1) := by
    rw [hBpred, hB'pred, hdval]
    have hdiff_ne : 3 ^ (d - 1) - b ≠ 0 := by omega
    have harg : 124 * b + 1 + 3 ^ (d - 1) = 2 ^ 2 * (3 ^ (d - 1) - b) := by
      omega
    rw [harg, oddPart_pow_two_mul hdiff_ne 2]
  have hagree : ∀ i ≤ d - 1, B i = B' i := by
    intro i hi
    -- Downward induction from level `d-1`.
    have key : ∀ m, m ≤ d - 1 → B (d - 1 - m) = B' (d - 1 - m) := by
      intro m
      induction m with
      | zero => intro _; simpa using hagree_pred
      | succ m ih =>
          intro hm
          have hm' : m ≤ d - 1 := by omega
          have hprev := ih hm'
          have hi_pos : 1 ≤ d - 1 - m := by omega
          have hi_le : d - 1 - m ≤ d - 1 := by omega
          have e1 := hpeel (d - 1 - m) hi_pos hi_le
          have e2 := hpeel' (d - 1 - m) hi_pos hi_le
          have hidx : d - 1 - (m + 1) = (d - 1 - m) - 1 := by omega
          rw [hidx, e1, e2, hprev]
    have h := key (d - 1 - i) (by omega)
    have hidx : d - 1 - (d - 1 - i) = i := by omega
    rwa [hidx] at h
  refine ⟨htop, h1, hdval, hagree, ?_⟩
  intro i _ hi
  rw [hagree i hi]

end CollatzConjecture.TopMergeS7
