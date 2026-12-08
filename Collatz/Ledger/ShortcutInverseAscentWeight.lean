import Collatz.Ledger.FiniteSyracuseLegality

/-! # A uniform weight loss on increasing inverse odd branches -/

namespace CollatzConjecture

open Erdos1135.Tao Finset

private theorem exists_nonunit_ascent_exponent (y : ℕ) (hy : y % 3 = 1) :
    ∃ e : ℕ+, 2 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 6 ∧ (2^(e : ℕ) * y) % 9 = 1 := by
  have htable : ∀ r : Fin 9, r.val % 3 = 1 →
      ∃ e : Fin 7, 2 ≤ e.val ∧ (2^e.val * r.val) % 9 = 1 := by decide
  let r : Fin 9 := ⟨y % 9, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 = 1 := by dsimp [r]; omega
  obtain ⟨e, he, hm⟩ := htable r hr
  have hcong : Nat.ModEq 9 y r.val := by simp [Nat.ModEq, r]
  refine ⟨⟨e.val, by omega⟩, he, Nat.le_of_lt_succ e.isLt, ?_⟩
  have hm' : Nat.ModEq 9 (2^e.val * r.val) 1 := by simpa [Nat.ModEq] using hm
  simpa [Nat.ModEq] using (hcong.mul_left (2^e.val)).trans hm'

/-- Any finite collection of legal unit inverse branches of exponent at least
two has total homogeneous weight uniformly below one. -/
theorem syracuse_unit_ascent_weight_le {y : ℕ} (hy : 0 < y) (S : Finset ℕ+)
    (hS : ∀ e ∈ S, 2 ≤ (e : ℕ) ∧
      ((2^(e : ℕ) * y) % 9 = 4 ∨ (2^(e : ℕ) * y) % 9 = 7)) :
    (∑ e ∈ S, 3 / (2 : ℝ)^(e : ℕ)) ≤ 61 / 64 := by
  let w := fun e : ℕ+ => 3 / (2 : ℝ)^(e : ℕ)
  let legal := fun e : ℕ+ => 3 ∣ 2^(e : ℕ) * y - 1
  let f := fun e : ℕ+ => if legal e then w e else 0
  have hw : Summable w := by
    have hm := (pmf_summable_toReal geom2PNat).mul_left (3 : ℝ)
    simpa [w, geom2PNat_apply_toReal, div_pow, one_pow, div_eq_mul_inv] using hm
  have hnonneg (e : ℕ+) : 0 ≤ f e := by dsimp [f, w]; split <;> positivity
  have hf : Summable f := Summable.of_nonneg_of_le hnonneg (fun e => by
    dsimp [f, w]
    split
    · exact le_rfl
    · positivity) hw
  have hlegal (e : ℕ+) (hm : (2^(e : ℕ) * y) % 9 = 1 ∨
      (2^(e : ℕ) * y) % 9 = 4 ∨ (2^(e : ℕ) * y) % 9 = 7) : legal e := by
    dsimp [legal]
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hSl (e : ℕ+) (he : e ∈ S) : legal e := hlegal e (Or.inr (hS e he).2)
  have hsum : (∑' e, f e) =
      3 * (if y % 3 = 0 then 0 else if y % 3 = 1 then (1 / 3 : ℝ) else 2 / 3) := by
    rw [← syracuse_legal_exponent_weight_sum y hy, ← tsum_mul_left]
    apply tsum_congr
    intro e
    change (if legal e then w e else 0) = 3 * (if legal e then 1 / (2 : ℝ)^(e : ℕ) else 0)
    by_cases he : legal e <;> simp [he, w, div_eq_mul_inv]
  have hbase : (∑ e ∈ S, w e) ≤ ∑' e, f e := by
    calc
      _ = ∑ e ∈ S, f e := sum_congr rfl (fun e he => by simp [f, hSl e he])
      _ ≤ _ := hf.sum_le_tsum S (fun e _ => hnonneg e)
  have hadd (e : ℕ+) (he : e ∉ S) (hle : legal e) :
      w e + (∑ t ∈ S, w t) ≤ ∑' t, f t := by
    calc
      _ = ∑ t ∈ insert e S, f t := by
        rw [sum_insert he, show f e = w e by simp [f, hle]]
        congr 1
        exact sum_congr rfl (fun t ht => by simp [f, hSl t ht])
      _ ≤ _ := hf.sum_le_tsum _ (fun t _ => hnonneg t)
  by_cases h0 : y % 3 = 0
  · rw [hsum, ite_eq_left h0, mul_zero] at hbase
    exact hbase.trans (by norm_num)
  · by_cases h1 : y % 3 = 1
    · obtain ⟨e, _, he6, hm⟩ := exists_nonunit_ascent_exponent y h1
      have hne : e ∉ S := by
        intro he
        have he' := (hS e he).2
        omega
      have hle := hadd e hne (hlegal e (Or.inl hm))
      rw [hsum, ite_eq_right h0, ite_eq_left h1] at hle
      have hpow : (2 : ℝ)^(e : ℕ) ≤ 64 := by
        calc
          _ ≤ (2 : ℝ)^6 := pow_le_pow_right₀ (by norm_num) he6
          _ = _ := by norm_num
      have hwmin : 3 / 64 ≤ w e :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      linarith only [hle, hwmin]
    · have h2 : y % 3 = 2 := by omega
      have hne : (1 : ℕ+) ∉ S := by
        intro he
        have he' := (hS 1 he).1
        norm_num at he'
      have hleg : legal 1 := by
        change 3 ∣ 2 * y - 1
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hle := hadd 1 hne hleg
      rw [hsum, ite_eq_right h0, ite_eq_right h1] at hle
      norm_num [w] at hle
      linarith only [hle]

#print axioms syracuse_unit_ascent_weight_le

end CollatzConjecture
