import Collatz.Community.Ledger.PacketPriceCore

/-!
# Starting coordinates of one real size are independent modulo smaller sizes

Mathematics: anton (n-0cc5c6763d, §3: "Every `i = 0` coordinate is selected. In fact a
nonzero combination of them of the same weight retains that weight by (5) ... Smaller-weight
terms cannot supply this combination."), checked by joshuaalsalihi (n-e761b10615).
Lean: lean-183. Relative to `SubspaceHyp` (explicit hypothesis, NOT an axiom).

`level_indep`: let the units `U^t` (`t ∈ T`) be linearly independent as functions along the
ultrafilter, and let every `Y₀ U^t` (`t ∈ T`) have real size `e^{(c ± o(1))L}`. If a fixed
combination `∑_{t∈T} f₁(t) Y₀ U^t` agrees eventually with a fixed combination of functions of
size `≤ e^{(c - gap + o(1))L}`, then `f₁ = 0` on `T`. This is exactly the hypothesis of
`greedy` (`PacketPriceGreedy`) for the starting coordinates, via `noLoss`.

No sorry, no axiom, no native_decide.
-/

noncomputable section
open Filter Topology
open scoped BigOperators

namespace PacketWindow
namespace Price

open Setup

theorem level_indep (hsub : SubspaceHyp) (F : Ultrafilter ℕ) {L : ℕ → ℝ}
    (hL : Tendsto L (F : Filter ℕ) atTop) {k : ℕ} (a b : Fin k → ℕ → ℤ) (A : ℝ)
    (hab : ∀ᶠ n in (F : Filter ℕ), ∀ j, |(a j n : ℝ)| ≤ A * L n ∧ |(b j n : ℝ)| ≤ A * L n)
    (Y0 : ℕ → ℤ) (hY0 : ∀ n, 1 ≤ Y0 n) (T : Finset (Fin k → ℤ))
    (hT : ∀ c : (Fin k → ℤ) → ℚ,
      (∀ᶠ n in (F : Filter ℕ), ∑ t ∈ T, c t * Uf a b t n = 0) → ∀ t ∈ T, c t = 0)
    (lam : ℝ) (hlam : ∀ t ∈ T, ∀ δ > 0, ∀ᶠ n in (F : Filter ℕ),
      Real.exp ((lam - δ) * L n) ≤ |(((Y0 n : ℚ) * Uf a b t n : ℚ) : ℝ)|)
    {ι' : Type} (P : Finset ι') (h : ι' → ℕ → ℚ) (gap : ℝ) (hgap : 0 < gap)
    (hP : ∀ p ∈ P, ∀ δ > 0, ∀ᶠ n in (F : Filter ℕ),
      |((h p n : ℚ) : ℝ)| ≤ Real.exp ((lam - gap + δ) * L n))
    (f1 : (Fin k → ℤ) → ℚ) (f2 : ι' → ℚ)
    (heq : ∀ᶠ n in (F : Filter ℕ),
      ∑ t ∈ T, f1 t * ((Y0 n : ℚ) * Uf a b t n) = ∑ p ∈ P, f2 p * h p n) :
    ∀ t ∈ T, f1 t = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨ts, htsT, hts⟩ := hcon
  set T' := T.filter (fun t => f1 t ≠ 0) with hT'
  have htsT' : ts ∈ T' := Finset.mem_filter.mpr ⟨htsT, hts⟩
  -- integer coefficients
  set D : ℕ := ∏ t ∈ T', (f1 t).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun t _ => (f1 t).den_pos
  have hint : ∀ t ∈ T', ∃ z : ℤ, (z : ℚ) = f1 t * D := by
    intro t ht
    refine ⟨(f1 t).num * ∏ t' ∈ T'.erase t, ((f1 t').den : ℤ), ?_⟩
    rw [hD, ← Finset.mul_prod_erase T' _ ht]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  choose! cz hcz using hint
  let ι := {t // t ∈ T'}
  let α : ι → ℕ → ℤ := fun t n => ∑ j, t.1 j * a j n
  let β : ι → ℕ → ℤ := fun t n => ∑ j, t.1 j * b j n
  set Kt : ℝ := ∑ t ∈ T, ∑ j, |(t j : ℝ)| with hKt
  have hKt0 : 0 ≤ Kt := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL0 : ∀ᶠ n in (F : Filter ℕ), 0 ≤ L n := hL.eventually (eventually_ge_atTop 0)
  have hK : ∀ᶠ n in (F : Filter ℕ), ∀ i : ι,
      |(α i n : ℝ)| ≤ (Kt * |A|) * L n ∧ |(β i n : ℝ)| ≤ (Kt * |A|) * L n := by
    filter_upwards [hab, hL0] with n hn hl
    intro i
    have hsub' : ∑ j, |(i.1 j : ℝ)| ≤ Kt :=
      Finset.single_le_sum (f := fun t => ∑ j, |(t j : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_filter.mp i.2).1
    have hAA : A * L n ≤ |A| * L n := mul_le_mul_of_nonneg_right (le_abs_self A) hl
    have key : ∀ e : Fin k → ℕ → ℤ, (∀ j, |(e j n : ℝ)| ≤ A * L n) →
        |((∑ j, i.1 j * e j n : ℤ) : ℝ)| ≤ (Kt * |A|) * L n := by
      intro e he
      push_cast
      calc |∑ j, (i.1 j : ℝ) * (e j n : ℝ)| ≤ ∑ j, |(i.1 j : ℝ) * (e j n : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |(i.1 j : ℝ)| * (|A| * L n) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((he j).trans hAA) (abs_nonneg _)
        _ = (∑ j, |(i.1 j : ℝ)|) * (|A| * L n) := by rw [Finset.sum_mul]
        _ ≤ Kt * (|A| * L n) :=
            mul_le_mul_of_nonneg_right hsub' (mul_nonneg (abs_nonneg _) hl)
        _ = _ := by ring
    exact ⟨key a fun j => (hn j).1, key b fun j => (hn j).2⟩
  have hind : ∀ c : ι → ℚ,
      (∀ᶠ n in (F : Filter ℕ), ∑ i, c i * u23 (α i n) (β i n) = 0) → c = 0 := by
    intro c hc
    let c' : (Fin k → ℤ) → ℚ := fun t => if ht : t ∈ T' then c ⟨t, ht⟩ else 0
    have := hT c' (by
      filter_upwards [hc] with n hn
      rw [← hn, ← Finset.sum_filter_add_sum_filter_not T (fun t => f1 t ≠ 0)]
      have h0 : ∑ t ∈ T.filter (fun t => ¬ f1 t ≠ 0), c' t * Uf a b t n = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have : t ∉ T' := by
          simp only [hT', Finset.mem_filter] at ht ⊢; tauto
        simp [c', this]
      rw [h0, add_zero, ← hT', ← Finset.sum_coe_sort T']
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [c', i.2, Uf, α, β])
    funext i
    have := this i.1 (Finset.mem_filter.mp i.2).1
    simpa [c', i.2] using this
  have hc0 : ∀ i : ι, cz i.1 ≠ 0 := by
    intro i h0
    have := hcz i.1 i.2
    rw [h0] at this
    push_cast at this
    have hne : f1 i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
    have : f1 i.1 * D = 0 := this.symm
    rcases mul_eq_zero.mp this with h | h
    · exact hne h
    · exact absurd h (by exact_mod_cast hDpos.ne')
  set δ : ℝ := gap / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hNL := noLoss hsub F hL α β (Kt * |A|) hK hind (fun i => cz i.1) hc0 ⟨ts, htsT'⟩ δ hδ0
  -- the upper bound for the right side
  set C2 : ℝ := ∑ p ∈ P, |((f2 p : ℚ) : ℝ)| with hC2
  have hup : ∀ᶠ n in (F : Filter ℕ), |((∑ p ∈ P, f2 p * h p n : ℚ) : ℝ)| ≤
      C2 * Real.exp ((lam - gap + δ) * L n) := by
    filter_upwards [(Finset.eventually_all P).mpr fun p hp => hP p hp δ hδ0] with n hn
    push_cast
    calc _ ≤ ∑ p ∈ P, |((f2 p : ℚ) : ℝ) * ((h p n : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, |((f2 p : ℚ) : ℝ)| * Real.exp ((lam - gap + δ) * L n) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hn p hp) (abs_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hbig : ∀ᶠ n in (F : Filter ℕ), (D : ℝ) * C2 < Real.exp (δ * L n) := by
    have : Tendsto (fun n => δ * L n) (F : Filter ℕ) atTop := hL.const_mul_atTop hδ0
    filter_upwards [this.eventually (eventually_gt_atTop (Real.log (D * C2 + 1)))] with n hn
    have h1 : (D : ℝ) * C2 < D * C2 + 1 := by linarith
    have h2 : (0 : ℝ) < D * C2 + 1 := by positivity
    calc (D : ℝ) * C2 < D * C2 + 1 := h1
      _ = Real.exp (Real.log (D * C2 + 1)) := (Real.exp_log h2).symm
      _ < _ := Real.exp_lt_exp.mpr hn
  obtain ⟨n, hn, hen, hupn, hlo, hbg, hl⟩ :=
    (hNL.and (heq.and (hup.and ((hlam ts htsT δ hδ0).and (hbig.and hL0))))).exists
  -- relate the noLoss sum to the left side
  have hsumeq : (∑ i : ι, (cz i.1 : ℚ) * u23 (α i n) (β i n)) * (Y0 n : ℚ) =
      D * ∑ t ∈ T, f1 t * ((Y0 n : ℚ) * Uf a b t n) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun t => f1 t ≠ 0)]
    have h0 : ∑ t ∈ T.filter (fun t => ¬ f1 t ≠ 0), f1 t * ((Y0 n : ℚ) * Uf a b t n) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        simp only [Finset.mem_filter, ne_eq, not_not] at ht; simp [ht.2]
    rw [h0, add_zero, ← hT', ← Finset.sum_coe_sort T', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcz i.1 i.2]
    simp only [Uf, α, β]
    ring
  rw [hen] at hsumeq
  have hY0pos : (1 : ℝ) ≤ (Y0 n : ℝ) := by exact_mod_cast hY0 n
  have hczts : (1 : ℝ) ≤ |((cz ts : ℤ) : ℝ)| := by
    have := hc0 ⟨ts, htsT'⟩
    exact_mod_cast Int.one_le_abs this
  -- lower bound: e^{-δL} |c_{ts} U_{ts}| Y₀ < |∑ c U| Y₀ = D |∑ f₂ h|
  have hlow : Real.exp (-(δ * L n)) * Real.exp ((lam - δ) * L n) <
      (D : ℝ) * |((∑ p ∈ P, f2 p * h p n : ℚ) : ℝ)| := by
    have e1 : |((∑ i : ι, (cz i.1 : ℚ) * u23 (α i n) (β i n) : ℚ) : ℝ)| * (Y0 n : ℝ) =
        (D : ℝ) * |((∑ p ∈ P, f2 p * h p n : ℚ) : ℝ)| := by
      have hY0r : (0 : ℝ) < (Y0 n : ℝ) := by linarith
      calc _ = |(((∑ i : ι, (cz i.1 : ℚ) * u23 (α i n) (β i n)) * (Y0 n : ℚ) : ℚ) : ℝ)| := by
            rw [Rat.cast_mul, abs_mul, Rat.cast_intCast, abs_of_pos hY0r]
        _ = |((D * ∑ p ∈ P, f2 p * h p n : ℚ) : ℝ)| := by rw [hsumeq]
        _ = _ := by
            rw [Rat.cast_mul, abs_mul, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [← e1]
    have hlo' : Real.exp ((lam - δ) * L n) ≤
        |(((cz ts : ℚ) * u23 (α ⟨ts, htsT'⟩ n) (β ⟨ts, htsT'⟩ n) : ℚ) : ℝ)| * (Y0 n : ℝ) := by
      have hu : Uf a b ts n = u23 (α ⟨ts, htsT'⟩ n) (β ⟨ts, htsT'⟩ n) := rfl
      have hY0r : (0 : ℝ) < (Y0 n : ℝ) := by linarith
      calc Real.exp ((lam - δ) * L n) ≤ |(((Y0 n : ℚ) * Uf a b ts n : ℚ) : ℝ)| := hlo
        _ = (Y0 n : ℝ) * |((u23 (α ⟨ts, htsT'⟩ n) (β ⟨ts, htsT'⟩ n) : ℚ) : ℝ)| := by
            rw [hu, Rat.cast_mul, abs_mul, Rat.cast_intCast, abs_of_pos hY0r]
        _ ≤ _ := by
            rw [Rat.cast_mul, abs_mul, Rat.cast_intCast]
            have := mul_le_mul_of_nonneg_right hczts (mul_nonneg
              (abs_nonneg ((u23 (α ⟨ts, htsT'⟩ n) (β ⟨ts, htsT'⟩ n) : ℚ) : ℝ)) hY0r.le)
            linarith
    calc Real.exp (-(δ * L n)) * Real.exp ((lam - δ) * L n)
        ≤ Real.exp (-(δ * L n)) *
          (|(((cz ts : ℚ) * u23 (α ⟨ts, htsT'⟩ n) (β ⟨ts, htsT'⟩ n) : ℚ) : ℝ)| * (Y0 n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlo' (Real.exp_pos _).le
      _ = (Real.exp (-(δ * L n)) *
          |(((cz ts : ℚ) * u23 (α ⟨ts, htsT'⟩ n) (β ⟨ts, htsT'⟩ n) : ℚ) : ℝ)|) * (Y0 n : ℝ) := by
          ring
      _ < _ := mul_lt_mul_of_pos_right hn (by linarith)
  have hfin : (D : ℝ) * |((∑ p ∈ P, f2 p * h p n : ℚ) : ℝ)| ≤
      (D : ℝ) * C2 * Real.exp ((lam - gap + δ) * L n) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hupn (by positivity)
  have hcomb := hlow.trans_le hfin
  rw [← Real.exp_add] at hcomb
  have e2 : Real.exp ((lam - gap + δ) * L n) =
      Real.exp (-(δ * L n) + (lam - δ) * L n) * Real.exp (-(δ * L n)) := by
    rw [← Real.exp_add]; congr 1; rw [hδ]; ring
  rw [e2] at hcomb
  have hpos := Real.exp_pos (-(δ * L n) + (lam - δ) * L n)
  have h3 : 1 < (D : ℝ) * C2 * Real.exp (-(δ * L n)) := by
    by_contra hh
    push_neg at hh
    have := mul_le_mul_of_nonneg_left hh hpos.le
    nlinarith
  have h4 : (D : ℝ) * C2 * Real.exp (-(δ * L n)) < 1 := by
    have := mul_lt_mul_of_pos_right hbg (Real.exp_pos (-(δ * L n)))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  linarith

end Price
end PacketWindow

end
