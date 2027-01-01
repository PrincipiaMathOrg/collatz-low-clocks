import Collatz.Ledger.PowerPairedLogLaurent

namespace CollatzConjecture.PowerPairedLog

/-!
Clearing a signed integral.  The monomial step follows DriftMono.scaled
in Community/Ledger/DriftMinimum.  We keep the three endpoints and a bound
on the logarithmic coefficient at the same time, with no asymptotic inputs.
-/

open MeasureTheory Real
noncomputable section

def edge (x : ℝ) := x = 6 ∨ x = 8 ∨ x = 9

lemma edge.pos {x} (h : edge x) : 0 < x := by
  rcases h with rfl | rfl | rfl <;> norm_num

variable {N : ℕ} {a x y : ℝ} {m : ℤ} {f : ℝ → ℝ}

theorem Term.clear (h : Term N a m) (hn : m ≠ 0) (hx : edge x) (hy : edge y) :
    ∃ z : ℤ, (Nat.lcmUpto N : ℝ)*(∫ t in x..y, a*t^m/t) = z := by
  obtain ⟨u,hu⟩ := h.value x hx
  obtain ⟨v,hv⟩ := h.value y hy
  have hd : m.natAbs ∣ Nat.lcmUpto N :=
    Finset.dvd_lcm (f := id) (s := Finset.Icc 1 N) (b := m.natAbs)
      (Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn,h.size⟩)
  obtain ⟨b,hb⟩ := Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr hd)
  have scale : (Nat.lcmUpto N:ℝ) = (m:ℝ)*b := by exact_mod_cast hb
  have outside := Set.notMem_uIcc_of_lt hx.pos hy.pos
  have eq : (∫ t in x..y, a*t^m/t) = ∫ t in x..y, a*t^(m-1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have nz : t ≠ 0 := fun e => outside (e ▸ ht)
    change a*t^m/t = a*t^(m-1)
    rw [zpow_sub₀ nz, zpow_one, mul_div_assoc]
  refine ⟨b*(v-u),?_⟩
  rw [eq, intervalIntegral.integral_const_mul,
    integral_zpow (Or.inr ⟨by omega,outside⟩), sub_add_cancel, Int.cast_sub, Int.cast_one,
    sub_add_cancel, scale, Int.cast_mul, Int.cast_sub, ← hv, ← hu]
  have nz : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  field_simp

theorem Rep.integ (h : Rep N f) (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t => f t / t) volume x y := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have pt : 0 < t := lt_of_lt_of_le (lt_min hx hy) ht.1
  exact ((h.cont pt.ne').div continuousAt_id pt.ne').continuousWithinAt

theorem Rep.clear (h : Rep N f) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ f (-1) ∧ ∀ x y : ℝ, edge x → edge y → ∃ z : ℤ,
      (Nat.lcmUpto N : ℝ)*((∫ t in x..y, f t / t) - c*log (y/x)) = z := by
  induction h with
  | @mono a m t =>
    by_cases z : m = 0
    · subst m
      have ha : 0 ≤ a := by simpa using t.sign
      refine ⟨a, ha, by simp, ?_⟩
      intro x y hx hy
      refine ⟨0, ?_⟩
      simp only [zpow_zero, mul_one, div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx.pos hy.pos, div_eq_mul_inv]
      simp
    refine ⟨0, le_rfl, t.sign, ?_⟩
    intro x y hx hy
    simpa only [zero_mul,sub_zero] using t.clear z hx hy
  | @add f g u v i j =>
    obtain ⟨a,ha,ha',ca⟩ := i
    obtain ⟨b,hb,hb',cb⟩ := j
    refine ⟨a+b, add_nonneg ha hb, add_le_add ha' hb', ?_⟩
    intro x y hx hy
    obtain ⟨r,hr⟩ := ca x y hx hy
    obtain ⟨s,hs⟩ := cb x y hx hy
    refine ⟨r+s, ?_⟩
    simp only [add_div]
    rw [intervalIntegral.integral_add (u.integ hx.pos hy.pos) (v.integ hx.pos hy.pos),
      Int.cast_add, ← hr, ← hs]
    ring
  | @eq f g _ e i =>
    obtain ⟨a,ha,ha',ca⟩ := i
    refine ⟨a,ha,by rwa [← e (-1) (by norm_num)],?_⟩
    intro x y hx hy
    have same : (∫ t in x..y, g t / t) = ∫ t in x..y, f t / t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have pt : 0 < t := lt_of_lt_of_le (lt_min hx.pos hy.pos) ht.1
      change g t / t = f t / t
      rw [e t pt.ne']
    rw [same]
    exact ca x y hx hy

def gap (A B : ℕ) : ℝ := A*log 2 - B*log 3

def form (A B : ℕ) (f : ℝ → ℝ) : ℝ :=
  (2*(A:ℝ)-3*B)*(∫ x in (6:ℝ)..8, f x/x) - (2*(B:ℝ)-A)*(∫ x in (8:ℝ)..9, f x/x)

theorem integer_form (h : Rep N f) (A B : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ f (-1) ∧ ∃ z : ℤ,
      (Nat.lcmUpto N : ℝ)*(form A B f - c*gap A B) = z := by
  obtain ⟨c,hc,cb,cl⟩ := h.clear
  obtain ⟨i,hi⟩ := cl 6 8 (.inl rfl) (.inr (.inl rfl))
  obtain ⟨j,hj⟩ := cl 8 9 (.inr (.inl rfl)) (.inr (.inr rfl))
  have first : log (8/6) = 2*log 2 - log 3 := by
    rw [show (8:ℝ)/6 = 2^2/3 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  have second : log (9/8) = 2*log 3 - 3*log 2 := by
    rw [show (9:ℝ)/8 = 3^2/2^3 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow, log_pow]
    norm_num
  rw [first] at hi
  rw [second] at hj
  refine ⟨c,hc,cb,(2*(A:ℤ)-3*B)*i-(2*(B:ℤ)-A)*j,?_⟩
  push_cast
  rw [← hi, ← hj]
  unfold form gap
  ring

end

#print axioms Term.clear
#print axioms Rep.integ
#print axioms Rep.clear
#print axioms integer_form
end CollatzConjecture.PowerPairedLog
