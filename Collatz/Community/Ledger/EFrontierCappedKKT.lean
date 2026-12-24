import Mathlib.Tactic

namespace CollatzConjecture.EFrontierCappedKKT

/-- Stationary perturbation coefficient from slices 170/171/174
(n-a193e5dd22, n-eed0b38572, n-4d6a0a0829). Abstract reals only;
identification of `a, b` with concrete delta bounds, persistence, and
any census/Gamma conclusion are caller hypotheses, not established here. -/
noncomputable def E (a b : ℝ) : ℝ := (10 + 10 * a) / (1 - b)

/-- Frontier demand: cutting `da, db` reaches `E ≤ T` exactly when
`10 * da + T * db ≥ frontierD a0 b0 T` (positive denominator). -/
noncomputable def frontierD (a0 b0 T : ℝ) : ℝ := 10 * a0 + T * b0 - (T - 10)

theorem frontier_iff {a0 b0 T da db : ℝ} (hden : 0 < 1 - (b0 - db)) :
    E (a0 - da) (b0 - db) ≤ T ↔ frontierD a0 b0 T ≤ 10 * da + T * db := by
  unfold E frontierD
  rw [div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Uncapped quadratic optimum. The hypotheses `0 ≤ D` and the cap bound
are essential: for `D < 0` the uncapped point is negative while `(0,0)`
is feasible with cost `0` (see `uncapped_false_without_D_nonneg`). -/
theorem uncapped_optimal {T D cap x y : ℝ} (hT : 10 < T) (hD : 0 ≤ D)
    (_hcap : T * D / (100 + T ^ 2) ≤ cap)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_hyc : y ≤ cap)
    (hfront : D ≤ 10 * x + T * y) :
    (10 * D / (100 + T ^ 2)) ^ 2 + (T * D / (100 + T ^ 2)) ^ 2 ≤ x ^ 2 + y ^ 2 := by
  have hQ : (0 : ℝ) < 100 + T ^ 2 := by positivity
  have h1 : D ^ 2 ≤ (10 * x + T * y) ^ 2 := pow_le_pow_left₀ hD hfront 2
  have heq : (10 * D / (100 + T ^ 2)) ^ 2 + (T * D / (100 + T ^ 2)) ^ 2
      = D ^ 2 / (100 + T ^ 2) := by
    field_simp
    ring
  rw [heq, div_le_iff₀ hQ]
  nlinarith [sq_nonneg (T * x - 10 * y), h1]

/-- Capped quadratic optimum (KKT point `db = cap`), when the cap binds.
Proof is the KKT multiplier identity with
`λ = ((D - T*cap)/10)/5` and `μ = (T*D - (100+T^2)*cap)/50 > 0`. -/
theorem capped_optimal {T D cap x y : ℝ} (hT : 10 < T) (hD : 0 ≤ D)
    (hcap0 : 0 ≤ cap) (hcaplt : cap < T * D / (100 + T ^ 2))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyc : y ≤ cap)
    (hfront : D ≤ 10 * x + T * y) :
    ((D - T * cap) / 10) ^ 2 + cap ^ 2 ≤ x ^ 2 + y ^ 2 := by
  have hQ : (0 : ℝ) < 100 + T ^ 2 := by positivity
  have hcapQ : cap * (100 + T ^ 2) < T * D := (lt_div_iff₀ hQ).mp hcaplt
  have hxa : 0 ≤ (D - T * cap) / 10 := by
    have h : 0 < D - T * cap := by
      nlinarith [hcapQ, hT, hD, hcap0, sq_nonneg T,
        mul_nonneg hD hcap0, mul_pos (show (0:ℝ) < T by linarith) hQ]
    linarith
  have hμ : 0 < (T * D - (100 + T ^ 2) * cap) / 50 := by
    have : (100 + T ^ 2) * cap < T * D := by linarith [hcapQ]
    linarith
  nlinarith [sq_nonneg (x - (D - T * cap) / 10), sq_nonneg (y - cap),
    mul_nonneg (show (0:ℝ) ≤ ((D - T * cap) / 10) / 5 by linarith [hxa])
      (show (0:ℝ) ≤ 10 * x + T * y - D by linarith [hfront]),
    mul_nonneg hμ.le (show (0:ℝ) ≤ cap - y by linarith [hyc])]

/-- Cap feasibility: some cuts within the caps meet the frontier demand
iff the maximal cuts do. -/
theorem cap_feasible_iff {a0 T D cap : ℝ} (hT : 10 < T)
    (ha0 : 0 ≤ a0) (hcap0 : 0 ≤ cap) :
    (∃ da db, 0 ≤ da ∧ da ≤ a0 ∧ 0 ≤ db ∧ db ≤ cap ∧ D ≤ 10 * da + T * db)
      ↔ D ≤ 10 * a0 + T * cap := by
  constructor
  · rintro ⟨da, db, hda, hdaa, hdb, hdbc, hfront⟩
    nlinarith [hfront, hdaa, hdbc, hT]
  · intro h
    exact ⟨a0, cap, ha0, le_refl a0, hcap0, le_refl cap, h⟩

/-- The capped point's `da` fits under `a0` exactly under the same
feasibility inequality. -/
theorem capped_da_le_iff {a0 T D cap : ℝ} :
    (D - T * cap) / 10 ≤ a0 ↔ D ≤ 10 * a0 + T * cap := by
  constructor <;> intro h <;> linarith

/-- Monotonicity along a fixed total budget `s`: shifting budget from
`a` to `b` increases `E`, at rate numerator `10 * (a0 + b0 + s)`.
The denominator hypothesis `b0 + t2 < 1` is essential (pole crossing
reverses the inequality; see `asym_false_without_denominator`). -/
theorem budget_mono {a0 b0 s t1 t2 : ℝ} (ht : t1 ≤ t2)
    (hpos : 0 < a0 + b0 + s) (hden : b0 + t2 < 1) :
    E (a0 + s - t1) (b0 + t1) ≤ E (a0 + s - t2) (b0 + t2) := by
  have hd1 : (0 : ℝ) < 1 - (b0 + t1) := by linarith
  have hd2 : (0 : ℝ) < 1 - (b0 + t2) := by linarith
  unfold E
  rw [div_le_iff₀ hd1, div_mul_eq_mul_div, le_div_iff₀ hd2]
  nlinarith [mul_nonneg hpos.le (show (0:ℝ) ≤ t2 - t1 by linarith [ht])]

/-- Asymmetric eps budget: all-`eb` is worst, all-`ea` is best. -/
theorem asymmetric_budget {a0 b0 s ea eb : ℝ}
    (hsum : ea + eb = s) (hea : 0 ≤ ea) (heb : 0 ≤ eb)
    (hpos : 0 < a0 + b0 + s) (hden : b0 + s < 1) :
    E (a0 + ea) (b0 + eb) ≤ E a0 (b0 + s)
      ∧ E (a0 + s) b0 ≤ E (a0 + ea) (b0 + eb) := by
  have hs : 0 ≤ s := by linarith
  have hebs : eb ≤ s := by linarith
  have hmid : a0 + ea = a0 + s - eb := by linarith
  constructor
  · have h := budget_mono (a0 := a0) (b0 := b0) (s := s) (t1 := eb) (t2 := s)
      hebs hpos hden
    rw [hmid]
    simpa using h
  · have h := budget_mono (a0 := a0) (b0 := b0) (s := s) (t1 := 0) (t2 := eb)
      heb hpos (by linarith)
    rw [hmid]
    simpa using h

/-- Robust interval frontier: uncertainty `(ea, eb)` costs exactly the
extra demand `10 * ea + T * eb` at the worst corner. -/
theorem robust_frontier {a0 b0 T a b ea eb da db : ℝ} (hT : 10 < T)
    (ha : a ≤ a0 + ea) (hb : b ≤ b0 + eb)
    (hfront : frontierD a0 b0 T + 10 * ea + T * eb ≤ 10 * da + T * db)
    (hden : 0 < 1 - (b - db)) :
    E (a - da) (b - db) ≤ T := by
  unfold E frontierD at *
  rw [div_le_iff₀ hden]
  have hbT : T * b ≤ T * (b0 + eb) :=
    mul_le_mul_of_nonneg_left hb (by linarith [hT])
  linarith [ha, hbT, hfront]

/-- Numeric instantiation at the recorded bounds (exact fractions). -/
theorem numeric_E0 :
    E (637784 / 1000000) (288366 / 1000000) = 8188920 / 355817 := by
  norm_num [E]

theorem numeric_sum :
    (637784 : ℝ) / 1000000 + 288366 / 1000000 = 18523 / 20000 := by
  norm_num

theorem numeric_D (T : ℝ) :
    frontierD (637784 / 1000000) (288366 / 1000000) T
      = 204723 / 12500 - 355817 * T / 500000 := by
  unfold frontierD
  ring

theorem numeric_T15 :
    frontierD (637784 / 1000000) (288366 / 1000000) 15 = 570333 / 100000
      ∧ 10 * (570333 / 100000 : ℝ) / (100 + 15 ^ 2) = 570333 / 3250000
      ∧ 15 * (570333 / 100000 : ℝ) / (100 + 15 ^ 2) = 1710999 / 6500000
      ∧ ((570333 / 100000 : ℝ) - 15 * (1 / 10)) / 10 = 420333 / 1000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [frontierD]

theorem numeric_T20 :
    frontierD (637784 / 1000000) (288366 / 1000000) 20 = 53629 / 25000
      ∧ 10 * (53629 / 25000 : ℝ) / (100 + 20 ^ 2) = 53629 / 1250000
      ∧ 20 * (53629 / 25000 : ℝ) / (100 + 20 ^ 2) = 53629 / 625000
      ∧ ((53629 / 25000 : ℝ) - 20 * (1 / 20)) / 10 = 114516 / 1000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [frontierD]

/-- The asymmetric-budget inequality as stated without a denominator
hypothesis is false: crossing the pole at `b = 1` reverses it. -/
theorem asym_false_without_denominator :
    ¬ E (10 + 0) (0 + 2) ≥ E (10 + 2) 0 := by
  norm_num [E]

/-- The uncapped quadratic claim as stated without `0 ≤ D` is false:
at `D = -10, T = 20` the uncapped point has positive cost while the
feasible point `(0, 0)` has cost `0`. -/
theorem uncapped_false_without_D_nonneg :
    ¬ ((10 * (-10 : ℝ) / (100 + 20 ^ 2)) ^ 2
        + (20 * (-10 : ℝ) / (100 + 20 ^ 2)) ^ 2 ≤ 0 ^ 2 + 0 ^ 2) := by
  norm_num

end CollatzConjecture.EFrontierCappedKKT
