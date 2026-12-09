import Collatz.Community.Ledger.RunGrowth14424Matrix

/-! Negative resolution of existing task B08, not a new Collatz bound.
The impossible 1% target was first diagnosed in prior B08 handoffs.
The imported matrix belongs to its existing N05 author. Pure weights are
the specified source277 kind1/tier2/uncapped row, lifted by its accepted
31-to-29 parent map. This file checks their finite numbers and the conflict
between the requested constants. No analytic Collatz input is assumed.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace CollatzConjecture.B08PenaltyTarget

abbrev W := RunGrowth14424.W
def pureV : Fin 29 → ℕ := ![1216185733322, 1210979168012, 1208715241941, 1203678637410, 1201016473698, 1191895821714, 1182760809916, 1173991391885, 1167656209343, 1162248409998, 1155342627397, 1146134917264, 1136927207130, 1128584925677, 1129556537751, 1129499288896, 1127749207116, 1119193732051, 1118845202875, 1118831825692, 1116469074431, 1113434444957, 1109131714460, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776]
def parent : Fin 31 → Fin 29 := ![0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]
def V (i : Fin 31) : ℕ := pureV (parent i)
def N : ℕ := 11123205013380991727753725
def D : ℕ := 11017137294247022827667456
noncomputable def q : ℝ := (N : ℝ)/D
noncomputable def ratio (i j : Fin 31) : ℝ :=
  ((W i j*V j*100000 : ℕ) : ℝ)/((2^40*143291*V i : ℕ) : ℝ)

theorem finite_certificate :
    (∀ i : Fin 31, 0 < V i) ∧
    (∀ i j : Fin 31,
      W i j*V j*100000*D ≤ 2^40*143291*V i*N) ∧
    W 20 6*V 6*100000*D = 2^40*143291*V 20*N ∧
    W 20 7*V 7*100000*D = 2^40*143291*V 20*N ∧
    D < N ∧ 99*N < 100*D := by
  decide +kernel

theorem ratio_le_q (i j : Fin 31) : ratio i j ≤ q := by
  have hpos : (0 : ℝ) < ((2^40*143291*V i : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (2:ℕ)^40*143291*V i by
      have := finite_certificate.1 i
      positivity)
  have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  apply (div_le_div_iff₀ hpos hD).mpr
  have hh := finite_certificate.2.1 i j
  exact_mod_cast (by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hh)

theorem critical_ratio : ratio 20 6 = q := by
  norm_num [ratio, q, N, D, W, RunGrowth14424.W, V, pureV, parent]

theorem one_lt_q : (1 : ℝ) < q := by norm_num [q, N, D]
theorem ninety_nine_percent_lt_one : (99:ℝ)/100*q < 1 := by
  norm_num [q, N, D]

/-- The target is impossible even if stronger existing data lower L_old.
It does not assert that actual anomalous trajectories violate a growth bound. -/
theorem impossible_target {L_old L_new : ℝ} (hOld : L_old ≤ q)
    (hLower : 1 ≤ L_new) (hUpper : L_new ≤ (99:ℝ)/100*L_old) : False := by
  have hq := ninety_nine_percent_lt_one
  nlinarith

theorem no_requested_constant {L_old : ℝ} (hOld : L_old ≤ q) :
    ¬∃ L_new : ℝ, 1 ≤ L_new ∧ L_new ≤ (99:ℝ)/100*L_old := by
  rintro ⟨L_new, hLower, hUpper⟩
  exact impossible_target hOld hLower hUpper

#print axioms finite_certificate
#print axioms ratio_le_q
#print axioms critical_ratio
#print axioms no_requested_constant

end CollatzConjecture.B08PenaltyTarget
