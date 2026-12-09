import Collatz.Community.Ledger.RunGrowth14424Matrix

/-!
# Sharper exact weighted consumer on the same certified 31-state matrix

The only new finite data are the weights from refinement certificate SHA256
315f7d4595075ac00f0b24bb7956246ffcc9ef652faa6532e87640baedc1f4a3.
Its matrix, partition, parent map, seven cover trees, and Padé rates are the
same as the independently replayed original N05 refinement. The imported
accepted matrix is reused directly; no fresh matrix literal is introduced.

Formal boundary: this file proves the finite arithmetic and its consequence
for any nonnegative real path satisfying the displayed per-edge bounds.
Actual Collatz-run edge estimates still use the unchanged published paper277
inputs and independently checked complete-domain refinement. This generic
consumer alone is not a Collatz cycle exclusion or a formal analytic bridge.
-/

namespace CollatzConjecture.RunGrowth14409

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev W : Matrix (Fin 31) (Fin 31) ℕ := RunGrowth14424.W

/-- Exact positive integer Lyapunov weights from the checked certificate. -/
def V : Fin 31 → ℕ :=
  ![1394391467402311240047974416041, 1384098899353365199421067834170, 1373806331302818879101458570482, 1365985304728346299190730837343,
    1363336933502413525877299224008, 1352967425389072544294893614528, 1344000836985796089480761970186, 1343782330522235492313577554926,
    1338943507204657501156828434775, 1334409036594006875495850887261, 1329481712543895715011232282570, 1318969945174603748026051074548,
    1308458177806946141656498707822, 1297946410437654174671317499801, 1287434643069179387993950712427, 1292598118377378922435224613297,
    1294647569945887860815944316308, 1289252106400727312261379039191, 1278461179309526076591764994787, 1278461179309526076591764994787,
    1277126672412173133567941989616, 1269948377573098078583474237385, 1267650600228229401496703205376, 1267650600228229401496703205376,
    1267650600228229401496703205376, 1267650600228229401496703205376, 1267650600228229401496703205376, 1267650600228229401496703205376,
    1267650600228229401496703205376, 1267650600228229401496703205376, 1267650600228229401496703205376]

private theorem finite_checks :
    (∀ i : Fin 31, 0 < V i) ∧
    (∀ i j : Fin 31, 10000 * W i j * V j < 14409 * 2 ^ 40 * V i) ∧
    (∀ i j : Fin 31, 10 * V i ≤ 11 * V j) := by
  decide

theorem V_pos (i : Fin 31) : 0 < V i :=
  finite_checks.1 i

theorem weighted_edge (i j : Fin 31) :
    10000 * W i j * V j < 14409 * 2 ^ 40 * V i :=
  finite_checks.2.1 i j

theorem weight_oscillation (i j : Fin 31) : 10 * V i ≤ 11 * V j :=
  finite_checks.2.2 i j

/-- The old `6 → 17 → 6` cycle forces a larger constant for every old
positive-weight matrix certificate, including its optimum. -/
theorem improves_old_cycle :
    (14409 : ℕ) ^ 2 * (2 ^ 40) ^ 2 <
      10000 ^ 2 * 1665503930570 * 1510460495452 := by
  decide

/-- Real form of the exact weighted-edge inequality. -/
theorem weighted_edge_real (i j : Fin 31) :
    (V j : ℝ) * ((W i j : ℝ) / (2 : ℝ) ^ 40) ≤
      (14409 / 10000 : ℝ) * (V i : ℝ) := by
  have h : (10000 : ℝ) * (W i j : ℝ) * (V j : ℝ) ≤
      14409 * (2 : ℝ) ^ 40 * (V i : ℝ) := by
    exact_mod_cast (Nat.le_of_lt (weighted_edge i j))
  norm_num at h ⊢
  nlinarith only [h]

/-- Weighted heights contract by at most `14409/10000` at each edge. -/
theorem weighted_height_bound (height : ℕ → ℝ) (state : ℕ → Fin 31)
    (hheight : ∀ t, 0 ≤ height t)
    (hedge : ∀ t, height (t + 1) ≤
      ((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ) ^ 40) * height t)
    (k : ℕ) :
    (V (state k) : ℝ) * height k ≤
      (14409 / 10000 : ℝ) ^ k * ((V (state 0) : ℝ) * height 0) := by
  have hstep : ∀ t, (V (state (t + 1)) : ℝ) * height (t + 1) ≤
      (14409 / 10000 : ℝ) * ((V (state t) : ℝ) * height t) := by
    intro t
    have hV : (0 : ℝ) ≤ (V (state (t + 1)) : ℝ) := by positivity
    calc
      _ ≤ (V (state (t + 1)) : ℝ) *
          (((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ) ^ 40) * height t) :=
        mul_le_mul_of_nonneg_left (hedge t) hV
      _ = ((V (state (t + 1)) : ℝ) *
          ((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ) ^ 40)) * height t := by ring
      _ ≤ ((14409 / 10000 : ℝ) * (V (state t) : ℝ)) * height t :=
        mul_le_mul_of_nonneg_right
          (weighted_edge_real (state t) (state (t + 1))) (hheight t)
      _ = _ := by ring
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        _ ≤ (14409 / 10000 : ℝ) * ((V (state k) : ℝ) * height k) := hstep k
        _ ≤ (14409 / 10000 : ℝ) *
            ((14409 / 10000 : ℝ) ^ k * ((V (state 0) : ℝ) * height 0)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [pow_succ]; ring

/-- The all-run envelope, conditional only on actual per-edge estimates.
Connecting these estimates to Collatz runs is a separate formal boundary. -/
theorem height_bound (height : ℕ → ℝ) (state : ℕ → Fin 31)
    (hheight : ∀ t, 0 ≤ height t)
    (hedge : ∀ t, height (t + 1) ≤
      ((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ) ^ 40) * height t)
    (k : ℕ) :
    height k ≤ (11 / 10 : ℝ) * (14409 / 10000 : ℝ) ^ k * height 0 := by
  have hweighted := weighted_height_bound height state hheight hedge k
  have hratio : (V (state 0) : ℝ) ≤ (11 / 10 : ℝ) * (V (state k) : ℝ) := by
    have h : (10 : ℝ) * (V (state 0) : ℝ) ≤ 11 * (V (state k) : ℝ) := by
      exact_mod_cast weight_oscillation (state 0) (state k)
    linarith
  have hnonneg : 0 ≤ (14409 / 10000 : ℝ) ^ k * height 0 := by
    exact mul_nonneg (by positivity) (hheight 0)
  have hVk : (0 : ℝ) < (V (state k) : ℝ) := by exact_mod_cast V_pos (state k)
  apply (mul_le_mul_iff_right₀ hVk).mp
  calc
    _ ≤ (14409 / 10000 : ℝ) ^ k * ((V (state 0) : ℝ) * height 0) := hweighted
    _ = (V (state 0) : ℝ) * ((14409 / 10000 : ℝ) ^ k * height 0) := by ring
    _ ≤ ((11 / 10 : ℝ) * (V (state k) : ℝ)) *
          ((14409 / 10000 : ℝ) ^ k * height 0) :=
      mul_le_mul_of_nonneg_right hratio hnonneg
    _ = _ := by ring

/-- Exact comparison with the previously accepted rational rate. -/
theorem improves_previous_rate : (14409 : ℕ) * 1250 < 1803 * 10000 := by
  decide

#print axioms improves_previous_rate
#print axioms V_pos
#print axioms weighted_edge
#print axioms weight_oscillation
#print axioms improves_old_cycle
#print axioms height_bound

end CollatzConjecture.RunGrowth14409
