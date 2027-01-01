import Mathlib
import Collatz.Community.Ledger.InfiniteBranchingAntichainStopping

/-! [lean-i] Infinite-branching antichain geometric decay
(companion to lean-5644df2fdbd0; named consumer thinking-k a068
Below/noDivergentOrbit tail packaging). If child weights sum to at
most c * w u, level-n frontier and deep antichains weigh at most
c^n * w []. Abstract stopping only; identification, delta, Below
NOT established. -/

namespace InfiniteBranchingAntichainDecay

open InfiniteBranchingAntichainStopping

variable {w : List ℕ → ℝ}


/-- Geometric decay: if child weights sum to at most `c * w u` with
`0 < c`, the level-`n` frontier weighs at most `c ^ n * w []`.
Scaling `w' u = (c ^ u.length)⁻¹ * w u` reduces to `level_tsum_le`. -/
theorem level_tsum_le_pow (hw : ∀ u, 0 ≤ w u) {c : ℝ} (hc : 0 < c)
    (hchildc : ∀ u, Summable (fun k => w (u ++ [k])) ∧
      ∑' k, w (u ++ [k]) ≤ c * w u) (n : ℕ) :
    Summable (fun v : {v : List ℕ // v.length = n} => w v) ∧
      ∑' v : {v : List ℕ // v.length = n}, w v ≤ c ^ n * w [] := by
  set w' : List ℕ → ℝ := fun u => (c ^ u.length)⁻¹ * w u with hw'def
  have hw' : ∀ u, 0 ≤ w' u := fun u =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _)) (hw u)
  have hchild' : ∀ u, Summable (fun k => w' (u ++ [k])) ∧
      ∑' k, w' (u ++ [k]) ≤ w' u := by
    intro u
    have hlen : ∀ k : ℕ, (u ++ [k]).length = u.length + 1 :=
      fun k => by simp
    have hfun : (fun k => w' (u ++ [k])) =
        fun k => (c ^ (u.length + 1))⁻¹ * w (u ++ [k]) := by
      funext k
      simp [hw'def, hlen k]
    refine ⟨by rw [hfun]; exact Summable.mul_left _ (hchildc u).1, ?_⟩
    have htsum : ∑' k, w' (u ++ [k]) =
        (c ^ (u.length + 1))⁻¹ * ∑' k, w (u ++ [k]) := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun k => by simp [hw'def, hlen k])
    rw [htsum]
    calc (c ^ (u.length + 1))⁻¹ * ∑' k, w (u ++ [k])
        ≤ (c ^ (u.length + 1))⁻¹ * (c * w u) :=
          mul_le_mul_of_nonneg_left (hchildc u).2
            (inv_nonneg.mpr (pow_pos hc _).le)
      _ = w' u := by
          have hcne : c ≠ 0 := hc.ne'
          simp only [hw'def]
          rw [pow_succ, mul_inv]
          have hring : (c ^ u.length)⁻¹ * c⁻¹ * (c * w u) =
              (c ^ u.length)⁻¹ * (c⁻¹ * c) * w u := by ring
          rw [hring, inv_mul_cancel₀ hcne, mul_one]
  have h := level_tsum_le (w := w') hw' hchild' n
  have hpoint : ∀ v : {v : List ℕ // v.length = n},
      w v = c ^ n * w' v := by
    intro v
    simp only [hw'def, v.2]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hc.ne'), one_mul]
  have hw'root : w' [] = w [] := by simp [hw'def]
  refine ⟨(h.1.mul_left (c ^ n)).congr (fun v => (hpoint v).symm), ?_⟩
  have htsum : ∑' v : {v : List ℕ // v.length = n}, w v =
      c ^ n * ∑' v : {v : List ℕ // v.length = n}, w' v := by
    rw [← tsum_mul_left]
    exact tsum_congr hpoint
  rw [htsum]
  calc c ^ n * ∑' v : {v : List ℕ // v.length = n}, w' v
      ≤ c ^ n * w' [] :=
        mul_le_mul_of_nonneg_left h.2 (pow_nonneg hc.le n)
    _ = c ^ n * w [] := by rw [hw'root]

/-- Deep antichain decay: an antichain at depth at least `n` weighs
at most `c ^ n * w []` when `0 < c ≤ 1`. -/
theorem deep_antichain_tsum_le_pow (hw : ∀ u, 0 ≤ w u) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hchildc : ∀ u, Summable (fun k => w (u ++ [k])) ∧
      ∑' k, w (u ++ [k]) ≤ c * w u)
    (S : Set (List ℕ))
    (hanti : ∀ v ∈ S, ∀ x ∈ S, v ≠ x → ¬ v <+: x)
    (n : ℕ) (hdeep : ∀ v ∈ S, n ≤ v.length) :
    Summable (fun v : S => w v) ∧ ∑' v : S, w v ≤ c ^ n * w [] := by
  set w' : List ℕ → ℝ := fun u => (c ^ u.length)⁻¹ * w u with hw'def
  have hw' : ∀ u, 0 ≤ w' u := fun u =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _)) (hw u)
  have hchild' : ∀ u, Summable (fun k => w' (u ++ [k])) ∧
      ∑' k, w' (u ++ [k]) ≤ w' u := by
    intro u
    have hlen : ∀ k : ℕ, (u ++ [k]).length = u.length + 1 :=
      fun k => by simp
    have hfun : (fun k => w' (u ++ [k])) =
        fun k => (c ^ (u.length + 1))⁻¹ * w (u ++ [k]) := by
      funext k
      simp [hw'def, hlen k]
    refine ⟨by rw [hfun]; exact Summable.mul_left _ (hchildc u).1, ?_⟩
    have htsum : ∑' k, w' (u ++ [k]) =
        (c ^ (u.length + 1))⁻¹ * ∑' k, w (u ++ [k]) := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun k => by simp [hw'def, hlen k])
    rw [htsum]
    calc (c ^ (u.length + 1))⁻¹ * ∑' k, w (u ++ [k])
        ≤ (c ^ (u.length + 1))⁻¹ * (c * w u) :=
          mul_le_mul_of_nonneg_left (hchildc u).2
            (inv_nonneg.mpr (pow_pos hc _).le)
      _ = w' u := by
          have hcne : c ≠ 0 := hc.ne'
          simp only [hw'def]
          rw [pow_succ, mul_inv]
          have hring : (c ^ u.length)⁻¹ * c⁻¹ * (c * w u) =
              (c ^ u.length)⁻¹ * (c⁻¹ * c) * w u := by ring
          rw [hring, inv_mul_cancel₀ hcne, mul_one]
  have h := antichain_tsum_le_root (w := w') hw' hchild' S hanti
  have hbound : ∀ v : S, w v ≤ c ^ n * w' v := by
    intro v
    have hpow : c ^ (v : List ℕ).length ≤ c ^ n := by
      first
        | exact pow_le_pow_right_of_le_one hc.le hc1 (hdeep v v.2)
        | exact pow_le_pow_of_le_one hc.le hc1 (hdeep v v.2)
        | exact pow_le_pow_right₀ hc.le hc1 (hdeep v v.2)
    have hpoint : w v = c ^ (v : List ℕ).length * w' v := by
      simp only [hw'def]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
    rw [hpoint]
    exact mul_le_mul_of_nonneg_right hpow (hw' v)
  have hsumm : Summable (fun v : S => w v) :=
    Summable.of_nonneg_of_le (fun v => hw v) hbound (h.1.mul_left (c ^ n))
  refine ⟨hsumm, ?_⟩
  calc ∑' v : S, w v ≤ ∑' v : S, c ^ n * w' v := by
        first
          | exact tsum_le_tsum hbound
          | exact tsum_le_tsum (fun v => hbound v)
          | exact Summable.tsum_le_tsum hbound hsumm (h.1.mul_left (c ^ n))
          | exact tsum_le_tsum hbound hsumm (h.1.mul_left (c ^ n))
    _ = c ^ n * ∑' v : S, w' v := tsum_mul_left
    _ ≤ c ^ n * w [] := by
        have hw'root : w' [] = w [] := by simp [hw'def]
        rw [← hw'root]
        exact mul_le_mul_of_nonneg_left h.2 (pow_nonneg hc.le n)

end InfiniteBranchingAntichainDecay
