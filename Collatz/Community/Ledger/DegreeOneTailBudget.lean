import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace DegreeOneTailBudget

open Filter Topology

/-- Degree-one norm comparison (n-8467a5ad93 §1): with `R = U / u ≥ 1`,
`max λ |6r/u - λ| ≤ (2R - 1) * max λ |6r/U - λ|`. -/
theorem norm_bound {lam U u r : ℝ} (hlam : 0 < lam) (hu : 0 < u) (hUu : u ≤ U) :
    max lam |6 * r / u - lam| ≤ (2 * (U / u) - 1) * max lam |6 * r / U - lam| := by
  set R : ℝ := U / u with hRdef
  set B : ℝ := max lam |6 * r / U - lam| with hBdef
  have hU : 0 < U := hu.trans_le hUu
  have hR1 : 1 ≤ R := by
    rw [hRdef, le_div_iff₀ hu]; linarith
  have hBge : lam ≤ B := le_max_left _ _
  have hBabs : |6 * r / U - lam| ≤ B := le_max_right _ _
  have hBpos : 0 < B := hlam.trans_le hBge
  have key : 6 * r / u - lam = R * (6 * r / U - lam) + (R - 1) * lam := by
    rw [hRdef]; field_simp; ring
  have habs : |6 * r / u - lam| ≤ (2 * R - 1) * B := by
    rw [key]
    calc |R * (6 * r / U - lam) + (R - 1) * lam|
        ≤ |R * (6 * r / U - lam)| + |(R - 1) * lam| := abs_add_le _ _
      _ = R * |6 * r / U - lam| + (R - 1) * lam := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ R),
            abs_of_nonneg (by linarith : (0:ℝ) ≤ R - 1), abs_of_pos hlam]
      _ ≤ R * B + (R - 1) * B := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hBabs (by linarith)
          · exact mul_le_mul_of_nonneg_left hBge (by linarith)
      _ = (2 * R - 1) * B := by ring
  apply max_le
  · calc lam ≤ B := hBge
      _ = 1 * B := by ring
      _ ≤ (2 * R - 1) * B :=
          mul_le_mul_of_nonneg_right (by linarith) hBpos.le
  · exact habs

/-- Coefficient lower bound (n-8467a5ad93 §1): if `∑ a = λ`,
`0 ≤ Δ ≤ H`, `H > 0` and `∑ a * Δ = 3r`, then
`max λ |6r/H - λ| ≤ ∑ |a|`. -/
theorem coeff_bound {ι : Type*} (s : Finset ι) (a Δ : ι → ℝ) {lam H r : ℝ}
    (hH : 0 < H) (hsum : ∑ j ∈ s, a j = lam)
    (hΔ0 : ∀ j ∈ s, 0 ≤ Δ j) (hΔH : ∀ j ∈ s, Δ j ≤ H)
    (hmom : ∑ j ∈ s, a j * Δ j = 3 * r) :
    max lam |6 * r / H - lam| ≤ ∑ j ∈ s, |a j| := by
  set p : ℝ := ∑ j ∈ s, max (a j) 0 with hpdef
  set n : ℝ := ∑ j ∈ s, max (-a j) 0 with hndef
  have habs_eq : ∀ j, |a j| = max (a j) 0 + max (-a j) 0 := by
    intro j
    rcases le_total 0 (a j) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  have ha_eq : ∀ j, a j = max (a j) 0 - max (-a j) 0 := by
    intro j
    rcases le_total 0 (a j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hL : ∑ j ∈ s, |a j| = p + n := by
    rw [hpdef, hndef, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => habs_eq j
  have hpn : p - n = lam := by
    have : ∑ j ∈ s, a j = p - n := by
      rw [hpdef, hndef, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => ha_eq j
    rw [hsum] at this; exact this.symm
  have hupper : 3 * r ≤ p * H := by
    rw [← hmom, hpdef, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rcases le_total 0 (a j) with h | h
    · rw [max_eq_left h]
      exact mul_le_mul_of_nonneg_left (hΔH j hj) h
    · rw [max_eq_right h]
      have : a j * Δ j ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (hΔ0 j hj)
      linarith
  have hlower : -n * H ≤ 3 * r := by
    rw [← hmom, neg_mul, hndef, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rcases le_total 0 (a j) with h | h
    · rw [max_eq_right (by linarith : -a j ≤ 0)]
      have : 0 ≤ a j * Δ j := mul_nonneg h (hΔ0 j hj)
      linarith
    · rw [max_eq_left (by linarith : (0:ℝ) ≤ -a j)]
      have h1 : a j * H ≤ a j * Δ j :=
        mul_le_mul_of_nonpos_left (hΔH j hj) h
      linarith
  have hp0 : 0 ≤ p :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  have hn0 : 0 ≤ n :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  rw [hL]
  have h6up : 6 * r / H ≤ 2 * p := by
    rw [div_le_iff₀ hH]; nlinarith [hupper]
  have h6lo : -2 * n ≤ 6 * r / H := by
    rw [le_div_iff₀ hH]; nlinarith [hlower]
  apply max_le
  · linarith
  · rw [abs_le]; constructor <;> linarith

/-- Tail of a sequence. -/
noncomputable def tail (u : ℕ → ℝ) (i : ℕ) : ℝ := ∑' m, u (i + m)

theorem tail_eq (u : ℕ → ℝ) (hu : Summable u) (i : ℕ) :
    tail u i = u i + tail u (i + 1) := by
  have hshift : Summable fun m => u (i + m) := by
    simpa [add_comm] using (summable_nat_add_iff i).mpr hu
  have h := hshift.tsum_eq_zero_add
  rw [tail, tail, h]
  simp only [add_zero]
  congr 1
  apply tsum_congr
  intro m
  congr 1
  omega

theorem tail_nonneg (u : ℕ → ℝ) (hu0 : ∀ i, 0 ≤ u i) (i : ℕ) :
    0 ≤ tail u i :=
  tsum_nonneg fun m => hu0 _

theorem tail_pos (u : ℕ → ℝ) (hu : Summable u) (hu0 : ∀ i, 0 < u i) (i : ℕ) :
    0 < tail u i := by
  rw [tail_eq u hu i]
  have := tail_nonneg u (fun j => (hu0 j).le) (i + 1)
  linarith [hu0 i]

/-- Cofinal selection (n-8467a5ad93 §2): for positive summable `u` with tails
`U i` and `W i ≥ U i`, `(i+1) * W i → 0`, some increasing subsequence has
`W i * U i / u i → 0`. -/
theorem cofinal_subseq (u W : ℕ → ℝ) (hu : Summable u)
    (hu0 : ∀ i, 0 < u i) (hW : ∀ i, tail u i ≤ W i)
    (hlim : Tendsto (fun i : ℕ => ((i : ℝ) + 1) * W i) atTop (nhds 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => W (φ k) * tail u (φ k) / u (φ k)) atTop (nhds 0) := by
  -- Good indices are infinite.
  set good : Set ℕ := {i | 1 / ((i : ℝ) + 2) ≤ u i / tail u i} with hgooddef
  have hgood_inf : good.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    -- For i ≥ N, i is bad: (i+2) * tail (i+1) > (i+1) * tail i.
    have hbad : ∀ i ≥ N + 1, ((i : ℝ) + 1) * tail u i < ((i : ℝ) + 2) * tail u (i + 1) := by
      intro i hi
      have hnot : i ∉ good := by
        intro hmem
        have hleN := hN hmem; omega
      have hlt : u i / tail u i < 1 / ((i : ℝ) + 2) := by
        by_contra h
        exact hnot (by simpa [hgooddef] using not_lt.mp h)
      have hUpos := tail_pos u hu hu0 i
      have hi2 : (0:ℝ) < i + 2 := by positivity
      rw [div_lt_div_iff₀ hUpos hi2] at hlt
      have htail := tail_eq u hu i
      nlinarith [hlt, htail, hu0 i, hUpos]
    -- Hence (i+1) * tail i ≥ (N+1) * tail N > 0 for i ≥ N.
    have hmono : ∀ i ≥ N + 1, ((N : ℝ) + 2) * tail u (N + 1) ≤ ((i : ℝ) + 1) * tail u i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
          have hcast : ((N : ℝ) + 2) = (((N + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
          rw [hcast]
      | succ k hk ih =>
          have hb := hbad k hk
          have hk2 : (0:ℝ) < k + 2 := by positivity
          have hstep : ((k : ℝ) + 1) * tail u k
              ≤ (((k + 1 : ℕ) : ℝ) + 1) * tail u (k + 1) := by
            push_cast
            linarith [hb]
          exact le_trans ih hstep
    have hpos : 0 < ((N : ℝ) + 2) * tail u (N + 1) := by
      have h1 := tail_pos u hu hu0 (N + 1)
      have h2 : (0:ℝ) < (N : ℝ) + 2 := by positivity
      exact mul_pos h2 h1
    -- But (i+1) * tail i ≤ (i+1) * W i → 0, contradiction.
    have hle : ∀ i ≥ N + 1, ((N : ℝ) + 2) * tail u (N + 1) ≤ ((i : ℝ) + 1) * W i := by
      intro i hi
      refine le_trans (hmono i hi) ?_
      apply mul_le_mul_of_nonneg_left (hW i)
      positivity
    have hlim' := hlim.eventually (Iio_mem_nhds hpos)
    rw [eventually_atTop] at hlim'
    obtain ⟨M, hM⟩ := hlim'
    set K : ℕ := max (N + 1) M with hKdef
    have h1 := hle K (le_max_left _ _)
    have h2 : ((K : ℝ) + 1) * W K < ((N : ℝ) + 2) * tail u (N + 1) :=
      hM K (le_max_right _ _)
    linarith
  refine ⟨Nat.nth (· ∈ good), Nat.nth_strictMono hgood_inf, ?_⟩
  have hmem : ∀ k, Nat.nth (· ∈ good) k ∈ good :=
    fun k => Nat.nth_mem_of_infinite hgood_inf k
  have hbound : ∀ k, W (Nat.nth (· ∈ good) k) * tail u (Nat.nth (· ∈ good) k)
      / u (Nat.nth (· ∈ good) k)
      ≤ 2 * (((Nat.nth (· ∈ good) k : ℝ) + 1) * W (Nat.nth (· ∈ good) k)) := by
    intro k
    set i := Nat.nth (· ∈ good) k with hidef
    have hg : 1 / ((i : ℝ) + 2) ≤ u i / tail u i := hmem k
    have hUpos := tail_pos u hu hu0 i
    have hWpos : 0 < W i := hUpos.trans_le (hW i)
    have hi2 : (0:ℝ) < i + 2 := by positivity
    rw [div_le_div_iff₀ hi2 hUpos] at hg
    -- tail i / u i ≤ i + 2
    have hratio : tail u i / u i ≤ i + 2 := by
      rw [div_le_iff₀ (hu0 i)]
      nlinarith [hg, hu0 i, hUpos]
    have h1 : W i * tail u i / u i ≤ W i * (i + 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hratio hWpos.le
    have h2 : W i * ((i : ℝ) + 2) ≤ 2 * (((i : ℝ) + 1) * W i) := by
      have hi1 : (1:ℝ) ≤ i + 1 := by
        have : (0:ℝ) ≤ i := by exact_mod_cast Nat.zero_le i
        linarith
      nlinarith [hWpos, hi1, mul_nonneg hWpos.le (show (0:ℝ) ≤ i by exact_mod_cast Nat.zero_le i)]
    exact le_trans h1 h2
  have hnonneg : ∀ k, 0 ≤ W (Nat.nth (· ∈ good) k) * tail u (Nat.nth (· ∈ good) k)
      / u (Nat.nth (· ∈ good) k) := by
    intro k
    have hUpos := tail_pos u hu hu0 (Nat.nth (· ∈ good) k)
    have hWpos : 0 < W (Nat.nth (· ∈ good) k) :=
      hUpos.trans_le (hW _)
    exact div_nonneg (mul_nonneg hWpos.le hUpos.le) (hu0 _).le
  have hlim2 : Tendsto (fun k => 2 * (((Nat.nth (· ∈ good) k : ℝ) + 1)
      * W (Nat.nth (· ∈ good) k))) atTop (nhds 0) := by
    have hcomp : Tendsto (fun k => (((Nat.nth (· ∈ good) k : ℝ) + 1)
        * W (Nat.nth (· ∈ good) k))) atTop (nhds 0) :=
      hlim.comp ((Nat.nth_strictMono hgood_inf).tendsto_atTop)
    simpa using hcomp.const_mul 2
  exact squeeze_zero hnonneg hbound hlim2

end DegreeOneTailBudget
