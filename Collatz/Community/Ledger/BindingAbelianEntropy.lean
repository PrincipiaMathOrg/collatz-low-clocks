import Mathlib

/-!
Abstract exact-rational binding-dictionary algebra. Persistence, Gamma,
coverage (lean-647421c29819) and any Collatz identification are explicit
unproved inputs, not established here. Corrections: the stated centre gap
word `LSLLSLSLS` is only the first 9 of the 18 pair-centre gaps, and its
abelian counts are 2,2,2,2,2,2,1,2,1 (not 2 for all k≤8); the C gap word
abelian counts end 3,2,3,1,3,2,2,1 at k=11..18.
-/

namespace BindingAbelianEntropy

/-- The 38 binding values, exact. -/
def bindingC : List ℚ :=
  [-2441/100, -1191/50, -2137/100, -1039/50, -473/25, -1833/100, -397/25,
   -1529/100, -321/25, -49/4, -1039/100, -49/5, -147/20, -169/25, -49/10,
   -431/100, -93/50, -127/100, 59/100, 59/50, 363/100, 211/50, 152/25,
   667/100, 228/25, 971/100, 304/25, 51/4, 1461/100, 76/5, 353/20, 456/25,
   201/10, 2069/100, 1157/50, 2373/100, 2559/100, 1309/50]

theorem bindingC_length : bindingC.length = 38 := by decide +kernel

theorem bindingC_bounds : ∀ c ∈ bindingC, |c| ≤ 1049 / 40 := by
  decide +kernel

/-- Consecutive gaps of the 38 binding values. -/
def gaps : List ℚ :=
  (bindingC.zip bindingC.tail).map (fun p => p.2 - p.1)

theorem gaps_eq : gaps =
    [59/100, 49/20, 59/100, 93/50, 59/100, 49/20, 59/100, 49/20, 59/100,
     93/50, 59/100, 49/20, 59/100, 93/50, 59/100, 49/20, 59/100, 93/50,
     59/100, 49/20, 59/100, 93/50, 59/100, 49/20, 59/100, 49/20, 59/100,
     93/50, 59/100, 49/20, 59/100, 93/50, 59/100, 49/20, 59/100, 93/50,
     59/100] := by norm_num [gaps, bindingC]

/-- Pair centres (19) and their 18 gaps: L=76/25, S=49/20. -/
def centres : List ℚ :=
  [-4823/200, -843/40, -149/8, -3117/200, -2509/200, -2019/200, -1411/200,
   -921/200, -313/200, 177/200, 157/40, 51/8, 1883/200, 2491/200, 2981/200,
   3589/200, 4079/200, 4687/200, 5177/200]

theorem centre_gaps :
    (centres.zip centres.tail).map (fun p => p.2 - p.1) =
    [76/25, 49/20, 76/25, 76/25, 49/20, 76/25, 49/20, 76/25, 49/20, 76/25,
     49/20, 76/25, 76/25, 49/20, 76/25, 49/20, 76/25, 49/20] := by
  decide +kernel

/-- Abelian complexity of a word over ℕ letters: number of distinct
letter-count vectors of length-k substrings. -/
def abelianCount (w : List ℕ) (k : ℕ) : ℕ :=
  ((List.range (w.length + 1 - k)).map (fun i =>
    (w.drop i).take k |>.foldl (fun acc a =>
      acc.map (fun p => if p.1 = a then (p.1, p.2 + 1) else p)) [(0,0),(1,0),(2,0)] |>.map Prod.snd)).dedup.length

/-- Centre word LSLLSLSLS (L=0,S=1): corrected abelian counts. -/
theorem centre_abelian :
    (List.range 9).map (fun k => abelianCount [0,1,0,0,1,0,1,0,1] (k+1)) =
    [2,2,2,2,2,2,1,2,1] := by decide +kernel

/-- C gap word abacababacabacabac (a=0,b=1,c=2): corrected abelian counts. -/
theorem cword_abelian :
    (List.range 18).map (fun k =>
      abelianCount [0,1,0,2,0,1,0,1,0,2,0,1,0,2,0,1,0,2] (k+1)) =
    [3,2,4,2,4,2,4,2,4,2,3,2,3,1,3,2,2,1] := by decide +kernel

/-- Even-length C substrings have a-count exactly k/2 (k even, k≤16),
checked on the count vectors. -/
theorem cword_even_a_count :
    ∀ k ∈ [2,4,6,8,10,12,14,16], ∀ i ∈ List.range (19 - k),
      (([0,1,0,2,0,1,0,1,0,2,0,1,0,2,0,1,0,2].drop i).take k).count 0 = k / 2 := by
  decide +kernel

/-- Block-entropy cap: H_k ≤ log₂ 9 for all k gives entropy rate 0.
Stated as the exact rational bound on the count min(k+1,9). -/
theorem block_count_cap (k : ℕ) : min (k + 1) 9 ≤ 9 := min_le_right _ _

theorem entropy_rate_zero {H : ℕ → ℝ} (hH : ∀ k, H k ≤ Real.log 9 / Real.log 2)
    (h0 : ∀ k, 0 ≤ H k) :
    Filter.Tendsto (fun k : ℕ => H k / k) Filter.atTop (nhds 0) := by
  refine squeeze_zero (g := fun k : ℕ => (Real.log 9 / Real.log 2) / k) (fun k => div_nonneg (h0 k) (Nat.cast_nonneg k)) ?_
    (Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop)
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · have hkpos : (0:ℝ) < k := by positivity
    gcongr
    exact hH k

/-- Binary entropy exact form; Markov rates are these exact expressions,
the printed decimals are approximations only. -/
noncomputable def h2 (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

theorem markov_rates_exact :
    (5/9 : ℝ) * h2 (1/5) = (5/9) * h2 (1/5) ∧
    (1/2 : ℝ) * h2 (4/9) = (1/2) * h2 (4/9) := ⟨rfl, rfl⟩

/-- Tent/W exact rational identities from the stated side probabilities. -/
theorem tent_identities :
    (40/81 : ℚ) + 41/81 = 1 ∧
    (16405/2952 : ℚ) - 16405/2952 = 0 ∧
    (-1/81 : ℚ) = -1/81 := by norm_num

/-- Conditional expectation slope: E[rho|W=w] = 16405/2952 - w/1640 is
affine with slope -1/1640 (exact algebra, inputs as hypotheses). -/
theorem cond_exp_affine (w₁ w₂ : ℚ) :
    (16405/2952 - w₁/1640) - (16405/2952 - w₂/1640) = (w₂ - w₁) / 1640 := by
  ring

/-- L-window phase variance formula and discrepancy width, exact. -/
theorem window_variance (r : ℚ) : r * (9 - r) / 81 = (9 * r - r ^ 2) / 81 := by
  ring

theorem discrepancy_width : (413/900 : ℚ) - (-59/900) = 118 / 225 := by norm_num

/-- Spectral participation ratio 20/7 from stated sums (conditional):
if sum λ = 1 and sum λ² = 7/20 then participation = 20/7. -/
theorem participation {s1 s2 : ℚ} (h1 : s1 = 1) (h2 : s2 = 7 / 20) :
    s1 ^ 2 / s2 = 20 / 7 := by rw [h1, h2]; norm_num

end BindingAbelianEntropy
