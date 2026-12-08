import Collatz.Community.Ledger.HV18Clock
import Collatz.Community.Ledger.HV18Cylinders

/-! No eventually capped clock potential is logarithmically regular on even one admissible residue rectangle. -/

namespace CollatzConjecture.HV18LogCore

/-- Cofinal observations under the terminal cap bound the slope even with a fixed linear error. -/
theorem slope_le_three {a C : ℝ} (hC : 0 ≤ C)
    (cof : ∀ T : ℝ, ∃ X p : ℝ, T ≤ X ∧ |p - a*X| ≤ X/8+C ∧ p ≤ (5/2)*X) :
    a ≤ 3 := by
  by_contra! ha
  obtain ⟨X, p, hX, hp, hcap⟩ := cof (8*C+1)
  have hX0 : 0 ≤ X := by linarith
  have hprod := mul_le_mul_of_nonneg_right ha.le hX0
  have hlow := (abs_le.mp hp).1
  linarith

/-- Distinct logarithmic growth rates of the endpoints conflict with the accumulated cost. -/
theorem sandwich_incompatible {a B C X Z Y p q : ℝ}
    (ha : 0 ≤ a) (ha3 : a ≤ 3) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hX : 20*B+10*C+1 ≤ X) (hZl : 3*X-B ≤ Z) (hZu : Z ≤ 3*X+B)
    (hYu : Y ≤ (7/2)*X+B) (hcost : 3*X ≤ q-p)
    (hp : |p-a*Z| ≤ Z/8+C) (hq : |q-a*Y| ≤ Y/8+C) : False := by
  have hd : Y-Z ≤ X/2+2*B := by linarith
  have hd0 : 0 ≤ X/2+2*B := by linarith
  have hprod := (mul_le_mul_of_nonneg_left hd ha).trans
    (mul_le_mul_of_nonneg_right ha3 hd0)
  have hlow := (abs_le.mp hp).1
  have hupp := (abs_le.mp hq).2
  linarith

end CollatzConjecture.HV18LogCore

namespace CollatzConjecture.HV18SandboxLogs

open RestrictedMinima

private theorem log_eight : Real.log 8 = 3*Real.log 2 := by
  have h := Real.log_pow (2:ℝ) 3
  norm_num at h ⊢
  exact h

private theorem log_nine : Real.log 9 ≤ (7/2:ℝ)*Real.log 2 := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<9^2) (by norm_num : (9:ℝ)^2 ≤ 2^7)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

/-- Actual returns to every bilateral cylinder with uniform logarithmic
height errors and arbitrarily large binary logarithmic time. -/
theorem exists_log_sandwich (S U : List Letter) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, ∃ m z y : ℕ,
      T ≤ (m:ℝ)*Real.log 2 ∧ 0 < z ∧ 0 < y ∧
      Bilateral S U z ∧ Bilateral S U y ∧ Path (U ++ List.replicate m Letter.B ++ S) z y ∧
      3*((m:ℝ)*Real.log 2)-B ≤ Real.log z ∧ Real.log z ≤ 3*((m:ℝ)*Real.log 2)+B ∧
      Real.log y ≤ (7/2:ℝ)*((m:ℝ)*Real.log 2)+B := by
  obtain ⟨a,b,ha,p⟩ := HV18Forward.exists_positive_path (S++U)
  obtain ⟨v,C,hv,hC,h⟩ := HV18Sandwich.exists_sandwich S U ha p
  let E := 3^U.length+1
  have hE : 0 < E := by dsimp [E]; positivity
  have lv : 0 ≤ Real.log v := Real.log_nonneg (by exact_mod_cast hv)
  have lC : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast hC)
  have lE : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast hE)
  let L := Real.log E + Real.log v + Real.log C
  refine ⟨L,by dsimp [L]; linarith,?_⟩
  intro T
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (T/Real.log 2)
  obtain ⟨m,z,y,hm,hz,hy,hzcell,hycell,pr,low,upp,_,yupp⟩ := h N
  have hT := (div_le_iff₀ l2).mp (hN.trans (by exact_mod_cast hm : (N:ℝ) ≤ m))
  refine ⟨m,z,y,hT,hz,hy,hzcell,hycell,pr,?_,?_,?_⟩
  · have h0 : 8^m ≤ 8^m*v := Nat.le_mul_of_pos_right _ hv
    have h1 : 8^m ≤ E*z := by dsimp [E]; rw [Nat.add_mul]; simp only [Nat.one_mul]; omega
    have hl := Real.log_le_log (by positivity : (0:ℝ)<8^m)
      (by exact_mod_cast h1 : (8:ℝ)^m ≤ (E:ℝ)*z)
    rw [Real.log_pow,log_eight,Real.log_mul (by positivity) (by positivity)] at hl
    dsimp [L]; linarith
  · have hh : z ≤ 8^m*v := upp.trans (Nat.sub_le _ _)
    have hl := Real.log_le_log (by exact_mod_cast hz : (0:ℝ)<z)
      (by exact_mod_cast hh : (z:ℝ) ≤ 8^m*v)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,log_eight] at hl
    dsimp [L]; linarith
  · have hl := Real.log_le_log (by exact_mod_cast hy : (0:ℝ)<y)
      (by exact_mod_cast yupp : (y:ℝ) ≤ (C:ℝ)*9^m)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
    have h9 := mul_le_mul_of_nonneg_left log_nine (by positivity : (0:ℝ) ≤ m)
    dsimp [L]; linarith

end CollatzConjecture.HV18SandboxLogs

namespace CollatzConjecture.HV18ForwardCap
open RestrictedMinima RestrictedMinimaPotential

/-- The terminal cap reaches unbounded logarithmic heights inside every
bilateral cylinder, on actual forward-qualified centers in their own shells. -/
theorem capped_points_in_every_cylinder {P : ℕ → ℝ} (hcap : EventuallyCapped P)
    (S U : List Letter) (T : ℝ) :
    ∃ K z : ℕ, Bilateral S U z ∧ ForwardQualified K z ∧ T ≤ Real.log (z : ℝ) ∧
      P z ≤ (5/2 : ℝ) * Real.log (z : ℝ) := by
  obtain ⟨K₀, hc⟩ := hcap
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (T / Real.log 2)
  obtain ⟨K,x,z,y,R,hK,hx,hl,hu,pp,pf,hd⟩ :=
    HV18Forward.forward_shell_every_cylinder S U (K₀+N)
  obtain ⟨w,pu,_⟩ := HV18Lift.split_path U pf
  have hfw : ForwardQualified K z := ⟨hl,hu,U++R,y,pf,hd⟩
  have hc' := hc K (by omega) z hfw
  have hl' : (2:ℝ)^K ≤ z := by exact_mod_cast hl
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^K) hl'
  rw [Real.log_pow] at hlog
  have hN' : T ≤ (N:ℝ) * Real.log 2 := ((div_lt_iff₀ htwo).mp hN).le
  have hNK : (N:ℝ) ≤ K := by exact_mod_cast (show N ≤ K by omega)
  refine ⟨K,z,⟨⟨x,hx,pp⟩,w,pu⟩,hfw, hN'.trans ((mul_le_mul_of_nonneg_right hNK htwo.le).trans hlog),?_⟩
  linarith

/-- Affine approximation on the cylinder transfers to cofinally many pairs
of a logarithmic abscissa and the value of the capped clock. -/
theorem capped_pairs_of_regularity {P : ℕ → ℝ} (hcap : EventuallyCapped P)
    (S U : List Letter) {cell : ℕ → Prop}
    (hcell : ∀ n, Bilateral S U n → cell n)
    {a C : ℝ} {N : ℕ}
    (hreg : ∀ n, N ≤ n → 0 < n → cell n →
      |P n-a*Real.log (n:ℝ)| ≤ Real.log (n:ℝ)/8+C)
    (T : ℝ) : ∃ X p : ℝ, T ≤ X ∧ |p-a*X| ≤ X/8+C ∧ p ≤ (5/2:ℝ)*X := by
  obtain ⟨K,z,hbi,hfw,hlog,hcap'⟩ := capped_points_in_every_cylinder hcap S U
    (max T (Real.log ((N:ℝ)+1)))
  have hz : 0 < z := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^K) hfw.1
  have hNz' : (N:ℝ)+1 ≤ z := (Real.log_le_log_iff (by positivity) (by exact_mod_cast hz)).mp
    ((le_max_right _ _).trans hlog)
  have hNz : N ≤ z := by exact_mod_cast (by linarith : (N:ℝ) ≤ z)
  exact ⟨_,_, (le_max_left _ _).trans hlog, hreg z hNz hz (hcell _ hbi), hcap'⟩

end CollatzConjecture.HV18ForwardCap

set_option maxHeartbeats 0

namespace CollatzConjecture.HV18LogObstruction

open RestrictedMinima RestrictedMinimaPotential

private theorem three_log_two_le_two_log_three :
    3 * Real.log 2 ≤ 2 * Real.log 3 := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 3)
    (by norm_num : (2 : ℝ) ^ 3 ≤ 3 ^ 2)
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

/-- An actual B sandwich accumulates at least three binary logarithmic
units of ternary clock, independently of the fixed boundary words. -/
theorem sandwich_clock_bound {P : ℕ → ℝ} (hP : ClockPotential P)
    {S U : List Letter} {m z y : ℕ} (hz : 0 < z)
    (hp : Path (U ++ List.replicate m Letter.B ++ S) z y) :
    3 * ((m : ℝ) * Real.log 2) ≤ P y - P z := by
  have ht : 2 * m ≤ ternaryCost (U ++ List.replicate m Letter.B ++ S) := by
    simp only [HV18TwistPaths.ternaryCost_append,
      HV18TwistPaths.ternaryCost_replicate, tcost]
    omega
  have htR : (2 : ℝ) * m ≤ 
      (ternaryCost (U ++ List.replicate m Letter.B ++ S) : ℝ) := by
    exact_mod_cast ht
  have htlog := mul_le_mul_of_nonneg_right htR
    (by positivity : 0 ≤ Real.log 3)
  have hlogs := mul_le_mul_of_nonneg_left three_log_two_le_two_log_three
    (by positivity : 0 ≤ (m : ℝ))
  have hclock := clockPotential_path hP hp hz
  nlinarith only [htlog, hlogs, hclock]

/-- No potential with the original full-shell terminal cap can be
logarithmically regular, even on one cell containing a bilateral cylinder.
The error is allowed only eventually and may have an arbitrary constant. -/
theorem no_log_regular_clockPotential_on_cell
    {P : ℕ → ℝ} (hP : ClockPotential P) (hcap : EventuallyCapped P)
    (S U : List Letter) {cell : ℕ → Prop}
    (hcell : ∀ n, Bilateral S U n → cell n)
    {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (N : ℕ)
    (hreg : ∀ n, N ≤ n → 0 < n → cell n →
      |P n - a * Real.log (n : ℝ)| ≤ Real.log (n : ℝ) / 8 + C) : False := by
  have ha3 : a ≤ 3 := HV18LogCore.slope_le_three hC
    (HV18ForwardCap.capped_pairs_of_regularity hcap S U hcell hreg)
  obtain ⟨B, hB, hsandwich⟩ := HV18SandboxLogs.exists_log_sandwich S U
  let T := max (20 * B + 10 * C + 1) ((Real.log ((N : ℝ) + 1) + B) / 3)
  obtain ⟨m, z, y, hT, hz, hy, hzc, hyc, hp, hZl, hZu, hYu⟩ := hsandwich T
  have hX : 20 * B + 10 * C + 1 ≤ (m : ℝ) * Real.log 2 :=
    (le_max_left _ _).trans hT
  have hX' : (Real.log ((N : ℝ) + 1) + B) / 3 ≤ 
      (m : ℝ) * Real.log 2 := (le_max_right _ _).trans hT
  have hNzlog : Real.log ((N : ℝ) + 1) ≤ Real.log (z : ℝ) := by
    linarith
  have hNz' : (N : ℝ) + 1 ≤ z :=
    (Real.log_le_log_iff (by positivity) (by exact_mod_cast hz)).mp hNzlog
  have hNz : N ≤ z := by exact_mod_cast (by linarith : (N : ℝ) ≤ z)
  have hNy : N ≤ y := hNz.trans (path_le hp)
  have hcost := sandwich_clock_bound hP hz hp
  exact HV18LogCore.sandwich_incompatible ha ha3 hB hC hX hZl hZu hYu hcost
    (hreg z hNz hz (hcell z hzc)) (hreg y hNy hy (hcell y hyc))

/-- Direct form on any prescribed finite positive past/future cylinder. -/
theorem no_log_regular_clockPotential_on_bilateral
    {P : ℕ → ℝ} (hP : ClockPotential P) (hcap : EventuallyCapped P)
    (S U : List Letter) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (N : ℕ)
    (hreg : ∀ n, N ≤ n → 0 < n → Bilateral S U n →
      |P n - a * Real.log (n : ℝ)| ≤ Real.log (n : ℝ) / 8 + C) : False :=
  no_log_regular_clockPotential_on_cell hP hcap S U (fun _ h => h) ha hC N hreg

/-- Uniform sublogarithmic approximation on positive members of a cell,
written with its exact epsilon quantifier. -/
def SublogRegular (cell : ℕ → Prop) (P : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → 0 < n → cell n →
    |P n - a * Real.log (n : ℝ)| ≤ ε * Real.log (n : ℝ)

/-- In particular, a clock certificate cannot have one asymptotic
logarithmic slope on even one such cell. Behavior outside that cell is unrestricted. -/
theorem no_sublog_regular_clockPotential_on_cell
    {P : ℕ → ℝ} (hP : ClockPotential P) (hcap : EventuallyCapped P)
    (S U : List Letter) {cell : ℕ → Prop}
    (hcell : ∀ n, Bilateral S U n → cell n)
    {a : ℝ} (hreg : SublogRegular cell P a) : False := by
  have ha : 0 ≤ a := by
    by_contra! hneg
    have heps : 0 < -a / 2 := by linarith
    obtain ⟨N, hN⟩ := hreg (-a / 2) heps
    obtain ⟨K, z, hbi, hfw, hlog, _hcap⟩ :=
      HV18ForwardCap.capped_points_in_every_cylinder hcap S U
        (max 1 (Real.log ((N : ℝ) + 1)))
    have hz : 0 < z := lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ K) hfw.1
    have hNz' : (N : ℝ) + 1 ≤ z :=
      (Real.log_le_log_iff (by positivity) (by exact_mod_cast hz)).mp
        ((le_max_right _ _).trans hlog)
    have hNz : N ≤ z := by exact_mod_cast (by linarith : (N : ℝ) ≤ z)
    have hL : 0 < Real.log (z : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ((le_max_left _ _).trans hlog)
    have hp := (abs_le.mp (hN z hNz hz (hcell z hbi))).2
    have hp0 := hP.1 z
    have hprod : 0 < (-a / 2) * Real.log (z : ℝ) := mul_pos heps hL
    nlinarith only [hp, hp0, hprod]
  obtain ⟨N, hN⟩ := hreg (1 / 8) (by norm_num)
  apply no_log_regular_clockPotential_on_cell hP hcap S U hcell ha
    (C := 0) (by norm_num) N
  intro n hn hpos hcelln
  have h := hN n hn hpos hcelln
  convert h using 1
  ring

/-- A product of a binary input class and a ternary output class, both
supplied by actual finite words, is already a sufficient cell. -/
theorem no_sublog_regular_clockPotential_on_rectangle
    {P : ℕ → ℝ} (hP : ClockPotential P) (hcap : EventuallyCapped P)
    {S U : List Letter} {x y r s i j : ℕ}
    (hs : Path S x s) (hu : Path U r y)
    (hi : i ≤ binaryCost U) (hj : j ≤ ternaryCost S)
    {a : ℝ}
    (hreg : SublogRegular
      (fun n => n ≡ r [MOD 2 ^ i] ∧ n ≡ s [MOD 3 ^ j]) P a) : False := by
  apply no_sublog_regular_clockPotential_on_cell hP hcap S U
    (fun n hn => HV18Rectangle.bilateral_rectangle hs hu hi hj hn) hreg


end CollatzConjecture.HV18LogObstruction

set_option maxHeartbeats 0

namespace CollatzConjecture.HV18SharpSlope

open RestrictedMinima RestrictedMinimaPotential HV18LogObstruction

/-- Exact endpoint rates of genuine positive returns to a bilateral cylinder. -/
private theorem exact_log_sandwich (S U : List Letter) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ k : ℕ, ∃ m z y : ℕ,
      k ≤ m ∧ 0 < z ∧ 0 < y ∧ Bilateral S U z ∧ Bilateral S U y ∧
      Path (U ++ List.replicate m Letter.B ++ S) z y ∧
      (m:ℝ)*Real.log 8 - E ≤ Real.log z ∧ Real.log z ≤ (m:ℝ)*Real.log 8 + E ∧
      Real.log y ≤ (m:ℝ)*Real.log 9 + E := by
  obtain ⟨a,b,ha,p⟩ := HV18Forward.exists_positive_path (S++U)
  obtain ⟨v,C,hv,hC,h⟩ := HV18Sandwich.exists_sandwich S U ha p
  let D := 3^U.length+1
  have hD : 0 < D := by dsimp [D]; positivity
  have lv : 0 ≤ Real.log v := Real.log_nonneg (by exact_mod_cast hv)
  have lC : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast hC)
  have lD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  let E := Real.log D + Real.log v + Real.log C
  refine ⟨E,by dsimp [E]; linarith,?_⟩
  intro k
  obtain ⟨m,z,y,hm,hz,hy,hzc,hyc,hp,low,upp,_,yupp⟩ := h k
  refine ⟨m,z,y,hm,hz,hy,hzc,hyc,hp,?_,?_,?_⟩
  · have hl0 : 8^m ≤ 8^m*v := Nat.le_mul_of_pos_right _ hv
    have hl1 : 8^m ≤ D*z := by dsimp [D]; rw [Nat.add_mul]; simp only [Nat.one_mul]; omega
    have hl := Real.log_le_log (by positivity : (0:ℝ)<8^m)
      (by exact_mod_cast hl1 : (8:ℝ)^m ≤ (D:ℝ)*z)
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at hl
    dsimp [E]; linarith
  · have hh : z ≤ 8^m*v := upp.trans (Nat.sub_le _ _)
    have hl := Real.log_le_log (by exact_mod_cast hz : (0:ℝ)<z)
      (by exact_mod_cast hh : (z:ℝ) ≤ 8^m*v)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
    dsimp [E]; linarith
  · have hl := Real.log_le_log (by exact_mod_cast hy : (0:ℝ)<y)
      (by exact_mod_cast yupp : (y:ℝ) ≤ (C:ℝ)*9^m)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
    dsimp [E]; linarith

private theorem bounded_cofinal_coefficient {g c : ℝ}
    (h : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ (m:ℝ)*g ≤ c) : g ≤ 0 := by
  by_contra! hg
  obtain ⟨k,hk⟩ := exists_nat_gt (c/g)
  obtain ⟨m,hm,hh⟩ := h k
  have hlt := (div_lt_iff₀ hg).mp (hk.trans_le (by exact_mod_cast hm : (k:ℝ) ≤ m))
  linarith

/-- Every asymptotic logarithmic slope of a clock potential on a cell
containing a bilateral cylinder is at least the sharp one-run exponent.
Only the edge increments are used. -/
theorem clockPotential_sharp_slope
    {P : ℕ → ℝ} (hP : ClockPotential P)
    (S U : List Letter) {cell : ℕ → Prop} (hcell : ∀ n, Bilateral S U n → cell n)
    {a : ℝ} (hreg : SublogRegular cell P a) :
    2 * Real.log 3 / Real.log (9/8) ≤ a := by
  obtain ⟨E,hE,returns⟩ := exact_log_sandwich S U
  have l8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have l9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have l98 : 0 < Real.log (9/8) := Real.log_pos (by norm_num)
  have hzcut (N : ℕ) : ∃ k : ℕ, ∀ m z : ℕ, k ≤ m → 0 < z →
      (m:ℝ)*Real.log 8-E ≤ Real.log z → N < z := by
    obtain ⟨k,hk⟩ := exists_nat_gt ((Real.log ((N:ℝ)+1)+E)/Real.log 8)
    refine ⟨k,?_⟩
    intro m z hm hz hl
    have hh := (div_lt_iff₀ l8).mp (hk.trans_le (by exact_mod_cast hm : (k:ℝ) ≤ m))
    have hlog : Real.log ((N:ℝ)+1) < Real.log z := by linarith
    have hcz := (Real.log_lt_log_iff (by positivity) (by exact_mod_cast hz)).mp hlog
    exact_mod_cast (by linarith : (N:ℝ)<z)
  have ha : 0 ≤ a := by
    by_contra! ha
    obtain ⟨N,hN⟩ := hreg (-a/2) (by linarith)
    obtain ⟨k,hk⟩ := hzcut (N+1)
    obtain ⟨m,z,y,hm,hz,_,hzc,_,_,hl,_,_⟩ := returns k
    have hNz := hk m z hm hz hl
    have hlz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hup := (abs_le.mp (hN z (by omega) hz (hcell z hzc))).2
    have hneg := mul_neg_of_neg_of_pos ha hlz
    have hpositive := hP.1 z
    linarith
  have h_eps (e : ℝ) (he : 0 < e) :
      2*Real.log 3 ≤ a*(Real.log 9-Real.log 8)+e*(Real.log 9+Real.log 8) := by
    obtain ⟨N,hN⟩ := hreg e he
    obtain ⟨k0,hk0⟩ := hzcut N
    have hcoef : 2*Real.log 3 - a*(Real.log 9-Real.log 8)-e*(Real.log 9+Real.log 8) ≤ 0 := by
      apply bounded_cofinal_coefficient (c := 2*(a+e)*E)
      intro k
      obtain ⟨m,z,y,hm,hz,hy,hzc,hyc,hp,hl,hu,hv⟩ := returns (max k k0)
      have hNz := hk0 m z ((le_max_right _ _).trans hm) hz hl
      have hNy := hNz.le.trans (path_le hp)
      have lo := (abs_le.mp (hN z hNz.le hz (hcell z hzc))).1
      have hi := (abs_le.mp (hN y hNy hy (hcell y hyc))).2
      have ht : 2*m ≤ ternaryCost (U ++ List.replicate m Letter.B ++ S) := by
        simp only [HV18TwistPaths.ternaryCost_append,HV18TwistPaths.ternaryCost_replicate,tcost]
        omega
      have ht' : (2:ℝ)*m ≤ (ternaryCost (U ++ List.replicate m Letter.B ++ S) : ℝ) := by
        exact_mod_cast ht
      have clk := clockPotential_path hP hp hz
      have hclock := mul_le_mul_of_nonneg_right ht' (by positivity : (0:ℝ) ≤ Real.log 3)
      have hd : Real.log y - Real.log z ≤ (m:ℝ)*(Real.log 9-Real.log 8)+2*E := by linarith
      have hs : Real.log y + Real.log z ≤ (m:ℝ)*(Real.log 9+Real.log 8)+2*E := by linarith
      have hdl := mul_le_mul_of_nonneg_left hd ha
      have hsl := mul_le_mul_of_nonneg_left hs he.le
      refine ⟨m,(le_max_left _ _).trans hm,?_⟩
      linarith only [clk,hclock,lo,hi,hdl,hsl]
    linarith
  apply (div_le_iff₀ l98).mpr
  rw [Real.log_div (by norm_num) (by norm_num)]
  by_contra! hbad
  let g := 2*Real.log 3 - a*(Real.log 9-Real.log 8)
  have hg : 0 < g := by dsimp [g]; linarith
  have hden : 0 < Real.log 9 + Real.log 8 := by linarith
  have hh := h_eps ((g/2)/(Real.log 9+Real.log 8)) (by positivity)
  rw [div_mul_cancel₀ _ hden.ne'] at hh
  dsimp [g] at hh
  linarith

end CollatzConjecture.HV18SharpSlope

namespace CollatzConjecture.HV18OptimalClock

open RestrictedMinima

noncomputable def coefficient : ℝ := 2 * Real.log 3 / Real.log ((9 : ℝ) / 8)

noncomputable def potential (n : ℕ) : ℝ := coefficient * Real.log (n : ℝ)

theorem log_ratio_pos : 0 < Real.log ((9 : ℝ) / 8) :=
  Real.log_pos (by norm_num)

theorem coefficient_pos : 0 < coefficient := by
  unfold coefficient
  exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) log_ratio_pos

theorem coefficient_mul_log_ratio :
    coefficient * Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 := by
  unfold coefficient
  exact div_mul_cancel₀ _ log_ratio_pos.ne'

/-- The imported exact positive-path growth estimate yields a global
logarithmic clock with the limiting B-branch coefficient. -/
theorem path_log_bound {W : List Letter} {w u : ℕ} (h : Path W w u)
    (hw : 0 < w) :
    (ternaryCost W : ℝ) * Real.log 3 ≤ 
      coefficient * (Real.log (u : ℝ) - Real.log (w : ℝ)) := by
  have hu : 0 < u := hw.trans_le (path_le h)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hg : (9 : ℝ) ^ ternaryCost W * (w : ℝ) ^ 2 ≤ 
      (8 : ℝ) ^ ternaryCost W * (u : ℝ) ^ 2 := by
    exact_mod_cast path_sq_growth h
  have hl := Real.log_le_log (by positivity :
    (0 : ℝ) < (9 : ℝ) ^ ternaryCost W * (w : ℝ) ^ 2) hg
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hl
  simp only [Real.log_pow, Nat.cast_ofNat] at hl
  have hc : (ternaryCost W : ℝ) * Real.log ((9 : ℝ) / 8) ≤ 
      2 * (Real.log (u : ℝ) - Real.log (w : ℝ)) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    nlinarith
  unfold coefficient
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ log_ratio_pos).2
  have hm := mul_le_mul_of_nonneg_right hc (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  nlinarith

theorem potential_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ potential n := by
  unfold potential
  exact mul_nonneg coefficient_pos.le
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))

theorem path_supersolution {W : List Letter} {w u : ℕ} (h : Path W w u)
    (hw : 0 < w) :
    potential w + (ternaryCost W : ℝ) * Real.log 3 ≤ potential u := by
  have hb := path_log_bound h hw
  unfold potential
  nlinarith

theorem edge_supersolution {l : Letter} {w u : ℕ} (h : StepOK l w u)
    (hw : 0 < w) :
    potential w + (tcost l : ℝ) * Real.log 3 ≤ potential u := by
  have hp := path_supersolution (Path.cons h (Path.nil u)) hw
  simpa only [ternaryCost, add_zero] using hp

theorem path_log_ratio_bound {W : List Letter} {w u : ℕ} (h : Path W w u)
    (hw : 0 < w) :
    (ternaryCost W : ℝ) * Real.log 3 ≤ coefficient * Real.log ((u : ℝ) / w) := by
  have hu : 0 < u := hw.trans_le (path_le h)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  rw [Real.log_div huR.ne' hwR.ne']
  exact path_log_bound h hw

theorem path_rpow_bound {W : List Letter} {w u : ℕ} (h : Path W w u)
    (hw : 0 < w) : (3 : ℝ) ^ ternaryCost W ≤ ((u : ℝ) / w) ^ coefficient := by
  have hu : 0 < u := hw.trans_le (path_le h)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  apply (Real.log_le_log_iff (by positivity)
    (Real.rpow_pos_of_pos (div_pos huR hwR) _)).1
  rw [Real.log_pow, Real.log_rpow (div_pos huR hwR)]
  exact path_log_ratio_bound h hw

theorem ternary_log_le_potential {W : List Letter} {w u : ℕ} (h : Path W w u)
    (hw : 0 < w) : (ternaryCost W : ℝ) * Real.log 3 ≤ potential u := by
  have hs := path_supersolution h hw
  have hp := potential_nonneg w hw
  linarith

theorem ternary_power_le_rpow {W : List Letter} {w u : ℕ} (h : Path W w u)
    (hw : 0 < w) : (3 : ℝ) ^ ternaryCost W ≤ (u : ℝ) ^ coefficient := by
  have hu : 0 < u := hw.trans_le (path_le h)
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos huR _)).1
  rw [Real.log_pow, Real.log_rpow huR]
  exact ternary_log_le_potential h hw

theorem exists_global_log_supersolution :
    ∃ P : ℕ → ℝ, (∀ n, 0 < n → 0 ≤ P n) ∧
      (∀ (l : Letter) (w u : ℕ), 0 < w → StepOK l w u →
        P w + (tcost l : ℝ) * Real.log 3 ≤ P u) := by
  exact ⟨potential, potential_nonneg,
    fun _ _ _ hw hs => edge_supersolution hs hw⟩


end CollatzConjecture.HV18OptimalClock

namespace CollatzConjecture.HV18SlopeRange

open RestrictedMinima RestrictedMinimaPotential HV18LogObstruction

/-- The forward-qualified shell cap forces the original coefficient 5/2 on
any cell of asymptotic regularity, using only actual forward-qualified centers. -/
theorem capped_slope_le {P : ℕ → ℝ} (hc : EventuallyCapped P) (S U : List Letter)
    {cell : ℕ → Prop} (hcell : ∀ n, Bilateral S U n → cell n)
    {a : ℝ} (hr : SublogRegular cell P a) : a ≤ 5/2 := by
  by_contra! ha
  obtain ⟨N,hN⟩ := hr ((a-5/2)/2) (by linarith)
  obtain ⟨K,z,hzcell,hfw,hl,hp⟩ := HV18ForwardCap.capped_points_in_every_cylinder hc S U
    (max 1 (Real.log ((N:ℝ)+1)))
  have hz : 0 < z := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^K) hfw.1
  have hNZ := (Real.log_le_log_iff (by positivity : (0:ℝ)<(N:ℝ)+1)
    (by exact_mod_cast hz : (0:ℝ)<z)).mp ((le_max_right _ _).trans hl)
  have hNz : N ≤ z := by exact_mod_cast (by linarith : (N:ℝ) ≤ z)
  have hlog : 0 < Real.log z := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ((le_max_left _ _).trans hl)
  have hfit := (abs_le.mp (hN z hNz hz (hcell _ hzcell))).1
  have hgap := mul_pos (sub_pos.mpr ha) hlog
  linarith

/-- Exact range of attainable logarithmic slopes for the positive-edge clock
on every prescribed finite past/future cylinder. -/
theorem exists_clock_of_slope_iff (S U : List Letter) (a : ℝ) :
    (∃ P : ℕ → ℝ, ClockPotential P ∧ SublogRegular (Bilateral S U) P a) ↔
    HV18OptimalClock.coefficient ≤ a := by
  constructor
  · rintro ⟨P,hP,hr⟩
    exact HV18SharpSlope.clockPotential_sharp_slope hP S U (fun _ h => h) hr
  · intro ha
    have hc := HV18OptimalClock.coefficient_pos
    have ha0 : 0 ≤ a := hc.le.trans ha
    refine ⟨fun n => a * Real.log n, ⟨?_, ?_⟩, ?_⟩
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact mul_nonneg ha0 (Real.log_nonneg (by exact_mod_cast hn))
    · intro l x y hx hxy
      have p : Path [l] x y := .cons hxy (.nil y)
      have hle := path_le p
      have hd : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr
        (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hle))
      have h := HV18OptimalClock.path_log_bound p hx
      simp only [ternaryCost,Nat.add_zero] at h
      have hprod := (mul_le_mul_of_nonneg_right ha hd)
      linarith
    · intro ε hε
      refine ⟨0,fun n _ hn _ => ?_⟩
      simp only [sub_self,abs_zero]
      exact mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast hn))

end CollatzConjecture.HV18SlopeRange

namespace CollatzConjecture.HV18CanonicalOscillation

open RestrictedMinima RestrictedMinimaPotential HV18Lift

private theorem last_step {l : Letter} {x y : ℕ} (p : Path [l] x y) : StepOK l x y := by
  cases p with
  | cons he pt => cases pt; exact he

private theorem incoming_unique {i j : Letter} {x x' y : ℕ}
    (h : StepOK i x y) (h' : StepOK j x' y) : i=j ∧ x=x' := by
  cases i <;> cases j <;> simp only [StepOK] at h h' <;> simp <;> omega

theorem backwardCost_step_eq {l : Letter} {x y : ℕ} (hx : 0<x) (h : StepOK l x y) :
    backwardCost y = backwardCost x + tcost l := by
  apply le_antisymm _ (backwardCost_step hx h)
  have hy := hx.trans_le (path_le (Path.cons h (Path.nil y)))
  obtain ⟨W,w,hw,p,he⟩ := backwardCost_realized hy
  rcases W.eq_nil_or_concat' with rfl | ⟨V,j,rfl⟩
  · simpa only [←he,ternaryCost] using Nat.zero_le _
  · obtain ⟨v,pv,pj⟩ := split_path V p
    obtain ⟨rfl,rfl⟩ := incoming_unique (last_step pj) h
    rw [←he,HV18TwistPaths.ternaryCost_append]
    simpa only [ternaryCost,Nat.add_zero] using
      Nat.add_le_add_right (realizedCost_le_backwardCost pv hw) (tcost j)

theorem backwardCost_path {W : List Letter} {x y : ℕ} (p : Path W x y) (hx : 0<x) :
    backwardCost y = backwardCost x + ternaryCost W := by
  induction p with
  | nil x => simp [ternaryCost]
  | @cons l W x u y hs p ih =>
    have hu := hx.trans_le (path_le (Path.cons hs (Path.nil u)))
    rw [ih hu, backwardCost_step_eq hx hs]; simp [ternaryCost,Nat.add_assoc]

theorem backwardCost_root {x : ℕ} (hr : x%3=1) : backwardCost x = 0 := by
  obtain ⟨W,w,hw,p,he⟩ := backwardCost_realized (by omega : 0<x)
  rcases W.eq_nil_or_concat' with rfl | ⟨V,j,rfl⟩
  · exact he.symm
  · obtain ⟨v,_,pj⟩ := split_path V p
    have hs := last_step pj
    cases j <;> simp only [StepOK] at hs <;> omega

/-- Each finite bilateral cylinder contains arbitrarily large centers of
the exact minimal backward clock compatible with the prescribed past. -/
theorem cofinally_minimal (S U : List Letter) (H : ℕ) :
    ∃ n, H ≤ n ∧ Bilateral S U n ∧ backwardCost n = ternaryCost S := by
  obtain ⟨a,b,ha,p⟩ := HV18Forward.exists_positive_path (S++U)
  let D := 2^binaryCost (S++U)
  have hd : 0 < D := by dsimp [D]; positivity
  have co : Nat.Coprime D 3 := (by decide : Nat.Coprime 2 3).pow_left _
  obtain ⟨r,hr2,hr3⟩ := Nat.chineseRemainder co a 1
  let x := r+D*(3*(H+a+1))
  have hx2 : x ≡ a [MOD D] := Nat.add_modulus_mul_modEq_iff.mpr hr2
  have hx3 : x%3=1 := by
    change x ≡ 1 [MOD 3]
    dsimp [x]
    rw [show D*(3*(H+a+1))=3*(D*(H+a+1)) by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr hr3
  have hbound : H+a+1 ≤ x := by
    have hf := Nat.le_mul_of_pos_left (3*(H+a+1)) hd
    dsimp [x]; omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add (show a ≤ x by omega)).mp hx2.symm
  have p' : Path (S++U) x (b+3^ternaryCost (S++U)*k) := hk ▸ path_translate p k
  obtain ⟨n,ps,pu⟩ := split_path S p'
  have hn := path_le ps
  have hx : 0<x := by omega
  refine ⟨n,by omega,⟨⟨x,hx,ps⟩,_,pu⟩,?_⟩
  simp [backwardCost_path ps hx,backwardCost_root hx3]

/-- In the very same cylinder the minimal clock also comes within a
constant of, or exceeds, log(height) at arbitrarily large positive points. -/
theorem cofinally_large (S U : List Letter) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ H : ℕ, ∃ n, H ≤ n ∧ Bilateral S U n ∧
      Real.log (n:ℝ) - D ≤ canonicalPotential n := by
  obtain ⟨a,b,ha,p⟩ := HV18Forward.exists_positive_path (S++U)
  obtain ⟨v,C,hv,hC,h⟩ := HV18Sandwich.exists_sandwich S U ha p
  refine ⟨Real.log C,Real.log_nonneg (by exact_mod_cast hC),?_⟩
  intro H
  obtain ⟨m,z,y,hm,hz,hy,_,hyc,q,_,_,hlo,hi⟩ := h (H+1)
  have hsmall := Nat.lt_two_pow_self (n := m)
  have hbig : (2:ℕ)^m ≤ 9^m := Nat.pow_le_pow_left (by decide) _
  have hm9 : 9^m ≤ 9^m*v := Nat.le_mul_of_pos_right _ hv
  refine ⟨y,by omega,hyc,?_⟩
  have hco : 2*m ≤ backwardCost y := by
    have hu := realizedCost_le_backwardCost q hz
    simp only [HV18TwistPaths.ternaryCost_append,HV18TwistPaths.ternaryCost_replicate,tcost] at hu
    omega
  have hcr : (2:ℝ)*m ≤ backwardCost y := by exact_mod_cast hco
  have hP := mul_le_mul_of_nonneg_right hcr (by positivity : 0 ≤ Real.log 3)
  have hc := Real.log_le_log (by exact_mod_cast hy : (0:ℝ)<y)
    (by exact_mod_cast hi : (y:ℝ) ≤ (C:ℝ)*9^m)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    show (9:ℝ)=3^2 by norm_num,Real.log_pow] at hc
  norm_num at hc
  unfold canonicalPotential
  linarith

private theorem cofinal_log {Q : ℕ → Prop}
    (h : ∀ H, ∃ n, H ≤ n ∧ Q n) (N : ℕ) (T : ℝ) :
    ∃ n, N ≤ n ∧ T ≤ Real.log (n:ℝ) ∧ Q n := by
  obtain ⟨M,hM⟩ := exists_nat_ge (Real.exp T)
  obtain ⟨n,hn,hq⟩ := h (N+M+1)
  have hMn : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have hlog := Real.log_le_log (Real.exp_pos T) (hM.trans hMn)
  exact ⟨n,by omega, by simpa only [Real.log_exp] using hlog,hq⟩

private theorem coefficient_nonpos {a C : ℝ}
    (obs : ∀ T : ℝ, ∃ X : ℝ, T ≤ X ∧ a*X ≤ C) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨X,hX,h⟩ := obs (C/a+1)
  have hlt := (div_lt_iff₀ ha).mp (by linarith : C/a<X)
  linarith

/-- A linear-in-log approximation to the canonical clock on a bilateral
cylinder requires a relative error of at least one half, without a cap. -/
theorem canonical_tolerance_ge_half (S U : List Letter) {a ε C : ℝ} {N : ℕ}
    (reg : ∀ n, N ≤ n → Bilateral S U n →
      |canonicalPotential n-a*Real.log (n:ℝ)| ≤ ε*Real.log (n:ℝ)+C) :
    (1/2 : ℝ) ≤ ε := by
  have hlow : a-ε ≤ 0 := by
    apply coefficient_nonpos (C:=C + (ternaryCost S:ℝ)*Real.log 3)
    intro T
    obtain ⟨n,hN,hT,hn,he⟩ := cofinal_log (cofinally_minimal S U) N T
    have hl := (abs_le.mp (reg n hN hn)).1
    rw [canonicalPotential,he] at hl
    exact ⟨_,hT,by linarith⟩
  obtain ⟨D,_,high⟩ := cofinally_large S U
  have hupp : 1-a-ε ≤ 0 := by
    apply coefficient_nonpos (C:=C+D)
    intro T
    obtain ⟨n,hN,hT,hn,he⟩ := cofinal_log high N T
    have hl := (abs_le.mp (reg n hN hn)).2
    exact ⟨_,hT,by linarith⟩
  linarith

end CollatzConjecture.HV18CanonicalOscillation
