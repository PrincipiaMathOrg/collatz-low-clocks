import Collatz.Ledger.ShortcutDualFlux
import Collatz.Ledger.ProtectedShortcutClocks

/-!
# An elementary explicit-target obstruction to uniformly decaying signed duals

This supplies a self-contained sparse-target alternative to the written
bounded-normalized-potential obstruction. The latter used an external
progression distribution input; this proof uses explicit terminating integers.
The stronger written population/moment obstruction is not claimed here.

The stopped Dirichlet identity and its square-root bounds come from the
canonical ShortcutStationaryDirichlet development; the positive coefficient
bound is made quantitative. The full actual survival factor is retained.

This restricts profile-independent global dual certificates. It leaves
profile-dependent inequalities on escaping support and heavy normalized tails
open, together with both central Collatz obligations.
-/

set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators Topology
namespace CollatzConjecture.DualDecayObstruction
open Function Filter Finset

def Nonperiodic (y : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → shortcutStep^[k] y ≠ y

private theorem hit_clocks_unique {y n k l : ℕ} (hy : Nonperiodic y)
    (hk : shortcutStep^[k] n = y) (hl : shortcutStep^[l] n = y) : k = l := by
  have ordered {i j : ℕ} (hi : shortcutStep^[i] n = y)
      (hj : shortcutStep^[j] n = y) (hij : i ≤ j) : i = j := by
    by_contra hne
    apply hy (j-i) (by omega)
    calc
      shortcutStep^[j-i] y = shortcutStep^[j-i] (shortcutStep^[i] n) := by rw [hi]
      _ = shortcutStep^[j-i+i] n := by rw [iterate_add_apply]
      _ = y := by rw [Nat.sub_add_cancel hij,hj]
  rcases le_total k l with h | h
  · exact ordered hk hl h
  · exact (ordered hl hk h).symm

/-- Actual survival through the unique first hit of a nonperiodic target. -/
noncomputable def hitWeight (y n : ℕ) : ℝ :=
  ∑' k : ℕ, if shortcutStep^[k] n = y then shortcutSurvival k n else 0

theorem hitWeight_of_hit {y n k : ℕ} (hy : Nonperiodic y)
    (hk : shortcutStep^[k] n = y) : hitWeight y n = shortcutSurvival k n := by
  unfold hitWeight
  rw [tsum_eq_single k]
  · simp [hk]
  · intro i hi
    have hne : shortcutStep^[i] n ≠ y := fun h => hi (hit_clocks_unique hy h hk)
    simp [hne]

theorem hitWeight_of_no_hit {y n : ℕ}
    (h : ¬∃ k : ℕ, shortcutStep^[k] n = y) : hitWeight y n = 0 := by
  unfold hitWeight
  have he : (fun k : ℕ => if shortcutStep^[k] n = y then shortcutSurvival k n else 0) =
      fun _ => (0:ℝ) := by
    funext k
    exact ite_eq_right (fun hk => h ⟨k,hk⟩)
  rw [he]
  simp

private theorem survival_bounds (k n : ℕ) :
    0 ≤ shortcutSurvival k n ∧ shortcutSurvival k n ≤ 1 := by
  constructor
  · exact (Real.exp_pos _).le
  · have h : 0 ≤ shortcutPrefixCorrection k n :=
      Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
    rw [shortcutSurvival,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)

theorem hitWeight_bounds {y : ℕ} (hy : Nonperiodic y) (n : ℕ) :
    0 ≤ hitWeight y n ∧ hitWeight y n ≤ 1 := by
  by_cases h : ∃ k : ℕ, shortcutStep^[k] n = y
  · obtain ⟨k,hk⟩ := h
    rw [hitWeight_of_hit hy hk]
    exact survival_bounds k n
  · rw [hitWeight_of_no_hit h]
    norm_num

theorem hitWeight_self {y : ℕ} (hy : Nonperiodic y) : hitWeight y y = 1 := by
  rw [hitWeight_of_hit (k:=0) hy rfl]
  simp [shortcutSurvival,shortcutPrefixCorrection]

/-- Stopping at the target creates one exact boundary defect. -/
theorem hitWeight_defect {y : ℕ} (hy : Nonperiodic y) (n : ℕ) :
    shortcutDirichletDefect (hitWeight y) n = if n=y then 1 else 0 := by
  by_cases hn : n=y
  · subst n
    have hno : ¬∃ k : ℕ, shortcutStep^[k] (shortcutStep y) = y := by
      rintro ⟨k,hk⟩
      apply hy (k+1) (by omega)
      simpa only [iterate_succ_apply] using hk
    simp [shortcutDirichletDefect,hitWeight_self hy,hitWeight_of_no_hit hno]
  · by_cases h : ∃ k : ℕ, shortcutStep^[k] n = y
    · obtain ⟨k,hk⟩ := h
      cases k with
      | zero => exact (hn hk).elim
      | succ k =>
        have ht : shortcutStep^[k] (shortcutStep n) = y := by
          simpa only [iterate_succ_apply] using hk
        rw [shortcutDirichletDefect,hitWeight_of_hit hy hk,
          hitWeight_of_hit hy ht,shortcutSurvival_succ_start]
        simp [hn]
    · have hno : ¬∃ k : ℕ, shortcutStep^[k] (shortcutStep n) = y := by
        rintro ⟨k,hk⟩
        apply h
        exact ⟨k+1,by simpa only [iterate_succ_apply] using hk⟩
      simp [shortcutDirichletDefect,hitWeight_of_no_hit h,hitWeight_of_no_hit hno,hn]

theorem hitWeight_double {y : ℕ} (hy : Nonperiodic y) (ho : Odd y) (n : ℕ) :
    hitWeight y (2*n) = hitWeight y n := by
  have hne : 2*n ≠ y := fun h => (Nat.not_even_iff_odd.mpr ho) (h ▸ even_two_mul n)
  have he : Even (2*n) := even_two_mul n
  have hstep : shortcutStep (2*n) = n := by rw [shortcutStep,ite_eq_left he]; omega
  have hγ : shortcutSurvival 1 (2*n) = 1 := by
    simp [shortcutSurvival,shortcutPrefixCorrection,shortcutLogCorrection,he]
  have h := hitWeight_defect hy (2*n)
  simp only [shortcutDirichletDefect,hstep,hγ,one_mul,hne,ite_false] at h
  linarith

private theorem iterate_one_mem (k : ℕ) : shortcutStep^[k] 1 = 1 ∨ shortcutStep^[k] 1 = 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · rw [h]; right; norm_num [shortcutStep]
    · rw [h]; left; norm_num [shortcutStep]

theorem hitWeight_one {y : ℕ} (hy : 2 < y) : hitWeight y 1 = 0 := by
  apply hitWeight_of_no_hit
  rintro ⟨k,hk⟩
  rcases iterate_one_mem k with h | h <;> omega

private theorem nonperiodic_of_hits_one {y h : ℕ} (hy : 2 < y)
    (hh : shortcutStep^[h] y = 1) : Nonperiodic y := by
  intro t ht hreturn
  have hm : ∀ j : ℕ, shortcutStep^[t*j] y = y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,iterate_add_apply,hreturn,ih]
  have hle : h ≤ t*h := by nlinarith
  have hb := iterate_one_mem (t*h-h)
  have he : shortcutStep^[t*h-h] 1 = y := by
    rw [← hh,← iterate_add_apply,Nat.sub_add_cancel hle,hm]
  rcases hb with hb | hb <;> omega

private theorem halves_pow (j n : ℕ) : shortcutStep^[j] (2^j*n) = n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : Even (2^(j+1)*n) := ⟨2^j*n,by ring⟩
    have hs : shortcutStep (2^(j+1)*n) = 2^j*n := by
      rw [shortcutStep,ite_eq_left he]
      rw [show 2^(j+1)*n = 2*(2^j*n) by ring]
      omega
    rw [iterate_succ_apply,hs,ih]

/-- The elementary lifting identity supplies arbitrarily deep ternary divisibility. -/
theorem ternary_divides (k : ℕ) : 3^(k+1) ∣ 2^(3^k)+1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    have hi : (2:ℤ)^(3^k)+1 = (3:ℤ)^(k+1)*(q:ℤ) := by exact_mod_cast hq
    have hz : (3:ℤ)^(k+2) ∣ (2:ℤ)^(3^(k+1))+1 := by
      refine ⟨3^(2*k+1)*(q:ℤ)^3-(2:ℤ)^(3^k)*(q:ℤ),?_⟩
      rw [show (3:ℕ)^(k+1)=3^k*3 by ring,pow_mul]
      have he : (3:ℤ)^(k+2)*3^(2*k+1) = (3^(k+1):ℤ)^3 := by
        simp only [← pow_mul,← pow_add]
        congr 1
        omega
      calc
        ((2:ℤ)^(3^k))^3+1 = (((2:ℤ)^(3^k))+1)^3-
            3*(2:ℤ)^(3^k)*(((2:ℤ)^(3^k))+1) := by ring
        _ = _ := by
          rw [hi]
          calc
            (3^(k+1)*(q:ℤ))^3-3*(2:ℤ)^(3^k)*(3^(k+1)*(q:ℤ)) =
                (3^(k+2)*3^(2*k+1))*(q:ℤ)^3-3^(k+2)*(2:ℤ)^(3^k)*(q:ℤ) := by
              rw [he,show (3:ℤ)^(k+2)=3*3^(k+1) by ring]
              ring
            _ = _ := by ring
    exact_mod_cast hz

def quotient (k : ℕ) : ℕ := (2^(3^k)+1)/3^(k+1)
def target (k : ℕ) : ℕ := 2*3^k*quotient k-1
def origin (k : ℕ) : ℕ := 2^(k+1)*quotient k-1

private theorem quotient_eq (k : ℕ) : 3^(k+1)*quotient k = 2^(3^k)+1 := by
  exact Nat.mul_div_cancel' (ternary_divides k)

private theorem quotient_pos (k : ℕ) : 0 < quotient k := by
  have he := quotient_eq k
  have h2 : 0 < (2:ℕ)^(3^k) := by positivity
  by_contra h
  have hz : quotient k=0 := by omega
  rw [hz,mul_zero] at he
  omega

theorem target_shift (k : ℕ) : target k+1 = 2*3^k*quotient k := by
  have hp := quotient_pos k
  have h3 : 0 < (3:ℕ)^k := by positivity
  unfold target
  apply Nat.sub_add_cancel
  have h : 0 < 2*3^k*quotient k := by positivity
  omega

theorem origin_shift (k : ℕ) : origin k+1 = 2^(k+1)*quotient k := by
  have hp := quotient_pos k
  have h2 : 2 ≤ (2:ℕ)^(k+1) := by
    calc 2 = 2^1 := by norm_num
         _ ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold origin
  apply Nat.sub_add_cancel
  have h : 0 < 2^(k+1)*quotient k := by positivity
  omega

theorem target_terminal (k : ℕ) : 3*target k+1 = 2^(3^k+1) := by
  have hq := quotient_eq k
  have ht := target_shift k
  rw [pow_succ] at hq ⊢
  nlinarith

theorem target_odd (k : ℕ) : Odd (target k) := by
  rw [Nat.odd_iff]
  have h : target k+1 = 2*(3^k*quotient k) := by rw [target_shift];ring
  omega

theorem target_large (k : ℕ) : k+1 ≤ target k := by
  have ht := target_shift k
  have hp := quotient_pos k
  have hpows : ∀ j : ℕ, j+1 ≤ (3:ℕ)^j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ];nlinarith
  have hpow := hpows k
  nlinarith

theorem target_hits_one (k : ℕ) : shortcutStep^[3^k+1] (target k) = 1 := by
  have ht := target_terminal k
  have ho := target_odd k
  have hs : shortcutStep (target k) = 2^(3^k) := by
    rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    rw [ht,pow_succ]
    omega
  rw [iterate_succ_apply,hs]
  simpa using halves_pow (3^k) 1

theorem target_nonperiodic {k : ℕ} (hk : 1 ≤ k) : Nonperiodic (target k) := by
  apply nonperiodic_of_hits_one (h:=3^k+1) _ (target_hits_one k)
  have ht := target_shift k
  have hp := quotient_pos k
  have hpow : 3 ≤ (3:ℕ)^k := by
    calc 3 = 3^1 := by norm_num
         _ ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
  nlinarith

theorem origin_pos (k : ℕ) : 0 < origin k := by
  have hp := quotient_pos k
  have he := origin_shift k
  have hpow : 2 ≤ (2:ℕ)^(k+1) := by
    calc 2 = 2^1 := by norm_num
         _ ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith

theorem origin_to_target (k : ℕ) : shortcutStep^[k] (origin k) = target k := by
  have hd : 2^k ∣ origin k+1 := by
    rw [origin_shift,pow_succ]
    exact ⟨2*quotient k,by ring⟩
  have ha := allOddShortcutPrefix_of_dvd_add_one hd
  have he := shortcutIterate_add_one_of_allOdd ha
  have ht := target_shift k
  have hu := origin_shift k
  have hh : 2^k*(target k+1)=3^k*(origin k+1) := by rw [ht,hu,pow_succ];ring
  have h2 : 0 < (2:ℕ)^k := by positivity
  nlinarith

theorem origin_lt_target {k : ℕ} (hk : 1 ≤ k) : origin k < target k := by
  have h23 : (2:ℕ)^k < 3^k := Nat.pow_lt_pow_left (by decide) (by omega)
  have ht := target_shift k
  have hu := origin_shift k
  have hp := quotient_pos k
  rw [pow_succ] at hu
  nlinarith

private theorem coefficient_lower {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    (1/20000:ℝ) ≤ shortcutDirichletOddCoefficient (3/2) n := by
  have hpow (x : ℝ) (hx : 0< x) : x^(3/2:ℝ)=x*Real.sqrt x := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hx,Real.rpow_one,← Real.sqrt_eq_rpow]
  have hγ : (9/10:ℝ) ≤ shortcutSurvival 1 n := by
    have hy : 5 ≤ shortcutStep n := by
      rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      omega
    have hyR : (5:ℝ) ≤ shortcutStep n := by exact_mod_cast hy
    rw [shortcutSurvival_one_eq_odd_image_factor ho]
    have h := one_div_le_one_div_of_le (by norm_num:(0:ℝ)< 10)
      (show (10:ℝ) ≤ 2*(shortcutStep n:ℝ) by linarith)
    linarith only [h]
  have hrootγ : (237/250:ℝ) ≤ Real.sqrt (shortcutSurvival 1 n) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) hγ)
  have hroot3 : (102/125:ℝ) ≤ Real.sqrt (2/3:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hroot2 : (140/99:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hinv : 1/(2*Real.sqrt (2:ℝ)) ≤ (99/280:ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num:(0:ℝ)< 280/99)
      (show (280/99:ℝ) ≤ 2*Real.sqrt 2 by linarith only [hroot2])
    norm_num at h ⊢
    exact h
  have hden : (543/280:ℝ) ≤ 3*(1-1/(2*Real.sqrt 2)) := by linarith only [hinv]
  have hc := one_div_le_one_div_of_le (by norm_num:(0:ℝ)< 543/280) hden
  have hmul := mul_le_mul hroot3 hrootγ (by norm_num:(0:ℝ) ≤ 237/250) (Real.sqrt_nonneg _)
  unfold shortcutDirichletOddCoefficient
  rw [show (3/2:ℝ)-1=1/2 by norm_num,← Real.sqrt_eq_rpow,
    hpow _ (by norm_num),hpow _ (by norm_num)]
  norm_num at hc hmul ⊢
  linarith only [hc,hmul]

private theorem rootCoefficient_bounds :
    0 ≤ (1/(3*(1-1/(2:ℝ)^(3/2:ℝ)))) ∧
    (1/(3*(1-1/(2:ℝ)^(3/2:ℝ)))) ≤ 1 := by
  have hp : (2:ℝ) ≤ (2:ℝ)^(3/2:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2)
      (by norm_num:(1:ℝ) ≤ 3/2)
  have hq := one_div_le_one_div_of_le (by norm_num:(0:ℝ)< 2) hp
  have hd : (3/2:ℝ) ≤ 3*(1-1/(2:ℝ)^(3/2:ℝ)) := by linarith
  constructor
  · positivity
  · exact (one_div_le_one_div_of_le (by norm_num:(0:ℝ)< 3/2) hd).trans (by norm_num)

private theorem coefficient_le_one (n : ℕ) : shortcutDirichletOddCoefficient (3/2) n ≤ 1 := by
  have hγ := survival_bounds 1 n
  have hr : shortcutSurvival 1 n ^ ((3/2:ℝ)-1) ≤ 1 :=
    Real.rpow_le_one hγ.1 hγ.2 (by norm_num)
  have hb : (2/3:ℝ)^(3/2:ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hm := mul_le_mul hb hr (Real.rpow_nonneg hγ.1 _)
    (by norm_num:(0:ℝ) ≤ 1)
  unfold shortcutDirichletOddCoefficient
  linarith [rootCoefficient_bounds.1]

private theorem term_summable {p : ℕ→ℝ} (hp : ∀ n,0 ≤ p n ∧ p n ≤ 1) :
    Summable (stationaryDirichletTerm p (3/2)) := by
  apply Summable.of_nonneg_of_le _ _ (Real.summable_one_div_nat_rpow.mpr (by norm_num:(1:ℝ)< 3/2))
  · intro n;exact div_nonneg (hp n).1 (by positivity)
  · intro n;exact div_le_div_of_nonneg_right (hp n).2 (by positivity)

/-- A genuine small ancestor gives positive stopped Mellin charge, with one explicit root loss. -/
theorem first_hit_contrast_lower {y u : ℕ} (hy : Nonperiodic y) (hyo : Odd y)
    (hy2 : 2< y) (hu : 3 ≤ u) (huo : Odd u) (huy : u≠y)
    (hweight : (1/2:ℝ) ≤ hitWeight y u) :
    (1/40000:ℝ)/(u:ℝ)^(3/2:ℝ)-1/(y:ℝ)^(3/2:ℝ) ≤ 
      stationaryDirichletContrast (hitWeight y) (3/2) := by
  let p := hitWeight y
  let g (k:ℕ) := if 2*k+1=y then (0:ℝ) else
    shortcutDirichletOddCoefficient (3/2) (2*k+1)*stationaryDirichletTerm p (3/2) (2*k+1)
  have hp := hitWeight_bounds hy
  have hsmall : p 1=0 := hitWeight_one hy2
  have hself : p y=1 := hitWeight_self hy
  have hg0 (k:ℕ) : 0 ≤ g k := by
    dsimp [g]
    split_ifs
    · exact le_rfl
    · by_cases hk : k=0
      · simp [hk,stationaryDirichletTerm,hsmall]
      · apply mul_nonneg
        · exact (by norm_num:(0:ℝ) ≤ 1/20000).trans (coefficient_lower (by omega) (Nat.odd_iff.mpr (by omega)))
        · exact div_nonneg (hp _).1 (by positivity)
  have hg1 (k:ℕ) : g k ≤ stationaryDirichletTerm p (3/2) (2*k+1) := by
    dsimp [g]
    split_ifs
    · exact div_nonneg (hp _).1 (by positivity)
    · exact mul_le_of_le_one_left (div_nonneg (hp _).1 (by positivity)) (coefficient_le_one _)
  have hsum : Summable g := by
    apply Summable.of_nonneg_of_le hg0 hg1
    exact (term_summable hp).comp_injective (fun a b h => by
      change 2*a+1=2*b+1 at h
      omega)
  have hlabel : 2*(u/2)+1=u := by have hh:=Nat.odd_iff.mp huo;omega
  have hc := coefficient_lower hu huo
  have hprod : (1/40000:ℝ) ≤ shortcutDirichletOddCoefficient (3/2) u*p u := by
    have h := mul_le_mul hc hweight (by norm_num:(0:ℝ) ≤ 1/2)
      ((by norm_num:(0:ℝ) ≤ 1/20000).trans hc)
    norm_num at h
    exact h
  have hpoint : (1/40000:ℝ)/(u:ℝ)^(3/2:ℝ) ≤ g (u/2) := by
    dsimp [g]
    rw [hlabel,ite_eq_right huy,stationaryDirichletTerm,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hprod (by positivity)
  have hbulk : (1/40000:ℝ)/(u:ℝ)^(3/2:ℝ) ≤ ∑' k,g k := by
    apply hpoint.trans
    have h := hsum.sum_le_tsum ({u/2}:Finset ℕ) (fun k _=>hg0 k)
    simpa using h
  have hd (n:ℕ) : shortcutDirichletDefect p n=if n=y then p y else 0 := by
    rw [hself]
    exact hitWeight_defect hy n
  have heq := stationaryDirichletContrast_eq_of_single_odd_defect hp (hitWeight_double hy hyo)
    (by norm_num:(1:ℝ)< 3/2) hyo hd
  change stationaryDirichletContrast p (3/2)=_ at heq
  change _ ≤ stationaryDirichletContrast p (3/2)
  rw [heq]
  change _ ≤ (∑' k,g k)-(1/(3*(1-1/(2:ℝ)^(3/2:ℝ))))*stationaryDirichletTerm p (3/2) y
  rw [stationaryDirichletTerm,hself]
  have hr := mul_le_mul_of_nonneg_right rootCoefficient_bounds.2
    (by positivity:(0:ℝ) ≤ 1/(y:ℝ)^(3/2:ℝ))
  nlinarith

private theorem stopped_boundary {p φ : ℕ→ℝ} {y R : ℕ}
    (hd : ∀ n,shortcutDirichletDefect p n=if n=y then 1 else 0)
    (hy : 0< y) (hyR : y ≤ 2*R) (hyS : shortcutStep y ≤ R) :
    (∑ n ∈ Icc 1 R,p n*(φ n-shortcutDualAdjoint φ n)) =
      shortcutDualOutwardFlux p φ R-shortcutDualInwardFlux p φ R+φ y := by
  have hpartition := sum_filter_add_sum_filter_not (Icc 1 R) (fun n=>shortcutStep n ≤ R)
    (fun n=>p n*φ n)
  simp only [not_le] at hpartition
  change (∑ n ∈ (Icc 1 R).filter (fun n=>shortcutStep n ≤ R),p n*φ n)+
    shortcutDualOutwardFlux p φ R=∑ n ∈ Icc 1 R,p n*φ n at hpartition
  let A := (Icc 1 (2*R)).filter (fun n=>shortcutStep n ≤ R)
  have hdelta : (∑ n ∈ A,if n=y then φ n else 0)=φ y := by
    have hm : y∈A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,hyR⟩,hyS⟩
    simp [hm]
  have hreindex : (∑ n ∈ Icc 1 R,p n*shortcutDualAdjoint φ n)=
      (∑ n ∈ A,p n*φ n)-φ y := by
    rw [shortcutDualAdjoint_pairing_Icc]
    change (∑ n ∈ A,p (shortcutStep n)*(shortcutSurvival 1 n*φ n))=_
    have he (n:ℕ) : p (shortcutStep n)*(shortcutSurvival 1 n*φ n)=
        p n*φ n-(if n=y then φ n else 0) := by
      have hh := hd n
      unfold shortcutDirichletDefect at hh
      have hrel:p (shortcutStep n)*shortcutSurvival 1 n=p n-(if n=y then 1 else 0) := by
        nlinarith only [hh]
      rw [←mul_assoc,hrel]
      split_ifs <;> ring
    simp_rw [he]
    rw [sum_sub_distrib,hdelta]
  have hunion : Icc 1 (2*R)=Icc 1 R∪Ioc R (2*R) := by
    ext n;simp only [mem_Icc,mem_Ioc,mem_union];omega
  have hdis : Disjoint (Icc 1 R) (Ioc R (2*R)) := by
    apply disjoint_left.mpr
    intro n hn hn'
    have hh:=mem_Icc.mp hn;have hh':=mem_Ioc.mp hn';omega
  have hparents : (∑ n ∈ A,p n*φ n)=
      (∑ n ∈ (Icc 1 R).filter (fun n=>shortcutStep n ≤ R),p n*φ n)+
        shortcutDualInwardFlux p φ R := by
    dsimp [A]
    unfold shortcutDualInwardFlux
    rw [sum_filter,hunion,sum_union hdis,←sum_filter,←sum_filter]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,hreindex,hparents,←hpartition]
  ring

private theorem finite_tail_small {φ : ℕ→ℝ} (hφ : Summable φ)
    (ε:ℝ) (hε:0<ε) : ∃ N:ℕ,∀ a  ≥  N,∀ b,a ≤ b →
      ∑ n ∈ Ico a b,|φ n|<ε := by
  have hc : CauchySeq (fun N:ℕ=>∑ n ∈ range N,|φ n|) :=
    hφ.abs.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨N,?_⟩
  intro a ha b hab
  have h:=hN b (ha.trans hab) a ha
  rw [Real.dist_eq,←Finset.sum_Ico_eq_sub _ hab] at h
  exact (le_abs_self _).trans_lt h

private theorem net_flux_small {p φ : ℕ→ℝ} (hp : ∀ n,0 ≤ p n ∧ p n ≤ 1)
    (hφ : Summable φ) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ R:ℕ in atTop,shortcutDualOutwardFlux p φ R-shortcutDualInwardFlux p φ R ≤ ε := by
  obtain ⟨N,hN⟩:=finite_tail_small hφ (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop (max 2 (2*N))] with R hR
  have hR2 : 2 ≤ R := by omega
  let F := Ico (R/2+1) (2*R+1)
  have htail : (∑ n ∈ F,|φ n|)<ε/2 := hN _ (by omega) _ (by omega)
  have hsum (S:Finset ℕ) (hS:S⊆F) : |∑ n ∈ S,p n*φ n| ≤ ∑ n ∈ F,|φ n| := by
    calc
      _ ≤ ∑ n ∈ S,|p n*φ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S,|φ n| := by
        apply sum_le_sum
        intro n hn
        rw [abs_mul,abs_of_nonneg (hp n).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hp n).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>abs_nonneg _)
  have hOut : |shortcutDualOutwardFlux p φ R| ≤ ∑ n ∈ F,|φ n| := by
    rw [shortcutDualOutwardFlux_eq_odd_shell p φ hR2]
    apply hsum
    intro n hn
    have hh:=mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hIn : |shortcutDualInwardFlux p φ R| ≤ ∑ n ∈ F,|φ n| := by
    unfold shortcutDualInwardFlux
    apply hsum
    intro n hn
    have hh:=mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have h₁:=le_abs_self (shortcutDualOutwardFlux p φ R)
  have h₂:=neg_le_abs (shortcutDualInwardFlux p φ R)
  linarith

/-- Summable signed potentials pair with an actual stopped profile at its single boundary. -/
theorem contrast_le_target {φ : ℕ→ℝ} {y:ℕ} (hy:Nonperiodic y) (hy0:0< y)
    (hφ:Summable φ)
    (hdual:∀ n,0< n → 0< hitWeight y n →
      shortcutDualReward (3/2) n ≤ φ n-shortcutDualAdjoint φ n) :
    stationaryDirichletContrast (hitWeight y) (3/2) ≤ φ y := by
  let p:=hitWeight y
  have hp:=hitWeight_bounds hy
  have hd:=hitWeight_defect hy
  have hlim:=tendsto_shortcutDualReward_sum hp (by norm_num:(1:ℝ)< 3/2)
  by_contra hbad
  have hgap : 0< stationaryDirichletContrast p (3/2)-φ y := sub_pos.mpr (lt_of_not_ge hbad)
  let ε := (stationaryDirichletContrast p (3/2)-φ y)/2
  have hε:0<ε := by dsimp [ε];linarith
  have hevent : ∀ᶠ R:ℕ in atTop,
      (∑ n ∈ Icc 1 R,p n*shortcutDualReward (3/2) n) ≤ φ y+ε := by
    filter_upwards [net_flux_small hp hφ ε hε,eventually_ge_atTop (max y (shortcutStep y))]
      with R hflux hR
    have hineq : (∑ n ∈ Icc 1 R,p n*shortcutDualReward (3/2) n) ≤ 
        ∑ n ∈ Icc 1 R,p n*(φ n-shortcutDualAdjoint φ n) := by
      apply sum_le_sum
      intro n hn
      by_cases hz:p n=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left
          (hdual n (mem_Icc.mp hn).1 (lt_of_le_of_ne (hp n).1 (Ne.symm hz))) (hp n).1
    rw [stopped_boundary hd hy0 (by omega) (by omega)] at hineq
    linarith
  have hfinal:=le_of_tendsto_of_frequently hlim hevent.frequently
  dsimp [ε] at hfinal
  linarith

private theorem survival_append (i j n:ℕ) :
    shortcutSurvival (i+j) n=shortcutSurvival i n*shortcutSurvival j (shortcutStep^[i] n) := by
  rw [shortcutSurvival,shortcutPrefixCorrection_add,neg_add,Real.exp_add]
  rfl

private theorem survival_all_odd {f n:ℕ} (h:AllOddShortcutPrefix f n) :
    shortcutSurvival f n*(shortcutStep^[f] n:ℝ)=(3/2:ℝ)^f*(n:ℝ) := by
  induction f with
  | zero => simp [shortcutSurvival,shortcutPrefixCorrection]
  | succ f ih =>
    have hinit:AllOddShortcutPrefix f n:=fun j hj=>h j (by omega)
    have ho:Odd (shortcutStep^[f] n):=Nat.not_even_iff_odd.mp (h f (by omega))
    let q:=shortcutStep^[f] n
    have he:2*shortcutStep q=3*q+1 := by
      rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      have hh:=Nat.odd_iff.mp ho;omega
    have heR:2*(shortcutStep q:ℝ)=3*(q:ℝ)+1 := by exact_mod_cast he
    have hq:(0:ℝ)< (shortcutStep q:ℝ) := by
      have hq0:(0:ℝ) ≤ (q:ℝ) := Nat.cast_nonneg q
      nlinarith
    have hg:shortcutSurvival 1 q*(shortcutStep q:ℝ)=(3/2:ℝ)*(q:ℝ) := by
      rw [shortcutSurvival_one_eq_odd_image_factor (n:=q) ho]
      field_simp [hq.ne']
      nlinarith [heR]
    rw [survival_append,iterate_succ_apply']
    change (shortcutSurvival f n*shortcutSurvival 1 q)*(shortcutStep q:ℝ)=_
    calc
      _=shortcutSurvival f n*(shortcutSurvival 1 q*(shortcutStep q:ℝ)) := by ring
      _=shortcutSurvival f n*((3/2:ℝ)*(q:ℝ)) := by rw [hg]
      _=(3/2:ℝ)*(shortcutSurvival f n*(shortcutStep^[f] n:ℝ)) := by dsimp [q];ring
      _=_ := by rw [ih hinit,pow_succ];ring

private theorem origin_odd (k:ℕ) : Odd (origin k) := by
  rw [Nat.odd_iff]
  have h:origin k+1=2*(2^k*quotient k) := by rw [origin_shift,pow_succ];ring
  omega

private theorem origin_ge_three {k:ℕ} (hk:1 ≤ k) : 3 ≤ origin k := by
  have hp:=quotient_pos k
  have hs:=origin_shift k
  have hpow:(4:ℕ) ≤ 2^(k+1) := by
    calc 4=2^2 := by norm_num
         _ ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith

private theorem ratio_identity (k:ℕ) :
    (3/2:ℝ)^k*((origin k:ℝ)+1)=(target k:ℝ)+1 := by
  have ht:=target_shift k
  have hu:=origin_shift k
  have hh:2^k*(target k+1)=3^k*(origin k+1) := by rw [ht,hu,pow_succ];ring
  have hR:(2:ℝ)^k*((target k:ℝ)+1)=(3:ℝ)^k*((origin k:ℝ)+1) := by exact_mod_cast hh
  rw [div_pow]
  field_simp
  linarith

theorem origin_survival (k:ℕ) : (1/2:ℝ) ≤ shortcutSurvival k (origin k) := by
  have hall:AllOddShortcutPrefix k (origin k) := by
    apply allOddShortcutPrefix_of_dvd_add_one
    rw [origin_shift,pow_succ]
    exact ⟨2*quotient k,by ring⟩
  have hprod:=survival_all_odd hall
  rw [origin_to_target] at hprod
  have hrel:=ratio_identity k
  have hu:(1:ℝ) ≤ origin k := by exact_mod_cast origin_pos k
  have hy:(0:ℝ)< target k := by have ht:=target_large k;exact_mod_cast (show 0< target k by omega)
  have hp:(0:ℝ)< (3/2:ℝ)^k := by positivity
  have hm:=mul_nonneg hp.le (sub_nonneg.mpr hu)
  nlinarith

/-- Every summable global supersolution must grow on this explicit terminating family. -/
theorem normalized_growth {φ:ℕ→ℝ} {k:ℕ} (hk:1 ≤ k) (hφ:Summable φ)
    (hdual:∀ n,0< n → 0< hitWeight (target k) n →
      shortcutDualReward (3/2) n ≤ φ n-shortcutDualAdjoint φ n) :
    (1/40000:ℝ)*((3/2:ℝ)^k)^(3/2:ℝ)-1 ≤ 
      (target k:ℝ)^(3/2:ℝ)*φ (target k) := by
  have hnp:=target_nonperiodic hk
  have hu:=origin_pos k
  have hy:=target_large k
  have huR:(0:ℝ)< origin k := by exact_mod_cast hu
  have hyR:(0:ℝ)< target k := by exact_mod_cast (show 0< target k by omega)
  have hlt:=origin_lt_target hk
  have hweight:(1/2:ℝ) ≤ hitWeight (target k) (origin k) := by
    rw [hitWeight_of_hit hnp (origin_to_target k)]
    exact origin_survival k
  have h₁:=first_hit_contrast_lower hnp (target_odd k) (by
      have ht:=target_shift k;have hp:=quotient_pos k
      have hpow:(3:ℕ) ≤ 3^k := by
        calc 3=3^1 := by norm_num
             _ ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
      nlinarith)
    (origin_ge_three hk) (origin_odd k) hlt.ne hweight
  have h₂:=contrast_le_target hnp (by omega) hφ hdual
  have hrel:=ratio_identity k
  have hpow:(1:ℝ) ≤ (3/2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hratio:(3/2:ℝ)^k ≤ (target k:ℝ)/(origin k:ℝ) := by
    apply (le_div_iff₀ huR).mpr
    nlinarith
  have hrpow:=Real.rpow_le_rpow (by positivity:(0:ℝ) ≤ (3/2:ℝ)^k) hratio
    (by norm_num:(0:ℝ) ≤ 3/2)
  have hnorm:(1/40000:ℝ)*((target k:ℝ)/(origin k:ℝ))^(3/2:ℝ)-1 ≤ 
      (target k:ℝ)^(3/2:ℝ)*φ (target k) := by
    calc
      _=(target k:ℝ)^(3/2:ℝ)*((1/40000:ℝ)/(origin k:ℝ)^(3/2:ℝ)-
          1/(target k:ℝ)^(3/2:ℝ)) := by
        rw [Real.div_rpow hyR.le huR.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)
  nlinarith

private theorem bounded_of_hits_one {n h:ℕ} (hh:shortcutStep^[h] n=1) :
    ∃ M:ℕ,∀ t:ℕ,shortcutStep^[t] n ≤ M := by
  let M:=max 2 ((range (h+1)).sup (fun t=>shortcutStep^[t] n))
  refine ⟨M,?_⟩
  intro t
  by_cases ht:t ≤ h
  · exact (Finset.le_sup (f:=fun t=>shortcutStep^[t] n) (mem_range.mpr (by omega))).trans
      (Nat.le_max_right _ _)
  · have hht:h ≤ t := by omega
    have he:shortcutStep^[t] n=shortcutStep^[t-h] 1 := by
      rw [←hh,←iterate_add_apply,Nat.sub_add_cancel hht]
    rw [he]
    rcases iterate_one_mem (t-h) with he | he <;> rw [he] <;> dsimp [M] <;> omega

private theorem low_source_cutoff (B:ℕ) : ∃ M:ℕ,∀ y:ℕ,
    (∃ h:ℕ,shortcutStep^[h] y=1) → M< y →
    ∀ n:ℕ,n< B → ¬∃ t:ℕ,shortcutStep^[t] n=y := by
  have pointwise:∀ n:ℕ,∃ M:ℕ,∀ y:ℕ,(∃ h:ℕ,shortcutStep^[h] y=1) → M< y →
      ¬∃ t:ℕ,shortcutStep^[t] n=y := by
    intro n
    by_cases hn:∃ h:ℕ,shortcutStep^[h] n=1
    · obtain ⟨h,hh⟩:=hn
      obtain ⟨M,hM⟩:=bounded_of_hits_one hh
      refine ⟨M,?_⟩
      intro y hy hMy ht
      obtain ⟨t,ht⟩:=ht
      have hle:=hM t
      omega
    · refine ⟨0,?_⟩
      intro y hy hy0 ht
      obtain ⟨h,hh⟩:=hy
      obtain ⟨t,ht⟩:=ht
      apply hn
      refine ⟨h+t,?_⟩
      rw [iterate_add_apply,ht,hh]
  choose bound hb using pointwise
  refine ⟨(range B).sup bound,?_⟩
  intro y hy hMy n hn
  apply hb n y hy
  exact lt_of_le_of_lt (Finset.le_sup (f:=bound) (mem_range.mpr hn)) hMy

/-- Finite changes to the dual inequality do not remove the explicit-target obstruction. -/
theorem eventual_normalized_growth {φ:ℕ→ℝ} (hφ:Summable φ) (B:ℕ)
    (hdual:∀ n:ℕ,B ≤ n → 0< n → shortcutDualReward (3/2) n ≤ φ n-shortcutDualAdjoint φ n) :
    ∃ K:ℕ,∀ k:ℕ,K ≤ k →
      (1/40000:ℝ)*((3/2:ℝ)^k)^(3/2:ℝ)-1 ≤ 
        (target k:ℝ)^(3/2:ℝ)*φ (target k) := by
  obtain ⟨M,hM⟩:=low_source_cutoff B
  refine ⟨max 1 M,?_⟩
  intro k hk
  apply normalized_growth (by omega) hφ
  intro n hn hweight
  apply hdual n _ hn
  by_contra hbad
  have hlow:=hM (target k) ⟨3^k+1,target_hits_one k⟩
    (by have ht:=target_large k;omega) n (by omega)
  have hz:=hitWeight_of_no_hit hlow
  linarith

private theorem linear_le_power (k:ℕ) : 1+(k:ℝ)/2 ≤ (3/2:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    have hk0:(0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    nlinarith

/-- No signed dual supersolution outside any finite cutoff can have the uniform
`n^(-3/2)` decay needed by the residue-coefficient certificate class. -/
theorem no_eventual_power_decay (φ:ℕ→ℝ) (C:ℝ) (B N:ℕ)
    (hnorm:∀ n:ℕ,N ≤ n → 0< n → |φ n| ≤ C/(n:ℝ)^(3/2:ℝ))
    (hdual:∀ n:ℕ,B ≤ n → 0< n → shortcutDualReward (3/2) n ≤ φ n-shortcutDualAdjoint φ n) :
    False := by
  have hφ:Summable φ := by
    apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_rpow.mpr (by norm_num:(1:ℝ)< 3/2)).mul_left C)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    simpa only [Real.norm_eq_abs,mul_one_div] using hnorm n (by omega) (by omega)
  obtain ⟨K,hK⟩:=eventual_normalized_growth hφ B hdual
  obtain ⟨j,hj⟩:=exists_nat_gt (80000*(C+1))
  let k:=max j (max K N)
  have hkK:K ≤ k := by dsimp [k];omega
  have hkN:N ≤ k := by dsimp [k];omega
  have hjk:j ≤ k := by dsimp [k];omega
  have hbig:80000*(C+1)< (k:ℝ) := hj.trans_le (by exact_mod_cast hjk)
  have hlow:=hK k hkK
  have ht:=target_large k
  have ht0:0< target k := by omega
  have hr:|φ (target k)| ≤ C/(target k:ℝ)^(3/2:ℝ) := hnorm _ (by omega) ht0
  have hp:(0:ℝ)< (target k:ℝ)^(3/2:ℝ) := by positivity
  have hupper:(target k:ℝ)^(3/2:ℝ)*φ (target k) ≤ C := by
    have hh:φ (target k) ≤ C/(target k:ℝ)^(3/2:ℝ) := (le_abs_self _).trans hr
    have hh':=(le_div_iff₀ hp).mp hh
    nlinarith
  have hbase:(1:ℝ) ≤ (3/2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hraise:(3/2:ℝ)^k ≤ ((3/2:ℝ)^k)^(3/2:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase
      (by norm_num:(1:ℝ) ≤ 3/2)
  have hlin:=linear_le_power k
  nlinarith

end CollatzConjecture.DualDecayObstruction

#print axioms CollatzConjecture.DualDecayObstruction.hitWeight_of_hit
#print axioms CollatzConjecture.DualDecayObstruction.hitWeight_of_no_hit
#print axioms CollatzConjecture.DualDecayObstruction.hitWeight_bounds
#print axioms CollatzConjecture.DualDecayObstruction.hitWeight_self
#print axioms CollatzConjecture.DualDecayObstruction.hitWeight_defect
#print axioms CollatzConjecture.DualDecayObstruction.hitWeight_double
#print axioms CollatzConjecture.DualDecayObstruction.hitWeight_one
#print axioms CollatzConjecture.DualDecayObstruction.ternary_divides
#print axioms CollatzConjecture.DualDecayObstruction.target_shift
#print axioms CollatzConjecture.DualDecayObstruction.origin_shift
#print axioms CollatzConjecture.DualDecayObstruction.target_terminal
#print axioms CollatzConjecture.DualDecayObstruction.target_odd
#print axioms CollatzConjecture.DualDecayObstruction.target_large
#print axioms CollatzConjecture.DualDecayObstruction.target_hits_one
#print axioms CollatzConjecture.DualDecayObstruction.target_nonperiodic
#print axioms CollatzConjecture.DualDecayObstruction.origin_pos
#print axioms CollatzConjecture.DualDecayObstruction.origin_to_target
#print axioms CollatzConjecture.DualDecayObstruction.origin_lt_target
#print axioms CollatzConjecture.DualDecayObstruction.first_hit_contrast_lower
#print axioms CollatzConjecture.DualDecayObstruction.contrast_le_target
#print axioms CollatzConjecture.DualDecayObstruction.origin_survival
#print axioms CollatzConjecture.DualDecayObstruction.normalized_growth
#print axioms CollatzConjecture.DualDecayObstruction.eventual_normalized_growth
#print axioms CollatzConjecture.DualDecayObstruction.no_eventual_power_decay
