import Collatz.Community.Ledger.PeriodicRankStencil
import Collatz.Community.Ledger.SingleWindowSigns

namespace CollatzConjecture.OneSidedRankGap

open RankLift RankSign Fin.CommRing

theorem abs_ge_of_dvd {g j : ℤ} (hg : 0 < g) (hd : g ∣ j) (hj : j ≠ 0) :
    g ≤ |j| := by
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc; exact hj hc
  have hca : 1 ≤ |c| := by have := abs_pos.mpr hc0; omega
  rw [hc, abs_mul, abs_of_pos hg]
  nlinarith

theorem dyadic_difference_ne_zero {u v x y : ℕ}
    (hx : Odd x) (hy : Odd y) (hxy : x ≠ y) :
    (2 : ℤ) ^ u * x - (2 : ℤ) ^ v * y ≠ 0 := by
  let m := min u v
  have hu : m + (u - m) = u := by dsimp [m]; omega
  have hv : m + (v - m) = v := by dsimp [m]; omega
  have hz : u - m = 0 ∨ v - m = 0 := by dsimp [m]; omega
  have hi := SingleWindowSigns.normalized_difference_ne_zero
    (p := u - m) (q := v - m) hy hx hxy.symm hz
  have he : (2 : ℤ) ^ u * x - (2 : ℤ) ^ v * y =
      (2 : ℤ) ^ m * ((2 : ℤ) ^ (u - m) * x - (2 : ℤ) ^ (v - m) * y) := by
    rw [mul_sub, ← mul_assoc, ← pow_add, hu, ← mul_assoc, ← pow_add, hv]
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hi

theorem dyadic_difference_lower {u v x y : ℕ}
    (hx : Odd x) (hy : Odd y) (hxy : x ≠ y) :
    min ((2 : ℤ) ^ u) ((2 : ℤ) ^ v) ≤
      |(2 : ℤ) ^ u * x - (2 : ℤ) ^ v * y| := by
  have hmin : min ((2 : ℤ) ^ u) ((2 : ℤ) ^ v) = (2 : ℤ) ^ min u v := by
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_right₀ (by norm_num) h)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_right₀ (by norm_num) h)]
  rw [hmin]
  apply abs_ge_of_dvd (by positivity) _ (dyadic_difference_ne_zero hx hy hxy)
  apply dvd_sub
  · refine ⟨(2 : ℤ) ^ (u - min u v) * x, ?_⟩
    rw [← mul_assoc, ← pow_add, show min u v + (u - min u v) = u by omega]
  · refine ⟨(2 : ℤ) ^ (v - min u v) * y, ?_⟩
    rw [← mul_assoc, ← pow_add, show min u v + (v - min u v) = v by omega]

theorem equal_weight_difference_lower {u x y : ℕ}
    (hx : Odd x) (hy : Odd y) (hxy : x ≠ y) :
    2 * (2 : ℤ) ^ u ≤ |(2 : ℤ) ^ u * x - (2 : ℤ) ^ u * y| := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hxz : (x : ℤ) = 2 * (a : ℤ) + 1 := by omega
  have hyz : (y : ℤ) = 2 * (b : ℤ) + 1 := by omega
  apply abs_ge_of_dvd (by positivity) _ (dyadic_difference_ne_zero ⟨a, ha⟩ ⟨b, hb⟩ hxy)
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [hxz, hyz]
  ring

theorem exact_dyadic_lower {u v x y : ℕ}
    (hx : Odd x) (hy : Odd y) (hxy : x ≠ y) :
    (if u = v then 2 * (2 : ℤ) ^ u else min ((2 : ℤ) ^ u) ((2 : ℤ) ^ v)) ≤
      |(2 : ℤ) ^ u * x - (2 : ℤ) ^ v * y| := by
  split_ifs with h
  · subst v; exact equal_weight_difference_lower hx hy hxy
  · exact dyadic_difference_lower hx hy hxy

theorem weighted_positive {I : Type*} [Fintype I]
    {next : I → I} {scale J a b : I → ℤ} {w : I → ℝ} {Q : ℝ}
    (hrec : Recurrence next scale J (b - a)) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hnz : ∀ i, J i ≠ 0) (hlower : ∀ i, min (a i) (b i) ≤ |J i|)
    (hQ : Q ≤ 4) (hratio : ∀ i, (a i : ℝ) ≤ Q * (b i : ℝ))
    (hw : ∀ i, 0 ≤ w i) (heval : 0 < eval w J) : ∀ i, 0 < J i := by
  have hforce (i : I) : -3 * min (a i) (b i) ≤ b i - a i := by
    by_cases hab : a i ≤ b i
    · rw [min_eq_left hab]
      have := ha i
      omega
    · have hbr : (0 : ℝ) ≤ b i := by exact_mod_cast (hb i).le
      have har : (a i : ℝ) ≤ 4 * (b i : ℝ) :=
        (hratio i).trans (mul_le_mul_of_nonneg_right hQ hbr)
      have hai : a i ≤ 4 * b i := by exact_mod_cast har
      rw [min_eq_right (by omega)]
      omega
  have hstep (i : I) (hi : 0 < J i) : 0 < J (next i) := by
    have hl : min (a i) (b i) ≤ J i := by simpa only [abs_of_pos hi] using hlower i
    have hr := hrec i
    have hf := hforce i
    change scale i * J (next i) = 3 * J i + (b i - a i) at hr
    have hp : 0 ≤ scale i * J (next i) := by omega
    have hp' : 0 ≤ J (next i) := (mul_nonneg_iff_of_pos_left (hscale i)).mp hp
    exact lt_of_le_of_ne hp' (hnz _).symm
  have hs : ∃ i, 0 < J i := by
    by_contra! h
    have hnon : eval w J ≤ 0 := by
      exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
        (by exact_mod_cast h i))
    linarith
  obtain ⟨i₀, hi₀⟩ := hs
  have hn (n : ℕ) : 0 < J (next^[n] i₀) := by
    induction n with
    | zero => exact hi₀
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hstep _ ih
  intro i
  obtain ⟨n, rfl⟩ := hcycle i₀ i
  exact hn n

theorem weighted_gap {I : Type*} [Fintype I]
    {next : I ≃ I} {scale J a b : I → ℤ} {w : I → ℝ} {Q lam factor : ℝ}
    (hrec : Recurrence next scale J (b - a)) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hnz : ∀ i, J i ≠ 0) (hlower : ∀ i, min (a i) (b i) ≤ |J i|)
    (hQ₁ : 1 ≤ Q) (hQ₄ : Q ≤ 4) (hratio : ∀ i, (a i : ℝ) ≤ Q * (b i : ℝ))
    (hw : ∀ i, 0 ≤ w i) (heval : 0 < eval w J) (hea : 0 < eval w a)
    (hlam : 3 ≤ lam) (hcal : ∀ i, w i * (scale i : ℝ) = lam * w (next i))
    (hfactor : eval w (b - a) = factor * eval w a) : lam - 3 ≤ Q * factor := by
  have hp := weighted_positive hrec hscale hcycle ha hb hnz hlower hQ₄ hratio hw heval
  have hbound : eval w a ≤ Q * eval w J := by
    have hpoint (i : I) : (a i : ℝ) ≤ Q * (J i : ℝ) := by
      have hmin : (a i : ℝ) ≤ Q * (min (a i) (b i) : ℝ) := by
        by_cases h : a i ≤ b i
        · have hr : (a i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast h
          rw [min_eq_left hr]
          have har : (0 : ℝ) ≤ a i := by exact_mod_cast (ha i).le
          nlinarith
        · have hr : (b i : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (show b i ≤ a i by omega)
          rw [min_eq_right hr]
          exact hratio i
      have hm : (min (a i) (b i) : ℝ) ≤ (J i : ℝ) := by
        exact_mod_cast (show min (a i) (b i) ≤ J i by
          simpa only [abs_of_pos (hp i)] using hlower i)
      exact hmin.trans (mul_le_mul_of_nonneg_left hm (by linarith))
    calc
      eval w a ≤ ∑ i, w i * (Q * (J i : ℝ)) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i))
      _ = Q * eval w J := by simp only [eval, Finset.mul_sum]; congr 1; funext i; ring
  have hbal := hrec.eval_balance hcal
  apply le_of_mul_le_mul_right _ hea
  calc
    (lam - 3) * eval w a ≤ (lam - 3) * (Q * eval w J) :=
      mul_le_mul_of_nonneg_left hbound (by linarith)
    _ = Q * ((lam - 3) * eval w J) := by ring
    _ = Q * eval w (b - a) := by rw [hbal]
    _ = (Q * factor) * eval w a := by rw [hfactor]; ring



theorem predecessor_ne_self {k d : ℕ} (hd0 : 0 < d) (hd : d < k + 1)
    (r : Fin (k + 1)) : predecessor k d r ≠ r := by
  intro h
  have hz : (d : Fin (k + 1)) = 0 := by
    have ht : r - (d : Fin (k + 1)) = r := by simpa only [predecessor_apply] using h
    linear_combination -ht
  have hv := Fin.natCast_eq_zero.mp hz
  have := Nat.le_of_dvd hd0 hv
  omega

def dyadicForcing {k : ℕ} (h : Fin (k + 1) → ℕ) : Fin (k + 1) → ℤ := fun r => 2 ^ h r

def dyadicState {k : ℕ} (h X : Fin (k + 1) → ℕ) : Fin (k + 1) → ℤ :=
  fun r => 2 ^ h r * X r

theorem rank_difference_bounds {k d : ℕ} (hd0 : 0 < d) (hd : d < k + 1)
    (h X : Fin (k + 1) → ℕ) (hodd : ∀ r, Odd (X r))
    (hinj : Function.Injective X) (r : Fin (k + 1)) :
    PeriodicRank.shiftDifference k d (dyadicState h X) r ≠ 0 ∧
      min (dyadicForcing h r) (transport k d (dyadicForcing h) r) ≤
        |PeriodicRank.shiftDifference k d (dyadicState h X) r| ∧
      (if wrap k d r + h (predecessor k d r) = h r then 2 * (2 : ℤ) ^ h r
       else min (dyadicForcing h r) (transport k d (dyadicForcing h) r)) ≤
        |PeriodicRank.shiftDifference k d (dyadicState h X) r| := by
  have hxy : X (predecessor k d r) ≠ X r := fun he =>
    predecessor_ne_self hd0 hd r (hinj he)
  have he : PeriodicRank.shiftDifference k d (dyadicState h X) r =
      (2 : ℤ) ^ (wrap k d r + h (predecessor k d r)) * X (predecessor k d r) -
        (2 : ℤ) ^ h r * X r := by
    simp only [PeriodicRank.shiftDifference_apply, dyadicState, pow_add]
    ring
  have hf : transport k d (dyadicForcing h) r =
      (2 : ℤ) ^ (wrap k d r + h (predecessor k d r)) := by
    simp only [transport_apply, dyadicForcing, pow_add]
  rw [he, hf]
  dsimp only [dyadicForcing]
  refine ⟨dyadic_difference_ne_zero (hodd _) (hodd _) hxy, ?_, ?_⟩
  · simpa only [min_comm] using dyadic_difference_lower (u := wrap k d r + h (predecessor k d r))
      (v := h r) (hodd _) (hodd _) hxy
  · split_ifs with heq
    · rw [heq]
      exact equal_weight_difference_lower (hodd _) (hodd _) hxy
    · simpa only [min_comm] using dyadic_difference_lower
        (u := wrap k d r + h (predecessor k d r)) (v := h r) (hodd _) (hodd _) hxy

theorem rank_gap {k s d : ℕ} (hcop : Nat.Coprime s (k + 1))
    (hd0 : 0 < d) (hd : d < k + 1) (h X : Fin (k + 1) → ℕ)
    (hX : ∀ r, 0 < X r) (hodd : ∀ r, Odd (X r)) (hinj : Function.Injective X)
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r)
      (dyadicState h X) (dyadicForcing h))
    {ω Q : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2)
    (hQ₁ : 1 ≤ Q) (hQ₄ : Q ≤ 4)
    (hratio : ∀ r, (dyadicForcing h r : ℝ) ≤ Q * (transport k d (dyadicForcing h) r : ℝ)) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ Q * (ω ^ d - 1) := by
  have hw0 : 0 < ω := by linarith
  have heval {V : Fin (k + 1) → ℤ} (hV : ∀ i, 0 < V i) :
      0 < eval (fun r => ω ^ r.val) V := by
    exact Finset.sum_pos (fun r _ => mul_pos (pow_pos hw0 _) (by exact_mod_cast hV r))
      Finset.univ_nonempty
  have hF : ∀ r, 0 < dyadicForcing h r := fun r => by dsimp [dyadicForcing]; positivity
  have hG : ∀ r, 0 < dyadicState h X r := by
    intro r
    exact mul_pos (by positivity) (by exact_mod_cast hX r)
  have hef := heval hF
  have heg := heval hG
  have hcal := RankGap.transport_calibration k s hω
  have hbal := hrec.eval_balance hcal
  have hpos : 0 < ω ^ s - 3 := by
    rw [hbal] at hef
    exact (mul_pos_iff_of_pos_right heg).mp hef
  refine ⟨hpos, ?_⟩
  have hmap := hrec.map (PeriodicRank.shiftDifference k d)
    (fun V => PeriodicRank.shiftDifference_transport k d s V)
  have hj := PeriodicRank.eval_shiftDifference k d (dyadicState h X) hω
  have hdw : 0 < ω ^ d - 1 := sub_pos.mpr (one_lt_pow₀ hw hd0.ne')
  have heJ : 0 < eval (fun r => ω ^ r.val) (PeriodicRank.shiftDifference k d (dyadicState h X)) := by
    rw [hj]
    exact mul_pos hdw heg
  have hforce : PeriodicRank.shiftDifference k d (dyadicForcing h) =
      transport k d (dyadicForcing h) - dyadicForcing h := rfl
  rw [hforce] at hmap
  exact weighted_gap hmap (fun _ => by positivity) (predecessor_transitive k s hcop)
    hF (fun r => mul_pos (by positivity) (hF _))
    (fun r => (rank_difference_bounds hd0 hd h X hodd hinj r).1)
    (fun r => (rank_difference_bounds hd0 hd h X hodd hinj r).2.1)
    hQ₁ hQ₄ hratio (fun _ => (pow_pos hw0 _).le) heJ (heval hF) (by linarith) hcal
    (PeriodicRank.eval_shiftDifference k d (dyadicForcing h) hω)

theorem one_step_contradiction {k s : ℕ}
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2)
    (hlog : 1 < (s : ℝ) * Real.log 2 - (k + 1 : ℕ) * Real.log 3)
    (hgap : ω ^ s - 3 ≤ 2 * (ω - 1)) : False := by
  have hn : (0 : ℝ) < k + 1 := by positivity
  have hln := congrArg Real.log hω
  rw [Real.log_pow] at hln
  have hw0 : 0 < ω := by linarith
  have hratio : 0 < ω ^ s / 3 := by positivity
  have hlogratio : (k + 1 : ℕ) * Real.log (ω ^ s / 3) =
      (s : ℝ) * Real.log 2 - (k + 1 : ℕ) * Real.log 3 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast at *
    linear_combination (s : ℝ) * hln
  have hlow := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hratio) hn.le
  have hroot := one_add_mul_sub_le_pow (a := ω) (by linarith) (k + 1)
  rw [hω] at hroot
  push_cast at hlogratio hlog hln hroot
  rw [hlogratio] at hlow
  have hup := mul_le_mul_of_nonneg_left hgap hn.le
  have hstrict : (3 : ℝ) < ((k : ℝ) + 1) * (ω ^ s - 3) := by nlinarith
  nlinarith

#print axioms rank_difference_bounds
#print axioms rank_gap
#print axioms one_step_contradiction

end CollatzConjecture.OneSidedRankGap
