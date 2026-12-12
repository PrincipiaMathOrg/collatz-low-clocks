import Mathlib

namespace CollatzConjecture.TriplingTiltedShell
open Finset

noncomputable def moment (r : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+2)*r^j

theorem sum_moment {r : ℝ} (rp : 0<r) (ro : r<1) : Summable (moment r) := by
  have rnorm : ‖r‖<1 := by rwa [Real.norm_eq_abs,abs_of_pos rp]
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 rnorm
  have b := (summable_geometric_of_lt_one rp.le ro).mul_left 2
  change Summable (fun j:ℕ => ((j:ℝ)+2)*r^j)
  simpa [add_mul] using a.add b

noncomputable def bound (r : ℝ) : ℝ := r^(-2:ℝ) * ∑' j, moment r j

/-- Uniform first geometric moment on the unit lattice translated by -t. -/
theorem lattice {t r : ℝ} (t0 : 0≤ t) (rp : 0<r) (ro : r<1) (m : ℕ) :
    ∑ k ∈ (range (m+1)).filter (fun k : ℕ => -1≤(k:ℝ)-t),
      ((k:ℝ)-t+2)*r^((k:ℝ)-t) ≤ bound r := by
  let n:=⌊t⌋₊
  let l:=n-1
  let A:Finset ℕ := (range (m+1)).filter (fun k => -1≤(k:ℝ)-t)
  have nl : l≤ n := Nat.sub_le .. 
  have ln1 : n≤ l+1 := by dsimp [l];omega
  have flo : (n:ℝ)≤ t := Nat.floor_le t0
  have hi : t<(n:ℝ)+1 := Nat.lt_floor_add_one t
  have lp : (l:ℝ)≤ t := (show (l:ℝ)≤ n by exact_mod_cast nl).trans flo
  have delta : -2 ≤ (l:ℝ)-t := by
    have h : (n:ℝ)≤ l+1 := by exact_mod_cast ln1
    linarith
  have kl {k} (hk : k∈A) : l≤ k := by
    have h := (mem_filter.mp hk).2
    have b : (n:ℝ)≤(k:ℝ)+1 := by linarith
    have b' : n≤ k+1 := by exact_mod_cast b
    dsimp [l];omega
  have point {k} (hk : k∈A) :
      ((k:ℝ)-t+2)*r^((k:ℝ)-t) ≤ r^(-2:ℝ)*moment r (k-l) := by
    have hs := (mem_filter.mp hk).2
    have nn : (0:ℝ) ≤ k-t+2 := by linarith
    have diff : ((k-l:ℕ):ℝ) = (k:ℝ)-l := Nat.cast_sub (kl hk)
    have split : (k:ℝ)-t = (l-t) + ((k-l:ℕ):ℝ) := by rw [diff];ring
    have e := Real.rpow_le_rpow_of_exponent_ge rp ro.le delta
    calc
      _ ≤ (((k-l:ℕ):ℝ)+2)*(r^(-2:ℝ)*r^(k-l)) := by
        apply mul_le_mul (by rw [diff];linarith)
        · rw [split,Real.rpow_add rp,Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right e (pow_nonneg rp.le _)
        · positivity
        · positivity
      _ = _ := by unfold moment;ring
  have inj : Set.InjOn (fun k:ℕ => k-l) A := by
    intro a ha b hb eqn
    have la:=kl ha
    have lb:=kl hb
    change a-l=b-l at eqn
    omega
  have ss := sum_moment rp ro
  calc
    _ ≤ ∑ k ∈ A,r^(-2:ℝ)*moment r (k-l) := sum_le_sum fun _ h => point h
    _ = r^(-2:ℝ) * ∑ j ∈ A.image (fun k:ℕ => k-l),moment r j := by
      rw [Finset.sum_image inj,Finset.mul_sum]
    _ ≤ bound r := mul_le_mul_of_nonneg_left
      (ss.sum_le_tsum _ (fun i _ => by unfold moment;positivity)) (by positivity)

/-- An endpoint factorization suffices to turn the killed-binomial estimate
into a uniform sharp count. C' is chosen before the count array. -/
theorem shell_of_factor {p H : ℝ} (hp : 1/2<p) (hp1 : p<1)
    (factor : ∀ m k : ℕ, k≤ m →
      1/(p^k*(1-p)^(m-k)) =
        (2:ℝ)^(H*(m:ℝ))*((1-p)/p)^((k:ℝ)-p*m))
    (C : ℝ) :
    ∃ C' : ℝ, 0≤ C' ∧ ∀ a : ℕ → ℕ → ℝ,
      (∀ m k, 0≤ a m k) →
      (∀ m k : ℕ, k≤ m → (k:ℝ)-p*m < -1 → a m k=0) →
      (∀ m k : ℕ, 1≤ m → k≤ m → -1≤(k:ℝ)-p*m →
        a m k*(p^k*(1-p)^(m-k)) ≤ C*((k:ℝ)-p*m+2)/(m:ℝ)^(3/2:ℝ)) →
      ∀ m : ℕ, 1≤ m →
        ∑ k ∈ range (m+1),a m k ≤ C'*(2:ℝ)^(H*(m:ℝ))/(m:ℝ)^(3/2:ℝ) := by
  let r:ℝ := (1-p)/p
  have pp : 0<p := by linarith
  have rp : 0<r := div_pos (by linarith) pp
  have ro : r<1 := (div_lt_one pp).mpr (by linarith)
  have C0 : 0≤ max 0 C := le_max_left .. 
  have bp : 0≤ bound r := by
    apply mul_nonneg (by positivity)
    apply tsum_nonneg
    intro j
    unfold moment
    positivity
  refine ⟨max 0 C*bound r,mul_nonneg C0 bp,?_⟩
  intro a _ supp endpoint m hm
  let A:Finset ℕ := (range (m+1)).filter (fun k : ℕ => -1≤(k:ℝ)-p*m)
  let F:ℝ := (max 0 C)*(2:ℝ)^(H*(m:ℝ))/(m:ℝ)^(3/2:ℝ)
  have Fp : 0≤ F := by dsimp [F];positivity
  have range_eq : ∑ k ∈ range (m+1), a m k = ∑ k ∈ A, a m k := by
    apply (sum_subset (filter_subset ..) ?_).symm
    intro k hk absent
    have lt : (k:ℝ)-p*m < -1 := lt_of_not_ge (fun yes => absent (mem_filter.mpr ⟨hk,yes⟩))
    exact supp m k (by simpa using hk) lt
  have term {k : ℕ} (hk : k∈A) :
      a m k ≤ F*(((k:ℝ)-p*m+2)*r^((k:ℝ)-p*m)) := by
    obtain ⟨hkr,side⟩ := mem_filter.mp hk
    have km : k≤ m := by simpa using hkr
    have weight : 0<p^k*(1-p)^(m-k) := mul_pos (pow_pos pp _) (pow_pos (by linarith) _)
    have w := endpoint m k hm km side
    have w' := mul_le_mul_of_nonneg_right w (show 0≤1/(p^k*(1-p)^(m-k)) by positivity)
    have cancel : (a m k*(p^k*(1-p)^(m-k)))*(1/(p^k*(1-p)^(m-k)))=a m k := by
      field_simp
    rw [cancel,factor m k km] at w'
    apply w'.trans
    have amp : 0≤((k:ℝ)-p*m+2)/(m:ℝ)^(3/2:ℝ)*
        ((2:ℝ)^(H*(m:ℝ))*r^((k:ℝ)-p*m)) := by
      apply mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)
    have maxC := mul_le_mul_of_nonneg_right (le_max_right 0 C) amp
    dsimp only [F,r] at *
    convert maxC using 1 <;> ring
  rw [range_eq]
  calc
    _ ≤ ∑ k ∈ A,F*(((k:ℝ)-p*m+2)*r^((k:ℝ)-p*m)) := sum_le_sum fun _ hk => term hk
    _ = F*(∑ k ∈ A,((k:ℝ)-p*m+2)*r^((k:ℝ)-p*m)) := (mul_sum ..).symm
    _ ≤ F*bound r := mul_le_mul_of_nonneg_left (lattice (by positivity) rp ro m) Fp
    _ = _ := by dsimp [F];ring

theorem entropy_factor {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (m k : ℕ) (km : k ≤ m) :
    1/(p^k*(1-p)^(m-k)) =
      (2:ℝ)^((-p*Real.logb 2 p-(1-p)*Real.logb 2 (1-p))*(m:ℝ)) *
      ((1-p)/p)^((k:ℝ)-p*m) := by
  have pp : 0 < p := by linarith
  have qp : 0 < 1-p := sub_pos.mpr hp1
  have rp : 0 < (1-p)/p := div_pos qp pp
  have logTwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [←Real.rpow_natCast p k, ←Real.rpow_natCast (1-p) (m-k),
    Real.rpow_def_of_pos pp, Real.rpow_def_of_pos qp, ←Real.exp_add,
    one_div, ←Real.exp_neg, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos rp, ←Real.exp_add, Real.log_div qp.ne' pp.ne',
    Nat.cast_sub km]
  unfold Real.logb
  congr 1
  field_simp [logTwo]
  ring


/-- Uniform upper shell count at the binary entropy exponent. -/
theorem sharp_shell {p : ℝ} (hp : 1/2<p) (hp1 : p<1) (C : ℝ) :
    ∃ C' : ℝ, 0≤ C' ∧ ∀ a : ℕ → ℕ → ℝ,
      (∀ m k, 0≤ a m k) →
      (∀ m k : ℕ, k≤ m → (k:ℝ)-p*m < -1 → a m k=0) →
      (∀ m k : ℕ, 1≤ m → k≤ m → -1≤(k:ℝ)-p*m →
        a m k*(p^k*(1-p)^(m-k)) ≤ C*((k:ℝ)-p*m+2)/(m:ℝ)^(3/2:ℝ)) →
      ∀ m : ℕ, 1≤ m →
        ∑ k ∈ range (m+1),a m k ≤ C'*(2:ℝ)^((-p*Real.logb 2 p-(1-p)*Real.logb 2 (1-p))*(m:ℝ))/(m:ℝ)^(3/2:ℝ) :=
  shell_of_factor hp hp1 (entropy_factor hp hp1) C

#print axioms sharp_shell
#print axioms lattice
#print axioms shell_of_factor
end CollatzConjecture.TriplingTiltedShell
