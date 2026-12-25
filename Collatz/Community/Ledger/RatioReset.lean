import Collatz.Community.Ledger.TieCost
import Collatz.Ledger.HLRatioStep
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# When the absolute and relative unit minima coincide
At cost at most 5/3, the least price point also minimizes x/K(x).
At cost at most 7/4, any exception forces both choices to coincide
on the next date. The proof uses the crossing of an accumulated clock
with the initial price difference. See n-288b92b877.
-/

namespace CollatzConjecture.RatioReset

/-- At the first date crossing the exponent h the discrepancy reaches one scaled
unit. If the exponent reaches h exactly, parity supplies a second scaled unit. -/
theorem cross (y E : ℕ → ℕ) (x h : ℕ) (odd : x%2=1) (yo : ∀ i, y i%2=1)
    (z : E 0=0) (inc : ∀ i, E i < E (i+1))
    (recY : ∀ i, 2^E (i+1)*y (i+1)=3*(2^E i*y i)+2^E i)
    (lt : y 0 < 2^h*x) :
    ∃ n, h≤E n ∧ 2^E n*y n + 2^h ≤ 3^n*(2^h*x) ∧
      (E n=h → 2^E n*y n + 2*2^h ≤ 3^n*(2^h*x)) := by
  have grow (i : ℕ) : i ≤ E i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := inc i; omega
  have reaches : ∃ i, h ≤ E i := ⟨h, grow h⟩
  let n := Nat.find reaches
  have positive (i : ℕ) (hi : i ≤ n) : 2^E i*y i < 3^i*(2^h*x) := by
    induction i with
    | zero => simpa [z] using lt
    | succ i ih =>
      have small : E i < h := Nat.lt_of_not_ge (Nat.find_min reaches (by omega : i < n))
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 small.le
      have rhs : 3^i*(2^h*x) = 2^E i*(3^i*q*x) := by rw [hq]; ring
      have prev := ih (by omega)
      rw [rhs] at prev
      have ly : y i < 3^i*q*x := Nat.lt_of_mul_lt_mul_left prev
      have jump := Nat.mul_le_mul_left (2^E i) (show y i + 1 ≤ 3^i*q*x by omega)
      rw [Nat.mul_add, Nat.mul_one, ← rhs] at jump
      rw [recY, pow_succ', Nat.mul_assoc]
      have nz : 0 < 2^E i := Nat.pow_pos (by decide : 0 < 2)
      omega
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (Nat.find_spec reaches)
  have rhs : 3^n*(2^h*x) = 2^h*(3^n*x) := by ring
  have diff := positive n (by omega)
  change 2^E n = 2^h*q at hq
  rw [hq, rhs, Nat.mul_assoc] at diff
  have one : q*y n < 3^n*x := Nat.lt_of_mul_lt_mul_left diff
  refine ⟨n, Nat.find_spec reaches, ?_, ?_⟩
  · rw [rhs, hq, Nat.mul_assoc, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ one
  · intro hit
    have py : 3^n % 2 = 1 := by
      induction n with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have parity : (3^n*x)%2 = 1 := by rw [Nat.mul_mod, py, odd]
    have prev := positive n (by omega)
    rw [hit, rhs] at prev
    have ly : y n < 3^n*x := Nat.lt_of_mul_lt_mul_left prev
    have evenGap : y n + 2 ≤ 3^n*x := by have := yo n; omega
    rw [hit, rhs, Nat.mul_comm 2 (2^h), ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ evenGap


end CollatzConjecture.RatioReset

namespace CollatzConjecture.RatioReset

/-- Charge the all-one lower bound on the initial segment and retain
the exact residual cost. No sign assumption on that residual is needed. -/
theorem cost_floor (U F : ℕ → ℝ) (d : ℕ → ℕ) (pos : ∀ i, 0 < U i)
    (lo : ∀ i, 1 ≤ d i) (rate : ∀ i, 2^d i * U (i+1) = 3 * U i)
    (fr : ∀ i, 3*F i = 1 + 2^d i * F (i+1)) (n : ℕ) :
    1-(2/3:ℝ)^n + U 0 * (F n/U n) ≤ F 0 := by
  have aux (k i : ℕ) : 1-(2/3:ℝ)^k + U i * (F (i+k)/U (i+k)) ≤ F i := by
    induction k generalizing i with
    | zero =>
      rw [Nat.add_zero, pow_zero, sub_self, zero_add, mul_div_cancel₀ _ (pos i).ne']
    | succ k ih =>
      have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (lo i)
      rw [pow_one] at hp
      have hr : 0 ≤ 1 - (2/3:ℝ)^k :=
        sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      have ht := congrArg (fun y => y * (F (i+1+k) / U (i+1+k))) (rate i)
      have hs := mul_le_mul_of_nonneg_left (ih (i+1)) (show (0:ℝ) ≤ 2^d i by positivity)
      rw [show i+(k+1) = i+1+k by omega, pow_succ]
      linarith only [hs, ht, fr i, mul_le_mul_of_nonneg_right hp hr]
  simpa only [Nat.zero_add] using aux n 0

theorem margin (n : ℕ) : (7/9:ℝ) ≤ 1-(2/3:ℝ)^n+2/3^n := by
  by_cases hn : n < 4
  · rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num) (show 4 ≤ n by omega)
  linarith only [hp, show (0:ℝ) ≤ 2/3^n by positivity]

end CollatzConjecture.RatioReset

namespace CollatzConjecture.RatioReset
open TieCost Function

/-- A small score defect forces two actual unit gaps. -/
theorem rem_of_defect {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U : ℕ → ℝ} {x : ℕ}
    (r : Track P S E d K U) (px : P 0 x)
    (dx : ∀ i, 1 < K (S^[i] x) - (S^[i] x : ℕ))
    (small : K x - (x:ℝ) ≤ 13/12) : x%8=7 := by
  have one {i y : ℕ} (p : P i y) (h : K y - (y:ℝ) ≤ 9/8)
      (hn : 1 < K (S y) - (S y:ℝ)) :
      E y = 1 ∧ 2 * (K (S y) - (S y:ℝ)) = 3*(K y - (y:ℝ))-1 := by
    have hv : (2:ℝ)^E y * S y = 3*(y:ℝ)+1 := by exact_mod_cast r.val p
    have hd : (2:ℝ)^E y * (K (S y) - (S y:ℝ)) = 3*(K y - (y:ℝ))-1 := by
      linarith only [hv, r.jump p]
    have he : E y = 1 := by
      by_contra ne
      have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 2 ≤ E y by have := r.gap p; omega)
      have hh := mul_lt_mul_of_pos_left hn (show (0:ℝ) < 2^E y by positivity)
      linarith only [h, hh, hp, hd]
    rw [he, pow_one] at hd
    exact ⟨he, hd⟩
  have py := (r.next px).1
  obtain ⟨hx, hxy⟩ := one px (by linarith only [small]) (dx 1)
  have hy := (one py (by linarith only [small, hxy]) (dx 2)).1
  have vx := r.val px
  have vy := r.val py
  rw [hx, pow_one] at vx
  rw [hy, pow_one] at vy
  have ho := r.odd (r.next py).1
  omega

theorem first_digit {U F : ℕ → ℝ} {d : ℕ → ℕ} {v : ℝ}
    (cost : F 0 ≤ 7/4) (vpos : 0 < U 0) (step : 2^d 0 * U 1 = 3*U 0)
    (pay : 3*F 0 = 1 + 2^d 0 * F 1) (floor : 1 < F 1)
    (price : 4*v = 3*U 0) (minv : U 1 ≤ v) :
    d 0 = 2 ∧ U 1 = v ∧ F 1 ≤ 17/16 := by
  have low : 2 ≤ d 0 := by
    have h : (2:ℝ)^2 * v ≤ 2^d 0 * v := by
      have hp := mul_le_mul_of_nonneg_left minv (show (0:ℝ) ≤ 2^d 0 by positivity)
      linarith only [hp, price, step]
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      (le_of_mul_le_mul_right h (by linarith only [price, vpos]))
  have eq : d 0 = 2 := by
    by_contra ne
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 3 ≤ d 0 by omega)
    have hh := mul_lt_mul_of_pos_left floor (show (0:ℝ) < 2^d 0 by positivity)
    linarith only [hh, hp, cost, pay]
  rw [eq] at step pay
  exact ⟨eq, by linarith only [price, step], by linarith only [pay, cost]⟩

end CollatzConjecture.RatioReset

namespace CollatzConjecture.RatioReset

private theorem divide {h e y t x : ℕ} (le : h ≤ e)
    (eq : 2^e*y + 2^h = t*(2^h*x)) : 2^(e-h)*y + 1 = t*x := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (by decide)) (n := 2^h)
  calc
    2^h*(2^(e-h)*y+1) = 2^(h+(e-h))*y+2^h := by rw [pow_add]; ring
    _ = t*(2^h*x) := by rwa [show h+(e-h)=e by omega]
    _ = 2^h*(t*x) := by ring

private theorem small_power {k y t : ℕ} (eq : 2^k*y+1=t) (hm : t%8≠1) : k ≤ 2 := by
  by_contra! no
  obtain ⟨j, hj⟩ := Nat.pow_dvd_pow 2 (show 3 ≤ k by omega)
  change 2^k = 8*j at hj
  rw [hj, Nat.mul_assoc] at eq
  omega

private theorem four_mod {k y t : ℕ} (odd : y%2=1)
    (eq : 2^k*y+1=t) (hm : t%8=5) : k=2 := by
  have bound := small_power eq (by omega)
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
  · simp at eq; omega
  · simp at eq; omega
  · rfl

theorem one_eq (x h : ℕ) (y E : ℕ → ℕ) (rem : x%8=7) (yo : ∀ i, y i%2=1)
    (bound : h≤E 1) (eq : 2^E 1*y 1+2^h=3^1*(2^h*x)) :
    E 1=h+2 ∧ 4*y 1+1=3*x := by
  have q := divide bound eq
  simp only [pow_one] at q
  have k := four_mod (yo 1) q (by omega)
  rw [k] at q
  exact ⟨by omega, q⟩

theorem four_bound (x h n : ℕ) (y E : ℕ → ℕ) (rem : x%8=7)
    (yo : ∀ i, y i%2=1) (inc : ∀ i, E i<E (i+1))
    (recY : ∀ i, 2^E (i+1)*y (i+1)=3*(2^E i*y i)+2^E i)
    (bound : h≤E n) (eq : 2^E n*y n+2^h=3^n*(2^h*x)) (cases : n=2 ∨ n=3) :
    2^E 4*y 4 ≤ 3^4*(2^h*x)+2^h := by
  have q := divide bound eq
  have last := recY 3
  change 2^E 4*y 4=3*(2^E 3*y 3)+2^E 3 at last
  change 2^E 4*y 4 ≤ 81*(2^h*x)+2^h
  rcases cases with rfl | rfl
  · change 2^(E 2-h)*y 2+1=9*x at q
    have k := small_power q (by omega)
    have odd := yo 2
    have k2 : E 2-h=1 := by
      rcases (show E 2-h=0 ∨ E 2-h=1 ∨ E 2-h=2 by omega) with h0 | h1 | h2
      · rw [h0] at q; simp at q; omega
      · exact h1
      · rw [h2] at q; change 4*y 2+1=9*x at q; omega
    rw [k2, pow_one] at q
    have e2 : E 2=h+1 := by omega
    have r := recY 2
    change 2^E 3*y 3=3*(2^E 2*y 2)+2^E 2 at r
    have s (i : ℕ) (hi : E 2+i=E 3) : 2^i*y 3=3*y 2+1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (by decide)) (n := 2^E 2)
      calc
        2^E 2*(2^i*y 3) = 2^(E 2+i)*y 3 := by rw [pow_add,Nat.mul_assoc]
        _ = 3*(2^E 2*y 2)+2^E 2 := by rwa [hi]
        _ = 2^E 2*(3*y 2+1) := by ring
    have ij : E 2 < E 3 := inc 2
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ij.le
    have t := s j hj.symm
    have j1 : j=1 := by
      by_contra! no
      obtain ⟨u, hu⟩ := Nat.pow_dvd_pow 2 (show 2 ≤ j by omega)
      change 2^j=4*u at hu
      rw [hu, Nat.mul_assoc] at t
      omega
    have price2 : 2^E 2=2^h*2 := by rw [e2, pow_succ]
    have price3 : 2^E 3=2^h*4 := by rw [hj,j1,pow_succ,price2]; omega
    change 2^E 2*y 2+2^h=9*(2^h*x) at eq
    omega
  · change 2^(E 3-h)*y 3+1=27*x at q
    have k := four_mod (yo 3) q (by omega)
    have e3 : E 3=h+2 := by omega
    have price3 : 2^E 3=2^h*4 := by rw [e3,pow_add]; rfl
    change 2^E 3*y 3+2^h=27*(2^h*x) at eq
    omega


end CollatzConjecture.RatioReset

namespace CollatzConjecture.RatioReset

theorem tiny (x h n : ℕ) (y E : ℕ → ℕ) (D F : ℝ) (dx : 1<D)
    (res : D≤13/12 → x%8=7) (yo : ∀ i, y i%2=1)
    (inc : ∀ i, E i < E (i+1))
    (recY : ∀ i, 2^E (i+1)*y (i+1)=3*(2^E i*y i)+2^E i)
    (bound : h≤E n) (gap : 2^E n*y n+2^h≤3^n*(2^h*x))
    (low : ∀ i, ∀ k : ℤ, (2:ℤ)^E i * y i + k*2^h ≤ 3^i*(2^h*(x:ℤ)) →
      D+1-(2/3:ℝ)^i + (k:ℝ)/3^i ≤ F) (cap : F≤7/4) :
    D+2/3 ≤ F ∧ E 1=h+2 ∧ 4*y 1+1=3*x := by
  have one := low n 1 (by rw [one_mul]; exact_mod_cast gap)
  norm_num only [Int.cast_one] at one
  have dates : n=1 ∨ n=2 ∨ n=3 := by
    by_cases late : 4 ≤ n
    · have power := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
        (by norm_num) late
      norm_num at power
      have nonneg : (0:ℝ) ≤ 1/3^n := by positivity
      linarith
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with rfl|ht
    · norm_num at one
      linarith
    · exact ht
  have useful : D+2/3 ≤ F := by
    rcases dates with rfl|rfl|rfl <;> norm_num at one <;> linarith
  have rem := res (by linarith)
  have noTwo : ¬ 2^E n*y n + 2*2^h ≤ 3^n*(2^h*x) := by
    intro double
    have charge := low n 2 (by exact_mod_cast double)
    norm_num only [Int.cast_ofNat] at charge
    linarith only [margin n, charge, dx, cap]
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 bound
  have left : 2^E n*y n=2^h*(q*y n) := by rw [hq,Nat.mul_assoc]
  have right : 3^n*(2^h*x)=2^h*(3^n*x) := by ring
  have pos : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  have eq : 2^E n*y n+2^h=3^n*(2^h*x) := by
    rw [left, right, ← Nat.mul_succ] at gap ⊢
    rw [left, right, Nat.mul_comm 2 (2^h), ← Nat.mul_add] at noTwo
    have upper := Nat.le_of_mul_le_mul_left gap pos
    have lower : ¬ q*y n+2 ≤ 3^n*x := fun hle => noTwo (Nat.mul_le_mul_left _ hle)
    rw [show (q*y n).succ=3^n*x by omega]
  refine ⟨useful, ?_⟩
  rcases dates with rfl | later
  · exact one_eq x h y E rem yo bound eq
  · have bad := four_bound x h n y E rem yo inc recY bound eq later
    have ibad : (2:ℤ)^E 4 * y 4 ≤ 3^4*(2^h*(x:ℤ))+2^h := by exact_mod_cast bad
    have charge := low 4 (-1) (by linarith only [ibad])
    norm_num at charge
    linarith


end CollatzConjecture.RatioReset

namespace CollatzConjecture.RatioReset
open TieCost Function

variable {P : ℕ → ℕ → Prop} {S e d : ℕ → ℕ} {K U F : ℕ → ℝ}
  {x y h : ℕ}

theorem defects (r : Track P S e d K U) (fp : ∀ i, 0<F i)
    (fr : ∀ i, 3*F i=1+2^d i*F (i+1)) {i x : ℕ} (p : P i x) :
    1 < K x-(x:ℝ) ∧ (U i≤K x → (K x-(x:ℝ))/K x ≤ F i/U i) := by
  let z (j : ℕ) := S^[j] x
  have mem (j : ℕ) : P (i+j) (z j) := by
    induction j with
    | zero => exact p
    | succ j ih =>
      simpa only [z,iterate_succ_apply',Nat.add_succ] using (r.next ih).1
  let a : Ray (fun j => U (i+j)) (fun j => d (i+j)) :=
    { z := z
      e := fun j => e (z j)
      K := fun j => K (z j)
      pos := fun j => by
        have o := r.odd (mem j)
        have l : 0 < z j := by omega
        exact lt_of_lt_of_le (by exact_mod_cast l) (r.major (mem j))
      epos := fun j => r.gap (mem j)
      value := fun j => by simpa only [z,iterate_succ_apply'] using r.val (mem j)
      rate := fun j => by simpa only [z,iterate_succ_apply'] using r.jump (mem j)
      major := fun j => r.major (mem j)
      low := fun j hj => by
        apply r.least (mem j)
        obtain _|j := j
        · omega
        simpa only [z,iterate_succ_apply'] using (r.next (mem j)).2
      limit := r.limit p }
  have est := a.bounds (fun j => r.pos _) (fun j => r.lo _) (fun j => r.rate _)
    (fun j => F (i+j)) (fun j => fp _) (fun j => fr _)
  refine ⟨est.1,fun w => ?_⟩
  rw [div_le_div_iff₀ ((r.pos i).trans_le w) (r.pos i)]
  have v : (K x-(x:ℝ)-1/3)*U i ≤ K x*(F i-1/3) := est.2.1
  linarith only [v,w]

theorem compare (r : Track P S e d K U) (fp : ∀ i, 0<F i)
    (fr : ∀ i, 3*F i=1+2^d i*F (i+1))
    {i t : ℕ} (p : P i t) (w : U i ≤ K t) {m : ℕ} (k : ℤ)
    (rate : (2:ℝ)^m * K t = 3^i*(2^h*U 0))
    (gap : (2:ℤ)^m * t + k*2^h ≤ 3^i*(2^h*(x:ℤ))) :
    U 0-(x:ℝ)+1-(2/3:ℝ)^i + (k:ℝ)/3^i ≤ F 0 := by
  have g : (2:ℝ)^m * t + k*2^h ≤ 3^i*(2^h*(x:ℝ)) := by exact_mod_cast gap
  have j := (defects r fp fr p).2 w
  have p₀ := r.pos 0
  have pt := (r.pos i).trans_le w
  have eq : U 0*((K t - (t:ℝ))/K t) = U 0 - 2^m * (t:ℝ)/(3^i*2^h) := by
    have u : (3:ℝ)^i*2^h * U 0 = 2^m * K t := by rw [mul_assoc,rate]
    field_simp
    linarith only [congrArg (fun z : ℝ => z*t) u]
  have a : 2^m * (t:ℝ)/(3^i*2^h) + (k:ℝ)/3^i ≤ x := by
    field_simp
    linarith only [g]
  have hj := mul_le_mul_of_nonneg_left j p₀.le
  linarith only [cost_floor U F d r.pos r.lo r.rate fr i, hj,eq,a]

end CollatzConjecture.RatioReset

namespace CollatzConjecture.RatioReset
open TieCost Function

variable {P : ℕ → ℕ → Prop} {S e d : ℕ → ℕ} {K U : ℕ → ℝ} {x v h : ℕ} {B : ℝ}

theorem reset (r : Track P S e d K U) (cost : ℕ → ℕ → ℝ)
    (step : ∀ i k, 3*cost i (k+1) = 1+2^d i * cost (i+1) k)
    (zero : ∀ i, cost i 0 = 0) (small : ∀ k, cost 0 k ≤ B) (cap : B ≤ 7/4)
    (px : P 0 x) (pv : P 0 v) (uv : v%3≠0) (kx : K x = U 0) (kv : K v = 2^h*U 0)
    (lt : v < 2^h*x) (ev : e v ≤ 4) :
    5/3 < B ∧ v+1=2*x ∧ d 0=2 ∧ U 1=K (S v) ∧ 4*S v+1=3*x ∧ ∀ k, cost 1 k ≤ 17/16 := by
  let F : ℕ → ℝ := Nat.rec B (fun i u => (3*u-1)/2^d i)
  have eq (i : ℕ) : 3*F i=1+2^d i*F (i+1) := by
    change 3*F i=1+2^d i*((3*F i-1)/2^d i)
    field_simp
    ring
  have bd (i k : ℕ) : cost i k ≤ F i := by
    induction i generalizing k with
    | zero => exact small k
    | succ i ih =>
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^d i by positivity)
      linarith only [step i k,eq i,ih (k+1)]
  have fp (i : ℕ) : 0 < F i := by
    have c := step i 0
    rw [zero,mul_zero] at c
    linarith only [c,bd i 1]
  let y (i : ℕ) := S^[i] v
  let E : ℕ → ℕ := Nat.rec 0 (fun i t => t+e (y i))
  have mem {a : ℕ} (p : P 0 a) (i : ℕ) : P i (S^[i] a) := by
    induction i with
    | zero => exact p
    | succ i ih => rw [iterate_succ_apply']; exact (r.next ih).1
  have w (i : ℕ) : U i ≤ K (y i) := by
    apply r.least (mem pv i)
    cases i with
    | zero => exact uv
    | succ i => rw [iterate_succ_apply']; exact (r.next (mem pv i)).2
  have yo (i : ℕ) : y i%2=1 := r.odd (mem pv i)
  have inc (i : ℕ) : E i < E (i+1) :=
    Nat.lt_add_of_pos_right (r.gap (mem pv i))
  have suc (i : ℕ) : y (i+1) = S (y i) := iterate_succ_apply' _ _ _
  have clk (i : ℕ) : E (i+1) = E i+e (y i) := rfl
  have recY (i : ℕ) : 2^E (i+1)*y (i+1)=3*(2^E i*y i)+2^E i := by
    have hv : 2^e (y i) * S (y i) = 3*y i+1 := r.val (mem pv i)
    rw [clk, pow_add, suc, mul_assoc, hv]
    ring
  have rate (i : ℕ) : (2:ℝ)^E i * K (y i) = 3^i*(2^h*U 0) := by
    induction i with
    | zero =>
      rw [show E 0=0 from rfl,pow_zero,one_mul,pow_zero,one_mul]; exact kv
    | succ i ih =>
      have hv : (2:ℝ)^e (y i) * K (S (y i)) = 3*K (y i) := r.jump (mem pv i)
      rw [clk, pow_add, suc, mul_assoc, hv, pow_succ]
      linarith only [congrArg (fun z : ℝ => 3*z) ih]
  have dx : 1 < U 0 - (x:ℝ) := by rw [←kx]; exact (defects r fp eq px).1
  have res (b : U 0 - (x:ℝ) ≤ 13/12) : x%8=7 :=
    rem_of_defect r px (fun i => (defects r fp eq (mem px i)).1) (by rw [kx]; exact b)
  obtain ⟨n,hn,gn,_⟩ := cross y E x h (r.odd px) yo rfl inc recY lt
  obtain ⟨a,c,g⟩ := tiny x h n y E (U 0 - (x:ℝ)) B dx res yo inc recY hn gn
    (fun i k l => compare r fp eq (mem pv i) (w i) k (rate i) l) cap
  have evh : e v = h+2 := by
    change 0 + e v = h + 2 at c
    rw [zero_add] at c
    exact c
  have q : 4*K (S v) = 3*U 0 := by
    have u := r.jump pv
    rw [evh,pow_add,kv] at u
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^h≠0)
    linarith only [u]
  obtain ⟨dd,un,nxt⟩ := first_digit (F:=F) (d:=d) cap (r.pos 0)
    (r.rate 0) (eq 0) ((r.budget fp eq).floor 1) q (w 1)
  change 4*S v+1=3*x at g
  refine ⟨by linarith only [dx,a], ?_,dd,un,g, fun k => (bd 1 k).trans nxt⟩
  have u := r.val pv
  have h2 : h ≤ 2 := by omega
  rcases (show h=0 ∨ h=1 ∨ h=2 by omega) with rfl|rfl|rfl <;>
    rw [evh] at u <;> norm_num at u <;> omega

end CollatzConjecture.RatioReset


namespace CollatzConjecture.RatioReset
open Function Erdos1135.Tao HLPhaseBudget

variable {a i x : ℕ} {b : ℤ} {n d : Seq} {B : ℝ}

/-- The only possible cheaper relative position under the 7/4 cap. -/
private theorem exception (r : Row a b n d) (small : ∀ k, cost n i k ≤ B)
    (cap : B ≤ 7/4) (fail : ¬ HLRatio.Best a (b+i) (n i)) :
    5/3 < B ∧ HLRatio.Best a (b+i) (2*n i-1) ∧ d i=2 ∧
    K (n (i+1))=K (syracuse (2*n i-1)) ∧ 4*syracuse (2*n i-1)+1=3*n i ∧
    ∀ k, cost n (i+1) k ≤ 17/16 := by
  have p := r.point i
  obtain ⟨y,q⟩ := HLRatio.exists_best p r.escape
  have ylow := q.point.score r.escape
  have xlow := p.score r.escape
  have lattice : ∃ h : ℕ, K y = 2^h * K (n i) := by
    rcases HLRatio.lattice p q.point r.escape with first|⟨k,hk⟩
    · exact first
    refine ⟨0,?_⟩
    rw [pow_zero,one_mul]
    refine le_antisymm ?_ (r.least i y q.point)
    exact (le_mul_of_one_le_left ylow.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
      (le_of_eq hk.symm)
  obtain ⟨h,hy⟩ := lattice
  have lt : y < 2^h*n i := by
    have z : HLRatio.pos y < HLRatio.pos (n i) := by
      by_contra! weak
      exact fail ⟨p,fun t pt => weak.trans (q.least t pt)⟩
    unfold HLRatio.pos at z
    rw [div_lt_div_iff₀ ylow xlow,hy,←mul_assoc,mul_comm (n i : ℝ)] at z
    exact_mod_cast lt_of_mul_lt_mul_right z xlow.le
  obtain ⟨high,ey,two,eq,val,rest⟩ :=
    reset (TieCost.track r i) (fun j => cost n (i+j)) (fun j => r.cost_step _)
      (fun j => by simp [cost]) small cap (x := n i) (v := y) (h := h)
      ⟨p.odd,p.phase⟩ ⟨q.point.odd,q.point.phase⟩
      (fun hz => q.point.unit (Nat.dvd_of_mod_eq_zero hz)) rfl hy lt (q.cap r.escape).2
  have yid : y=2*n i-1 := by omega
  subst y
  exact ⟨high,q,two,eq,val,rest⟩

/-- At cost at most 5/3 the point of least score minimizes relative position. -/
theorem cheap (r : Row a b n d) (small : ∀ k, cost n i k ≤ 5/3) :
    HLRatio.Best a (b+i) (n i) := by
  by_contra fail
  exact (lt_irrefl (5/3:ℝ)) (exception r small (by norm_num) fail).1

/-- At cost at most 7/4 the two choices agree now or after a single
actual Syracuse step of the point of least relative position. -/
theorem one_step (r : Row a b n d) (small : ∀ k, cost n i k ≤ 7/4) :
    HLRatio.Best a (b+i) (n i) ∨
    (HLRatio.Best a (b+i) (2*n i-1) ∧ d i=2 ∧
      syracuse (2*n i-1)=n (i+1) ∧ 4*n (i+1)+1=3*n i ∧
      HLRatio.Best a (b+↑(i+1)) (n (i+1)) ∧ ∀ k, cost n (i+1) k ≤ 17/16) := by
  by_cases ok : HLRatio.Best a (b+i) (n i)
  · exact Or.inl ok
  obtain ⟨_,q,two,eq,val,rest⟩ := exception r small le_rfl ok
  have pt : Point a (b+↑(i+1)) (syracuse (2*n i-1)) := q.point.iter 1
  have actual : syracuse (2*n i-1)=n (i+1) := by
    by_contra diff
    have p := r.point (i+1)
    obtain ⟨k,big⟩ := TieCost.spike r pt.odd pt.phase eq.symm p.odd p.phase rfl diff
    linarith only [big,rest k]
  rw [actual] at val
  exact Or.inr ⟨q,two,actual,val,cheap r (fun k => (rest k).trans (by norm_num)),rest⟩

#print axioms cheap
#print axioms one_step
end CollatzConjecture.RatioReset
