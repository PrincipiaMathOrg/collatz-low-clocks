import Collatz.Ledger.HLRestartShadow
import Collatz.Ledger.HLRestartCone

/-!
# Periodic signed openings of all minimum-price visitors

Only a short initial cap window is needed. One mark whose
terminal signed center is bounded and whose opening has
sufficient dyadic precision forces every tied mark to follow
a periodic signed shadow throughout that precision.
-/

namespace CollatzConjecture.HLRestartPeriodic

open Function Finset Erdos1135.Tao HLPhaseBudget HLRestartShadow
open HLRestartCrowd (clock)

variable {a i x y j k m t W q Q L : ℕ} {b : ℤ} {n d z : Seq} {C : ℝ}

def Window (n : Seq) (i t : ℕ) (C : ℝ) : Prop :=
  ∀ j, i ≤ j → j ≤ i+t → Cap n j C

theorem one (r : Row a b n d) (h : Cap n i C) (j : ℕ) :
    K (n i) ≤ 3*C*K (n (i+j)) := by
  have q : 1/(3*K (n (i+j))) ≤ ∑ l ∈ range (j+1), 1/(3*K (n (i+l))) := by
    apply single_le_sum (f:=fun l => 1/(3*K (n (i+l)))) _ (mem_range.mpr (Nat.lt_succ_self j))
    intro l _
    have := (r.point (i+l)).score r.escape
    positivity
  have v := (mul_le_mul_of_nonneg_left q ((r.point i).score r.escape).le).trans (h (j+1))
  have g := (r.point (i+j)).score r.escape
  rw [← mul_div_assoc,mul_one] at v
  have u := (div_le_iff₀ (show (0:ℝ) < 3*K (n (i+j)) by positivity)).mp v
  linarith

theorem linear (r : Row a b n d) (h : Window n i m C) :
    ((m:ℝ)+1)*K (n i) ≤ 9*C^2*K (n (i+m)) := by
  have h₀ := h i le_rfl (by omega)
  have c : 0 < C := by
    have u := (r.point i).score r.escape
    have g := one r h₀ 0
    rw [Nat.add_zero] at g
    nlinarith
  have s := (r.point (i+m)).score r.escape
  have l : ∑ _ ∈ range (m+1), 1/(9*C*K (n (i+m))) ≤
      ∑ j ∈ range (m+1), 1/(3*K (n (i+j))) := by
    apply sum_le_sum
    intro j u
    have z := mem_range.mp u
    have p := one r (h (i+j) (by omega) (by omega)) (m-j)
    rw [show i+j+(m-j)=i+m by omega] at p
    have v := (r.point (i+j)).score r.escape
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have v := (mul_le_mul_of_nonneg_left l ((r.point i).score r.escape).le).trans (h₀ (m+1))
  rw [sum_const,card_range,nsmul_eq_mul] at v
  push_cast at v
  field_simp at v
  nlinarith only [v]

theorem strong (r : Row a b n d) (h : Window n i (m+m) C) (c : 0 < C)
    (big : 162*C^4*(C+Q) < (m:ℝ)+1) (l : q ≤ Q) :
    ((↑(m+m:ℕ):ℝ)+1)*((q:ℝ)+C)*K (n i) < K (n (i+(m+m))) := by
  have p : Window n i m C := fun j v w => h j v (by omega)
  have s : Window n (i+m) m C := fun j v w => h j (by omega) (by omega)
  have u := linear r p
  have v := linear r s
  rw [Nat.add_assoc] at v
  have g := mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ m+1 by positivity)
  have f := mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 9*C^2 by positivity)
  have z : ((m:ℝ)+1)^2*K (n i) ≤ 81*C^4*K (n (i+(m+m))) := by
    nlinarith only [f,g]
  have w : 81*C^4*((↑(m+m:ℕ):ℝ)+1)*((q:ℝ)+C) < ((m:ℝ)+1)^2 := by
    push_cast
    have q₀ : (q:ℝ) ≤ Q := by exact_mod_cast l
    have q₁ := mul_le_mul_of_nonneg_left q₀ (show (0:ℝ) ≤ 162*C^4 by positivity)
    have w₀ : 162*C^4*((q:ℝ)+C) < (m:ℝ)+1 := by linarith only [big,q₁]
    have w₁ := mul_lt_mul_of_pos_right w₀ (show (0:ℝ) < m+1 by positivity)
    have w₂ : (0:ℝ) < 81*C^4*((q:ℝ)+C) := by positivity
    nlinarith only [w₁,w₂]
  have e := mul_lt_mul_of_pos_right w ((r.point i).score r.escape)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 81*C^4 by positivity)
  nlinarith only [e,z]

theorem below (r : Row a b n d) (p : Mark a b n i x) (s : Mark a b n i y)
    (l : 0 < t) (cap : Cap n (i+t) C) (c : 0 < C)
    (center : Center x W q t) (even : Even W)
    (big : ((t:ℝ)+1)*((q:ℝ)+C)*K (n i) < K (n (i+t))) : y < W := by
  by_contra! bad
  have o := s.odd
  rw [Nat.odd_iff] at o
  rw [Nat.even_iff] at even
  have w : (1:ℝ) ≤ (y:ℝ)-W := by
    have p : W+1 ≤ y := by omega
    have u : (W:ℝ)+1 ≤ y := by exact_mod_cast p
    linarith
  have f := above r p s l cap center
  have g := mul_le_mul_of_nonneg_right w ((r.point (i+t)).score r.escape).le
  have e : C ≤ ((t:ℝ)+1)*((q:ℝ)+C) := by nlinarith
  have z := mul_le_mul_of_nonneg_right e ((r.point i).score r.escape).le
  linarith only [z,big,f,g]

#print axioms one
#print axioms linear
#print axioms strong
#print axioms below


theorem initial (v : Trace y z L) (e : t ≤ L) : Trace y z t :=
  ⟨fun i p => v.pos i (by omega),fun i p => v.step i (by omega)⟩


theorem tracked {J : ℕ} (r : Row a b n d) (p : Mark a b n i x)
    (size : (3:ℝ)^L*K (n i) ≤ 2^J*K (n (i+L))) (t : ℕ) (u : t ≤ L) :
    clock x t ≤ J := by
  have m : Monotone (clock x) := monotone_nat_of_le_succ
    (by intro j; rw [clock]; omega)
  apply (m u).trans
  by_cases e : 0 < L
  · have w := r.least _ _ (p.point e)
    rw [p.slope r,div_mul_eq_mul_div] at w
    have v := ((le_div_iff₀ (by positivity : (0:ℝ) < 2^clock x L)).mp w).trans size
    rw [mul_comm] at v
    exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).le_iff_le.mp
      (le_of_mul_le_mul_right v ((r.point _).score r.escape))
  rw [show L=0 by omega,clock]
  omega

#print axioms tracked

variable {J : ℕ}

theorem allOdd (r : Row a b n d) (s : Mark a b n i y)
    (w : y+z 0=W) (v : Trace y z L) 
    (size : (3:ℝ)^L*K (n i) ≤ 2^J*K (n (i+L))) (dv : 2^(J+1) ∣ W) (j : ℕ) (u : j ≤ L) :
    Odd (z j) := by
  have p := (initial v u).center w
  unfold Center at p
  obtain ⟨a,h⟩ : 2^(clock y j+1) ∣ W :=
    (pow_dvd_pow _ (by have := tracked r s size j u; omega : clock y j+1 ≤ J+1)).trans dv
  have e : syracuse^[j] y+z j = 2*(3^j*a) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2^clock y j by positivity)
    rw [p,h,pow_succ]
    ring
  have o := (HLRestartCrowd.ticks s.odd j).1
  rw [Nat.odd_iff] at o ⊢
  omega

theorem recurrence (r : Row a b n d) (p : Mark a b n i x) (s : Mark a b n i y)
    (l : 0 < m) (h : Window n i (m+m) C) (c : 0 < C)
    (big : 162*C^4*(C+Q) < (m:ℝ)+1) (u : q ≤ Q)
    (cx : Center x W q (m+m)) (f : m+m ≤ L)
    (size : (3:ℝ)^L*K (n i) ≤ 2^J*K (n (i+L))) (dv : 2^(J+1) ∣ W) :
    ∃ z, y+z 0=W ∧ Trace y z L ∧ (∀ j ≤ L, Odd (z j)) ∧
      ∃ j k, j<k ∧ k < m+m ∧ z j=z k := by
  have g := strong r h c big u
  have cap := h (i+(m+m)) (by omega) le_rfl
  have l₁ : 0 < m+m := by omega
  have even : Even W := even_iff_two_dvd.mpr
    ((dvd_pow_self 2 (show J+1 ≠ 0 by omega)).trans dv)
  have b := below r p s l₁ cap c cx even g
  have d : 2^clock y L ∣ W :=
    (pow_dvd_pow _ (by have := tracked r s size L le_rfl; omega : clock y L ≤ J+1)).trans dv
  obtain ⟨z,w,v⟩ := automatic b d
  refine ⟨z,w,v,allOdd r s w v size dv,?_⟩
  by_contra! bad
  have a₁ : Set.InjOn z (range (m+m) : Finset ℕ) := by
    intro x hx y hy e
    have l₂ := mem_range.mp hx
    have l₃ := mem_range.mp hy
    exact le_antisymm (le_of_not_gt fun u => bad _ _ u l₂ e.symm)
      (le_of_not_gt fun u => bad _ _ u l₃ e)
  have e₁ : (1:ℝ) ≤ z 0 := by exact_mod_cast v.pos 0 (by omega)
  exact (growth r p s l₁ cap cx (initial v f) w a₁).not_gt
    (lt_of_lt_of_le g (le_mul_of_one_le_left ((r.point _).score r.escape).le e₁))

theorem det (v : Trace y z L) (odd : ∀ j ≤ L, Odd (z j))
    (l : j<k) (e : z j=z k) (t : ℕ) (r : k+t<L) :
    syracuseExponent (syracuse^[j+t] y)=syracuseExponent (syracuse^[k+t] y) ∧
    z (j+t+1)=z (k+t+1) := by
  induction t with
  | zero =>
    have p := v.step j (by omega)
    have q := v.step k (by omega)
    rw [e] at p
    exact two_pow_mul_odd_cancel (odd (j+1) (by omega)) (odd (k+1) (by omega))
      (Nat.add_right_cancel (p.trans q.symm))
  | succ t ih =>
    have p := v.step (j+t+1) (by omega)
    have q := v.step (k+t+1) (by omega)
    rw [(ih (by omega)).2] at p
    exact two_pow_mul_odd_cancel (odd (j+t+1+1) (by omega)) (odd (k+t+1+1) (by omega))
      (Nat.add_right_cancel (p.trans q.symm))

#print axioms initial
#print axioms allOdd
#print axioms recurrence
#print axioms det


theorem bound (r : Row a b n d) (p : Mark a b n i x) (s : Mark a b n i y)
    (l : 0 < m) (h : Window n i (m+m) C) (c : 0 < C)
    (big : 162*C^4*(C+Q) < (m:ℝ)+1) (u : q ≤ Q)
    (cx : Center x W q (m+m)) (f : m+m ≤ L)
    (size : (3:ℝ)^L*K (n i) ≤ 2^J*K (n (i+L))) (dv : 2^(J+1) ∣ W)
    (t : ℕ) (g : t<L) : syracuseExponent (syracuse^[t] y) ≤ 6*m := by
  obtain ⟨z,_,v,o,j,k,a₁,a₂,e⟩ := recurrence r p s l h c big u cx f size dv
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases z : t<k
    · have q := s.clock_le r (t+1)
      rw [clock] at q
      omega
    · have q := (det v o a₁ e (t-k) (by omega)).1
      rw [show k+(t-k)=t by omega] at q
      rw [←q]
      exact ih _ (by omega) (by omega)

theorem no_both {B : ℕ} (r : Row a b n d) (p : Mark a b n i x)
    (l : 0 < m) (h : Window n i (m+m) C) (c : 0 < C)
    (big : 162*C^4*(C+Q) < (m:ℝ)+1) (u : q ≤ Q)
    (cx : Center x W q (m+m)) (f : m+m ≤ L)
    (size : (3:ℝ)^L*K (n i) ≤ 2^J*K (n (i+L))) (dv : 2^(J+1) ∣ W)
    (g : k+1<L) (bb : 6*m ≤ B) :
    ¬ HLRestartCone.Both a (b+i) (K (n i)) k B := by
  intro a
  obtain ⟨y,o,q,v⟩ := a.2
  have e := bound r p ⟨o,q⟩ l h c big u cx f size dv (k+1) g
  rw [iterate_succ_apply'] at e
  exact v.mp (Or.inl (e.trans bb))

#print axioms bound
#print axioms no_both

theorem centered (p : Mark a b n i x) (dv : 2^clock x t ∣ x+1) :
    Center x (x+1) 1 t := by
  obtain ⟨z,w,v⟩ := automatic (Nat.lt_succ_self x) dv
  have u : ∀ j ≤ t, z j = 1 := by
    intro j e
    induction j with
    | zero => omega
    | succ j ih =>
      have s := v.step j e
      rw [ih (by omega)] at s
      have l := syracuseExponent_pos_of_odd (HLRestartCrowd.ticks p.odd j).1
      have g : 2 ≤ 2^syracuseExponent (syracuse^[j] x) :=
        Nat.le_of_dvd (by positivity) (dvd_pow_self _ l.ne')
      have h := v.pos (j+1) e
      nlinarith
  simpa only [u _ le_rfl] using v.center w

theorem initial_one {B : ℕ} (r : Row a b n d) (p : Mark a b n i x)
    (l : 0 < m) (h : Window n i (m+m) C) (c : 0 < C)
    (big : 162*C^4*(C+1) < (m:ℝ)+1)
    (f : m+m ≤ L)
    (size : (3:ℝ)^L*K (n i) ≤ 2^J*K (n (i+L))) (dv : 2^(J+1) ∣ x+1) (g : k+1<L) (bb : 6*m ≤ B) :
    ¬ HLRestartCone.Both a (b+i) (K (n i)) k B := by
  have s := tracked r p size (m+m) f
  have u : 2^clock x (m+m) ∣ x+1 :=
    (pow_dvd_pow _ (by omega : clock x (m+m) ≤ J+1)).trans dv
  have b : 162*C^4*(C+(1:ℕ)) < (m:ℝ)+1 := by simpa using big
  exact no_both r p l h c b le_rfl (centered p u) f size dv g bb

#print axioms centered
#print axioms initial_one

end CollatzConjecture.HLRestartPeriodic
