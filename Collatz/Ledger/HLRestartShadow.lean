import Collatz.Ledger.HLRestartCrowd

/-!
# Long tied openings near signed centers

A positive signed shadow with no repeated centers forces a
polynomial bound on the price growth between the two endpoints.
The proof uses the reciprocal cap at the last phase only.
-/

namespace CollatzConjecture.HLRestartShadow

open Function Finset Erdos1135.Tao HLPhaseBudget
open HLRestartCrowd (clock ticks)

variable {a i x y k t W q : ℕ} {b : ℤ} {n d z : Seq} {B : ℝ}

structure Mark (a : ℕ) (b : ℤ) (n : Seq) (i x : ℕ) : Prop where
  odd : Odd x
  visit : Visit a (b+i) x (K (n i))

def Cap (n : Seq) (i : ℕ) (B : ℝ) := ∀ k, cost n i k ≤ B

def Center (x W q t : ℕ) :=
  2^clock x t*(syracuse^[t] x+q)=3^t*W

theorem Mark.point (p : Mark a b n i x) (l : 0 < t) :
    Point a (b+↑(i+t)) (syracuse^[t] x) := by
  obtain ⟨_,w,u,_⟩ := ticks p.odd t
  have s := (shortcutOddOffset_iff_of_iterate (clock x t)).mpr p.visit.1
  rw [u,w] at s
  refine ⟨(ticks p.odd t).1,?_,by simpa [add_assoc] using s⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [iterate_succ_apply']
  exact syracuse_phase_unit _

theorem Mark.slope (p : Mark a b n i x) (r : Row a b n d) (t : ℕ) :
    K (syracuse^[t] x)=(3:ℝ)^t / 2^clock x t*K (n i) := by
  obtain ⟨_,w,u,_⟩ := ticks p.odd t
  have v := shortcutLimitScore_iterate_eq_gain_mul p.odd.pos
    (p.visit.1.hasUnboundedOrbit r.escape) (clock x t)
  rw [w,u] at v
  rw [←p.visit.2]
  exact v

theorem normalized (r : Row a b n d) (p : Point a (b+i) x) (v : Point a (b+i) y)
    (cap : Cap n i B) :
    (x:ℝ)/K x - (y:ℝ)/K y ≤ B/K (n i) := by
  obtain ⟨m,l⟩ := exists_syracuse_common_hit_of_same_oddOffset p.odd v.odd p.phase v.phase
  have q := shortcutLimitScore_syracuse_normalized_sub_of_common_hit p.odd v.odd
    (p.phase.hasUnboundedOrbit r.escape) (v.phase.hasUnboundedOrbit r.escape) l
  rw [sum_sub_distrib] at q
  change (x:ℝ)/K x - (y:ℝ)/K y=_ at q
  have h := (r.budget v m).trans (cap m)
  have s : 0 ≤ ∑ j ∈ range m, 1/(3*K (syracuse^[j] x)) := by
    apply sum_nonneg
    intro j _
    have := (p.iter j).score r.escape
    positivity
  rw [q]
  apply le_trans (sub_le_self _ s)
  apply (le_div_iff₀ ((r.point _).score r.escape)).mpr
  rw [mul_comm]
  exact h

theorem Center.price (c : Center x W q t) (p : Mark a b n i x) (r : Row a b n d) :
    ((syracuse^[t] x:ℝ)+q)/K (syracuse^[t] x)=(W:ℝ)/K (n i) := by
  have z := (r.point i).score r.escape
  rw [p.slope r]
  unfold Center at c
  have e : (2:ℝ)^clock x t*((syracuse^[t] x:ℝ)+q)=3^t*(W:ℝ) := by exact_mod_cast c
  field_simp
  rw [mul_comm]
  exact e

theorem finite_prod (s : Finset ℕ) (u : ∀ x ∈ s, 0 < x) :
    ∏ j ∈ s, (((j:ℝ)+1)/j) ≤ (s.card:ℝ)+1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|n
    · simp [e]
    let m := s.max' n
    have hm : m ∈ s := s.max'_mem n
    have p := u m hm
    have sub : s ⊆ Icc 1 m := fun i h => mem_Icc.mpr ⟨u i h,s.le_max' i h⟩
    have l := card_le_card sub
    rw [Nat.card_Icc] at l
    have g := ih (s.erase m) (erase_ssubset hm) (fun i h => u i (mem_of_mem_erase h))
    have c : ((s.erase m).card:ℝ)+1=s.card := by
      exact_mod_cast card_erase_add_one hm
    rw [c] at g
    rw [←mul_prod_erase _ _ hm]
    apply le_trans (mul_le_mul_of_nonneg_left g (by positivity))
    have w : (s.card:ℝ) ≤ m := by exact_mod_cast (show s.card ≤ m by omega)
    field_simp
    linarith

structure Trace (y : ℕ) (z : Seq) (t : ℕ) : Prop where
  pos : ∀ j ≤ t, 0 < z j
  step : ∀ j < t, 2^syracuseExponent (syracuse^[j] y)*z (j+1)+1=3*z j

noncomputable def factor (z : Seq) (j : ℕ) := ((z j:ℝ)+1)/z j

theorem Trace.prod (v : Trace y z t) :
    (z 0:ℝ)*3^t ≤ 2^clock y t*(z t:ℝ)*∏ j ∈ range t, factor z j := by
  induction t with
  | zero => simp [clock]
  | succ t ih =>
    have p := v.pos t (by omega)
    have pw : (0:ℝ)<z t := by exact_mod_cast p
    have q := v.step t (by omega)
    have e : (2:ℝ)^syracuseExponent (syracuse^[t] y)*(z (t+1):ℝ)+1=3*(z t:ℝ) := by
      exact_mod_cast q
    have s : (3:ℝ)*z t ≤ 2^syracuseExponent (syracuse^[t] y)*(z (t+1):ℝ)*factor z t := by
      unfold factor
      rw [eq_sub_of_add_eq e]
      have : (1:ℝ) ≤ z t := by exact_mod_cast p
      field_simp
      nlinarith
    have a₁ : (0:ℝ) ≤ ∏ j ∈ range t, factor z j :=
      prod_nonneg fun j _ => by unfold factor; positivity
    rw [clock,pow_add (2:ℝ),prod_range_succ,pow_succ]
    have a₂ := ih ⟨fun j l => v.pos j (by omega),fun j l => v.step j (by omega)⟩
    have a₃ := mul_le_mul_of_nonneg_left s
      (mul_nonneg (show (0:ℝ) ≤ 2^clock y t by positivity) a₁)
    nlinarith only [a₃,a₂]

theorem Trace.lower (v : Trace y z t) (u : Set.InjOn z (range t : Finset ℕ)) :
    (z 0:ℝ)*3^t ≤ 2^clock y t*(z t:ℝ)*(t+1:ℝ) := by
  apply v.prod.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have g := finite_prod ((range t).image z) (by
    intro i h
    obtain ⟨j,l,rfl⟩ := mem_image.mp h
    exact v.pos j (Nat.le_of_lt (mem_range.mp l)))
  rw [prod_image u,card_image_of_injOn u,card_range] at g
  exact g

#print axioms Mark.point
#print axioms Mark.slope
#print axioms normalized
#print axioms Center.price
#print axioms finite_prod
#print axioms Trace.prod
#print axioms Trace.lower

theorem Trace.center (v : Trace y z t) (w : y+z 0=W) :
    Center y W (z t) t := by
  induction t with
  | zero => simpa [Center,clock] using w
  | succ t ih =>
    have z₀ := v.step t (by omega)
    have m := two_pow_syracuseExponent_mul_syracuse (syracuse^[t] y)
    have e : 2^syracuseExponent (syracuse^[t] y)*(syracuse (syracuse^[t] y)+z (t+1)) =
        3*(syracuse^[t] y+z t) := by rw [mul_add]; omega
    have a₁ := ih ⟨fun j l => v.pos j (by omega),fun j l => v.step j (by omega)⟩
    unfold Center at *
    rw [clock,pow_add,mul_assoc,iterate_succ_apply',e,mul_left_comm, a₁]
    ring

theorem automatic (l : y < W) (d : 2^clock y t ∣ W) :
    ∃ z, y+z 0=W ∧ Trace y z t := by
  have m : Monotone (clock y) := monotone_nat_of_le_succ
    (by intro j; rw [clock]; omega)
  let f (i : ℕ) := 3^i*W / 2^clock y i
  have eq (i : ℕ) (u : i ≤ t) : 2^clock y i*f i = 3^i*W :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (m u)).trans d) _)
  have step (i : ℕ) (u : i < t) :
      2^syracuseExponent (syracuse^[i] y)*f (i+1) = 3*f i := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^clock y i by positivity)
    rw [← mul_assoc,← pow_add,← clock,eq _ u,mul_left_comm,eq _ (by omega),pow_succ]
    ring
  have pos (i : ℕ) (u : i ≤ t) : syracuse^[i] y < f i := by
    induction i with
    | zero => simpa [f,clock] using l
    | succ i ih =>
      rw [iterate_succ_apply']
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^syracuseExponent (syracuse^[i] y)))
      rw [two_pow_syracuseExponent_mul_syracuse,step _ u]
      have := ih (by omega)
      omega
  refine ⟨fun i => f i-syracuse^[i] y,by simpa [f,clock] using Nat.add_sub_of_le l.le,
    fun i u => Nat.sub_pos_of_lt (pos i u),fun i u => ?_⟩
  rw [Nat.mul_sub,iterate_succ_apply',two_pow_syracuseExponent_mul_syracuse,step i u]
  have := pos i (by omega)
  omega

#print axioms Trace.center
#print axioms automatic

theorem Trace.price_lower (v : Trace y z t) (u : Set.InjOn z (range t : Finset ℕ))
    (r : Row a b n d) (p : Mark a b n i y) :
    (z 0:ℝ)/(((t:ℝ)+1)*K (n i)) ≤ (z t:ℝ)/K (syracuse^[t] y) := by
  have pos := (r.point i).score r.escape
  rw [p.slope r]
  field_simp
  nlinarith only [v.lower u]

theorem pair (r : Row a b n d) (p : Mark a b n i x) (s : Mark a b n i y)
    (l : 0 < t) (cap : Cap n (i+t) B)
    (cx : Center x W q t) (cy : Center y W (z t) t) :
    (z t:ℝ)/K (syracuse^[t] y) ≤ ((q:ℝ)+B)/K (n (i+t)) := by
  have a₁ := cx.price p r
  have a₂ := cy.price s r
  rw [add_div] at a₁ a₂ ⊢
  have c := normalized r (p.point l) (s.point l) cap
  have d := div_le_div_of_nonneg_left (show (0:ℝ) ≤ q by positivity)
    ((r.point (i+t)).score r.escape) (r.least _ _ (p.point l))
  linarith only [a₁,a₂,c,d]

theorem growth (r : Row a b n d) (p : Mark a b n i x) (s : Mark a b n i y)
    (l : 0 < t) (cap : Cap n (i+t) B) (cx : Center x W q t)
    (v : Trace y z t) (w : y+z 0=W) (u : Set.InjOn z (range t : Finset ℕ)) :
    (z 0:ℝ)*K (n (i+t)) ≤ ((t:ℝ)+1)*((q:ℝ)+B)*K (n i) := by
  have a₁ := v.price_lower u r s
  have a₂ := pair r p s l cap cx (v.center w)
  have lo := (r.point i).score r.escape
  have hi := (r.point (i+t)).score r.escape
  have e := (div_le_div_iff₀ (by positivity : 0 < ((t:ℝ)+1)*K (n i)) hi).mp
    (a₁.trans a₂)
  nlinarith only [e]

theorem floor (r : Row a b n d) (i t : ℕ) :
    (3:ℝ)^t*K (n i) ≤ 2^(3*t)*K (n (i+t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have p := (r.point (i+t+1)).score r.escape
    have fac : (2:ℝ)^d (i+t)*K (n (i+t+1))=3*K (n (i+t)) := by
      rw [r.step]; field_simp
    have g := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (r.three (i+t))
    have w := mul_le_mul_of_nonneg_right g p.le
    rw [fac] at w
    rw [Nat.mul_succ,pow_add (2:ℝ),pow_succ (3:ℝ),← Nat.add_assoc]
    have m := mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ 2^(3*t) by positivity)
    nlinarith only [m,ih]

theorem Mark.clock_le (p : Mark a b n i x) (r : Row a b n d) (t : ℕ) :
    clock x t ≤ 3*t := by
  by_cases l : 0<t
  · have u := r.least _ _ (p.point l)
    rw [p.slope r,div_mul_eq_mul_div] at u
    have v := (le_div_iff₀ (by positivity : (0:ℝ) < 2^clock x t)).mp u
    have w := v.trans (floor r i t)
    rw [mul_comm] at w
    exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).le_iff_le.mp
      (le_of_mul_le_mul_right w ((r.point _).score r.escape))
  rw [show t=0 by omega,clock]

theorem repeating (r : Row a b n d) (p : Mark a b n i x) (s : Mark a b n i y)
    (l : 0 < t) (cap : Cap n (i+t) B) (cx : Center x W q t) (u : y<W)
    (dv : 2^(3*t) ∣ W)
    (g : ((t:ℝ)+1)*((q:ℝ)+B)*K (n i) < (W-y:ℕ)*K (n (i+t))) :
    ∃ z, y+z 0=W ∧ Trace y z t ∧ ∃ j k, j<k ∧ k<t ∧ z j=z k := by
  obtain ⟨z,w,v⟩ := automatic u ((pow_dvd_pow 2 (s.clock_le r _)).trans dv)
  refine ⟨z,w,v,?_⟩
  by_contra! bad
  have a₁ : Set.InjOn z (range t : Finset ℕ) := by
    intro x hx y hy h
    have l₁ := mem_range.mp hx
    have l₂ := mem_range.mp hy
    exact le_antisymm (le_of_not_gt fun u => bad _ _ u l₁ h.symm)
      (le_of_not_gt fun u => bad _ _ u l₂ h)
  rw [show W-y=z 0 by omega] at g
  exact (growth r p s l cap cx v w a₁).not_gt g

#print axioms Trace.price_lower
#print axioms pair
#print axioms growth
#print axioms floor
#print axioms Mark.clock_le
#print axioms repeating

theorem above (r : Row a b n d) (p : Mark a b n i x) (s : Mark a b n i y)
    (l : 0 < t) (cap : Cap n (i+t) B) (cx : Center x W q t) :
    ((y:ℝ)-W)*K (n (i+t)) ≤ B*K (n i) := by
  have lo := (r.point i).score r.escape
  have hi := (r.point (i+t)).score r.escape
  have m := normalized r (s.point l) (p.point l) cap
  have u := cx.price p r
  rw [add_div] at u
  have p₁ := (p.point l).score r.escape
  have u₁ : (0:ℝ) ≤ q/K (syracuse^[t] x) := by positivity
  have e : (y:ℝ)/K (n i) ≤ (syracuse^[t] y:ℝ)/K (syracuse^[t] y) := by
    rw [←s.visit.2]
    apply sub_nonneg.mp
    rw [shortcutLimitScore_syracuse_normalized_telescope s.odd
      (s.visit.1.hasUnboundedOrbit r.escape)]
    apply sum_nonneg
    intro j _
    have g := s.slope r j
    change 0 ≤ 1/(3*K (syracuse^[j] y))
    rw [g]
    positivity
  apply (div_le_div_iff₀ lo hi).mp
  rw [sub_div]
  linarith only [m,u,u₁,e]

#print axioms above

end CollatzConjecture.HLRestartShadow
