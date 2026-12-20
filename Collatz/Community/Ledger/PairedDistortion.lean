import Collatz.Community.Ledger.PairedSparse

/-!
# A fixed-anchor characterization of periodic shortcut trajectories

Periodic trajectories admit affine ordinary contacts at every discount,
with a single anchor and fixed target time. Discounting absorbs the anchor
on punctured binary neighborhoods. The center need not itself be paid.
-/
namespace CollatzConjecture.PairedPeriodic
open PairedOrbitCover
open PairedGapTransfer (threshold wide)
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def Repeats (x : ℕ) := ∃ i j : ℕ, i < j ∧ shortcutStep^[i] x = shortcutStep^[j] x

def Ray (x p i j b : ℕ) := ∀ u : ℕ,
    shortcutStep^[i] (x+2^i*u) = shortcutStep^[j] (B (p+b*u))

def Fixed (x : ℕ) := ∃ p j : ℕ, 0 < p ∧ ∀ D : ℕ,
    ∃ i b : ℕ, 0 < b ∧ 2^D*b < 2^i ∧ Ray x p i j b

variable {x p i j b L z D : ℕ}

private theorem straight (h : shortcutSlope L z=1) :
    2^L*shortcutStep^[L] z=z := by
  induction L generalizing z with
  | zero => simp
  | succ L ih =>
    have a := shortcutSlope_pos L (shortcutStep z)
    rw [shortcutSlope] at h
    have he : Even z := by
      by_contra b
      rw [ite_eq_right b] at h
      omega
    rw [ite_eq_left he,one_mul] at h
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc,ih h,shortcutStep,ite_eq_left he]
    rw [Nat.even_iff] at he
    omega

private theorem cycle (pz : 0 < z) (pl : 0 < L) (h : shortcutStep^[L] z=z) :
    3 ∣ shortcutSlope L z ∧ shortcutSlope L z < 2^L := by
  have notOne : shortcutSlope L z ≠ 1 := by
    intro bad
    have g := straight bad
    rw [h] at g
    have e := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ (by decide : 1 < (2:ℕ)) pl.ne') pz
    omega
  constructor
  · rw [shortcutSlope_eq_three_pow] at *
    have : 0 < shortcutOddCount L z := Nat.pos_of_ne_zero (fun b => notOne (by rw [b,pow_zero]))
    exact Nat.pow_dvd_pow 3 this
  have b := shortcutSlope_mul_le_shortcutIterate L z
  rw [h] at b
  have le := Nat.le_of_mul_le_mul_right b pz
  have odd := shortcutSlope_mod_two L z
  have e : 2 ∣ 2^L := Nat.pow_dvd_pow 2 pl
  omega

private theorem grow {a c : ℕ} (p : 0 < a) (l : a<c) (K M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ K*a^m < c^m := by
  have bound (r : ℕ) : (a+r)*a^r ≤ a*c^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        _ = (a+r)*a^r*a+a*a^r := by rw [pow_succ]; ring
        _ ≤ (a+r)*a^r*a+(a+r)*a^r := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by omega : a ≤ a+r)) _
        _ = (a+r)*a^r*(a+1) := by ring
        _ ≤ a*c^r*c := Nat.mul_le_mul ih l
        _ = _ := by rw [pow_succ,Nat.mul_assoc]
  let m := M+a*K
  refine ⟨m,by unfold m; omega,Nat.lt_of_mul_lt_mul_left (a:=a) ?_⟩
  rw [←Nat.mul_assoc]
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (by unfold m; omega : a*K < a+m) (pow_pos p _)) (bound m)

private theorem laps (h : shortcutStep^[L] (shortcutStep^[i] x)=shortcutStep^[i] x) (m : ℕ) :
    shortcutStep^[i+L*m] x=shortcutStep^[i] x ∧
    shortcutSlope (i+L*m) x=shortcutSlope i x*(shortcutSlope L (shortcutStep^[i] x))^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,shortcutSlope_add,ih.1,ih.2,pow_succ,Nat.mul_assoc]
    rw [Nat.add_comm (i+L*m) L,Function.iterate_add_apply,ih.1,h]
    exact ⟨rfl,rfl⟩

private theorem translate
    (pp : 0 < p)
    (e : shortcutStep^[i] x=shortcutStep^[j+63] (B p))
    (d : shortcutSlope (j+63) (B p) ∣ shortcutSlope i x)
    (price : 2^D*2^j*shortcutSlope i x < 2^i) :
    ∃ b : ℕ, 0 < b ∧ 2^D*b < 2^i ∧ Ray x p i (j+63) b := by
  obtain ⟨w,d⟩ := d
  have pos := shortcutSlope_pos i x
  rw [d] at pos
  have wp : 0 < w := Nat.pos_of_mul_pos_left pos
  refine ⟨2^j*w,Nat.mul_pos (Nat.two_pow_pos _) wp,?_,?_⟩
  · rw [←Nat.mul_assoc]
    apply lt_of_le_of_lt _ price
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (shortcutSlope_pos i x)
      (by rw [d]; exact dvd_mul_left _ _))
  intro u
  have y : B (p+2^j*w*u)=B p+2^(j+63)*(w*u) := by
    unfold B
    rw [Nat.mul_add,show 2^63*(2^j*w*u)=2^(j+63)*(w*u) by rw [pow_add]; ring]
    omega
  rw [y,shortcutIterate_add_pow,shortcutIterate_add_pow,e,d,Nat.mul_assoc]

private theorem padded {j : ℕ} (pp : 0 < p) (px : 0 < x)
    (pl : 0 < L) (h : shortcutStep^[L] (shortcutStep^[i] x)=shortcutStep^[i] x)
    (e : shortcutStep^[i] x=shortcutStep^[j+63] (B p)) (D : ℕ) :
    ∃ k b : ℕ, 0 < b ∧ 2^D*b < 2^k ∧ Ray x p k (j+63) b := by
  obtain ⟨dv,sh⟩ := cycle (shortcutIterate_pos px i) pl h
  obtain ⟨m,mh,sm⟩ := grow (shortcutSlope_pos _ _) sh
    (2^D*2^j*shortcutSlope i x) (shortcutOddCount (j+63) (B p))
  obtain ⟨r,g⟩ := laps h m
  refine ⟨i+L*m,translate pp (r.trans e) ?_ ?_⟩
  · rw [g,shortcutSlope_eq_three_pow (j+63)]
    exact dvd_mul_of_dvd_right ((Nat.pow_dvd_pow 3 mh).trans (pow_dvd_pow_of_dvd dv m)) _
  rw [g,←Nat.mul_assoc,pow_add,pow_mul]
  exact sm.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem fixed_of_repeats (px : 0 < x) (rep : Repeats x) : Fixed x := by
  obtain ⟨a,b,gt,eq⟩ := rep
  obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le gt.le
  have pl : 0 < L := by omega
  have loop : shortcutStep^[L] (shortcutStep^[a] x)=shortcutStep^[a] x := by
    rw [←Function.iterate_add_apply,Nat.add_comm,←hL,eq]
  obtain ⟨p,pp,⟨i,j,e⟩,_⟩ := PairedShortLift.uniform px le_rfl
  refine ⟨p,a+j+63,pp,fun D => padded (i:=a+i+63) pp px pl ?_ ?_ D⟩
  · rw [Nat.add_assoc,Nat.add_comm a,Function.iterate_add_apply,
      ←Function.iterate_add_apply,Nat.add_comm L,Function.iterate_add_apply,loop]
  rw [Nat.add_comm _ 63,Nat.add_comm (a+j) 63,Function.iterate_add_apply,
      Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,e]

theorem repeats_of_fixed (h : Fixed x) : Repeats x := by
  obtain ⟨p,j,_,r⟩ := h
  have many (D : ℕ) : ∃ i : ℕ, D < i ∧ shortcutStep^[i] x=shortcutStep^[j] (B p) := by
    obtain ⟨i,b,q,l,m⟩ := r D
    refine ⟨i,?_,by simpa using m 0⟩
    by_contra! no
    exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) no).trans
      (Nat.le_mul_of_pos_right _ q))) l
  obtain ⟨i,_,f⟩ := many 0
  obtain ⟨k,l,g⟩ := many i
  exact ⟨i,k,l,f.trans g.symm⟩

theorem fixed_iff (h : 0 < x) : Fixed x ↔ Repeats x :=
  ⟨repeats_of_fixed,fixed_of_repeats h⟩

#print axioms fixed_iff

/-- Discounting at exponent D+p absorbs the fixed anchor cost p for
    every positive lift. The untranslated center is excluded. -/
theorem punctured (px : 0 < x) (rep : Repeats x) (D : ℕ) :
    ∃ i : ℕ, D ≤ i ∧ ∀ u : ℕ, 0 < u →
      ∃ q : ℕ, 0 < q ∧ 2^D*q < 2^i*u ∧ Same (x+2^i*u) (B q) := by
  obtain ⟨p,j,pp,r⟩ := fixed_of_repeats px rep
  obtain ⟨i,b,pb,l,h⟩ := r (D+p)
  have large : D ≤ i := by
    by_contra! bad
    exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ D+p)).trans
      (Nat.le_mul_of_pos_right _ pb))) l
  refine ⟨i,large,fun u pu => ⟨p+b*u,by omega,?_,i,j,h u⟩⟩
  have lift : p+b*u ≤ 2^p*(b*u) := by
    calc
      _ ≤ p*(b*u)+b*u := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.mul_pos pb pu)) _
      _ = (p+1)*(b*u) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=p))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2^D) lift)
  rw [←Nat.mul_assoc,←pow_add,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right l pu

theorem punctured_H (px : 0 < x) (rep : Repeats x) :
    ∃ k : ℕ, ∀ u : ℕ, 0 < u → Hit (x+2^k*u) ((x+2^k*u)/2^40+1) := by
  obtain ⟨k,_,h⟩ := punctured px rep 40
  refine ⟨k,fun u pu => ?_⟩
  obtain ⟨p,pp,b,m⟩ := h u pu
  exact .inr ⟨p,pp,by omega,m⟩

theorem punctured_J (px : 0 < x) (rep : Repeats (C x)) :
    ∃ k : ℕ, ∀ u : ℕ, 0 < u → Hit (C (x+2^k*u)) (threshold (x+2^k*u)) := by
  obtain ⟨i,l,h⟩ := punctured (x:=C x) (by unfold C; omega) rep 67
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨k,fun u pu => ?_⟩
  obtain ⟨p,pp,b,m⟩ := h u pu
  rw [pow_add,Nat.mul_assoc] at b m
  have z := wide (x+2^k*u) (by omega)
  refine .inr ⟨p,pp,by omega,?_⟩
  rwa [show C (x+2^k*u)=C x+2^67*(2^k*u) by unfold C; omega]

/-- A nonrepeating natural trajectory eventually exceeds each bound. -/
theorem escapes (px : 0 < x) (h : ¬Repeats x) (N : ℕ) :
    ∃ K : ℕ, ∀ i : ℕ, K ≤ i → N < shortcutStep^[i] x := by
  induction N with
  | zero => exact ⟨0,fun i _ => shortcutIterate_pos px i⟩
  | succ N ih =>
    obtain ⟨K,s⟩ := ih
    by_cases atN : ∃ j, shortcutStep^[j] x=N+1
    · obtain ⟨j,q⟩ := atN
      refine ⟨K+j+1,fun i k => ?_⟩
      have t := s i (by omega)
      by_contra! bad
      exact h ⟨j,i,by omega,q.trans (by omega)⟩
    refine ⟨K,fun i k => ?_⟩
    have t := s i k
    have n : shortcutStep^[i] x ≠ N+1 := fun e => atN ⟨i,e⟩
    omega

theorem escape_H (px : 0 < x)
    (bad : ∀ k : ℕ, ∃ u : ℕ, 0 < u ∧ ¬Hit (x+2^k*u) ((x+2^k*u)/2^40+1)) (N : ℕ) :
    ∃ K : ℕ, ∀ i : ℕ, K ≤ i → N < shortcutStep^[i] x := by
  refine escapes px (fun rep => ?_) N
  obtain ⟨k,h⟩ := punctured_H px rep
  obtain ⟨u,pu,b⟩ := bad k
  exact b (h u pu)

theorem escape_J (px : 0 < x)
    (bad : ∀ k : ℕ, ∃ u : ℕ, 0 < u ∧ ¬Hit (C (x+2^k*u)) (threshold (x+2^k*u))) (N : ℕ) :
    ∃ K : ℕ, ∀ i : ℕ, K ≤ i → N < shortcutStep^[i] (C x) := by
  refine escapes (by unfold C; omega) (fun rep => ?_) N
  obtain ⟨k,h⟩ := punctured_J px rep
  obtain ⟨u,pu,b⟩ := bad k
  exact b (h u pu)

#print axioms punctured
#print axioms punctured_H
#print axioms punctured_J
#print axioms escape_H
#print axioms escape_J
end CollatzConjecture.PairedPeriodic


/-! A visit count at every dyadic scale for any nonrepeating orbit.
Rank the distinct injective future images and bound their total
weight by the exact shortcut parity moment at 194/125. -/
namespace CollatzConjecture.PairedDistortion
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

private theorem fine_boundary (k y m : ℕ) (h : y<2^k*m) :
    shortcutStep^[k] y < 3^shortcutOddCount k y*m := by
  induction k generalizing y m with
  | zero => simpa [shortcutOddCount] using h
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc] at h
    rw [Function.iterate_succ_apply,shortcutOddCount,pow_add,
        Nat.mul_assoc]
    apply ih
    unfold shortcutStep
    split <;> simp only [pow_zero,pow_one,one_mul] <;>
      first | rw [Nat.mul_left_comm _ 3]; omega | omega

private theorem step_mass {n U Y : ℝ} (hr : 2≤n) (u : 0≤U) (y : 0≤Y)
    (prev : 5^5*(n-1)^7 ≤ 7^5*U^5) (now : n^2≤Y^5) :
    5^5*n^7 ≤ 7^5*(U+Y)^5 := by
  have p : 0<n := by linarith
  by_cases h : 5*n*Y ≤ 7*(U+Y)
  · calc
      _ = (5*n)^5*n^2 := by ring
      _ ≤ (5*n)^5*Y^5 := mul_le_mul_of_nonneg_left now (by positivity)
      _ = (5*n*Y)^5 := by ring
      _ ≤ (7*(U+Y))^5 := pow_le_pow_left₀ (by positivity) h _
      _ = _ := by rw [mul_pow]
  have g : 5*n*U ≤ (5*n-7)*(U+Y) := by nlinarith
  have l : (5*n-7)^5*n^2 ≤ 5^5*(n-1)^7 := by
    let m := n-2
    have b : 0 ≤ m := by unfold m; linarith
    have id : 5^5*(n-1)^7 - (5*n-7)^5*n^2 =
        4375*m^5 + 20125*m^4 + 35350*m^3 + 30282*m^2 + 12803*m + 2153 := by
      unfold m
      ring
    rw [←sub_nonneg,id]
    positivity
  apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0<5*n-7) 5)
  calc
    _ = (5*n)^5*((5*n-7)^5*n^2) := by ring
    _ ≤ (5*n)^5*(7^5*U^5) := mul_le_mul_of_nonneg_left (l.trans prev) (by positivity)
    _ = 7^5*(5*n*U)^5 := by ring
    _ ≤ 7^5*((5*n-7)*(U+Y))^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g 5) (by positivity)
    _ = _ := by ring

private theorem lower_mass (S : Finset ℕ) (w : ℕ → ℝ) (v : ℕ → ℕ)
    (inj : Set.InjOn v S) (pos : ∀ i ∈ S, 0<v i) (wp : ∀ i, 0≤w i)
    (weight : ∀ i ∈ S, (v i:ℝ)^2 ≤ (w i)^5) :
    5^5*(S.card:ℝ)^7 ≤ 7^5*(∑ i ∈ S, w i)^5 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · simp
    obtain ⟨i,hi,top⟩ := exists_max_image S v h
    have up : S.card ≤ v i := by
      have f : S.image v ⊆ Icc 1 (v i) := by
        intro y r
        obtain ⟨x,o,rfl⟩ := mem_image.mp r
        exact mem_Icc.mpr ⟨pos x o,top x o⟩
      have t := card_le_card f
      rwa [card_image_iff.mpr inj,Nat.card_Icc,Nat.add_sub_cancel] at t
    have g : (S.card:ℝ)^2 ≤ w i^5 :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast up : (S.card:ℝ)≤v i) _).trans (weight i hi)
    rw [←sum_erase_add S w hi]
    have l : 0≤∑ j ∈ S.erase i, w j := sum_nonneg (fun j _ => wp j)
    have p := wp i
    by_cases big : 2≤S.card
    · apply step_mass (by exact_mod_cast big : (2:ℝ)≤S.card) l p _ g
      have a := ih (S.erase i) (erase_ssubset hi) (fun _ x _ y => inj (mem_of_mem_erase x)
        (mem_of_mem_erase y)) (fun _ t => pos _ (mem_of_mem_erase t))
        (fun _ t => weight _ (mem_of_mem_erase t))
      rwa [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr h),Nat.cast_one] at a
    have sm : S.card=1 := by have := card_pos.mpr h; omega
    have j := pow_le_pow_left₀ p (le_add_of_nonneg_left l) 5
    rw [sm,Nat.cast_one] at g ⊢
    linarith

/-- Ranking distinct future values gives the power-seven estimate
    with a smaller multiplicative constant at every scale. -/
theorem moment_count_on {S : Finset ℕ} {f : ℕ → ℕ} (k : ℕ)
    (sz : ∀ i ∈ S, f i<2^k) (pos : ∀ i ∈ S, 0<shortcutStep^[k] (f i))
    (inj : Set.InjOn (fun i => shortcutStep^[k] (f i)) S) :
    25 * S.card * 64^k ≤ 32*125^k := by
  let a : ℝ := 194/125
  have ap : 0<a := by unfold a; norm_num
  let w := fun n => a^shortcutOddCount k n
  let v := fun i => shortcutStep^[k] (f i)
  have weight (i) (h : i ∈ S) : (v i:ℝ)^2 ≤ w (f i)^5 := by
    have y : v i < 3^shortcutOddCount k (f i) := by
      simpa [v] using fine_boundary k (f i) 1 (by simpa using sz i h)
    have b : (v i:ℝ) ≤ (3:ℝ)^shortcutOddCount k (f i) := by exact_mod_cast y.le
    apply (pow_le_pow_left₀ (by positivity) b 2).trans
    unfold w
    rw [←pow_mul,←pow_mul,Nat.mul_comm _ 2,Nat.mul_comm _ 5,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by unfold a; norm_num) _
  have injf : Set.InjOn f S := by
    intro i h j u e
    exact inj h u (congrArg (shortcutStep^[k]) e)
  have up : ∑ i ∈ S, w (f i) ≤ (1+a)^k := by
    rw [←sum_image injf]
    have sub : S.image f ⊆ range (2^k) := by
      intro z h
      obtain ⟨i,p,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (sz i p)
    apply (sum_le_sum_of_subset_of_nonneg sub (f:=w) (fun _ _ _ => by unfold w; positivity)).trans
    exact le_of_eq (by simpa [w] using sum_shortcutOddCount_pow_dyadic a k 1)
  have wp : ∀ i, 0≤w (f i) := fun i => by unfold w; positivity
  have r := lower_mass S (fun i => w (f i)) v inj pos wp weight
  have z := r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg (fun i _ => wp i)) up 5) (by norm_num))
  have scale : (1+a)^5*64^7 ≤ (125:ℝ)^7 := by unfold a; norm_num
  have u : ((1+a)^k)^5*(64^k)^7 ≤ ((125:ℝ)^k)^7 := by
    rw [←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm k 5,Nat.mul_comm k 7,pow_mul,pow_mul,pow_mul]
    exact (by rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) scale _)
  suffices 25*(S.card:ℝ)*64^k ≤ 32*125^k by exact_mod_cast this
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 7≠0)).mp
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<5^5)
  calc
    _ = 25^7*(5^5*(S.card:ℝ)^7)*(64^k)^7 := by ring
    _ ≤ 25^7*(7^5*((1+a)^k)^5)*(64^k)^7 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num)) (by positivity)
    _ = (25^7*7^5)*(((1+a)^k)^5*(64^k)^7) := by ring
    _ ≤ (5^5*32^7)*((125:ℝ)^k)^7 := mul_le_mul (by norm_num) u (by positivity) (by norm_num)
    _ = _ := by ring

theorem moment_count {x : ℕ} (inj : Function.Injective (fun i : ℕ => shortcutStep^[i] x))
    (N k : ℕ) :
    25 * ((range N).filter fun i => shortcutStep^[i] x < 2^k).card * 64^k ≤ 32 * 125^k := by
  have pos : 0<x := by
    by_contra! h
    have no : 0=1 := inj (by simp [show x=0 by omega,shortcutStep])
    omega
  apply moment_count_on (f:=fun i => shortcutStep^[i] x) k
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun i _ => shortcutIterate_pos (shortcutIterate_pos pos i) k
  intro i _ j _ e
  have eq : k+i=k+j := inj (by dsimp; rw [Function.iterate_add_apply,Function.iterate_add_apply]; exact e)
  omega

#print axioms moment_count
end CollatzConjecture.PairedDistortion

/-!
# Uniform reciprocal mass along a nonrepeating shortcut orbit

The count at the upper endpoint of a dyadic shell and the reciprocal
at its lower endpoint differ by a geometric factor. Keeping the
remaining geometric tail in the induction gives an explicit bound
independent of both the orbit and the prefix length.
-/
namespace CollatzConjecture.PairedDistortion
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

private theorem recip_size {x : ℕ} (pos : 0<x) (i : ℕ) :
    0<shortcutStep^[i] x ∧ shortcutStep^[i] x≤2^i*x := by
  induction i with
  | zero => simpa using pos
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',Nat.mul_assoc]
    have h (u : ℕ) (p : 0<u) : 0<shortcutStep u ∧ shortcutStep u≤2*u := by
      unfold shortcutStep
      simp only [Nat.even_iff]
      split <;> omega
    have b := h _ ih.1
    exact ⟨b.1,b.2.trans (Nat.mul_le_mul_left _ ih.2)⟩

private def recut (x N s : ℕ) := (Finset.range N).filter
  (fun i => shortcutStep^[i] x<2^(s))

private theorem recut_complete {x : ℕ} (pos : 0<x) (N : ℕ) :
    recut x N (x+N) = Finset.range N := by
  unfold recut
  apply Finset.filter_true_of_mem
  intro i e
  have a := Finset.mem_range.mp e
  have b := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n:=x)) (Nat.two_pow_pos i)
  rw [←pow_add] at b
  apply ((recip_size pos i).2.trans_lt b).trans_le
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem recut_split (x N s : ℕ) :
    (recut x N (s+1)).filter (fun i => shortcutStep^[i] x<2^s) =
      recut x N s := by
  have b : 2^s≤(2:ℕ)^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
  ext i
  simp only [recut,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le b⟩,h.2⟩⟩

private theorem weighted_card {x N s : ℕ}
    (cnt : 25 * (recut x N s).card * 64^s ≤ 32*125^s) :
    ((recut x N s).card:ℚ)/2^s ≤ (32/25)*((125:ℚ)/128)^s := by
  rw [div_pow,←mul_div_assoc,div_le_div_iff₀
    (pow_pos (by decide) _) (pow_pos (by decide) _)]
  have b : ((recut x N s).card:ℚ)*64^s ≤ (32/25)*(125:ℚ)^s := by
    have h : 25 * ((recut x N s).card:ℚ)*64^s ≤ 32*(125:ℚ)^s := by exact_mod_cast cnt
    linarith
  rw [show (128:ℚ)=64*2 by norm_num,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right b (pow_nonneg (by decide) _)

private theorem reciprocal_shell (x N s : ℕ) :
    (∑ i ∈ recut x N (s+1), (1:ℚ)/(shortcutStep^[i] x:ℚ)) ≤
      (∑ i ∈ recut x N s, (1:ℚ)/(shortcutStep^[i] x:ℚ)) +
      (((recut x N (s+1)).card:ℚ) - ((recut x N s).card:ℚ))/2^s := by
  let G := (recut x N (s+1)).filter (fun i => ¬shortcutStep^[i] x<2^s)
  have card : ((recut x N (s+1)).card:ℚ) - ((recut x N s).card:ℚ)=G.card := by
    have e := Finset.card_filter_add_card_filter_not (s:=recut x N (s+1))
      (fun i => shortcutStep^[i] x<2^s)
    rw [recut_split] at e
    rw [sub_eq_iff_eq_add,add_comm (G.card:ℚ)]
    exact_mod_cast e.symm
  have h := Finset.sum_filter_add_sum_filter_not (recut x N (s+1))
    (fun i => shortcutStep^[i] x<2^s)
    (fun i => (1:ℚ)/(shortcutStep^[i] x:ℚ))
  rw [recut_split] at h
  rw [←h,card]
  apply add_le_add (le_refl _)
  calc
    _ ≤ ∑ _i ∈ G, (1:ℚ)/2^s := by
      apply Finset.sum_le_sum
      intro i hi
      apply one_div_le_one_div_of_le (pow_pos (by decide) _)
      exact_mod_cast Nat.le_of_not_gt (Finset.mem_filter.mp hi).2
    _ = (G.card:ℚ)/2^s := by
      rw [Finset.sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]

private theorem recut_sum {x N : ℕ} (pos : 0<x)
    (cnt : ∀ s, 25 * (recut x N s).card * 64^s ≤ 32*125^s) (s : ℕ) :
    (∑ i ∈ recut x N s, (1:ℚ)/(shortcutStep^[i] x:ℚ)) +
      54*((125:ℚ)/128)^s ≤ 54 + ((recut x N s).card:ℚ)/2^s := by
  induction s with
  | zero =>
    have empty : recut x N 0=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i e
      have a := (Finset.mem_filter.mp e).2
      have b := (recip_size pos i).1
      change shortcutStep^[i] x<1 at a
      omega
    simp [empty]
  | succ s ih =>
    have a := weighted_card (cnt (s+1))
    have b := reciprocal_shell x N s
    rw [sub_div] at b
    have d : ((recut x N (s+1)).card:ℚ)/2^s =
        2*(((recut x N (s+1)).card:ℚ)/2^(s+1)) := by
      rw [pow_succ',←mul_div_assoc,mul_div_mul_left _ _ (by decide : (2:ℚ)≠0)]
    rw [d] at b
    rw [pow_succ ((125:ℚ)/128)] at a ⊢
    have hpos := pow_nonneg (by norm_num : (0:ℚ)≤125/128) s
    linarith only [a,b,ih,hpos]

/-- Summation by parts retains the count at the lower endpoint of each
    shell and yields a uniform bound of 54. -/
theorem reciprocal_of_count {x : ℕ} (pos : 0 < x)
    (cnt : ∀ N s : ℕ,
      25 * ((Finset.range N).filter (fun i => shortcutStep^[i] x < 2^s)).card * 64^s ≤
        32 * 125^s) (N : ℕ) :
    (∑ i ∈ Finset.range N, (1:ℚ)/(shortcutStep^[i] x:ℚ)) ≤ 54 := by
  have h := recut_sum (N:=N) pos (cnt N) (x+N)
  have b := weighted_card (x:=x) (N:=N) (s:=x+N) (cnt N (x+N))
  rw [recut_complete pos] at h b
  have t := pow_nonneg (by norm_num : (0:ℚ)≤125/128) (x+N)
  linarith only [h,b,t]

#print axioms reciprocal_of_count
end CollatzConjecture.PairedDistortion


namespace CollatzConjecture.PairedDistortion
theorem reciprocal_sharp {x : ℕ} (pos : 0 < x)
    (inj : Function.Injective (fun i : ℕ => shortcutStep^[i] x)) (N : ℕ) :
    (∑ i ∈ Finset.range N, (1:ℚ)/(shortcutStep^[i] x:ℚ)) ≤ 54 :=
  reciprocal_of_count pos (moment_count inj) N

#print axioms reciprocal_sharp
end CollatzConjecture.PairedDistortion


/-!
# Bounding shortcut growth by the sum of reciprocal orbit values

Bernoulli's inequality absorbs the additive term at each odd step.
The rational factor remaining after the first N steps is at least
2^(-m) whenever the reciprocal sum is at most 3m/2.
-/
namespace CollatzConjecture.PairedDistortion
set_option maxHeartbeats 1500000

private theorem half {s : ℚ} {m : ℕ} (hm : 0 < m) (hs : s ≤ 3 * (m : ℚ)/2) :
    (1 : ℚ)/2 ≤ 1 - (s/3)/(m : ℚ) := by
  have q : (s/3)/(m : ℚ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

private theorem step {y m : ℕ} {s : ℚ} (hy : 0 < y) (hm : 0 < m) (hs : 0 ≤ s)
    (bound : s + 1/(y : ℚ) ≤ 3 * (m : ℚ)/2) :
    2 * (shortcutStep y : ℚ) * (1 - ((s + 1/(y : ℚ))/3)/(m : ℚ))^m ≤
      (shortcutSlope 1 y : ℚ) * y * (1 - (s/3)/(m : ℚ))^m := by
  have h : 6 * shortcutStep y ≤ shortcutSlope 1 y * (3*y+1) := by
    simp only [shortcutStep, shortcutSlope, mul_one]
    split <;> omega
  have h₀ : 6 * (shortcutStep y : ℚ) ≤ (shortcutSlope 1 y : ℚ) * (3*y + 1) := by
    exact_mod_cast h
  have h' : 2 * (shortcutStep y : ℚ) ≤ (shortcutSlope 1 y : ℚ) * ((y : ℚ) + 1/3) := by
    linarith
  have yp : 0 < (y : ℚ) := by positivity
  have mp : 0 < (m : ℚ) := by positivity
  let z := ((1 : ℚ)/y)/3
  let r := 1 - ((s + 1/(y : ℚ))/3)/(m : ℚ)
  have zp : 0 ≤ z := by unfold z; positivity
  have rp : 0 ≤ r := le_trans (by norm_num : (0 : ℚ) ≤ 1/2) (half hm bound)
  have br : 1 + z ≤ (1 + z/(m : ℚ))^m := by
    have h0 := one_add_mul_le_pow (show -2 ≤ z/(m : ℚ) by
      exact le_trans (by norm_num) (by positivity : 0 ≤ z/(m : ℚ))) m
    rwa [mul_div_cancel₀ _ mp.ne'] at h0
  have inc : (1 + z/(m : ℚ)) * r ≤ 1 - (s/3)/(m : ℚ) := by
    have rl : r ≤ 1 := sub_le_self _ (by positivity)
    have p := mul_le_of_le_one_right (by positivity : 0 ≤ z/(m : ℚ)) rl
    rw [add_mul, one_mul]
    exact (add_le_add_right p r).trans_eq (by unfold r z; ring)
  calc
    _ ≤ (shortcutSlope 1 y : ℚ) * ((y : ℚ) + 1/3) * r^m :=
      mul_le_mul_of_nonneg_right h' (pow_nonneg rp m)
    _ = (shortcutSlope 1 y : ℚ) * y * ((1 + z) * r^m) := by
      have e : (y : ℚ) * z = 1/3 := by
        unfold z; rw [← mul_div_assoc, mul_div_cancel₀ _ yp.ne']
      rw [← mul_assoc, mul_assoc (shortcutSlope 1 y : ℚ) (y : ℚ), mul_add (y : ℚ), mul_one, e]
    _ ≤ (shortcutSlope 1 y : ℚ) * y * ((1 + z/(m : ℚ))^m * r^m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right br (pow_nonneg rp m)) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) inc m) (by positivity)

private theorem partial_bound {x N m : ℕ} (hx : 0 < x) (hm : 0 < m)
    (hs : (∑ i ∈ Finset.range N, (1 : ℚ) / (shortcutStep^[i] x : ℚ)) ≤ 3 * (m : ℚ) / 2) :
    (2 : ℚ)^N * (shortcutStep^[N] x : ℚ) *
      (1 - ((∑ i ∈ Finset.range N, (1 : ℚ) / (shortcutStep^[i] x : ℚ))/3) / (m : ℚ))^m ≤
      (shortcutSlope N x : ℚ) * x := by
  induction N with
  | zero => simp [shortcutSlope]
  | succ N ih =>
    rw [Finset.sum_range_succ] at hs ⊢
    let y := shortcutStep^[N] x
    let s := ∑ i ∈ Finset.range N, (1 : ℚ) / (shortcutStep^[i] x : ℚ)
    have h0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => by positivity)
    have hp := ih ((le_add_of_nonneg_right (by positivity)).trans hs)
    have ht := step (shortcutIterate_pos hx N) hm h0 hs
    rw [Function.iterate_succ_apply', shortcutSlope_add N 1 x, Nat.cast_mul]
    calc
      _ = (2 : ℚ)^N *
          (2 * (shortcutStep y : ℚ) * (1 - ((s + 1/(y : ℚ))/3)/(m : ℚ))^m) := by
        unfold s y; rw [pow_succ]; ring
      _ ≤ (2 : ℚ)^N * ((shortcutSlope 1 y : ℚ) * y * (1 - (s/3)/(m : ℚ))^m) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (shortcutSlope 1 y : ℚ) * ((2 : ℚ)^N * y * (1 - (s/3)/(m : ℚ))^m) := by ring
      _ ≤ (shortcutSlope 1 y : ℚ) * ((shortcutSlope N x : ℚ) * x) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by unfold y; ring

theorem distortion {x N m : ℕ} (hx : 0 < x) (hm : 0 < m)
    (hs : (∑ i ∈ Finset.range N, (1 : ℚ) / (shortcutStep^[i] x : ℚ)) ≤ 3 * (m : ℚ) / 2) :
    (2 : ℚ)^N * (shortcutStep^[N] x : ℚ) ≤ (shortcutSlope N x : ℚ) * (x : ℚ) * (2 : ℚ)^m := by
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℚ)^m)).mp
  rw [← mul_one_div, ← one_div_pow]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (half hm hs) m) (by positivity)) (partial_bound hx hm hs)

#print axioms distortion
end CollatzConjecture.PairedDistortion

/-!
# One affine meeting certifies repetition, with an explicit threshold

The anchor, both clocks and the slope of the buyer can all vary.
A bound on an injective orbit, rather than a fixed-anchor pigeonhole
argument, is what permits a single certificate.
-/
namespace CollatzConjecture.PairedDistortion
open PairedOrbitCover PairedPeriodic Function
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
variable {x y i j p b : ℕ}

theorem injective_of_no_repeat (a : ¬Repeats x) :
    Injective (fun k : ℕ => T^[k] x) := by
  intro u v e
  by_contra h
  rcases lt_or_gt_of_ne h with l|l
  · exact a ⟨u,v,l,e⟩
  exact a ⟨v,u,l,e.symm⟩

/-- A common quantitative bound for every prefix of any nonrepeating
    shortcut orbit. -/
theorem rigidity (o : 0<x) (a : ¬Repeats x) (i : ℕ) :
    2^i * T^[i] x ≤ S i x * x * 2^36 := by
  have h := reciprocal_sharp o (injective_of_no_repeat a) i
  have g := distortion (N:=i) (m:=36) o (by decide)
    (h.trans (by norm_num))
  exact_mod_cast g

/-- The price slope is bounded from below without bounding either
    clock. There is no restriction on the target y. -/
private theorem priced (hi : 2^i*T^[i] x ≤ S i x*x*2^36)
    (h : T^[i] x=T^[j] y) (e : S i x*2^j=S j y*b) : y*2^i ≤ b*x*2^36 := by
  rw [h] at hi
  apply Nat.le_of_mul_le_mul_left _ (shortcutSlope_pos j y)
  calc
    _ = (S j y*y)*2^i := by ring
    _ ≤ (2^j*T^[j] y)*2^i := Nat.mul_le_mul_right _ (shortcutSlope_mul_le_shortcutIterate j y)
    _ = (2^i*T^[j] y)*2^j := by ring
    _ ≤ (S i x*x*2^36)*2^j := Nat.mul_le_mul_right _ hi
    _ = (S i x*2^j)*x*2^36 := by ring
    _ = _ := by rw [e]; ring

theorem price_slope (o : 0<x) (a : ¬Repeats x)
    (r : ∀ u : ℕ, T^[i] (x+2^i*u) = T^[j] (y+b*u)) :
    y*2^i ≤ b*x*2^36 := by
  have h : T^[i] x=T^[j] y := by simpa using r 0
  have step := r (2^j)
  rw [Nat.mul_comm b,shortcutIterate_add_pow,shortcutIterate_add_pow,h] at step
  have e := Nat.add_left_cancel step
  exact priced (rigidity o a i) h e

/-- A single unusually steep discount on an affine B family. -/
def Deep (x : ℕ) := ∃ p i j b : ℕ, 0<p ∧ 0<b ∧
  2^37*x*b < p*2^i ∧ Ray x p i j b

private theorem from_prices (hi : 2^i*T^[i] x ≤ S i x*x*2^36) (k : 0<p)
    (h : T^[i] x=T^[j] (B p)) (e : S i x*2^j=S j (B p)*(2^63*b)) :
    p*2^i ≤ 2^37*x*b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 62)
  calc
    _ = (2^62*p)*2^i := by ring
    _ ≤ B p*2^i := Nat.mul_le_mul_right _ (by unfold B; omega)
    _ ≤ (2^63*b)*x*2^36 := priced hi h e
    _ = _ := by ring

private theorem cost_of_ratio (hi : 2^i*T^[i] x ≤ S i x*x*2^36) (k : 0<p)
    (r : Ray x p i j b) :
    p*2^i ≤ 2^37*x*b := by
  have g : ∀ u : ℕ, T^[i] (x+2^i*u) = T^[j] (B p+(2^63*b)*u) := by
    intro u
    rw [r,show B (p+b*u)=B p+(2^63*b)*u by unfold B; rw [Nat.mul_add, Nat.mul_assoc]; omega]
  have h : T^[i] x=T^[j] (B p) := by simpa using g 0
  have step := g (2^j)
  rw [Nat.mul_comm (2^63*b),shortcutIterate_add_pow,shortcutIterate_add_pow,h] at step
  exact from_prices hi k h (Nat.add_left_cancel step)

theorem price_B (o : 0<x) (a : ¬Repeats x) (k : 0<p) (r : Ray x p i j b) :
    p*2^i ≤ 2^37*x*b := cost_of_ratio (rigidity o a i) k r

/-- Unlike Fixed, only one witness is required. -/
theorem deep_iff (o : 0<x) : Deep x ↔ Repeats x := by
  constructor
  · rintro ⟨p,i,j,b,k,_,l,r⟩
    by_contra a
    exact (not_lt.mpr (price_B o a k r)) l
  intro e
  obtain ⟨p,j,k,f⟩ := fixed_of_repeats o e
  obtain ⟨i,b,u,l,r⟩ := f (37+x)
  refine ⟨p,i,j,b,k,u,?_,r⟩
  rw [pow_add] at l
  exact lt_of_le_of_lt (Nat.mul_le_mul_right b
    (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=x)).le))
    (l.trans_le (Nat.le_mul_of_pos_left _ k))

/-- One prefix suffices. Both of these criteria use the original
    shortcut trajectory. Neither quantifies over B or C. -/
theorem ratio_iff (o : 0<x) :
    Repeats x ↔ ∃ i : ℕ, S i x*x*2^36 < 2^i*T^[i] x := by
  constructor
  · intro v
    obtain ⟨p,i,j,b,k,_,l,r⟩ := (deep_iff o).mpr v
    refine ⟨i,?_⟩
    by_contra! h
    exact (not_lt.mpr (cost_of_ratio h k r)) l
  rintro ⟨i,m⟩
  by_contra a
  exact (not_lt.mpr (rigidity o a i)) m

theorem sum_iff (o : 0<x) :
    Repeats x ↔ ∃ i : ℕ, (54:ℚ) < ∑ k ∈ Finset.range i, (1:ℚ)/(T^[k] x:ℚ) := by
  constructor
  · intro v
    obtain ⟨i,l⟩ := (ratio_iff o).mp v
    refine ⟨i,?_⟩
    by_contra! h
    have w := distortion (N:=i) (m:=36) o (by decide) (h.trans (by norm_num))
    have q : 2^i*T^[i] x ≤ S i x*x*2^36 := by exact_mod_cast w
    exact (not_lt.mpr q) l
  rintro ⟨i,m⟩
  by_contra a
  exact (not_lt.mpr (reciprocal_sharp o (injective_of_no_repeat a) i)) m

/-- The two samples are positive. The proof recovers the intercept
    and the slope by subtracting their affine expressions. -/
def Samples (x p i j b : ℕ) := ∀ u : ℕ, (u=2^j ∨ u=2^j*2) →
  T^[i] (x+2^i*u)=T^[j] (B (p+b*u))

private theorem identify (k : 0<p) (h : Samples x p i j b) :
    T^[i] x=T^[j] (B p) ∧ S i x*2^j=S j (B p)*(2^63*b) := by
  have t (u : ℕ) (r : u=1 ∨ u=2) :
      T^[i] x+S i x*2^j*u=T^[j] (B p)+S j (B p)*(2^63*b)*u := by
    have g := h (2^j*u) (by rcases r with rfl|rfl; simp; exact .inr rfl)
    have e : B (p+b*(2^j*u)) = B p+2^j*((2^63*b)*u) := by
      unfold B
      rw [Nat.mul_add,show 2^63*(b*(2^j*u))=2^j*((2^63*b)*u) by ring]
      omega
    rw [e,shortcutIterate_add_pow,shortcutIterate_add_pow] at g
    simpa only [Nat.mul_assoc] using g
  have := t 1 (.inl rfl)
  have z := t 2 (.inr rfl)
  omega

/-- A discount may pay the untranslated request even though neither
    the center nor its price was checked. The alternate outcome is
    a repeating orbit, which must be treated separately. -/
theorem recover {q : ℕ} (o : 0<x) (k : 0<p) (h : Samples x p i j b)
    (rate : 2^37*x*b < q*2^i) : Hit x q ∨ Repeats x := by
  by_cases rep : Repeats x
  · exact .inr rep
  obtain ⟨meet,slope⟩ := identify k h
  have small := from_prices (rigidity o rep i) k meet slope
  exact .inl (.inr ⟨p,k,Nat.lt_of_mul_lt_mul_right (small.trans_lt rate),i,j,meet⟩)

theorem recover_H (o : 0<x) (k : 0<p) (h : Samples x p i j b)
    (rate : 2^77*b ≤ 2^i) : Hit x (x/2^40+1) ∨ Repeats x := by
  apply recover o k h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^40)
  calc
    _ = x*(2^77*b) := by ring
    _ ≤ x*2^i := Nat.mul_le_mul_left _ rate
    _ < 2^40*(x/2^40+1)*2^i := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    _ = _ := by ring

theorem recover_J {v : ℕ} (o : 0<v) (k : 0<p) (h : Samples (C v) p i j b)
    (rate : 2^84*b ≤ 2^i) :
    Hit (C v) (PairedGapTransfer.threshold v) ∨ Repeats (C v) := by
  apply recover (by unfold C; omega) k h
  have lo := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (PairedGapTransfer.band v).1)
  calc
    _ ≤ 2^37*(2^67*v)*b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold C; omega))
    _ = 2^20*v*(2^84*b) := by ring
    _ ≤ 2^20*v*2^i := Nat.mul_le_mul_left _ rate
    _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold PairedGapTransfer.threshold; omega)
      (Nat.two_pow_pos _)

#print axioms ratio_iff
#print axioms sum_iff
#print axioms recover
#print axioms recover_H
#print axioms recover_J

#print axioms rigidity
#print axioms price_slope
#print axioms price_B
#print axioms deep_iff
end CollatzConjecture.PairedDistortion
