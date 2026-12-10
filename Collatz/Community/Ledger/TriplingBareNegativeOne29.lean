import Collatz.Community.Ledger.TriplingBareNegativeOne48
import Collatz.Community.Ledger.TriplingFiniteHighScalingBasis

/-! # Negative-one grade 29 on every positive cofactor

The comparison on the ray with intercept -17 is first proved with three
scaling laws. Its ternary-unit part is calibrated separately, by the
actual valuation of the ray value. -/

namespace CollatzConjecture.TriplingBareNegativeOne29

open TriplingFiniteHighScalingBasis (Scale)

abbrev R (P : ℕ → Prop) (r : ℕ) : Prop := P (r / 3^(padicValNat 3 r))
abbrev Y (r : ℕ) : ℕ := 2^50*r-17
abbrev Basis (P : ℕ → Prop) : Prop := ∀ j : ℕ, 10 ≤ j → j ≤ 35 → Scale P j

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

private theorem flip {j : ℕ} (s : Scale P j) : TriplingBareNegativeOne48.Scale P j :=
  fun x hx odd unit => (s x hx odd unit).symm

include hp

private theorem iterate_label (m x : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

private abbrev Clock (m A B c d : ℕ) : Prop :=
  c ≤ A ∧ d ≤ B ∧ 2^m ∣ A ∧
    shortcutStep^[m] (A-c)=B-d ∧ shortcutSlope m (A-c)*(A/2^m)=B

/-- The one-cofactor calculation and exact slope give the whole affine ray. -/
private theorem affine (m A B c d : ℕ) (clock : Clock m A B c d) (r : ℕ) (hr : 0 < r) :
    P (A*r-c) ↔ P (B*r-d) := by
  obtain ⟨cin,cout,divides,meet,slope⟩ := clock
  have muldiv := Nat.mul_div_cancel' divides
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
  have run := iterate_label hp m ((A-c)+2^m*((A/2^m)*v))
  rw [shortcutIterate_add_pow,meet] at run
  have lhs : A*(1+v)-c=A-c+2^m*((A/2^m)*v) := by
    rw [← Nat.mul_assoc,muldiv,Nat.mul_add,Nat.mul_one]
    omega
  have rhs : B*(1+v)-d=B-d+shortcutSlope m (A-c)*((A/2^m)*v) := by
    rw [← Nat.mul_assoc,slope,Nat.mul_add,Nat.mul_one]
    omega
  rwa [lhs,rhs]

omit hp in
private theorem scale_fixed {j : ℕ} (s : Scale P j) (A c r : ℕ) (hr : 0 < r)
    (hA : 6 ∣ A) (small : c < A) (odd : Odd c) (unit : ¬3 ∣ c) :
    P (A*r-c) ↔ P ((3^j*A)*r-3^j*c) := by
  have le : A ≤ A*r := by simpa using Nat.mul_le_mul_left A (show 1 ≤ r from hr)
  obtain ⟨k,hk⟩ := hA
  have mod : A*r=6*(k*r) := by rw [hk]; ring
  have pos : 0 < A*r-c := by omega
  have oc := Nat.odd_iff.mp odd
  have so : Odd (A*r-c) := by rw [Nat.odd_iff]; omega
  have su : ¬3 ∣ A*r-c := by omega
  simpa only [Nat.mul_sub,← Nat.mul_assoc] using (s _ pos so su).symm

private theorem minus_run (a t : ℕ) (ht : 0 < t) : P (2^a*t-1) ↔ P (3^a*t-1) := by
  induction a generalizing t with
  | zero => simp
  | succ a ih =>
    have pos : 0 < 2^a*t := Nat.mul_pos (pow_pos (by decide) _) ht
    have step : shortcutStep (2*(2^a*t)-1)=3*(2^a*t)-1 := by
      rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    have run := hp (2*(2^a*t)-1)
    rw [step,show 3*(2^a*t)=2^a*(3*t) by ring] at run
    rw [show 2^(a+1)*t=2*(2^a*t) by rw [pow_succ]; ring,
        show 3^(a+1)*t=3^a*(3*t) by rw [pow_succ]; ring]
    exact run.trans (ih _ (by omega))

private theorem ordinary_grade (H E r : ℕ) (hr : 0 < r) :
    P (2^H*3^E*r-1) ↔ P (3^(H+E)*r-1) := by
  simpa only [pow_add,Nat.mul_assoc] using
    minus_run hp H (3^E*r) (Nat.mul_pos (pow_pos (by decide) _) hr)

private theorem bare48 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (H E r : ℕ) (hr : 0 < r) (h : 48 ≤ H+E) : P (2^H*3^E*r-1) ↔ R P r :=
  TriplingBareNegativeOne48.grade48 hp (flip s10) (flip s11) (flip s19) r H E hr h

/-- Both grade-48 comparisons use precisely the same natural input. -/
private theorem smooth (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (a b r : ℕ) (hr : 0 < r) : R P (2^a*3^b*r) ↔ R P r := by
  have l := bare48 hp s10 s11 s19 48 0 (2^a*3^b*r) (by positivity) (by decide)
  have h := bare48 hp s10 s11 s19 (48+a) b r hr (by omega)
  simp only [pow_zero,Nat.mul_one,pow_add,Nat.mul_assoc] at l h
  simpa only [Nat.mul_assoc] using l.symm.trans h

private theorem extend (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (K : ℕ) (seed : ∀ r, 0 < r → (P (3^K*r-1) ↔ R P r))
    (H E r : ℕ) (hr : 0 < r) (hk : K ≤ H+E) : P (2^H*3^E*r-1) ↔ R P r := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  have sm := smooth hp s10 s11 s19 0 d r hr
  simp only [pow_zero,Nat.one_mul] at sm
  have paid := (seed (3^d*r) (by positivity)).trans sm
  have run := ordinary_grade hp H E r hr
  rw [hd,pow_add] at run
  exact run.trans (by simpa only [Nat.mul_assoc] using paid)

set_option maxRecDepth 8000 in
private theorem merge61 (s10 : Scale P 10) (r : ℕ) (hr : 0 < r) :
    P (2^6*3^25*r-17) ↔ P (2^40*3*r-1) := by
  have a := affine hp 6 (2^6*3^25) (3^30) 17 61 (by decide +kernel) r hr
  have b := affine hp 40 (3^10*(2^40*3)) (3^30) (3^10*1) 61 (by decide +kernel) r hr
  have s := scale_fixed s10 (2^40*3) 1 r hr (by decide) (by decide) (by decide) (by decide)
  exact a.trans (b.symm.trans s.symm)

set_option maxRecDepth 8000 in
private theorem merge16 (s10 : Scale P 10) (r : ℕ) (hr : 0 < r) :
    P (2^49*3*r-5) ↔ P (2^46*3^4*r-17) := by
  have a := affine hp 49 (3^10*(2^49*3)) (3^33) (3^10*5) 16 (by decide +kernel) r hr
  have b := affine hp 46 (3^10*(2^46*3^4)) (3^33) (3^10*17) 16 (by decide +kernel) r hr
  have l := scale_fixed s10 (2^49*3) 5 r hr (by decide) (by decide) (by decide) (by decide)
  have h := scale_fixed s10 (2^46*3^4) 17 r hr (by decide) (by decide) (by decide) (by decide)
  exact l.trans (a.trans (b.symm.trans h.symm))

set_option maxRecDepth 8000 in
private theorem seed5 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (r : ℕ) (hr : 0 < r) : P (2^49*3*r-5) ↔ R P r := by
  have join := merge61 hp s10 (2^7*r) (by positivity)
  have floor := bare48 hp s10 s11 s19 47 1 r hr (by decide)
  have cycles := affine hp 33 (2^46*3^4) (2^13*3^25) 17 17 (by decide +kernel) r hr
  simp only [← Nat.mul_assoc] at join
  norm_num1 at join floor cycles
  exact (merge16 hp s10 r hr).trans (cycles.trans (join.trans floor))

set_option maxRecDepth 8000 in
private theorem seed33 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (r : ℕ) (hr : 0 < r) : P (3^33*r-1) ↔ R P r := by
  have seed := seed5 hp s10 s11 s19 (2^4*r) (by positivity)
  have sm := smooth hp s10 s11 s19 4 0 r hr
  have s := scale_fixed s10 (2^53*3) 5 r hr (by decide) (by decide) (by decide) (by decide)
  have exit := affine hp 53 (3^10*(2^53*3)) (3^33) (3^10*5) 1 (by decide +kernel) r hr
  simp only [← Nat.mul_assoc] at seed
  norm_num1 at seed sm s exit ⊢
  exact exit.symm.trans (s.symm.trans (seed.trans sm))

private theorem floor33 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (H E r : ℕ) (hr : 0 < r) (h : 33 ≤ H+E) : P (2^H*3^E*r-1) ↔ R P r :=
  extend hp s10 s11 s19 33 (seed33 hp s10 s11 s19) H E r hr h

set_option maxRecDepth 8000 in
/-- The unstripped ray is calibrated using just the three baseline laws. -/
theorem ray_label (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (r : ℕ) (hr : 0 < r) : P (Y r) ↔ R P r := by
  have join := merge61 hp s10 (3^3*r) (by positivity)
  have floor := floor33 hp s10 s11 s19 40 1 (3^3*r) (by positivity) (by decide)
  have sm := smooth hp s10 s11 s19 0 3 r hr
  have cycles := affine hp 44 (2^50) (2^6*3^28) 17 17 (by decide +kernel) r hr
  simp only [← Nat.mul_assoc] at join floor
  norm_num1 at join floor sm cycles
  exact cycles.trans (join.trans (floor.trans sm))

private theorem all_high (basis : Basis P) : ∀ j, 10 ≤ j → Scale P j :=
  (TriplingFiniteHighScalingBasis.high_iff_finite hp 35 (by decide)).mpr
    ⟨fun j hj => basis j hj.1 (by omega),basis 35 (by decide) (by decide)⟩

private theorem ray_exit (s H E m : ℕ)
    (clock : Clock m (3^s*2^50) (2^H*3^E) (3^s*17) 1) (r : ℕ) (hr : 0 < r) :
    P (3^s*Y r) ↔ P (2^H*3^E*r-1) := by
  simpa only [Y,Nat.mul_sub,← Nat.mul_assoc] using affine hp _ _ _ _ _ clock r hr

set_option maxRecDepth 8000 in
private theorem middle_exits (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (s r : ℕ) (lo : 3 ≤ s) (hi : s ≤ 7) (hr : 0 < r) : P (3^s*Y r) ↔ R P r := by
  have pay (s H E m : ℕ) (h : 33 ≤ H+E)
      (c : Clock m (3^s*2^50) (2^H*3^E) (3^s*17) 1) :
      P (3^s*Y r) ↔ R P r :=
    (ray_exit hp s H E m c r hr).trans (floor33 hp s10 s11 s19 H E r hr h)
  interval_cases s
  · exact pay 3 38 5 12 (by decide) (by decide +kernel)
  · exact pay 4 19 17 31 (by decide) (by decide +kernel)
  · exact pay 5 19 17 31 (by decide) (by decide +kernel)
  · exact pay 6 19 17 31 (by decide) (by decide +kernel)
  · exact pay 7 19 17 31 (by decide) (by decide +kernel)

private theorem valuation_one (x g : ℕ) (eq : 3*x+17=16*g) : P x ↔ P (g-1) := by
  have form : x=5+16*(x/16) := by omega
  have run := iterate_label hp 4 (5+2^4*(x/16))
  rw [shortcutIterate_add_pow,show shortcutStep^[4] 5=1 by decide +kernel,
    show shortcutSlope 4 5=3 by decide +kernel,show 2^4=16 by decide,← form] at run
  have endpoint : 1+3*(x/16)=g-1 := by omega
  rwa [endpoint] at run

private theorem valuation_two (x g : ℕ) (eq : 9*x+17=32*g) : P x ↔ P (3*g-1) := by
  have form : x=23+32*(x/32) := by omega
  have run := iterate_label hp 5 (23+2^5*(x/32))
  rw [shortcutIterate_add_pow,show shortcutStep^[5] 23=20 by decide +kernel,
    show shortcutSlope 5 23=27 by decide +kernel,show 2^5=32 by decide,← form] at run
  have endpoint : 20+27*(x/32)=3*g-1 := by omega
  rwa [endpoint] at run

omit hp in
private theorem ray_shape (r : ℕ) (hr : 0 < r) : 0 < Y r ∧ Odd (Y r) ∧ Y r+17=2^50*r := by
  have bound : 2^50 ≤ 2^50*r := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^50) (show 1 ≤ r from hr)
  have enough : 17 < 2^50*r := lt_of_lt_of_le (by decide : 17 < (2:ℕ)^50) bound
  have add : Y r+17=2^50*r := Nat.sub_add_cancel enough.le
  have dbl : Y r+17=2*(2^49*r) := add.trans (by ring)
  refine ⟨Nat.sub_pos_of_lt enough,?_,add⟩
  rw [Nat.odd_iff]
  omega

private abbrev core (y : ℕ) : ℕ := y/3^(padicValNat 3 y)

omit hp in
private theorem split_odd (y : ℕ) (hy : 0 < y) (oy : Odd y) :
    0 < core y ∧ Odd (core y) ∧ ¬3 ∣ core y ∧ 3^(padicValNat 3 y)*core y=y := by
  let v := padicValNat 3 y
  let u := y.divMaxPow 3
  have fact : u*3^v=y := Nat.divMaxPow_mul_pow_padicValNat 3 y
  have q : core y=u := calc
    y/3^v=(u*3^v)/3^v := congrArg (fun z => z/3^v) fact.symm
    _=u := Nat.mul_div_cancel _ (pow_pos (by decide : 0 < (3:ℕ)) v)
  rw [q]
  have up : 0 < u := by
    by_contra! h
    have hz : u=0 := by omega
    rw [hz,Nat.zero_mul] at fact
    omega
  have ou : Odd u := by
    by_contra hn
    rw [Nat.odd_iff] at hn
    have ev : Even u := Nat.even_iff.mpr (by omega)
    obtain ⟨t,ht⟩ := ev
    have ye : y=2*(t*3^v) := by rw [← fact,ht]; ring
    have yo := Nat.odd_iff.mp oy
    rw [ye] at yo
    omega
  refine ⟨up,ou,Nat.not_dvd_divMaxPow (by decide : 1 < 3) (Nat.ne_of_gt hy),?_⟩
  exact (Nat.mul_comm _ _).trans fact

private theorem label_core (basis : Basis P) (r x v : ℕ) (hr : 0 < r) (hx : 0 < x)
    (odd : Odd x) (unit : ¬3 ∣ x) (fact : 3^v*x=Y r) : P x ↔ R P r := by
  have s10 := basis 10 (by decide) (by decide)
  have s11 := basis 11 (by decide) (by decide)
  have s19 := basis 19 (by decide) (by decide)
  have label := ray_label hp s10 s11 s19 r hr
  by_cases high : 10 ≤ v
  · have law := (all_high hp basis v high x hx odd unit).symm
    rw [fact] at law
    exact law.trans label
  by_cases zero : v=0
  · rw [zero,pow_zero,Nat.one_mul] at fact
    exact fact ▸ label
  have add := (ray_shape r hr).2.2
  by_cases one : v=1
  · have eq : 3*x+17=16*(2^46*r) := calc
      3*x+17=Y r+17 := by simpa only [one,pow_one] using congrArg (·+17) fact
      _=16*(2^46*r) := add.trans (by ring)
    have paid := floor33 hp s10 s11 s19 46 0 r hr (by decide)
    simp only [pow_zero,Nat.mul_one] at paid
    exact (valuation_one hp x (2^46*r) eq).trans paid
  by_cases two : v=2
  · have eq : 9*x+17=32*(2^45*r) := calc
      9*x+17=Y r+17 := by simpa only [two,show (3:ℕ)^2=9 by decide] using congrArg (·+17) fact
      _=32*(2^45*r) := add.trans (by ring)
    have turn := valuation_two hp x (2^45*r) eq
    have paid := floor33 hp s10 s11 s19 45 1 r hr (by decide)
    simp only [← Nat.mul_assoc] at turn
    norm_num1 at paid turn
    exact turn.trans paid
  have mid (j s : ℕ) (hj : 10 ≤ j) (split : j=s+v) (lo : 3 ≤ s) (hi : s ≤ 7) :
      P x ↔ R P r := by
    have law := (all_high hp basis j hj x hx odd unit).symm
    rw [split,pow_add,Nat.mul_assoc,fact] at law
    exact law.trans (middle_exits hp s10 s11 s19 s r lo hi hr)
  by_cases seven : v ≤ 7
  · exact mid 10 (10-v) (by decide) (by omega) (by omega) (by omega)
  · exact mid (3+v) 3 (by omega) rfl (by decide) (by decide)

/-- The ternary-unit part of the ray is calibrated at every positive cofactor. -/
theorem ray_core (basis : Basis P) (r : ℕ) (hr : 0 < r) : R P (Y r) ↔ R P r := by
  obtain ⟨yp,yo,_⟩ := ray_shape r hr
  obtain ⟨xp,xo,xu,fact⟩ := split_odd (Y r) yp yo
  exact label_core hp basis r (core (Y r)) _ hr xp xo xu fact

/-- Every high scaling at this ray preserves its unstripped label. -/
theorem ray_scaling (basis : Basis P) (r j : ℕ) (hr : 0 < r) (hj : 10 ≤ j) :
    P (3^j*Y r) ↔ P (Y r) := by
  obtain ⟨yp,yo,_⟩ := ray_shape r hr
  obtain ⟨xp,xo,xu,fact⟩ := split_odd (Y r) yp yo
  have law := all_high hp basis (j+padicValNat 3 (Y r)) (by omega) (core (Y r)) xp xo xu
  rw [pow_add,Nat.mul_assoc,fact] at law
  have label := ray_label hp (basis 10 (by decide) (by decide))
    (basis 11 (by decide) (by decide)) (basis 19 (by decide) (by decide)) r hr
  exact law.trans ((ray_core hp basis r hr).trans label.symm)

set_option maxRecDepth 8000 in
/-- Negative-one grade 29 and every larger grade at all positive cofactors. -/
theorem grade29 (basis : Basis P) (r H E : ℕ) (hr : 0 < r) (h : 29 ≤ H+E) :
    P (2^H*3^E*r-1) ↔ R P r := by
  have s10 := basis 10 (by decide) (by decide)
  have s11 := basis 11 (by decide) (by decide)
  have s19 := basis 19 (by decide) (by decide)
  apply extend hp s10 s11 s19 29 _ H E r hr h
  intro w hw
  have path := ray_exit hp 10 0 29 50 (by decide +kernel) w hw
  simp only [pow_zero,Nat.one_mul] at path
  exact path.symm.trans ((ray_scaling hp basis w 10 hw (by decide)).trans
    (ray_label hp s10 s11 s19 w hw))

#print axioms ray_label
#print axioms ray_core
#print axioms ray_scaling
#print axioms grade29

end CollatzConjecture.TriplingBareNegativeOne29
