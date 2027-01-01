import Collatz.Community.Ledger.OriginalPositiveCenterPaidCriterion
import Collatz.Community.Ledger.OriginalTransientShortPath
import Collatz.Community.Ledger.OriginalUpperWindowDensity

/-! # A fixed-clock or vanishing-density alternative for a transient upper center

At a positive parent center the frozen ternary precision is `10*m-1`.
If a paid path has at most this many odd steps, it gives a favorable
center path. Every other path has the `10*m` odds needed to extract
the suffix counted by the high-odd envelope. The two extra ternary
digits in the upper arm give the envelope its required phase.
-/
namespace CollatzConjecture.OriginalPositiveCenterWindowDichotomy

open Finset Filter Function WidePaidProgression
open WidePaidEnumeration (count count_lower)
open WidePaidShortPaths WidePaidShortClasses WidePaidWordMass
open OriginalPositiveCenterPaidCriterion (Favorable of_visit visit_of_rate)
open OriginalSinglePairReduction (upper)
open OriginalTransientShortPath (Transient)
open OriginalRowZeroTwelveShortPath (Short accepts mem_accepts)
open OriginalRowZeroLateCount (bad)
open WidePaidDiophantine (CZRational23)
open private take_suffix from Collatz.Community.Ledger.WidePaidShortPaths
open private refs ref_mass growth envelope envelope_bound center_address from Collatz.Community.Ledger.OriginalTransientShortPath
local notation "T" => shortcutStep
set_option Elab.async false

/-- Intercepts and ternary precision of the published wide-stride blocks. -/
def Selected (a m A : ℕ) : Prop := 2^(1000*m) ≤ A ∧ A ≡ a [MOD 3^(10*m-1)]

/-- An affordable positive source arrives at exactly the indicated clock. -/
def AtClock (j B : ℕ) : Prop := ∃ y>0, 196609*y ≤ B ∧ T^[j] y=upper B

noncomputable def visitors (m A : ℕ) : Finset ℕ := by
  classical
  exact (range (count m)).filter fun t=>∃ j ≤ 2000*m, AtClock j (A+stride m*t)

theorem mem_visitors {m A t : ℕ} : t∈visitors m A ↔ t<count m ∧ ∃ j ≤ 2000*m, AtClock j (A+stride m*t) := by
  classical
  simp [visitors]

private theorem selected_point {a m A : ℕ} (sel : Selected a m A) (t : ℕ) : Selected a m (A+stride m*t) := by
  refine ⟨sel.1.trans (Nat.le_add_right ..),?_⟩
  unfold stride
  rw [show 2^(1000*m+109)*3^(10*m-1)*t=3^(10*m-1)*(2^(1000*m+109)*t) by ring]
  exact (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).trans sel.2

/-- The quotient by the prescribed ternary modulus grows uniformly over
all selected intercepts, without an upper size bound on a block. -/
theorem far_shift (a K : ℕ) : ∀ᶠ m in atTop, ∀ B, Selected a m B →
    ∃ u>K, B=a+3^(10*m-1)*u := by
  filter_upwards [eventually_ge_atTop (a+K+2)] with m big
  intro B sel
  let q:=(3:ℕ)^(10*m-1)
  have modulus : q ≤ 2^(20*m) := calc
    _ ≤ 3^(10*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (2^2)^(10*m) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [←pow_mul];congr 1;omega
  have ap : a ≤ 2^(20*m) := (by omega : a ≤ 20*m).trans Nat.lt_two_pow_self.le
  have kp : K+1 ≤ 2^m := (by omega : K+1 ≤ m).trans Nat.lt_two_pow_self.le
  have below : a+q*K<B := calc
    _ ≤ 2^(20*m)*(K+1) := by rw [Nat.mul_add,Nat.mul_one];exact (Nat.add_le_add ap (Nat.mul_le_mul_right K modulus)).trans_eq (Nat.add_comm ..)
    _ ≤ 2^(20*m)*2^m := Nat.mul_le_mul_left _ kp
    _ = 2^(20*m+m) := (pow_add ..).symm
    _ < 2^(1000*m) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ B := sel.1
  obtain ⟨u,eqn⟩:=(Nat.modEq_iff_dvd' (by omega : a ≤ B)).mp sel.2.symm
  change B-a=q*u at eqn
  have form : B=a+q*u := by omega
  by_cases small : u ≤ K
  · have :=Nat.mul_le_mul_left q small
    omega
  exact ⟨u,by omega,form⟩

/-- One favorable word gives the very same clock on every point of every
sufficiently deep selected block. -/
theorem fixed {a j : ℕ} (ap : 0<a) (favor : Favorable a j) :
    ∀ᶠ m in atTop, ∀ A, Selected a m A → j ≤ 2000*m ∧ ∀ t, AtClock j (A+stride m*t) := by
  obtain ⟨z,zp,ref,rate⟩:=favor
  filter_upwards [far_shift a (196609*z),eventually_ge_atTop (j+1)] with m far clock
  intro A sel
  refine ⟨by omega,?_⟩
  intro t
  obtain ⟨u,large,eqn⟩:=far _ (selected_point sel t)
  rw [eqn]
  exact visit_of_rate (H:=10*m-1) ap zp ref rate ((shortcutOddCount_le j z).trans (by omega)) large.le

/-- A prescribed clock works uniformly on the blocks exactly when its
center path satisfies the strict tariff inequality. -/
theorem fixed_iff {a j : ℕ} (ap : 0<a) : Favorable a j ↔
    ∀ᶠ m in atTop, ∀ A, Selected a m A → j ≤ 2000*m ∧ ∀ t, AtClock j (A+stride m*t) := by
  refine ⟨fixed ap,?_⟩
  intro all
  obtain ⟨m,clock,far,works⟩:=((eventually_ge_atTop (j+1)).and ((far_shift a a).and all)).exists
  let A:=a+3^(10*m-1)*2^(1000*m)
  have sel : Selected a m A := ⟨(Nat.le_mul_of_pos_left _ (by positivity : 0<(3:ℕ)^(10*m-1))).trans
    (Nat.le_add_left ..),Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩
  obtain ⟨u,large,eqn⟩:=far A sel
  have atZero : AtClock j A := by simpa only [Nat.mul_zero,Nat.add_zero] using (works A sel).2 0
  obtain ⟨y,yp,fee,hit⟩:=atZero
  rw [eqn] at fee hit
  exact of_visit (H:=10*m-1) ap large yp fee ((shortcutOddCount_le j y).trans (by omega)) hit

private theorem high_cover {c D m A u t y j : ℕ} (cp : 0<c) (dp : 0<D)
    (price : 2*c ≤ D*(8*196609)) (big : 2^(1000*m) ≤ A) (inside : t<count m)
    (phase : 9*(A+stride m*t)-1=c+3^(10*m)*(3*(u+2^(1000*m+109)*t)))
    (yp : 0<y) (fee : 196609*y ≤ A+stride m*t) (clock : j ≤ 100*m)
    (hit : T^[j] y=9*(A+stride m*t)-1) (enough : 10*m ≤ shortcutOddCount j y) : t∈envelope c D m u := by
  classical
  let B:=A+stride m*t
  let v:=3*(u+2^(1000*m+109)*t)
  change 196609*y ≤ B at fee
  change T^[j] y=9*B-1 at hit
  change 9*B-1=c+3^(10*m)*v at phase
  have src : 3^j ≤ y := source_size <| calc
    _ ≤ 2^(1000*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ A := big
    _ ≤ 9*B-1 := by dsimp only [B];omega
    _ = _ := hit.symm
  obtain ⟨e,s,es,exactOdds⟩:=take_suffix (10*m) j y enough
  have last : T^[s] (T^[e] y)=c+3^(10*m)*v := by
    rw [←iterate_add_apply,Nat.add_comm s e,es,hit,phase]
  obtain ⟨z,zp,arrive,shift,refOdds,ratio⟩:=lift_from_center cp exactOdds last
  have bound:=shortcutSlope_mul_le_shortcutIterate s z
  rw [arrive] at bound
  have cap : z ≤ c*2^(100*m) := calc
    _ ≤ shortcutSlope s z*z := Nat.le_mul_of_pos_left _ (shortcutSlope_pos ..)
    _ ≤ 2^s*c := bound
    _ ≤ 2^(100*m)*c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := Nat.mul_comm ..
  have member : z∈refs c m := mem_filter.mpr ⟨mem_Icc.mpr ⟨zp,cap⟩,s,by omega,arrive,refOdds⟩
  rw [←phase] at ratio
  have lifted : (8*B)*z ≤ c*T^[e] y := (Nat.mul_le_mul_right _ (by omega : 8*B ≤ 9*B-1)).trans ratio
  have g:=growth dp price yp fee ((Nat.pow_le_pow_right (by decide : 0<3) (by omega : e ≤ j)).trans src) rfl lifted
  have res:=prefix_residue e y
  dsimp only at res
  rw [shift] at res
  exact mem_biUnion.mpr ⟨z,member,mem_biUnion.mpr
    ⟨e,mem_range.mpr (by omega),mem_biUnion.mpr ⟨y%2^e,mem_range.mpr (Nat.mod_lt _ (by positivity)),
      mem_filter.mpr ⟨mem_range.mpr inside,g,by rwa [suffixLength_eq cp arrive refOdds]⟩⟩⟩⟩

/-- Without a favorable center word, all surviving short-window paid
arrivals have the required high-odd suffix. The short estimate is
unconditional and uniform in the selected intercept. -/
theorem short {a : ℕ} (ap : 0<a) (trans : Transient (upper a)) (none : ∀ j, ¬Favorable a j) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ A, Selected a m A → K*(accepts m A).card ≤ count m := by
  classical
  let c:=upper a
  let D:=2*c+1
  have cp : 0<c := by dsimp only [c,upper];omega
  have dp : 0<D := Nat.succ_pos _
  have price : 2*c ≤ D*(8*196609) := by dsimp only [D];omega
  let f:ℝ:=(6*((D:ℝ)*Real.sqrt D))*(1-WideShortClockCount.ρ)⁻¹
  have van : Tendsto (fun m=>((K:ℝ)*f)*∑ z∈refs c m, WideShortClockCount.w z) atTop (nhds 0) := by
    simpa only [mul_zero] using (ref_mass trans).const_mul ((K:ℝ)*f)
  filter_upwards [eventually_ge_atTop 4,far_shift a a,
    van.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m hm far sm
  intro A sel
  obtain ⟨w,large,eqn⟩:=far A sel
  have pos : 0<A := (by positivity : 0<(2:ℕ)^(1000*m)).trans_le sel.1
  have low : c ≤ 9*A-1 := by dsimp only [c,upper];omega
  have phase : 9*A-1 ≡ c [MOD 3^(10*m+1)] := by
    have mass : (3:ℕ)^(10*m+1)=9*3^(10*m-1) := by rw [show 10*m+1=2+(10*m-1) by omega,pow_add];rfl
    rw [mass]
    apply Nat.ModEq.add_right_cancel' 1
    simpa only [c,upper,Nat.sub_add_cancel (by omega : 1 ≤ 9*A),Nat.sub_add_cancel (by omega : 1 ≤ 9*a)]
      using sel.2.mul_left' 9
  obtain ⟨u,form⟩:=center_address (by omega) pos low phase
  have subset : accepts m A⊆envelope c D m u := by
    intro t ht
    obtain ⟨inside,y,j,yp,fee,clock,hit⟩:=mem_accepts.mp ht
    apply high_cover cp dp price sel.1 inside (form t) yp fee clock hit
    by_contra! few
    obtain ⟨v,large',eqn'⟩:=far _ (selected_point sel t)
    rw [eqn'] at fee hit
    exact none j (of_visit (H:=10*m-1) ap large' yp fee (by omega) hit)
  have bound:=mul_le_mul_of_nonneg_left (envelope_bound c D dp hm u) (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  have up:=mul_le_mul_of_nonneg_left sm.le (Nat.cast_nonneg (count m) : (0:ℝ) ≤ count m)
  change (K:ℝ)*(envelope c D m u).card ≤ K*((count m:ℝ)*(f*∑ z∈refs c m, WideShortClockCount.w z)) at bound
  change (count m:ℝ)*((K*f)*∑ z∈refs c m, WideShortClockCount.w z) ≤ count m*1 at up
  have small : K*(envelope c D m u).card ≤ count m := by
    exact_mod_cast (by linarith only [bound,up] : (K:ℝ)*(envelope c D m u).card ≤ count m)
  exact (Nat.mul_le_mul_left K (card_le_card subset)).trans small

/-- The entire `2000*m`-window visitor set has uniformly vanishing share
on selected blocks at a transient center with no favorable path. The
long-clock estimate uses the stated rational two-prime hypothesis. -/
theorem thin (cz : CZRational23) {a : ℕ} (ap : 0<a) (trans : Transient (upper a))
    (none : ∀ j, ¬Favorable a j) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ A, Selected a m A → K*(visitors m A).card ≤ count m := by
  classical
  filter_upwards [short ap trans none (2*K),OriginalRowZeroLateCount.scaled cz (2*K),
    eventually_ge_atTop (33:ℕ)] with m early late hm
  intro A sel
  have pos : 0<A := (by positivity : 0<(2:ℕ)^(1000*m)).trans_le sel.1
  have cover : visitors m A⊆accepts m A ∪ bad m A (count m) := by
    intro t ht
    obtain ⟨inside,j,clock,y,yp,fee,hit⟩:=mem_visitors.mp ht
    by_contra outside
    exact OriginalUpperWindowDensity.success_of_avoids (A:=fun _=>A) hm inside
      (sel.1.trans (Nat.le_add_right ..)) (fun h=>outside (mem_union_left _ h))
      (fun h=>outside (mem_union_right _ h)) yp fee clock hit
  have size:=(card_le_card cover).trans (card_union_le ..)
  have est:=Nat.mul_le_mul_left (2*K) size
  rw [Nat.mul_add] at est
  have budget:=est.trans (Nat.add_le_add (early A sel) (late A pos))
  rw [Nat.mul_assoc] at budget
  omega

/-- Actual ordinary visitor density along any sequence of selected
intercepts, with the whole published block as denominator. -/
theorem share (cz : CZRational23) {a : ℕ} (ap : 0<a) (trans : Transient (upper a))
    (none : ∀ j, ¬Favorable a j) (A : ℕ→ℕ) (sel : ∀ᶠ m in atTop, Selected a m (A m)) :
    Tendsto (fun m=>((visitors m (A m)).card:ℝ)/(count m:ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨K,large⟩:=exists_nat_gt (1/ε)
  have kp : (0:ℝ)<K := (by positivity : (0:ℝ)<1/ε).trans large
  have small : (1:ℝ)/K<ε := (div_lt_iff₀ kp).mpr (by simpa only [mul_comm ε] using (div_lt_iff₀ ep).mp large)
  filter_upwards [eventually_ge_atTop (4:ℕ),thin cz ap trans none K,sel] with m hm bound used
  have pop : 0<count m := (by positivity : 0<(2:ℕ)^(200*m)).trans_le (count_lower hm)
  have bp : (0:ℝ)<count m := by exact_mod_cast pop
  have cap : (K:ℝ)*(visitors m (A m)).card ≤ count m := by exact_mod_cast bound (A m) used
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ small
  apply (div_le_div_iff₀ bp kp).mpr
  linarith only [cap]

/-- In the favorable case the visitor set eventually equals the entire
block, so its ratio is exactly one at every sufficiently large scale. -/
theorem full_share {a j : ℕ} (ap : 0<a) (favor : Favorable a j) (A : ℕ→ℕ)
    (sel : ∀ᶠ m in atTop, Selected a m (A m)) :
    Tendsto (fun m=>((visitors m (A m)).card:ℝ)/(count m:ℝ)) atTop (nhds 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [fixed ap favor,sel,eventually_ge_atTop (4:ℕ)] with m works use hm
  obtain ⟨clock,all⟩:=works (A m) use
  have eqn : visitors m (A m)=range (count m) := by
    ext t
    rw [mem_visitors,mem_range]
    exact ⟨And.left,fun inside=>⟨inside,j,clock,all t⟩⟩
  have pop : 0<count m := (by positivity : 0<(2:ℕ)^(200*m)).trans_le (count_lower hm)
  rw [eqn,card_range,div_self (by exact_mod_cast pop.ne' : (count m:ℝ)≠0)]

/-- There are no intermediate limiting shares. The same center test
classifies every sufficiently deep choice of the physical intercept. -/
theorem limit_iff (cz : CZRational23) {a : ℕ} (ap : 0<a) (trans : Transient (upper a))
    (A : ℕ→ℕ) (sel : ∀ᶠ m in atTop, Selected a m (A m)) (L : ℝ) :
    Tendsto (fun m=>((visitors m (A m)).card:ℝ)/(count m:ℝ)) atTop (nhds L) ↔
      ((∃ j, Favorable a j) ∧ L=1) ∨ ((∀ j, ¬Favorable a j) ∧ L=0) := by
  by_cases existsHit : ∃ j, Favorable a j
  · obtain ⟨j,yes⟩:=existsHit
    have one:=full_share ap yes A sel
    refine ⟨fun h=>Or.inl ⟨⟨j,yes⟩,tendsto_nhds_unique h one⟩,?_⟩
    rintro (⟨_,rfl⟩|⟨no,_⟩)
    · exact one
    · exact (no j yes).elim
  · have no (j : ℕ) : ¬Favorable a j := fun h=>existsHit ⟨j,h⟩
    have zero:=share cz ap trans no A sel
    refine ⟨fun h=>Or.inr ⟨no,tendsto_nhds_unique h zero⟩,?_⟩
    rintro (⟨yes,_⟩|⟨_,rfl⟩)
    · exact (existsHit yes).elim
    · exact zero

/-- The center-path predicate determines which of the two alternatives
holds for every sequence of wide blocks about this parent. -/
theorem dichotomy (cz : CZRational23) {a : ℕ} (ap : 0<a) (trans : Transient (upper a)) :
    (∃ j, Favorable a j ∧ ∀ᶠ m in atTop, ∀ A, Selected a m A →
      j ≤ 2000*m ∧ ∀ t, AtClock j (A+stride m*t)) ∨
    ((∀ j, ¬Favorable a j) ∧ ∀ K : ℕ, ∀ᶠ m in atTop, ∀ A, Selected a m A →
      K*(visitors m A).card ≤ count m) := by
  by_cases existsHit : ∃ j, Favorable a j
  · obtain ⟨j,hit⟩:=existsHit
    exact Or.inl ⟨j,hit,fixed ap hit⟩
  · have none (j : ℕ) : ¬Favorable a j := fun h=>existsHit ⟨j,h⟩
    exact Or.inr ⟨none,thin cz ap trans none⟩

#print axioms fixed
#print axioms fixed_iff
#print axioms short
#print axioms thin
#print axioms share
#print axioms limit_iff
#print axioms dichotomy
end CollatzConjecture.OriginalPositiveCenterWindowDichotomy
