import Collatz.Community.Ledger.OriginalRowZeroTwelveShortPath

/-! # Upper short paths at positive transient centers

A low-odd arrival transfers to an ancestor of the center in a finite
interval. On the remaining arrivals a suffix with the prescribed odd
count transfers exactly. Its positive reference source controls the
required prefix growth at a fixed scale, however large the center is.
-/
namespace CollatzConjecture.OriginalTransientShortPath

open Finset Filter Function WidePaidProgression WidePaidEnumeration
open WidePaidShortPaths WidePaidShortClasses WidePaidWordMass
open OriginalRowZeroTwelveShortPath (Short accepts mem_accepts)
open private take_suffix from Collatz.Community.Ledger.WidePaidShortPaths
open private union_bound from Collatz.Community.Ledger.OriginalRowZeroTwelveShortPath
local notation "T" => shortcutStep
set_option Elab.async false

/-- The center has no positive return time. -/
def Transient (c : ℕ) : Prop := ∀ {j : ℕ}, 0<j → T^[j] c≠c

/-- Every positive seed in the necessary interval avoids the center on
its entire ordinary orbit. -/
def SeedFree (c : ℕ) : Prop := ∀ {z j : ℕ}, 0<z → 8*196609*z ≤ c → T^[j] z≠c

theorem transient_of_reaches_one {c j : ℕ} (large : 2<c) (one : T^[j] c=1) : Transient c := by
  intro d dp looped
  have cycle (i : ℕ) : T^[i] 1=1 ∨ T^[i] 1=2 := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih => rw [iterate_succ_apply']; rcases ih with h|h <;> rw [h] <;> decide
  have rep (i : ℕ) : T^[d*i] c=c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ,iterate_add_apply,looped,ih]
  have room : j ≤ d*j := Nat.le_mul_of_pos_left _ dp
  have back : T^[d*j-j] 1=c := by rw [←one,←iterate_add_apply,Nat.sub_add_cancel room,rep]
  rcases cycle (d*j-j) with h|h <;> omega

/-- A cheap arrival with at most H odds would pull back to one of the
explicitly excluded integer seeds. There is no upper bound on the clock. -/
theorem more_odds {c B y j H u : ℕ} (cp : 0<c) (free : SeedFree c)
    (bp : 0<B) (yp : 0<y) (fee : 196609*y ≤ B)
    (phase : 9*B-1=c+3^H*u) (hit : T^[j] y=9*B-1) : H<shortcutOddCount j y := by
  by_contra! few
  let b:=shortcutOddCount j y
  have split : 3^H*u=3^b*(3^(H-b)*u) := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le few]
  have toCenter := hit.trans phase
  rw [split] at toCenter
  obtain ⟨z,zp,arrive,_,_,ratio⟩:=lift_from_center cp (show shortcutOddCount j y=b from rfl) toCenter
  have tar := (Nat.mul_le_mul_right z (by omega : (8*196609)*y ≤ 9*B-1)).trans
    ((Nat.mul_le_mul_right z ((phase.trans (by rw [split])).le)).trans ratio)
  have small : 8*196609*z ≤ c := Nat.le_of_mul_le_mul_right
    (by simpa only [Nat.mul_right_comm (8*196609) y z] using tar : (8*196609*z)*y ≤ c*y) yp
  exact free zp small arrive

private noncomputable def refs (c m : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (c*2^(100*m))).filter fun z=>∃ s ≤ 100*m, T^[s] z=c ∧ shortcutOddCount s z=10*m

private theorem ref_pos {c m z : ℕ} (h : z∈refs c m) : 0<z :=
  (mem_Icc.mp (mem_filter.mp h).1).1

private theorem disjoint_refs {c m n : ℕ} (trans : Transient c) (mn : m≠n) : Disjoint (refs c m) (refs c n) := by
  rw [Finset.disjoint_left]
  intro z left right
  obtain ⟨i,_,lo,oi⟩ := (mem_filter.mp left).2
  obtain ⟨j,_,hi,oj⟩ := (mem_filter.mp right).2
  have unique {i j : ℕ} (x : T^[i] z=c) (y : T^[j] z=c) : ¬i<j := by
    intro small
    apply trans (show 0<j-i by omega)
    rw [←x,←iterate_add_apply,Nat.sub_add_cancel small.le,y,x]
  have e : i=j := by have :=unique lo hi; have :=unique hi lo; omega
  subst j; omega

private theorem ref_mass {c : ℕ} (trans : Transient c) : Tendsto (fun m=>∑ z ∈ refs c m, WideShortClockCount.w z) atTop (nhds 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_sum_le (c:=3)
  · intro m; exact sum_nonneg fun z _=>by unfold WideShortClockCount.w; positivity
  intro I
  have disj : (I : Set ℕ).PairwiseDisjoint (refs c) := fun _ _ _ _ h=>disjoint_refs trans h
  rw [←sum_biUnion disj]
  apply WideShortClockCount.sum_w_le
  intro z hz
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp hz
  exact ref_pos hm

private noncomputable def indices (c D m u z e r : ℕ) : Finset ℕ := by
  classical
  let b:=shortcutOddCount e r
  let s:=suffixLength c (10*m) z
  exact (range (count m)).filter fun t=>((z:ℝ)/D)*2^e ≤ (3:ℝ)^b ∧
    z+2^s*(3*(u+2^(1000*m+109)*t)) ≡ T^[e] r [MOD 3^b]

private noncomputable def envelope (c D m u : ℕ) : Finset ℕ :=
  (refs c m).biUnion fun z=>(range (100*m+1)).biUnion fun e=>(range (2^e)).biUnion (indices c D m u z e)

private theorem growth {c D B x y e z : ℕ} (dp : 0<D)
    (price : 2*c ≤ D*(8*196609)) (yp : 0<y) (fee : 196609*y ≤ B) (large : 3^e ≤ y)
    (val : x=T^[e] y) (lifted : (8*B)*z ≤ c*x) :
    ((z:ℝ)/D)*2^e ≤ (3:ℝ)^shortcutOddCount e (y%2^e) := by
  rw [shortcutOddCount_mod_pow]
  let b:=shortcutOddCount e y
  have high:=(shortcutIterate_add_one_bounds e y).2
  rw [shortcutSlope_eq_three_pow,←val] at high
  have room:=large.trans (Nat.le_mul_of_pos_left y (by positivity : 0<3^b))
  have limit : 2^e*x ≤ 2*(3^b*y) := calc
    _ ≤ 2^e*(x+1) := Nat.mul_le_mul_left _ (Nat.le_succ x)
    _ ≤ 3^b*y+3^e := high
    _ ≤ 2*(3^b*y) := by omega
  have ratio : z*2^e ≤ D*3^b := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(8*196609)*y)
    calc
      z*2^e*((8*196609)*y) = ((8*196609)*y*z)*2^e := by ring
      _ ≤ (8*B*z)*2^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right z (by omega))
      _ ≤ (c*x)*2^e := Nat.mul_le_mul_right _ lifted
      _ = c*(2^e*x) := by ring
      _ ≤ c*(2*(3^b*y)) := Nat.mul_le_mul_left _ limit
      _ = (2*c)*(3^b*y) := by ring
      _ ≤ (D*(8*196609))*(3^b*y) := Nat.mul_le_mul_right _ price
      _ = (D*3^b)*((8*196609)*y) := by ring
  rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast dp : (0:ℝ)<D)]
  exact_mod_cast ratio.trans_eq (Nat.mul_comm ..)

private theorem center_address {c m A : ℕ} (mp : 1 ≤ m) (ap : 0<A) (low : c ≤ 9*A-1)
    (near : 9*A-1 ≡ c [MOD 3^(10*m+1)]) : ∃ u, ∀ t : ℕ,
    9*(A+stride m*t)-1=c+3^(10*m)*(3*(u+2^(1000*m+109)*t)) := by
  obtain ⟨u,eqn⟩:= (Nat.modEq_iff_dvd' low).mp near.symm
  have start : 9*A-1=c+3^(10*m+1)*u := by omega
  have mass : (3:ℕ)^(10*m)=3^(10*m-1)*3 := by
    have ei : 10*m-1+1=10*m := by omega
    exact ei ▸ pow_succ 3 (10*m-1)
  refine ⟨u,fun t=>?_⟩
  calc
    _ = (9*A-1)+9*(stride m*t) := by rw [Nat.mul_add];omega
    _ = _ := by rw [start,pow_succ,mass];unfold stride;ring

private theorem split {c B j y u H : ℕ} (cp : 0<c) (free : SeedFree c) (bp : 0<B)
    (yp : 0<y) (fee : 196609*y ≤ B) (phase : 9*B-1=c+3^H*u) (hit : T^[j] y=9*B-1) :
    ∃ e s z, e+s=j ∧ 0<z ∧ T^[s] z=c ∧ T^[e] y=z+2^s*u ∧
      shortcutOddCount s z=H ∧ (9*B-1)*z ≤ c*T^[e] y := by
  obtain ⟨e,s,es,num⟩:=take_suffix H j y (more_odds cp free bp yp fee phase hit).le
  have last : T^[s] (T^[e] y)=c+3^H*u := by
    rw [←iterate_add_apply,Nat.add_comm s e,es,hit,phase]
  obtain ⟨z,zp,arrive,shift,odd,mass⟩:=lift_from_center cp num last
  exact ⟨e,s,z,es,zp,arrive,shift,odd,phase.symm ▸ mass⟩

private theorem cover {c D m A u t : ℕ} (cp : 0<c) (dp : 0<D)
    (price : 2*c ≤ D*(8*196609)) (free : SeedFree c) (big : 2^(1000*m) ≤ A) (ht : t<count m)
    (phase : 9*(A+stride m*t)-1=c+3^(10*m)*(3*(u+2^(1000*m+109)*t)))
    (path : Short m A t) : t∈envelope c D m u := by
  classical
  obtain ⟨y,j,yp,fee,clock,hit⟩:=path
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
  have bp : 0<B := by omega
  have targ : 8*B ≤ 9*B-1 := by omega
  obtain ⟨e,s,z,es,zp,arrive,shift,refOdds,ratio⟩:=split cp free bp yp fee phase hit
  have bound:=shortcutSlope_mul_le_shortcutIterate s z
  rw [arrive] at bound
  have cap : z ≤ c*2^(100*m) := calc
    _ ≤ shortcutSlope s z*z := Nat.le_mul_of_pos_left _ (shortcutSlope_pos ..)
    _ ≤ 2^s*c := bound
    _ ≤ 2^(100*m)*c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := Nat.mul_comm .. 
  have member : z ∈ refs c m := mem_filter.mpr ⟨mem_Icc.mpr ⟨zp,cap⟩,s,by omega,arrive,refOdds⟩
  have lifted : (8*B)*z ≤ c*T^[e] y := (Nat.mul_le_mul_right _ targ).trans ratio
  have g:=growth dp price yp fee ((Nat.pow_le_pow_right (by decide : 0<3) (by omega : e ≤ j)).trans src) rfl lifted
  have res:=prefix_residue e y
  dsimp only at res
  rw [shift] at res
  exact mem_biUnion.mpr ⟨z,member,mem_biUnion.mpr
    ⟨e,mem_range.mpr (by omega),mem_biUnion.mpr ⟨y%2^e,mem_range.mpr (Nat.mod_lt _ (by positivity)),
      mem_filter.mpr ⟨mem_range.mpr ht,g,by rwa [suffixLength_eq cp arrive refOdds]⟩⟩⟩⟩

private theorem class_bound {m e : ℕ} (c D : ℕ) (hm : 4 ≤ m) (he : e ≤ 100*m) (u z r : ℕ) :
    ((indices c D m u z e r).card:ℝ) ≤ (count m:ℝ)*6*
      (if ((z:ℝ)/D)*2^e ≤ (3:ℝ)^shortcutOddCount e r then ((3:ℝ)^shortcutOddCount e r)⁻¹ else 0) := by
  classical
  let b:=shortcutOddCount e r
  have power : 3^b ≤ 2^(2*e) := by
    rw [pow_mul];exact (Nat.pow_le_pow_right (by decide : 0<3) (shortcutOddCount_le e r)).trans
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) e)
  have size:=power.trans ((Nat.pow_le_pow_right (by decide) (by omega : 2*e ≤ 200*m)).trans (count_lower hm))
  split_ifs with h
  · have bound:=WidePaidShortClasses.multiplicity (b:=b) (s:=suffixLength c (10*m) z) (A:=1000*m+109)
      (z:=z) (u:=u) (r:=T^[e] r) (indices c D m u z e r) (Or.inr rfl : (3:ℕ)=1 ∨ 3=3) size
      (fun _ hi=>mem_range.mp (mem_filter.mp hi).1) (fun _ hi=>(mem_filter.mp hi).2.2)
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm 6] using bound : (indices c D m u z e r).card*3^b ≤ count m*6)
  · have empty : indices c D m u z e r=∅ := eq_empty_iff_forall_notMem.mpr fun _ hi=>
      h ((mem_filter.mp hi).2.1)
    simp [empty]

private theorem threshold_weight {z D : ℕ} (zp : 0<z) (dp : 0<D) :
    (((z:ℝ)/D)*Real.sqrt ((z:ℝ)/D))⁻¹=(D*Real.sqrt D)*WideShortClockCount.w z := by
  rw [Real.sqrt_div (by positivity : (0:ℝ)≤z)]
  unfold WideShortClockCount.w
  field_simp

private theorem envelope_bound {m : ℕ} (c D : ℕ) (dp : 0<D) (hm : 4 ≤ m) (u : ℕ) :
    ((envelope c D m u).card:ℝ) ≤ (count m:ℝ)*((6*((D:ℝ)*Real.sqrt D))*(1-WideShortClockCount.ρ)⁻¹*
      ∑ z∈refs c m, WideShortClockCount.w z) := by
  classical
  have prefix_bound (z e : ℕ) (he : e ≤ 100*m) : (((range (2^e)).biUnion (indices c D m u z e)).card:ℝ) ≤ 
      (count m:ℝ)*6*WideShortClockCount.eligibleSum e ((z:ℝ)/D) := by
    apply (union_bound _ _).trans
    rw [←residue_sum,Finset.mul_sum]
    exact sum_le_sum fun r _=>class_bound c D hm he u z r
  have lengths (z : ℕ) (zp : 0<z) : (((range (100*m+1)).biUnion
      (fun e=>(range (2^e)).biUnion (indices c D m u z e))).card:ℝ) ≤ 
      ((count m:ℝ)*((6*((D:ℝ)*Real.sqrt D))*(1-WideShortClockCount.ρ)⁻¹))*WideShortClockCount.w z := by
    apply (union_bound _ _).trans
    calc
      _ ≤ ∑ e∈range (100*m+1), (count m:ℝ)*6*((((D:ℝ)*Real.sqrt D)*WideShortClockCount.w z)*WideShortClockCount.ρ^e) :=
        sum_le_sum fun e he=>(prefix_bound z e (by have :=mem_range.mp he;omega)).trans
          (mul_le_mul_of_nonneg_left (by rw [←threshold_weight zp dp];exact WideShortClockCount.eligible_word_sum e ((z:ℝ)/D) (by positivity)) (by positivity))
      _ = ((count m:ℝ)*6*(((D:ℝ)*Real.sqrt D)*WideShortClockCount.w z))*∑ e∈range (100*m+1), WideShortClockCount.ρ^e := by
        rw [Finset.mul_sum];apply sum_congr rfl;intro e _;ring
      _ ≤ ((count m:ℝ)*6*(((D:ℝ)*Real.sqrt D)*WideShortClockCount.w z))*(1-WideShortClockCount.ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left (WideShortClockCount.geom_le _) (by unfold WideShortClockCount.w;positivity)
      _ = _ := by ring
  unfold envelope
  apply (union_bound _ _).trans
  rw [←mul_assoc,Finset.mul_sum]
  exact sum_le_sum fun z hz=>lengths z (ref_pos hz)

/-- The same set of physical short-clock visitors works at every positive
transient upper center. D controls the permitted loss of prefix slope. -/
theorem scaled_upper (c D K : ℕ) (cp : 0<c) (dp : 0<D) (price : 2*c ≤ D*(8*196609))
    (trans : Transient c) (free : SeedFree c) : ∀ᶠ m in atTop, ∀ A : ℕ, 2^(1000*m) ≤ A →
    9*A-1 ≡ c [MOD 3^(10*m+1)] → K*(accepts m A).card ≤ count m := by
  classical
  let f:ℝ:=(6*((D:ℝ)*Real.sqrt D))*(1-WideShortClockCount.ρ)⁻¹
  have van : Tendsto (fun m=>((K:ℝ)*f)*∑ z∈refs c m, WideShortClockCount.w z) atTop (nhds 0) := by
    simpa only [mul_zero] using (ref_mass trans).const_mul ((K:ℝ)*f)
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop c,
    van.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m hm mc sm
  intro A big phase
  have large : 1000*m<2^(1000*m) := Nat.lt_two_pow_self
  have low : c ≤ 9*A-1 := by omega
  obtain ⟨u,form⟩:=center_address (by omega) (by omega) low phase
  have subset : accepts m A ⊆ envelope c D m u := fun t ht=>
    cover cp dp price free big (mem_accepts.mp ht).1 (form t) (mem_accepts.mp ht).2
  have bound:=mul_le_mul_of_nonneg_left (envelope_bound c D dp hm u) (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  have up:=mul_le_mul_of_nonneg_left sm.le (Nat.cast_nonneg (count m) : (0:ℝ) ≤ count m)
  change (K:ℝ)*(envelope c D m u).card ≤ K*((count m:ℝ)*(f*∑ z∈refs c m, WideShortClockCount.w z)) at bound
  change (count m:ℝ)*((K*f)*∑ z∈refs c m, WideShortClockCount.w z) ≤ count m*1 at up
  have small : K*(envelope c D m u).card ≤ count m := by
    exact_mod_cast (by linarith only [bound,up] : (K:ℝ)*(envelope c D m u).card ≤ count m)
  exact (Nat.mul_le_mul_left K (card_le_card subset)).trans small

/-- Parent-intercept form, with the old public event and count. -/
theorem scaled (a D K : ℕ) (ap : 0<a) (dp : 0<D) (price : 2*(9*a-1) ≤ D*(8*196609))
    (trans : Transient (9*a-1)) (free : SeedFree (9*a-1)) :
    ∀ᶠ m in atTop, ∀ A : ℕ, 2^(1000*m) ≤ A → A ≡ a [MOD 3^(10*m-1)] →
      K*(accepts m A).card ≤ count m := by
  filter_upwards [eventually_ge_atTop 1,scaled_upper (9*a-1) D K (by omega) dp price trans free]
    with m mp upper
  intro A big near
  apply upper A big
  have pos : 0<A := (by positivity : 0<(2:ℕ)^(1000*m)).trans_le big
  have mass : (3:ℕ)^(10*m+1)=9*3^(10*m-1) := by
    rw [show 10*m+1=2+(10*m-1) by omega,pow_add];rfl
  rw [mass]
  apply Nat.ModEq.add_right_cancel' 1
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 9*A),Nat.sub_add_cancel (by omega : 1 ≤ 9*a)]
    using near.mul_left' 9

#print axioms more_odds
#print axioms scaled_upper
#print axioms scaled
end CollatzConjecture.OriginalTransientShortPath
