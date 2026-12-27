import Collatz.Community.Ledger.WidePaidShortPaths
import Collatz.Community.Ledger.WidePaidShortClasses
import Collatz.Community.Ledger.WidePaidWordMass

/-! # Uniform short-clock exclusion at the twelve-step row-zero center

The last exactly 10m odd steps transfer an affordable upper arrival to
a positive ancestor of 78983. A surviving prefix must have slope at
least that ancestor. Its weighted contribution is summable, and the
reference sets at distinct depths are disjoint because 78983 reaches 1.
The physical intercept can vary arbitrarily with the depth.
-/
namespace CollatzConjecture.OriginalRowZeroTwelveShortPath

open Finset Filter Function WidePaidProgression WidePaidEnumeration
open WidePaidShortPaths WidePaidShortClasses WidePaidWordMass
local notation "T" => shortcutStep
set_option Elab.async false

def Short (m A t : ℕ) : Prop :=
  let B:=A+stride m*t
  ∃ y j : ℕ, 0<y ∧ 196609*y ≤ B ∧ j ≤ 100*m ∧ T^[j] y=9*B-1

noncomputable def accepts (m A : ℕ) : Finset ℕ := by
  classical
  exact (range (count m)).filter (Short m A)

theorem mem_accepts {m A t : ℕ} : t∈accepts m A ↔ t<count m ∧ Short m A t := by
  classical
  simp [accepts]

private noncomputable def refs (m : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (78983*2^(100*m))).filter fun z=>∃ s ≤ 100*m, T^[s] z=78983 ∧ shortcutOddCount s z=10*m

private theorem ref_pos {m z : ℕ} (h : z∈refs m) : 0<z :=
  (mem_Icc.mp (mem_filter.mp h).1).1

private theorem transient {d : ℕ} (dp : 0<d) (looped : T^[d] 78983=78983) : False := by
  have one : T^[67] 78983=1 := by decide +kernel
  have cycle (i : ℕ) : T^[i] 1=1 ∨ T^[i] 1=2 := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih => rw [iterate_succ_apply']; rcases ih with h|h <;> rw [h] <;> decide
  have rep (i : ℕ) : T^[d*i] 78983=78983 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ,iterate_add_apply,looped,ih]
  have room : 67 ≤ d*67 := Nat.le_mul_of_pos_left _ dp
  have back : T^[d*67-67] 1=78983 := by rw [←one,←iterate_add_apply,Nat.sub_add_cancel room,rep]
  rcases cycle (d*67-67) with h|h <;> omega

private theorem disjoint_refs {m n : ℕ} (mn : m≠n) : Disjoint (refs m) (refs n) := by
  rw [Finset.disjoint_left]
  intro z left right
  obtain ⟨i,_,lo,oi⟩ := (mem_filter.mp left).2
  obtain ⟨j,_,hi,oj⟩ := (mem_filter.mp right).2
  have unique {i j : ℕ} (x : T^[i] z=78983) (y : T^[j] z=78983) : ¬i<j := by
    intro small
    apply transient (show 0<j-i by omega)
    rw [←x,←iterate_add_apply,Nat.sub_add_cancel small.le,y,x]
  have e : i=j := by have :=unique lo hi; have :=unique hi lo; omega
  subst j; omega

private theorem ref_mass : Tendsto (fun m=>∑ z ∈ refs m, WideShortClockCount.w z) atTop (nhds 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_sum_le (c:=3)
  · intro m; exact sum_nonneg fun z _=>by unfold WideShortClockCount.w; positivity
  intro I
  have disj : (I : Set ℕ).PairwiseDisjoint refs := fun _ _ _ _ h=>disjoint_refs h
  rw [←sum_biUnion disj]
  apply WideShortClockCount.sum_w_le
  intro z hz
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp hz
  exact ref_pos hm

private noncomputable def indices (m u z e r : ℕ) : Finset ℕ := by
  classical
  let b:=shortcutOddCount e r
  let s:=suffixLength 78983 (10*m) z
  exact (range (count m)).filter fun t=>z*2^e ≤ 3^b ∧
    z+2^s*(3*(u+2^(1000*m+109)*t)) ≡ T^[e] r [MOD 3^b]

private noncomputable def envelope (m u : ℕ) : Finset ℕ :=
  (refs m).biUnion fun z=>(range (100*m+1)).biUnion fun e=>(range (2^e)).biUnion (indices m u z e)

private theorem growth {B x y e z : ℕ} (yp : 0<y) (fee : 196609*y ≤ B) (large : 3^e ≤ y)
    (val : x=T^[e] y) (lifted : B*z ≤ 78983*x) : z*2^e ≤ 3^shortcutOddCount e (y%2^e) := by
  rw [shortcutOddCount_mod_pow]
  let b:=shortcutOddCount e y
  have high:=(shortcutIterate_add_one_bounds e y).2
  rw [shortcutSlope_eq_three_pow,←val] at high
  have room:=large.trans (Nat.le_mul_of_pos_left y (by positivity : 0<3^b))
  have limit : 2^e*x ≤ 2*(3^b*y) := calc
    _ ≤ 2^e*(x+1) := Nat.mul_le_mul_left _ (Nat.le_succ x)
    _ ≤ 3^b*y+3^e := high
    _ ≤ 2*(3^b*y) := by omega
  have cash : (2*78983)*y ≤ B := (Nat.mul_le_mul_right y (by decide : 2*78983 ≤ 196609)).trans fee
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2*78983)*y)
  calc
    z*2^e*((2*78983)*y) = ((2*78983)*y*z)*2^e := by ring
    _ ≤ (B*z)*2^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cash)
    _ ≤ (78983*x)*2^e := Nat.mul_le_mul_right _ lifted
    _ = 78983*(2^e*x) := by ring
    _ ≤ 78983*(2*(3^b*y)) := Nat.mul_le_mul_left _ limit
    _ = 3^b*((2*78983)*y) := by ring

private theorem center_address {m A : ℕ} (mp : 1 ≤ m) (low : 8776 ≤ A)
    (near : A ≡ 8776 [MOD 3^(10*m-1)]) : ∃ u, ∀ t : ℕ,
    9*(A+stride m*t)-1=78983+3^(10*m)*(3*(u+2^(1000*m+109)*t)) := by
  obtain ⟨u,eqn⟩:= (Nat.modEq_iff_dvd' low).mp near.symm
  have start : A=8776+3^(10*m-1)*u := by omega
  have mass : (3:ℕ)^(10*m)=3^(10*m-1)*3 := by
    have ei : 10*m-1+1=10*m := by omega
    exact ei ▸ pow_succ 3 (10*m-1)
  refine ⟨u,fun t=>?_⟩
  have bal : 9*(A+stride m*t)=78984+3^(10*m)*(3*(u+2^(1000*m+109)*t)) := by
    rw [start,mass];unfold stride;ring
  omega

private theorem cover {m A u t : ℕ} (big : 2^(1000*m) ≤ A) (ht : t<count m)
    (phase : 9*(A+stride m*t)-1=78983+3^(10*m)*(3*(u+2^(1000*m+109)*t)))
    (path : Short m A t) : t∈envelope m u := by
  classical
  obtain ⟨y,j,yp,fee,clock,hit⟩:=path
  let B:=A+stride m*t
  let v:=3*(u+2^(1000*m+109)*t)
  change 196609*y ≤ B at fee
  change T^[j] y=9*B-1 at hit
  change 9*B-1=78983+3^(10*m)*v at phase
  have src : 3^j ≤ y := source_size <| calc
    _ ≤ 2^(1000*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ A := big
    _ ≤ 9*B-1 := by dsimp only [B];omega
    _ = _ := hit.symm
  have targ : B ≤ 9*B-1 := by omega
  have cheap : 78983*y<78983+3^(10*m)*v := by omega
  obtain ⟨e,s,z,es,zp,arrive,shift,refOdds,ratio⟩:=split_at_center (by decide) cheap (hit.trans phase)
  have bound:=shortcutSlope_mul_le_shortcutIterate s z
  rw [arrive] at bound
  have cap : z ≤ 78983*2^(100*m) := calc
    _ ≤ shortcutSlope s z*z := Nat.le_mul_of_pos_left _ (shortcutSlope_pos ..)
    _ ≤ 2^s*78983 := bound
    _ ≤ 2^(100*m)*78983 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := Nat.mul_comm .. 
  have member : z ∈ refs m := mem_filter.mpr ⟨mem_Icc.mpr ⟨zp,cap⟩,s,by omega,arrive,refOdds⟩
  have lifted : B*z ≤ 78983*T^[e] y := (Nat.mul_le_mul_right _ (targ.trans_eq phase)).trans ratio
  have g:=growth yp fee ((Nat.pow_le_pow_right (by decide : 0<3) (by omega : e ≤ j)).trans src) rfl lifted
  have res:=prefix_residue e y
  dsimp only at res
  rw [shift] at res
  exact mem_biUnion.mpr ⟨z,member,mem_biUnion.mpr
    ⟨e,mem_range.mpr (by omega),mem_biUnion.mpr ⟨y%2^e,mem_range.mpr (Nat.mod_lt _ (by positivity)),
      mem_filter.mpr ⟨mem_range.mpr ht,g,by rwa [suffixLength_eq (by decide : 0<78983) arrive refOdds]⟩⟩⟩⟩

private theorem class_bound {m e : ℕ} (hm : 4 ≤ m) (he : e ≤ 100*m) (u z r : ℕ) :
    ((indices m u z e r).card:ℝ) ≤ (count m:ℝ)*6*
      (if (z:ℝ)*2^e ≤ (3:ℝ)^shortcutOddCount e r then ((3:ℝ)^shortcutOddCount e r)⁻¹ else 0) := by
  classical
  let b:=shortcutOddCount e r
  have power : 3^b ≤ 2^(2*e) := by
    rw [pow_mul];exact (Nat.pow_le_pow_right (by decide : 0<3) (shortcutOddCount_le e r)).trans
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) e)
  have size:=power.trans ((Nat.pow_le_pow_right (by decide) (by omega : 2*e ≤ 200*m)).trans (count_lower hm))
  split_ifs with h
  · have bound:=WidePaidShortClasses.multiplicity (b:=b) (s:=suffixLength 78983 (10*m) z) (A:=1000*m+109)
      (z:=z) (u:=u) (r:=T^[e] r) (indices m u z e r) (Or.inr rfl : (3:ℕ)=1 ∨ 3=3) size
      (fun _ hi=>mem_range.mp (mem_filter.mp hi).1) (fun _ hi=>(mem_filter.mp hi).2.2)
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm 6] using bound : (indices m u z e r).card*3^b ≤ count m*6)
  · have empty : indices m u z e r=∅ := eq_empty_iff_forall_notMem.mpr fun _ hi=>
      h (by exact_mod_cast (mem_filter.mp hi).2.1)
    simp [empty]

private theorem union_bound (F : Finset ℕ) (sets : ℕ→Finset ℕ) :
    ((F.biUnion sets).card:ℝ) ≤ ∑ i∈F, ((sets i).card:ℝ) := by
  exact_mod_cast card_biUnion_le (s:=F) (t:=sets)

private theorem envelope_bound {m : ℕ} (hm : 4 ≤ m) (u : ℕ) :
    ((envelope m u).card:ℝ) ≤ (count m:ℝ)*(6*(1-WideShortClockCount.ρ)⁻¹*
      ∑ z∈refs m, WideShortClockCount.w z) := by
  classical
  have prefix_bound (z e : ℕ) (he : e ≤ 100*m) : (((range (2^e)).biUnion (indices m u z e)).card:ℝ) ≤ 
      (count m:ℝ)*6*WideShortClockCount.eligibleSum e (z:ℝ) := by
    apply (union_bound _ _).trans
    rw [←residue_sum,Finset.mul_sum]
    exact sum_le_sum fun r _=>class_bound hm he u z r
  have lengths (z : ℕ) (zp : 0<z) : (((range (100*m+1)).biUnion
      (fun e=>(range (2^e)).biUnion (indices m u z e))).card:ℝ) ≤ 
      ((count m:ℝ)*(6*(1-WideShortClockCount.ρ)⁻¹))*WideShortClockCount.w z := by
    apply (union_bound _ _).trans
    calc
      _ ≤ ∑ e∈range (100*m+1), (count m:ℝ)*6*(WideShortClockCount.w z*WideShortClockCount.ρ^e) :=
        sum_le_sum fun e he=>(prefix_bound z e (by have :=mem_range.mp he;omega)).trans
          (mul_le_mul_of_nonneg_left (WideShortClockCount.eligible_word_sum e z (by exact_mod_cast zp)) (by positivity))
      _ = ((count m:ℝ)*6*WideShortClockCount.w z)*∑ e∈range (100*m+1), WideShortClockCount.ρ^e := by
        rw [Finset.mul_sum];apply sum_congr rfl;intro e _;ring
      _ ≤ ((count m:ℝ)*6*WideShortClockCount.w z)*(1-WideShortClockCount.ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left (WideShortClockCount.geom_le _) (by unfold WideShortClockCount.w;positivity)
      _ = _ := by ring
  unfold envelope
  apply (union_bound _ _).trans
  rw [←mul_assoc,Finset.mul_sum]
  exact sum_le_sum fun z hz=>lengths z (ref_pos hz)

/-- Uniformly in the intercept, all affordable upper arrivals through the
first 100m ordinary steps occupy a vanishing share of the actual indices. -/
theorem scaled (K : ℕ) : ∀ᶠ m in atTop, ∀ A : ℕ, 2^(1000*m) ≤ A → A ≡ 8776 [MOD 3^(10*m-1)] →
    K*(accepts m A).card ≤ count m := by
  classical
  let f:ℝ:=6*(1-WideShortClockCount.ρ)⁻¹
  have van : Tendsto (fun m=>((K:ℝ)*f)*∑ z∈refs m, WideShortClockCount.w z) atTop (nhds 0) := by
    simpa only [mul_zero] using ref_mass.const_mul ((K:ℝ)*f)
  filter_upwards [eventually_ge_atTop 4,van.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m hm sm
  intro A big phase
  have low : 8776 ≤ A := (by decide : 8776 ≤ 2^14).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 14 ≤ 1000*m)).trans big)
  obtain ⟨u,form⟩:=center_address (by omega) low phase
  have subset : accepts m A ⊆ envelope m u := fun t ht=>
    cover big (mem_accepts.mp ht).1 (form t) (mem_accepts.mp ht).2
  have bound:=mul_le_mul_of_nonneg_left (envelope_bound hm u) (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  have upper:=mul_le_mul_of_nonneg_left sm.le (Nat.cast_nonneg (count m) : (0:ℝ) ≤ count m)
  change (K:ℝ)*(envelope m u).card ≤ K*((count m:ℝ)*(f*∑ z∈refs m, WideShortClockCount.w z)) at bound
  change (count m:ℝ)*((K*f)*∑ z∈refs m, WideShortClockCount.w z) ≤ count m*1 at upper
  have short : K*(envelope m u).card ≤ count m := by
    exact_mod_cast (by linarith only [bound,upper] :
      (K:ℝ)*(envelope m u).card ≤ count m)
  exact (Nat.mul_le_mul_left K (card_le_card subset)).trans short

#print axioms scaled
end CollatzConjecture.OriginalRowZeroTwelveShortPath
