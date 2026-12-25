import Collatz.Community.Ledger.UniformOddTargetLimits
import Collatz.Community.Ledger.FirstExitPredecessors

/-!
# A uniform lower bound for first odd landings

This is a formalization of the first-landing consequence of Anton
Shakov's n-e2e992da0f. It uses Lech Mazur's physical predecessor
theorems and fixed-modulus averaging on each landing cell. The
shift input is late_shift in UniformOddTargetLimits. The general
target, conductor and terminal-census modifications are identified
below. Mazur's files are copyright 2026 Lech Mazur, Apache-2.0.

* low_landing_lower_bound: UniformLowLandingLowerBound, the exact
  eventual hypothesis of ExitAttachment.lean.
* uniform_cells: one A > 0 works for every cutoff R and every
  odd a <= R prime to 3. The natural mass w of the cell of starts
  first reaching an odd number <= R at a satisfies 1 <= A * R * w.
* odd_cell_floor: the normalization in oddLandingCellFraction.
* terminalPath_lower: a bound on all intermediate odd states
  of the selected physical path, read from its root.

The limit in the original sample is taken first. This file gives
neither an effective joint sample threshold nor a proof that every
positive start reaches 1. It does not claim all the extra marker
conditions or the escaping-component results in the cited note.
-/

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## A bounded choice of two odd parents in a prescribed ternary class

This is for Anton Shakov's first-landing argument (n-e2e992da0f).
We use the general-target and physical path lemmas of Lech Mazur.
At most one of two distinct immediate predecessors can be periodic.
-/

def NoReturn (r : ℕ) := ∀ j : ℕ, 0 < j → (Erdos1135.Tao.syracuse^[j]) r ≠ r

def ParentOf (v x : ℕ) : Prop := ∃ e : ℕ, 0 < e ∧ 3*x+1 = 2^e*v

lemma parent_step (o : Odd v) (p : ParentOf v x) : Erdos1135.Tao.syracuse x = v := by
  obtain ⟨j,_,f⟩ := p
  have t := Erdos1135.Tao.two_pow_syracuseExponent_mul_syracuse x
  exact (Erdos1135.Tao.two_pow_mul_odd_cancel
    (Erdos1135.Tao.syracuse_odd x) o (t.trans f)).2

lemma two_parents (o : Odd v) (p : ParentOf v x) (q : ParentOf v y) (d : x ≠ y) :
    NoReturn x ∨ NoReturn y := by
  let f := Erdos1135.Tao.syracuse
  have u : f x = f y := (parent_step o p).trans (parent_step o q).symm
  by_contra! h
  obtain ⟨j,l,w⟩ := not_forall.mp h.1 |>.imp fun _ h => not_imp.mp h
  obtain ⟨k,r,g⟩ := not_forall.mp h.2 |>.imp fun _ h => not_imp.mp h
  have a : Function.IsPeriodicPt f j x := not_not.mp w
  have b : Function.IsPeriodicPt f k y := not_not.mp g
  have c : f^[k*j] x = x := a.const_mul k
  have e : f^[k*j] y = y := by rw [mul_comm];exact b.const_mul j
  have z : 0 < k*j := by positivity
  have s : f^[k*j] x = f^[k*j] y := by
    have h' : k*j = (k*j-1).succ := by omega
    rw [h',Function.iterate_succ_apply,Function.iterate_succ_apply,u]
  exact d (c.symm.trans (s.trans e))

lemma small_parent (l : 0 < v) (u : ¬3 ∣ v) : ∃ r ≤ 2*v, ParentOf v r := by
  have h : v % 3 = 1 ∨ v % 3 = 2 := by rw [Nat.dvd_iff_mod_eq_zero] at u;omega
  rcases h with h|h
  · have hm : (4*v)%3 = 1 := by simp [Nat.mul_mod,h]
    exact ⟨4*v/3,by omega,2,by decide,by norm_num;omega⟩
  have hm : (2*v)%3 = 1 := by simp [Nat.mul_mod,h]
  exact ⟨2*v/3,by omega,1,by decide,by norm_num;omega⟩

lemma grow_parent (p : ParentOf v x) : ParentOf v (4*x+1) := by
  obtain ⟨e,l,q⟩ := p
  exact ⟨e+2,by omega,by rw [pow_add];nlinarith⟩

lemma root_parent (p : ParentOf v r) (k : ℕ) : ParentOf v (ndGeneralTargetRoot r k) := by
  obtain ⟨e,l,q⟩ := p
  refine ⟨2*k+e,by omega,?_⟩
  rw [generalTargetRoot_cleared,q,pow_add,pow_mul]
  norm_num
  ring

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

lemma root_zero (r : ℕ) : ndGeneralTargetRoot r 0 = r := by
  have t := generalTargetRoot_cleared r 0
  rw [pow_zero,one_mul] at t
  omega

lemma root_succ (r k : ℕ) :
    ndGeneralTargetRoot r (k+1) = 4*ndGeneralTargetRoot r k + 1 := by
  have a := generalTargetRoot_cleared r (k+1)
  rw [pow_succ,mul_comm (4^k),mul_assoc,← generalTargetRoot_cleared] at a
  omega

lemma root_bounds (r k : ℕ) :
    r ≤ ndGeneralTargetRoot r k ∧ ndGeneralTargetRoot r k + 1 ≤ 4^k*(r+1) := by
  induction k with
  | zero => simp [root_zero]
  | succ k h =>
    rw [root_succ,pow_succ,mul_comm (4^k),mul_assoc]
    omega

lemma root_increases (r : ℕ) : StrictMono (ndGeneralTargetRoot r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [root_succ]
  omega

/-- At the first crossing the size is still comparable to the cutoff. -/
lemma comparable_parent (o : Odd v) (u : ¬3 ∣ v) (p : v ≤ R) (l : 1 ≤ L) :
    ∃ r : ℕ, L*R < r ∧ r+1 ≤ 6*(L*R) ∧ ParentOf v r := by
  obtain ⟨x,lx,b⟩ := small_parent o.pos u
  have h : ∃ k, L*R < ndGeneralTargetRoot x k :=
    ⟨_,lt_of_lt_of_le (Nat.lt_succ_self _) (generalTargetRoot_ge_index x _)⟩
  let k := Nat.find h
  have w : R ≤ L*R := Nat.le_mul_of_pos_left _ l
  have a : 0 < v := o.pos
  refine ⟨ndGeneralTargetRoot x k,Nat.find_spec h,?_,root_parent b k⟩
  cases t : k with
  | zero =>
    rw [root_zero]
    omega
  | succ i =>
    have d : ndGeneralTargetRoot x i ≤ L*R := le_of_not_gt (Nat.find_min h
      (show i < k by omega))
    rw [root_succ]
    omega

/-- The factor can be extremely large. Crucially it is independent of
the cutoff R and of the chosen unit v. -/
def seedFactor (L q : ℕ) : ℕ := 4^(3*3^q)*(6*L)

lemma seed_height (l : L*R < r) (u : r+1 ≤ 6*(L*R)) (d : m ≤ 3*3^q) :
    L*R < ndGeneralTargetRoot r m ∧ ndGeneralTargetRoot r m ≤ seedFactor L q * R := by
  refine ⟨l.trans_le (root_bounds r m).1,?_⟩
  have h := (root_bounds r m).2.trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) d) u)
  rw [seedFactor,mul_assoc,mul_assoc]
  exact (Nat.le_succ _).trans h

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## A controlled replacement for the nonreturning predecessor
in GeneralTargetResidueCoverage (Lech Mazur, 2026).
-/

def SeedReady (R v L q : ℕ) (y : Fin (3^q)) (r : ℕ) :=
  L*R < r ∧ r ≤ seedFactor L q * R ∧ Odd r ∧ ParentOf v r ∧ r % 3^q = y ∧ NoReturn r

theorem seed_in_class (o : Odd v) (u : ¬3 ∣ v) (p : v ≤ R) (l : 1 ≤ L)
    (q : ℕ) (y : Fin (3^q)) : ∃ r : ℕ, SeedReady R v L q y r := by
  obtain ⟨r,a,b,c⟩ := comparable_parent o u p l
  obtain ⟨m,h⟩ := generalTargetRoot_residue_surjective r q y
  let k := (m:ℕ) + 1*3^q
  let j := (m:ℕ) + 2*3^q
  have g : 0 < 3^q := by positivity
  have t := m.isLt
  have d : ndGeneralTargetRoot r k ≠ ndGeneralTargetRoot r j :=
    (root_increases r (show k < j by unfold k j;omega)).ne
  have v1 := root_parent c k
  have v2 := root_parent c j
  rcases two_parents o v1 v2 d with h1|h2
  · have f := seed_height (q:=q) (m:=k) a b (by unfold k;omega)
    have z := generalTargetRoot_modEq_of_period r q m 1
    exact ⟨_,f.1,f.2,generalTargetRoot_odd r k (by unfold k;omega),v1,
      Eq.trans z.symm (congrArg Fin.val h),h1⟩
  have f := seed_height (q:=q) (m:=j) a b (by unfold j;omega)
  have z := generalTargetRoot_modEq_of_period r q m 2
  exact ⟨_,f.1,f.2,generalTargetRoot_odd r j (by unfold j;omega),v2,
    Eq.trans z.symm (congrArg Fin.val h),h2⟩

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## A uniform seed with a direct arrow to the desired landing

Adapted from GeneralTargetFrozenSeed, copyright 2026 Lech Mazur,
Apache-2.0. Modifications keep a prescribed lower and upper size,
and a one-step odd return. See project notices. The conductor q
is fixed before choosing either the cutoff R or the target a.
-/

def seedConductor (b N : ℕ) :=
  ndRootCoreBackwardConductor b (explicitSeedFloor b N / 4) N

theorem landing_full_mark
    {a b k : ℕ} (ha : Odd a) (hthree : ¬ 3 ∣ a) (hR : a ≤ R)
    (hb : 2 ^ 80 ≤ b) (hk : 1 ≤ k)
    (cap : ℕ → ℕ) (hcap : ∀ n, 16 + n / 100 ≤ cap n) (n : ℕ) :
    ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      16^b*R < r ∧ r ≤ seedFactor (16^b) (ndRootCoreBackwardConductor b k n) * R ∧ ParentOf a r ∧
      (∀ t : ℕ, 0 < t → (Erdos1135.Tao.syracuse^[t]) r ≠ r) ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      (255 / 256 : ℝ) ≤
        (ndRootCoreSingletonState b r ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl).forwardCoreMarkedMass
          cap ndRootCoreWidth n k (fun _ => 1) := by
  have hb200 : 200 ≤ b := (by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb
  obtain ⟨y, _, hy⟩ := exists_unit_rootCoreBackwardMark_ge_full_product
    (b := b) hk cap ndRootCoreWidth n
  let q := ndRootCoreBackwardConductor b k n
  let residue : Fin (3 ^ q) := ⟨y.val, ZMod.val_lt y⟩
  obtain ⟨r, hl, hupp, hr, htarget, hres, hnonreturn⟩ :=
    seed_in_class ha hthree hR (show 1 ≤ 16^b by exact Nat.pow_pos (by decide)) q residue
  have hfloor : 16^b ≤ r := (Nat.le_mul_of_pos_right _ (ha.pos.trans_le hR)).trans hl.le
  have heq : (r : ZMod (3 ^ q)) = y := by
    calc
      _ = ((r % 3 ^ q : ℕ) : ZMod (3 ^ q)) := by simp
      _ = ((y.val : ℕ) : ZMod (3 ^ q)) := congrArg (fun a : ℕ => (a : ZMod (3 ^ q))) hres
      _ = y := ZMod.natCast_zmod_val y
  have hg : ndRootCoreProbabilityProduct b cap ndRootCoreWidth n ≤
      ndRootCoreBackwardMark b cap ndRootCoreWidth k n (r : ZMod (3 ^ q)) := by rwa [heq]
  let U := ndRootCoreSingletonState b r hb200 hr hfloor
  have hp : (255 / 256 : ℝ) ≤ ndRootCoreProbabilityProduct b cap ndRootCoreWidth n :=
    U.coreProbabilityProduct_ge_255_div_256 hb cap hcap n
  have hu : IsUnit (r : ZMod (3 ^ 1)) := by
    by_contra hn
    have hz := rootCoreBackwardMark_natCast_eq_zero_of_not_unit b cap ndRootCoreWidth hk n r hn
    rw [hz] at hg
    nlinarith
  refine ⟨r, hr, hfloor, hl, hupp, htarget, hnonreturn, hu, ?_⟩
  rw [rootCoreSingletonState_markedMass_eq_backwardMark _ _ _ _ _ _ _ _ _ hk]
  nlinarith

theorem landing_core_seed
    {a b : ℕ} (ha : Odd a) (hthree : ¬ 3 ∣ a) (hR : a ≤ R) (hb : 2 ^ 80 ≤ b) (N : ℕ) :
    ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      16^b*R < r ∧ r ≤ seedFactor (16^b) (seedConductor b N) * R ∧ ParentOf a r ∧
      (∀ t : ℕ, 0 < t → (Erdos1135.Tao.syracuse^[t]) r ≠ r) ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      (255 / 256 : ℝ) ≤
        (ndRootCoreSingletonState b r ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl).coreMarkedSequence
          (fun n => 16 + n / 100) ndRootCoreWidth N := by
  let k := explicitSeedFloor b N / 4
  have hfloor := explicitSeedFloor_bounds b N
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨r, hr, hl, hlow, hupp, ht, hnonreturn, hunit, hmark⟩ :=
    landing_full_mark ha hthree hR hb hk
      (fun n => 16 + n / 100) (fun _ => le_rfl) N
  refine ⟨r, hr, hl, hlow, hupp, ht, hnonreturn, hunit, ?_⟩
  unfold NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.coreMarkedSequence
  rw [NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.explicit_forward_floor]
  exact hmark

theorem landing_seed
    {a b : ℕ} (ha : Odd a) (hthree : ¬ 3 ∣ a) (hR : a ≤ R) (hb : 2 ^ 80 ≤ b) (C : ℕ)
    (hmix : Erdos1135.Tao.syracFineScaleMixingAt 6 (C : ℝ))
    {N : ℕ} (hN : explicitLogarithmicSeedGeneration b C ≤ N) :
    ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      16^b*R < r ∧ r ≤ seedFactor (16^b) (seedConductor b N) * R ∧ ParentOf a r ∧
      (∀ t : ℕ, 0 < t → (Erdos1135.Tao.syracuse^[t]) r ≠ r) ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      ∀ n ≥ explicitLogarithmicGoodMarkedStart b C N,
        let U := ndRootCoreSingletonState b r
          ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl;
        let V := U.forwardIterate (fun j => 16 + j / 100) n;
        ∀ (X : ℝ) (hX : 0 < X)
          (hi : ∀ i : V.state.Label,
            ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
            X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
          (2 / 3 : ℝ) ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass
            (fun j => 16 + j / 100) ndRootCoreWidth n (16 + n / 100) (V.floor / 4) X hX hi := by
  obtain ⟨r, hr, hl, hlow, hupp, ht, hnonreturn, hunit, hmark⟩ :=
    landing_core_seed ha hthree hR hb N
  refine ⟨r, hr, hl, hlow, hupp, ht, hnonreturn, hunit, ?_⟩
  intro n hn U V X hX hi
  let cap := fun j : ℕ => 16 + j / 100
  have hcap : ∀ j, cap j ≤ 17 * (j + 1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hD : U.denominator = 1 := rootCoreSingletonState_denominator_eq_one _ _ _ _ _
  have hseed : (255 / 256 : ℝ) * U.denominator ≤
      U.coreMarkedSequence cap ndRootCoreWidth N := by
    simpa only [hD, mul_one] using hmark
  have hNn : N ≤ n := by unfold explicitLogarithmicGoodMarkedStart at hn; omega
  have hnBudget : explicitLogarithmicTerminalStart U.floor C 0 ≤ n := by
    change explicitLogarithmicTerminalStart b C 0 ≤ n
    unfold explicitLogarithmicGoodMarkedStart at hn
    omega
  have h := NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.explicit_good_marked_margin_logarithmic_full
    C hmix U ((by norm_num : (32 : ℕ) ^ 5 ≤ 2 ^ 80).trans hb)
    cap 0 he hcap (fun _ => le_rfl) hN hNn hnBudget hseed X hX hi
  rw [hD, mul_one] at h
  exact (by norm_num : (2 / 3 : ℝ) ≤ 175 / 256).trans h

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

open Erdos1135.Tao FirstExitPredecessors

/-!
## A lower estimate for every odd state of a selected path

Read the physical blocks in the reverse direction from the earlier
height argument. The initial floor pays for a possibly poor terminal
block, with room for geometric growth on the rest of the path.
-/

def AboveSeed (x y d b : ℕ) : Prop :=
  ∀ i ≤ d, Real.log (y : ℝ) - 2*(b:ℝ) + ((d:ℝ)-i)/10 ≤
    Real.log ((syracuse^[i] x : ℕ) : ℝ)

lemma one_block {d : ℕ} (p : syracuse^[d] x = y) (o : Odd x)
    (l : 200 ≤ b) (h : d ≤ 2*(b+1)) : AboveSeed x y d b := by
  intro i r
  let z := syracuse^[i] x
  have v : Odd z := syracuse_iterate_odd _ _ o
  have q : y ≤ 2^(d-i)*z := by
    have := syracuse_iterate_le_twoPow_mul (d-i) z v
    unfold z at this
    rwa [← Function.iterate_add_apply,Nat.sub_add_cancel r,p] at this
  have a : Odd y := p ▸ syracuse_iterate_odd d x o
  have f : (0:ℝ) < y := by exact_mod_cast a.pos
  have g : (0:ℝ) < z := by exact_mod_cast v.pos
  have j := Real.log_le_log f (by exact_mod_cast q : (y:ℝ) ≤ 2^(d-i)*z)
  rw [Real.log_mul (by positivity) g.ne',Real.log_pow] at j
  have c := mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans
    (by norm_num : (0.6931471808:ℝ) ≤ 7/10)) (Nat.cast_nonneg (d-i) : (0:ℝ) ≤ ↑(d-i))
  rw [Nat.cast_sub r] at j c
  have w : (200:ℝ) ≤ b := by exact_mod_cast l
  have t : (d:ℝ) ≤ 2*((b:ℝ)+1) := by exact_mod_cast h
  change _ ≤ Real.log (z:ℝ)
  linarith only [c,j,t,w,Nat.cast_nonneg (α:=ℝ) i]

lemma extend_floor {d k : ℕ} (p : syracuse^[d] x = y) (o : Odd y)
    (s : syracuse^[k] y = z) (l : 200 ≤ b) (h : k ≤ 2*(b+1))
    (g : Real.log (z:ℝ) + (b:ℝ)*Real.log (4/3) - Real.log 4 ≤ Real.log (y:ℝ))
    (v : AboveSeed x y d (b+b/100)) : AboveSeed x z (d+k) b := by
  intro i r
  rcases le_total i d with t|t
  · have j := v i t
    have a := block_price l (le_refl (2*(b+1)))
    have c : 100*((b/100:ℕ):ℝ) ≤ b := by exact_mod_cast (show 100*(b/100) ≤ b by omega)
    have f : (k:ℝ) ≤ 2*((b:ℝ)+1) := by exact_mod_cast h
    push_cast at a j ⊢
    linarith only [g,j,a,c,f,Nat.cast_nonneg (α:=ℝ) b]
  have u := one_block s o l h (i-d) (by omega)
  rw [← p,← Function.iterate_add_apply,Nat.sub_add_cancel t,Nat.cast_sub t] at u
  rw [Nat.cast_add]
  linarith only [u]

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

open Erdos1135.Tao

/-!
## Every state before the last odd arrow is high

Induction pattern adapted from FirstExitPredecessors. Physical
path definitions and block-growth estimates by Lech Mazur, 2026,
Apache-2.0. Here the bound is from below and anchored at the seed.
-/

theorem terminalPath_lower (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    AboveSeed (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
      (U.state.root (fullTerminalAncestor z)) (U.fullTerminalPath cap n shift K z).depth
      U.floor := by
  induction n generalizing U cap with
  | zero =>
    have hb := U.floor_twoHundred
    have hx := (U.fullTerminalPath cap 0 shift K z).sourceOdd
    have hd := ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem z)
    let d := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
    have hdepth : (U.fullTerminalPath cap 0 shift K z).depth ≤ 2*(U.floor+1) := by
      change 0 + d ≤ 2*(U.floor+1)
      change d ≤ 2*U.floor+1 at hd
      omega
    exact one_block (U.fullTerminalPath cap 0 shift K z).terminal_eq hx hb hdepth
  | succ n ih =>
    let V := U.next (cap 0)
    let cap' := ndGeom2RootSideCapTail cap
    let first := U.forwardFirstIncidence cap n
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
    let edge := ndGeom2PredictableRootSideUnitChildIncidence.toPhysical first
    let e := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth edge
    let p := V.fullTerminalPath cap' n shift K z
    have ht := ih V cap' shift z
    have hb := U.floor_twoHundred
    have h9 : ∀ _ : U.state.Label, 9 ≤ U.floor := fun _ => by omega
    have hroot : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
      (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
    have hg := rootSidePhysicalBlock_log_source_growth U.state.root_odd h9 hroot edge
    change Real.log (U.state.root (fullTerminalAncestor z) : ℝ) +
      (U.floor : ℝ) * Real.log (4/3) +
      ((ndGeom2ShiftedWideSymmetricShiftRadius U.floor : ℝ) -
        ndGeom2ShiftedWideSymmetricShiftRadius U.floor) * Real.log 2 - Real.log 4 ≤
      Real.log (V.state.root (fullTerminalAncestor z) : ℝ) at hg
    simp only [sub_self, zero_mul, add_zero] at hg
    have hd := ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem edge)
    change e ≤ 2*U.floor+1 at hd
    have w : syracuse^[e] (V.state.root (fullTerminalAncestor z)) =
        U.state.root (fullTerminalAncestor z) := by
      have g := (U.fullTerminalPath cap (n+1) shift K z).terminal_eq
      change syracuse^[p.depth+e]
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) =
        U.state.root (fullTerminalAncestor z) at g
      rw [add_comm,Function.iterate_add_apply] at g
      exact (congrArg (syracuse^[e]) p.terminal_eq.symm).trans g
    exact extend_floor p.terminal_eq (V.state.root_odd _) w hb
      (show e ≤ 2*(U.floor+1) by omega) hg ht

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

open Erdos1135.Tao

lemma first_above {d : ℕ} (h : AboveSeed x r d b) (l : 16^b*R < r)
    (o : Odd x) (q : 0 < R) : ∀ i ≤ d, R < syracuse^[i] x := by
  intro i u
  have t := Real.log_lt_log (by positivity : 0 < (16:ℝ)^b*R)
    (by exact_mod_cast l : (16:ℝ)^b*R < r)
  have f : 2 ≤ Real.log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at t
  have v := syracuse_iterate_odd i x o
  have g : Real.log (R:ℝ) < Real.log ((syracuse^[i] x:ℕ):ℝ) := by
    linarith only [t,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) b),h i u,
      (Nat.cast_le.mpr u : (i:ℝ) ≤ d)]
  exact_mod_cast (Real.log_lt_log_iff (by positivity : (0:ℝ)<R)
    (by exact_mod_cast v.pos : (0:ℝ)<((syracuse^[i] x:ℕ):ℝ))).mp g

lemma cell_power (R a v e : ℕ) :
    firstOddLanding R (2^e*v) = some a ↔ firstOddLanding R v = some a := by
  induction e with
  | zero => simp
  | succ e h =>
    rw [pow_succ',mul_assoc,cell_double]
    exact h

lemma cell_odd_step (o : Odd x) (p : R < x) :
    firstOddLanding R (syracuse x) = some a ↔ firstOddLanding R x = some a := by
  have g := cell_step (a:=a) (not_and.mpr (fun h => (p.not_ge h).elim) : ¬ (x ≤ R ∧ Odd x))
  rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),
    ← two_pow_syracuseExponent_mul_syracuse x,cell_power] at g
  exact g

lemma path_label (o : Odd x) (d : ℕ) (g : ∀ i ≤ d, R < syracuse^[i] x) :
    firstOddLanding R (syracuse^[d] x) = some a ↔ firstOddLanding R x = some a := by
  induction d with
  | zero => exact Iff.rfl
  | succ d h =>
    rw [Function.iterate_succ_apply',cell_odd_step (syracuse_iterate_odd d _ o) (g d (by omega))]
    exact h fun i r => g i (by omega)

/-- The path and its landing use the same odd launch, with all earlier
odd states above the cutoff. -/
theorem exact_landing {d : ℕ} (o : Odd x) (p : a ≤ R) (u : Odd a)
    (q : ParentOf a r) (v : syracuse^[d] x = r)
    (h : AboveSeed x r d b) (l : 16^b*R < r) :
    firstOddLanding R x = some a := by
  have e := first_above h l o (u.pos.trans_le p)
  have f : Odd r := v ▸ syracuse_iterate_odd d x o
  have k : R < r := v ▸ e d le_rfl
  rw [← path_label o d e,v,← cell_odd_step f k,parent_step u q]
  exact cell_iff.mpr ⟨0,rfl,p,u,by simp⟩

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

open InvariantDensity TaoDensity

/-!
## A fixed-modulus averaging lemma for the landing label

The mean is over all starts. The shift estimate is the accepted
late_shift theorem. No limit in the ternary modulus is used here.
-/

noncomputable def landingBit (R a x : ℕ) : ℝ :=
  if firstOddLanding R x = some a then 1 else 0

def FirstMass (R a : ℕ) (d : ℝ) : Prop :=
  Tendsto (positiveStartsFraction (fun x => firstOddLanding R x = some a)) atTop (𝓝 d)

lemma landingBit_bounds (R a x : ℕ) :
    0 ≤ landingBit R a x ∧ landingBit R a x ≤ 1 := by
  unfold landingBit
  split <;> norm_num

lemma landingBit_shift (R a u : ℕ) :
    Tendsto (dis (landingBit R a) u) atTop (𝓝 0) :=
  late_shift (fun x => (landingBit_bounds R a x).1) (fun x => (landingBit_bounds R a x).2)
    R (fun _ q => if_congr (cell_late q) rfl rfl) u

variable {d : ℝ}

lemma FirstMass.mean (p : FirstMass R a d) :
    Tendsto (Av (landingBit R a)) atTop (𝓝 d) := by
  let f := landingBit R a
  let P := fun x => firstOddLanding R x = some a
  have t : Tendsto (positiveStartsFraction P) atTop (𝓝 d) := p
  have v : Tendsto (fun n => positiveStartsFraction P n - Av f n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (landingBit_shift R a 1)
    filter_upwards with n
    have e : positiveStartsFraction P n = (∑ x ∈ range n, f (x+1))/n := by
      simp only [positiveStartsFraction,P,f,landingBit,sum_boole]
    rw [e,Av,← sub_div,← sum_sub_distrib,Real.norm_eq_abs,abs_div,
      show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
  simpa only [sub_sub_cancel,sub_zero] using t.sub v

noncomputable def columnSum (f : ℕ → ℝ) (q t r : ℕ) :=
  ∑ i ∈ range t, f (q*i+r)

lemma blocks_sum (f : ℕ → ℝ) (q t : ℕ) :
    ∑ r ∈ range q, columnSum f q t r = ∑ n ∈ range (q*t), f n := by
  unfold columnSum
  rw [sum_comm]
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,sum_range_add f (q*t) q,sum_range_succ,ih]

lemma column_compare (f : ℕ → ℝ) (l : 0 < q) (t r : ℕ) :
    |columnSum f q t r - columnSum f q t 0| ≤
      ∑ x ∈ range (q*t), |f (x+r) - f x| := by
  simp only [columnSum,Nat.add_zero,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine sum_le_sum_of_injOn (fun i => q*i)
    (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left l e) ?_ (fun _ _ => le_rfl) ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) l)
  · exact fun _ _ _ => abs_nonneg _

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

open InvariantDensity
variable {d ε : ℝ} {f : ℕ → ℝ}

lemma one_column (l : 0 < q)
    (v : ∀ i ∈ range q, |columnSum f q t i - columnSum f q t 0| ≤ ε*t)
    (w : (∑ x ∈ range (q*t), f x) ≤ (d+ε)*(q*t:ℕ))
    (i : ℕ) (u : i ∈ range q) : columnSum f q t i ≤ (d+3*ε)*t := by
  have a : ∑ _j ∈ range q, (columnSum f q t 0 - ε*t) ≤ ∑ j ∈ range q, columnSum f q t j := by
    refine sum_le_sum fun j m => ?_
    linarith [(abs_le.mp (v j m)).1]
  rw [sum_const,nsmul_eq_mul,card_range,blocks_sum] at a
  have b := a.trans w
  rw [Nat.cast_mul,mul_left_comm (d+ε)] at b
  have o := le_of_mul_le_mul_left b (by positivity : 0 < (q:ℝ))
  linarith [(abs_le.mp (v i u)).2]

theorem columns_upper (p : FirstMass R a d) (q : ℕ) (l : 0 < q) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ i ∈ range q, columnSum (landingBit R a) q t i ≤ (d+ε)*t := by
  let f := landingBit R a
  let δ := ε/3
  have j : 0 < δ := by unfold δ;positivity
  have b : ∀ᶠ n in atTop, ∀ i ∈ range q, dis f i n < δ/q :=
    (eventually_all_finset _).mpr fun i _ =>
      (landingBit_shift R a i).eventually (gt_mem_nhds (by positivity))
  have g : ∀ᶠ n in atTop, Av f n < d+δ :=
    p.mean.eventually (gt_mem_nhds (by linarith))
  filter_upwards [eventually_gt_atTop 0,(tendsto_mul_nat l).eventually b,
    (tendsto_mul_nat l).eventually g] with t u h w
  rw [Av,div_lt_iff₀ (by positivity : 0 < ((q*t:ℕ):ℝ))] at w
  rw [show d+ε = d+3*δ by unfold δ;ring]
  refine one_column l ?_ w.le
  intro i r
  have v := h i r
  rw [dis,div_lt_iff₀ (by positivity : 0 < ((q*t:ℕ):ℝ)),Nat.cast_mul,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity)] at v
  exact (column_compare f l t i).trans v.le

lemma cast_column_sum (m : ℕ) (φ : ZMod (3^m) → ℝ) :
    ∑ r ∈ range (3^m), φ r = ∑ z, φ z := by
  refine sum_bij (fun i _ => (i : ZMod (3^m))) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i p j q e
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp p),
      Nat.mod_eq_of_lt (mem_range.mp q)] at this
  intro y _
  exact ⟨y.val,mem_range.mpr (ZMod.val_lt _),ZMod.natCast_zmod_val y⟩

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## The coarse conductor has the exact mean 2/3

Uniform in the choice of fan, even if its length grows. For a fixed
conductor all weights in this lemma are periodic on a fixed grid.
-/

variable {d ε : ℝ} {f : ℕ → ℝ}

lemma periodic_sum (m t : ℕ) (f : ℕ → ℝ) (φ : ZMod (3^m) → ℝ) :
    ∑ x ∈ range (3^m*t), f x * φ x =
      ∑ i ∈ range (3^m), columnSum f (3^m) t i * φ i := by
  rw [← blocks_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold columnSum
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]

lemma periodic_upper (φ : ZMod (3^m) → ℝ) (u : ∀ i, 0 ≤ φ i)
    (w : ndTernaryUniformMean m φ = 2/3)
    (p : ∀ i ∈ range (3^m), columnSum f (3^m) t i ≤ d*t) :
    ∑ x ∈ range (3^m*t), f x * φ x ≤ (2/3)*d*(3^m*t:ℕ) := by
  rw [periodic_sum]
  refine (sum_le_sum (fun i r => mul_le_mul_of_nonneg_right (p i r) (u _))).trans_eq ?_
  rw [← mul_sum,cast_column_sum]
  have z : (0:ℝ) < ((3^m:ℕ):ℝ) := by positivity
  unfold ndTernaryUniformMean ndTernaryUniformScale at w
  rw [one_div,inv_mul_eq_div,div_eq_iff z.ne'] at w
  rw [w,Nat.cast_mul]
  ring

noncomputable def fanPrice (m j x : ℕ) :=
  ndSyracuseUnitReferenceDensity m (ndTerminalSourceFan j x : ZMod (3^m))

lemma fan_nonneg (m j x : ℕ) : 0 ≤ fanPrice m j x := ndSyracuseUnitReferenceDensity_nonneg _ _

def FanCap (R a m Y : ℕ) (d : ℝ) : Prop :=
  ∀ j, (∑ x ∈ range Y, landingBit R a x * fanPrice m j x) ≤ (2/3)*d*Y

theorem coarse_upper (p : FirstMass R a d) (m : ℕ) (e : 0 < ε) :
    ∀ᶠ t in atTop, FanCap R a m (3^m*t) (d+ε) := by
  filter_upwards [columns_upper p (3^m) (by positivity) e] with t u
  intro j
  have v := periodic_upper (fun z => ndSyracuseUnitReferenceDensity m (ndTerminalResidueFan m j z))
    (fun _ => ndSyracuseUnitReferenceDensity_nonneg _ _)
    ((terminalResidueFan_fullMean ..).trans (unitReferenceDensity_fullMean_eq m)) u
  simpa only [terminalResidueFan_natCast,fanPrice] using v

lemma fan_sources {Y : ℕ} (p : FanCap R a m Y d) {S : Finset ℕ}
    (h : ∀ x ∈ S, x < Y ∧ firstOddLanding R x = some a) (j : ℕ) :
    ∑ x ∈ S, fanPrice m j x ≤ (2/3)*d*Y := by
  have q : ∑ x ∈ S, fanPrice m j x = ∑ x ∈ S, landingBit R a x * fanPrice m j x :=
    sum_congr rfl fun x u => by rw [landingBit,ite_eq_left (h x u).2,one_mul]
  rw [q]
  exact (sum_le_sum_of_subset_of_nonneg (fun x u => mem_range.mpr (h x u).1)
    (fun _ _ _ => mul_nonneg (landingBit_bounds ..).1 (fan_nonneg ..))).trans (p j)

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## Each individual translated residue test on physical sources

Adapted from GeneralTargetTerminalCensus, copyright 2026 Lech Mazur,
Apache-2.0. Modifications keep the coarse ternary mean on a fixed
landing event in place of its maximum height.
-/

theorem all_landing_sources
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (p : a ≤ R) (u : Odd a)
    (root : ∀ i, ParentOf a (U.state.root i))
    (above : ∀ i, 16^U.floor*R < U.state.root i) :
    ∀ x ∈ U.fullTerminalSources cap n shift K, firstOddLanding R x = some a := by
  intro x h
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  let t := U.fullTerminalPath cap n shift K z
  exact exact_landing t.sourceOdd p u (root _) t.terminal_eq
    (terminalPath_lower U cap n shift K z) (above _)

theorem coarse_sources
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (X : ℝ) (hX : 0 < X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    {Y : ℕ} (size : (Y:ℝ) = 32 * X)
    (landing : ∀ x ∈ U.fullTerminalSources cap n shift K, firstOddLanding R x = some a)
    {d : ℝ} (f : FanCap R a m Y d) (j : ℕ) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardIterate cap n).state.outerWeight z *
        fanPrice m j (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) ≤
      (64/3)*U.parentSourcePotential*d := by
  let _ := (U.forwardIterate cap n).state.labelFintype
  have g : ∀ x ∈ U.fullTerminalSources cap n shift K, x < Y ∧
      firstOddLanding R x = some a := by
    intro x h
    refine ⟨?_,landing x h⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact_mod_cast (hsource z).2.trans_eq size.symm
  have t := U.fullTerminal_weighted_source_charge_of_nonreturningSeed cap n shift K hseed
    X hX (fun z => (hsource z).1) (fanPrice m j) (fan_nonneg m j)
  refine t.trans ((mul_le_mul_of_nonneg_left (fan_sources f g j)
    (div_nonneg U.frozenSourcePotential_nonneg hX.le)).trans_eq ?_)
  rw [size]
  field_simp
  ring

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## Sum the family of residue tests without a height loss

Adapted from GeneralTargetTerminalCensus, copyright 2026 Lech Mazur,
Apache-2.0. Modifications retain the coarse mean on the landing
event, using the periodic estimate for all translated tests.
-/

theorem fine_landing_sum
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K J : ℕ)
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (v : U.FullTerminalAt cap n shift K → ℝ)
    (hv : ∀ z, 0 ≤ v z)
    (hvw : ∀ z, v z ≤ ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z)
    (m k : ℕ) (hmk : m ≤ k) (X : ℝ) (hX : 0 < X)
    (hQ : ((3 ^ k : ℕ) : ℝ) ≤ X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hL1 : ndTernaryUniformMean k (fun y => |ndSyracuseUnitReferenceDensity k y -
      ndSyracuseUnitReferenceDensity m (Erdos1135.Tao.taoZModThreeProjection hmk y)|) ≤ epsilon)
    {Y : ℕ} (size : (Y:ℝ) = 32 * X)
    (landing : ∀ x ∈ U.fullTerminalSources cap n shift K, firstOddLanding R x = some a)
    {d : ℝ} (hd : 0 ≤ d) (f : FanCap R a m Y d) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K, v z *
        ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val * ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j.val
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) : ZMod (3 ^ k))) ≤
      (256 / 9 : ℝ) * U.parentSourcePotential * d +
        44 * U.parentSourcePotential * epsilon := by
  classical
  let _ := (U.forwardIterate cap n).state.labelFintype
  let source := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let delta := fun y : ZMod (3 ^ k) => |ndSyracuseUnitReferenceDensity k y -
    ndSyracuseUnitReferenceDensity m (Erdos1135.Tao.taoZModThreeProjection hmk y)|
  have hstep (j : ℕ) :
      (∑ z, v z * ndSyracuseUnitReferenceDensity k
        (ndTerminalSourceFan j (source z) : ZMod (3 ^ k))) ≤
      (64/3)*U.parentSourcePotential*d + 33 * U.parentSourcePotential * epsilon := by
    let psi := fun y : ZMod (3 ^ k) => delta (ndTerminalResidueFan k j y)
    have hp : ∀ y, 0 ≤ psi y := fun _ => abs_nonneg _
    have hmean : ndTernaryUniformMean k psi ≤ epsilon := by
      rw [show psi = (fun y => delta (ndTerminalResidueFan k j y)) from rfl,
        terminalResidueFan_fullMean]
      exact hL1
    have hc := U.fullTerminal_weighted_residue_census_of_nonreturningSeed cap n shift K hseed
      k X hX hQ hsource psi hp
    have hc' : (∑ z, v z * psi (source z : ZMod (3 ^ k))) ≤
        33 * U.parentSourcePotential * epsilon := by
      apply le_trans (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (hvw z) (hp _)))
      exact hc.trans (mul_le_mul_of_nonneg_left hmean
        (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg))
    have hb := coarse_sources U cap n shift K hseed X hX hsource size landing f j
    have low : (∑ z, v z * fanPrice m j (source z)) ≤ (64/3)*U.parentSourcePotential*d := by
      exact (Finset.sum_le_sum (fun z _ =>
        mul_le_mul_of_nonneg_right (hvw z) (fan_nonneg m j (source z)))).trans hb
    have hpoint (x : ℕ) : ndSyracuseUnitReferenceDensity k
        (ndTerminalSourceFan j x : ZMod (3 ^ k)) ≤ fanPrice m j x + psi (x : ZMod (3 ^ k)) := by
      dsimp [psi, delta, fanPrice]
      rw [terminalResidueFan_natCast,Erdos1135.Tao.taoZModThreeProjection_natCast]
      exact sub_le_iff_le_add'.mp (le_abs_self _)
    calc
      _ ≤ ∑ z, v z * (fanPrice m j (source z) + psi (source z : ZMod (3 ^ k))) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint _) (hv z)
      _ ≤ _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        exact add_le_add low hc'
  let B := (64/3)*U.parentSourcePotential*d + 33 * U.parentSourcePotential * epsilon
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg) hd)
    (mul_nonneg (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg) he)
  calc
    _ = ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val *
        ∑ z, v z * ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j.val (source z) : ZMod (3 ^ k)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro z _
      dsimp [source]
      ring
    _ ≤ ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val * B :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep _) (by positivity)
    _ = (∑ j : Fin J, (1 / 4 : ℝ) ^ j.val) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (4 / 3 : ℝ) * B := mul_le_mul_of_nonneg_right (terminal_fan_coeff_sum_le J) hB
    _ = _ := by dsimp [B]; ring

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## A lower bound on the landing mass at one fixed coarse resolution

The coefficient multiplying the mass is independent of the chosen
coarse resolution, so it remains bounded as the error tends to zero.
-/

theorem core_upper
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K m k : ℕ) (hmk : m ≤ k) (hk : k ≤ (U.forwardIterate cap n).floor)
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    {C : ℝ} (hC : 0 ≤ C) (hmix : ndExplicitQuadraticMixingAt C m)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i))
    (hmark : (2/3:ℝ) ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi)
    {Y : ℕ} (size : (Y:ℝ) = 32 * X)
    (p : a ≤ R) (u : Odd a)
    (root : ∀ i, ParentOf a (U.state.root i))
    (above : ∀ i, 16^U.floor*R < U.state.root i)
    {d : ℝ} (hd : 0 ≤ d) (f : FanCap R a m Y d) :
    (2/3:ℝ) ≤ (256/9)*U.parentSourcePotential*d + 44*U.parentSourcePotential*(C/(m:ℝ)^2) := by
  let V := U.forwardIterate cap n
  let _ := V.state.labelFintype
  let shift := V.fullTerminalShift X hX hi
  have hOrig := ((by norm_num : (0:ℝ)<2/3).trans_le hmark).trans_le
    (U.forwardGoodDepthShiftUnitMass_le_original cap width n K k X hX hi)
  have hQ := U.terminal_conductor_room_of_pos_mark cap width n K k hk X hX hi hOrig
  have w := all_landing_sources U cap n shift 1 p u root above
  refine hmark.trans ((U.forwardGoodDepthShiftUnitMass_le_full_cap_one_fan
    cap width n K k X hX hi).trans ?_)
  exact fine_landing_sum U cap n shift 1 (K/2+1) hseed
    (U.fullGoodCoreTerminalWeight cap width n shift 1)
    (U.fullGoodCoreTerminalWeight_nonneg cap width n shift 1)
    (U.fullGoodCoreTerminalWeight_le_original cap width n shift 1)
    m k hmk X hX hQ.le (fun z => V.fullTerminal_source_window X hX hi z)
    (C/(m:ℝ)^2) (by positivity) (hmix k hmk) size w hd f

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## Choose a physical interval after fixing the coarse conductor

Adapted from OddClockPredecessors and Lech Mazur's
GeneralTargetPositiveDensity (2026, Apache-2.0). The density limit
is used only on a fixed ternary modulus at a time.
-/

theorem large_sample_bound
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (he : U.rootSpan 0) (hcap : ∀ n, cap n ≤ 17 * (n + 1))
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (hroot : ∀ i, U.state.root i = r)
    (hgood : ∀ n ≥ N,
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
        (hi : ∀ i : V.state.Label,
          ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
        (2/3:ℝ) ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass
          cap ndRootCoreWidth n (cap n) (V.floor / 4) X hX hi)
    (p : a ≤ R) (u : Odd a)
    (root : ParentOf a r) (above : 16^U.floor*R < r)
    {d C : ℝ} (f : FirstMass R a d) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hmix : ndExplicitQuadraticMixingAt C m) (hm : 1 ≤ m) :
    (2/3:ℝ) ≤ (256/9)*U.parentSourcePotential*(d+1/m) +
      44*U.parentSourcePotential*(C/(m:ℝ)^2) := by
  let J := N + 2 * m + 20 * 10 ^ 9
  let H := ndExplicitRootIntervalHeight U.floor 17 r J
  have hH := U.iterate_physicalIntervalMax_le_explicit cap 17 r hcap
    (fun i => (hroot i).le) J
  have hN : 1000000000 * (0 + 17 + 3) ≤ J := by dsimp [J];omega
  obtain ⟨t,t0,ht⟩ := ((eventually_ge_atTop (32*(H+1))).and
    (coarse_upper f m (by positivity : (0:ℝ) < 1 / m))).exists
  let Y := 3^m*t
  have hy : 32*(H+1) ≤ Y := t0.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hYlarge : 32*((H:ℝ)+1) ≤ Y := by exact_mod_cast hy
  let X := (Y:ℝ) / 32
  have hX : 0 < X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hHX : (H:ℝ) < X := by dsimp [X];linarith
  obtain ⟨n, hn, hi⟩ := U.exists_unstopped_generation_all_intervals_contain he cap hcap
    J hN X (fun i => (hH i).trans_lt hHX)
  have hif : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) := by
    rw [U.forwardIterate_eq_iterate cap n]
    exact hi
  have hr := U.explicitConductor_quarter_room cap m n (by dsimp [J] at hn; omega)
  exact core_upper U cap ndRootCoreWidth n (cap n) m ((U.forwardIterate cap n).floor / 4)
    hr.1 hr.2 hseed hC hmix X hX hif (hgood n (by dsimp [J] at hn;omega) X hX hif)
    (show (Y:ℝ) = 32*X by dsimp [X];ring) p u
    (fun i => by rw [hroot];exact root) (fun i => by rw [hroot];exact above)
    (by positivity) ht

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## A uniform lower bound for all odd unit landing cells

The argument is due to Anton Shakov (n-e2e992da0f), using Lech
Mazur's physical predecessor estimates and a fixed-modulus averaging
argument. We prove the first-landing consequence for every cutoff.
The stronger marker constraints in the note are not asserted here.
-/

lemma conductor_limit {d P C : ℝ}
    (v : ∀ m : ℕ, 1 ≤ m → (2/3:ℝ) ≤
      (256/9)*P*(d+1/m) + 44*P*(C/(m:ℝ)^2)) :
    3/128 ≤ P*d := by
  have a : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have b : Tendsto (fun m : ℕ => C/(m:ℝ)^2) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,mul_one_div,zero_pow (by decide : 2 ≠ 0),mul_zero] using
      (a.pow 2).const_mul C
  have g := (((a.const_add d).const_mul ((256/9)*P)).add (b.const_mul (44*P)))
  have o := ge_of_tendsto g (eventually_atTop.mpr ⟨1,v⟩)
  linarith

lemma FirstMass.nonnegative {d : ℝ} (p : FirstMass R a d) : 0 ≤ d := by
  unfold FirstMass at p
  apply ge_of_tendsto p
  filter_upwards with n
  unfold positiveStartsFraction
  positivity

theorem selected_floor
    (C : ℕ) (hmix : Erdos1135.Tao.syracFineScaleMixingAt 6 (C:ℝ))
    (hb : 2^80 ≤ b) (hN : explicitLogarithmicSeedGeneration b C ≤ N)
    (u : Odd a) (g : ¬3 ∣ a) (p : a ≤ R) {d : ℝ} (f : FirstMass R a d) :
    ∃ r : ℕ, 16^b*R < r ∧ r ≤ seedFactor (16^b) (seedConductor b N) * R ∧
      Odd r ∧ ParentOf a r ∧ NoReturn r ∧ 3/128 ≤ (r:ℝ)*d := by
  obtain ⟨r, hr, hl, low, high, root, hnonreturn, _, hgood⟩ :=
    landing_seed u g p hb C hmix hN
  have hb200 : 200 ≤ b := (by norm_num : (200:ℕ) ≤ 2^80).trans hb
  let U := ndRootCoreSingletonState b r hb200 hr hl
  let cap := fun j : ℕ => 16 + j/100
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hcap : ∀ j, cap j ≤ 17 * (j+1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i :=
    fun _ => hnonreturn
  have hP : U.parentSourcePotential = (r : ℝ) := by
    change ndGeom2PredictableRootSideParentSourcePotential (Finset.univ : Finset Unit)
      (fun _ => (1 : ℝ)) (fun _ => r) = _
    simp [ndGeom2PredictableRootSideParentSourcePotential]
  refine ⟨r,low,high,hr,root,hnonreturn,?_⟩
  rw [← hP]
  apply conductor_limit (C:=C)
  intro m hm
  exact large_sample_bound U cap he hcap hseed (r:=r) (fun _ => rfl)
    (N:=explicitLogarithmicGoodMarkedStart b C N) hgood p u root low f
    f.nonnegative (Nat.cast_nonneg C) (explicitMixing_quadratic (Nat.cast_nonneg C) hmix hm) hm

/-- The order matters: a single absolute A works for every cutoff,
every eligible target and the natural density of that landing cell.
The constant is not intended for direct computation. -/
theorem first_landing_floor :
    ∃ A : ℝ, 0 < A ∧ ∀ R a : ℕ, Odd a → ¬3 ∣ a → a ≤ R →
      ∀ d : ℝ, FirstMass R a d → 1 ≤ A*R*d := by
  let b := 2^80
  let C := explicitSyracuseMixingCoefficient
  let N := explicitLogarithmicSeedGeneration b C
  let S := seedFactor (16^b) (seedConductor b N)
  have hS : 0 < S := by unfold S seedFactor;positivity
  refine ⟨128/3*(S:ℝ),by positivity,?_⟩
  intro R a u g p d f
  obtain ⟨r,_,t,_,_,_,q⟩ := selected_floor C explicitSyracuseMixing_six
    (b:=b) le_rfl (N:=N) le_rfl u g p f
  have y : (r:ℝ) ≤ (S:ℝ)*R := by exact_mod_cast t
  linarith only [q,mul_le_mul_of_nonneg_right y f.nonnegative]

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-- Both normalizations of the cell mass. An odd-only count with
the all-start denominator has half of the all-start limit. -/
theorem uniform_cells :
    ∃ (A : ℝ) (w : ℕ → ℕ → ℝ), 0 < A ∧ ∀ R a,
      Tendsto (positiveStartsFraction (fun x => firstOddLanding R x = some a))
        atTop (𝓝 (w R a)) ∧
      Tendsto (positiveStartsFraction (fun x => Odd x ∧ firstOddLanding R x = some a))
        atTop (𝓝 (w R a/2)) ∧
      (Odd a → ¬3 ∣ a → a ≤ R → 1 ≤ A*R*w R a) := by
  obtain ⟨A,u,h⟩ := first_landing_floor
  have g (R a : ℕ) := odd_limit (P:=fun x => firstOddLanding R x = some a)
    cell_double R (fun _ hx => cell_late hx)
  choose w t r using g
  exact ⟨A,w,u,fun R a => ⟨t R a,r R a,fun o q l => h R a o q l _ (t R a)⟩⟩

/-- A direct lower bound for the normalization used by
UniformOddTargetLimits.landing_limits. -/
theorem odd_cell_floor :
    ∃ B : ℝ, 0 < B ∧ ∀ R a, Odd a → ¬3 ∣ a → a ≤ R →
      ∀ d : ℝ, Tendsto (oddLandingCellFraction R a) atTop (𝓝 d) → 1 ≤ B*R*d := by
  obtain ⟨A,w,u,h⟩ := uniform_cells
  refine ⟨2*A,by positivity,?_⟩
  intro R a o q l d p
  have e : d = w R a / 2 := tendsto_nhds_unique p (h R a).2.1
  rw [e]
  linarith only [(h R a).2.2 o q l]

end CollatzConjecture.Ceiling.UniformLandingFloor

namespace CollatzConjecture.Ceiling.UniformLandingFloor
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Filter Topology
open scoped Classical

variable {x y z a b r m t u v R L K q N : ℕ}

/-!
## The eventual hypothesis used in the public ledger

The lower bound is uniform over the finitely many eligible targets
for each cutoff. The sample threshold may depend on the cutoff.
Compare uimspeedrun, n-daa51db118, for the same eventual statement
via a different paper argument.
-/

theorem low_landing_lower_bound : UniformLowLandingLowerBound := by
  obtain ⟨A,w,p,h⟩ := uniform_cells
  refine ⟨1/(2*A),by positivity,?_⟩
  intro R r
  let Good := fun a N => 0 < a → a ≤ R → Odd a → ¬3 ∣ a →
    1/(2*A) / (R:ℝ) ≤ positiveStartsFraction (fun n => firstOddLanding R n = some a) N
  have t : ∀ᶠ N in atTop, ∀ a ∈ range (R+1), Good a N := by
    refine (eventually_all_finset _).mpr ?_
    intro a _
    by_cases q : a ≤ R ∧ Odd a ∧ ¬3 ∣ a
    · have l : 1/(2*A) / (R:ℝ) < w R a := by
        rw [div_lt_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
        linarith only [(h R a).2.2 q.2.1 q.2.2 q.1]
      filter_upwards [(h R a).1.eventually (lt_mem_nhds l)] with N f
      exact fun _ _ _ _ => f.le
    exact Eventually.of_forall fun _ _ g u v => (q ⟨g,u,v⟩).elim
  filter_upwards [t] with N f a i j
  exact f a (mem_range.mpr (Nat.lt_succ_of_le j)) i j

end CollatzConjecture.Ceiling.UniformLandingFloor
