import Collatz.Community.Ledger.AffinePhysicalShare
import Collatz.Community.Ledger.SourceWalletOrbit
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! Count source-wallet receipts on a tail of an affine source progression.
    The source stride is `2^h*v` for arbitrary positive odd `v`. The first
    finitely many cofactors need no payment or liveness classification. -/
namespace CollatzConjecture.AffineSourceWalletShare

open Function Finset FullHorizonShare FullHorizonOccupancy AffinePhysicalShare
open TriplingMersenneSupport (S paperRequests)
open private window coordinates parent_bound from Collatz.Community.Ledger.AffinePhysicalShare

/-- In a given ballot window, the lower cofactor cutoff is already 2^(m+r+1). -/
theorem tail_window {N h v C r A D shift m X first : ℕ} (b : Bounds N h v C r A D shift)
    (parents : Finset ℕ) (after : first ≤ 2^(m+r+1))
    (branch : ∀ t, first≤ t → Live (N+(2^h*v)*t) → 0<A+D*t → A+D*t≤ X → A+D*t ∈ parents)
    (cap : 2^(m+shift)≤ X) : tot dyadicBarrier m ≤ 4*parents.card := by
  classical
  have count : tot dyadicBarrier m ≤ 4*(window N h v r m).card :=
    class_window_lower N h v C r m b.odd b.noncontracting b.overhead b.reserve
  apply count.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => A+D*((n-N)/(2^h*v)))
  · intro n mem
    let t := (n-N)/(2^h*v)
    obtain ⟨eq,lo,hi,alive⟩ := coordinates b.odd mem
    have pos : 0<t := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<(2:ℕ))) lo
    exact branch t (after.trans lo) (eq ▸ alive)
      (Nat.lt_of_lt_of_le (Nat.mul_pos b.parentStride pos) (Nat.le_add_left ..))
      ((parent_bound b.parentCap hi).trans cap)
  · intro x hx y hy same
    have coordinate : (x-N)/(2^h*v)=(y-N)/(2^h*v) :=
      Nat.eq_of_mul_eq_mul_left b.parentStride (Nat.add_left_cancel same)
    exact (coordinates b.odd hx).1.trans
      ((congrArg (fun t => N+(2^h*v)*t) coordinate).trans (coordinates b.odd hy).1.symm)

/-- A delayed start changes only the cutoff. The multiplier still uses the
    original shift even when the first paid cofactor requires extra ballot levels. -/
theorem sparse_share_after {N h v C r A D shift X first lag : ℕ}
    (b : Bounds N h v C r A D shift) (parents : Finset ℕ) (after : first≤2^(lag+r+1))
    (branch : ∀ t, first≤ t → Live (N+(2^h*v)*t) → 0<A+D*t → A+D*t≤ X → A+D*t ∈ parents)
    (large : 2^(lag+shift)≤ X) (paper : 51208120046≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(shift+5)*parents.card := by
  have pos : 0<X := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<(2:ℕ))) large
  have logs : lag+shift≤ X.log2 := (Nat.le_log2 pos.ne').mpr large
  let m := X.log2-shift
  have eq : m+shift=X.log2 := by dsimp only [m]; omega
  have late : first≤2^(m+r+1) := after.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp [m]; omega))
  have lower := tail_window b parents late branch (eq ▸ Nat.log2_self_le pos.ne')
  have growth := tot_add_le dyadicBarrier m (shift+5)
  rw [show m+(shift+5)=X.log2+5 by omega] at growth
  have upper : (SymmetricShare.sparseUpTo X).card ≤ (18822*6)*tot dyadicBarrier (X.log2+5) := by
    simpa only [Nat.mul_assoc] using SymmetricShare.sparse_le_tot X paper
  calc
    _ ≤ (18822*6)*(2^(shift+5)*(4*parents.card)) :=
      upper.trans (Nat.mul_le_mul_left _ (growth.trans (Nat.mul_le_mul_left _ lower)))
    _ = _ := by ring

/-- The numerator records the exact cofactor, genuine live paper occurrence, and
    ordinary payment at the square of the same physical parent. -/
def PaidVia (N q A D first B : ℕ) : Prop := ∃ t, first≤ t ∧ B=A+D*t ∧
  Live (N+q*t) ∧ MarkedBandSources.LiveAt paperRequests (N+q*t) B ∧ SourceWalletOrbit.Accept (N+q*t) B (B^2)

noncomputable def paidUpTo (N q A D first X : ℕ) : Finset ℕ := by
  classical
  exact (SymmetricShare.sparseUpTo X).filter (PaidVia N q A D first)

/-- Population transfer for any affine physical lift with two-arm square receipts
    on its live paper tail. No restriction on the odd part of its source stride. -/
theorem paid_lift_share {N h v C r A D shift X first lag : ℕ}
    (b : Bounds N h v C r A D shift) (after : first≤2^(lag+r+1))
    (lift : ∀ t, first≤ t → Live (N+(2^h*v)*t) →
      MarkedBandSources.LiveAt paperRequests (N+(2^h*v)*t) (A+D*t) ∧
        SourceWalletOrbit.Accept (N+(2^h*v)*t) (A+D*t) ((A+D*t)^2))
    (large : 2^(lag+shift)≤ X) (paper : 51208120046≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(shift+5)*(paidUpTo N (2^h*v) A D first X).card := by
  classical
  apply sparse_share_after b _ after _ large paper
  intro t late live pos cap
  obtain ⟨occ,paid⟩ := lift t late live
  have orig : S (A+D*t) := (MarkedBandSources.sparse_iff_live_source _).mpr ⟨_,occ⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,cap⟩,orig⟩,t,late,rfl,live,occ,paid⟩

/-- The two ordinary trajectories meet with both clocks at most J. -/
def Within (J x y : ℕ) : Prop := ∃ i≤ J, ∃ j≤ J, shortcutStep^[i] x=shortcutStep^[j] y

/-- Each physical arm has its own positive representative strictly below the source. -/
def ShortPrices (J n C : ℕ) : Prop := ∃ x y, 0<x ∧ x<n ∧ 0<y ∧ y<n ∧
  Within J C x ∧ Within J (TriplingOrbitComponentResidual.upper C) y

private theorem iter_growth (j x : ℕ) : shortcutStep^[j] x≤2^j*x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    have step (z : ℕ) : shortcutStep z≤2*z := by rw [shortcutStep]; split <;> omega
    calc
      _ ≤ 2*(shortcutStep^[j] x) := step _
      _ ≤ 2*(2^j*x) := Nat.mul_le_mul_left 2 ih
      _ = _ := by ring

open TriplingOrbitComponentResidual

/-- Ordinary paths bounded through their two meeting clocks are genuinely connected
    in the finite graph at that same height. -/
theorem capped_ordinary {M x y i j : ℕ} (xp : 0<x) (yp : 0<y)
    (l : ∀ a, a ≤ i → shortcutStep^[a] x≤ M) (r : ∀ a, a ≤ j → shortcutStep^[a] y≤ M)
    (join : shortcutStep^[i] x=shortcutStep^[j] y) :
    ∃ p q : Fin M, value p=x ∧ value q=y ∧ (ordinaryGraph M).Reachable p q := by
  have xcap : x≤ M := by simpa using l 0 (Nat.zero_le i)
  have ycap : y≤ M := by simpa using r 0 (Nat.zero_le j)
  let p : Fin M := vertex x xp xcap
  let q : Fin M := vertex y yp ycap
  have px : value p=x := value_vertex xp xcap
  have qy : value q=y := value_vertex yp ycap
  have l' := value_iterate_stopped p i (fun k hk => by rw [px]; exact l k hk)
  have r' := value_iterate_stopped q j (fun k hk => by rw [qy]; exact r k hk)
  rw [px] at l'
  rw [qy] at r'
  have same := value_injective (l'.trans (join.trans r'.symm))
  exact ⟨p,q,px,qy,(reaches_iterate_stopped p i).trans (same.symm ▸ (reaches_iterate_stopped q j).symm)⟩

/-- For bounded clocks and source-to-parent ratio, the physical square contains every
    required prefix once C≥2^J·max(9,R). No residue or pointwise peak test is needed. -/
theorem square_of_short_prices {J R n C : ℕ} (physical : 0<C) (ratio : n≤ R*C)
    (large : 2^J*max 9 R≤ C) (receipts : ShortPrices J n C) : SourceWalletOrbit.Accept n C (C^2) := by
  let K := max 9 R
  have r : R≤ K := Nat.le_max_right ..
  have nine : 9≤ K := Nat.le_max_left ..
  have one : 1≤ K := by omega
  have room {i z : ℕ} (clock : i≤ J) (initial : z≤ K*C) : shortcutStep^[i] z≤ C^2 := calc
    _ ≤ 2^i*z := iter_growth i z
    _ ≤ 2^J*(K*C) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) clock) initial
    _ = (2^J*K)*C := (Nat.mul_assoc ..).symm
    _ ≤ C^2 := by rw [pow_two]; exact Nat.mul_le_mul_right C large
  have low : C≤ K*C := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right C one
  have hi : upper C≤ K*C := (Nat.sub_le (9*C) 1).trans (Nat.mul_le_mul_right C nine)
  have src := ratio.trans (Nat.mul_le_mul_right C r)
  obtain ⟨x,y,xp,xsmall,yp,ysmall,⟨i,ic,j,jc,l⟩,⟨a,ac,b,bc,h⟩⟩ := receipts
  obtain ⟨p,z,px,zx,left⟩ := capped_ordinary physical xp
    (fun _ hx => room (hx.trans ic) low) (fun _ hx => room (hx.trans jc) (xsmall.le.trans src)) l
  obtain ⟨q,w,qx,wx,right⟩ := capped_ordinary (by unfold upper; omega) yp
    (fun _ hx => room (hx.trans ac) hi) (fun _ hx => room (hx.trans bc) (ysmall.le.trans src)) h
  exact ⟨p,q,px,qx,Or.inr ⟨⟨z,zx ▸ xsmall,left⟩,w,wx ▸ ysmall,right⟩⟩

/-- A bounded-clock pair of ordinary price certificates on an affine paper lift pays
    a positive original-relative population even when the two strides have odd factors. -/
theorem short_lift_share {N h v C r A D shift X first lag J R : ℕ}
    (b : Bounds N h v C r A D shift) (after : first≤2^(lag+r+1))
    (baseRatio : N≤ R*A) (strideRatio : 2^h*v≤ R*D) (height : 2^J*max 9 R≤ A+D*first)
    (lift : ∀ t, first≤ t → Live (N+(2^h*v)*t) →
      MarkedBandSources.LiveAt paperRequests (N+(2^h*v)*t) (A+D*t) ∧ ShortPrices J (N+(2^h*v)*t) (A+D*t))
    (large : 2^(lag+shift)≤ X) (paper : 51208120046≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(shift+5)*(paidUpTo N (2^h*v) A D first X).card := by
  apply paid_lift_share b after _ large paper
  intro t later live
  obtain ⟨occ,short⟩ := lift t later live
  have high : 2^J*max 9 R≤ A+D*t := height.trans (Nat.add_le_add_left (Nat.mul_le_mul_left D later) A)
  have pos : 0<A+D*t := Nat.lt_of_lt_of_le (Nat.mul_pos (by positivity) (by have := Nat.le_max_left 9 R; omega)) high
  have ratio : N+(2^h*v)*t≤ R*(A+D*t) := calc
    _ ≤ R*A+(R*D)*t := Nat.add_le_add baseRatio (Nat.mul_le_mul_right t strideRatio)
    _ = _ := by ring
  exact ⟨occ,square_of_short_prices pos ratio high short⟩

#print axioms square_of_short_prices
#print axioms short_lift_share

#print axioms tail_window
#print axioms sparse_share_after
#print axioms paid_lift_share
end CollatzConjecture.AffineSourceWalletShare

/-! The square-height source receipt at the physical gate 72154 lifts to a whole original
    row-zero progression, with cofinally many genuinely live paper sources. -/
namespace CollatzConjecture.HardSquareReceiptFamily
open Function TriplingOrbitComponentResidual TriplingMersenneSupport TriplingOneFamilySparseRequests
open FullHorizonOccupancy
open OneFamilyComponentMinimum (HasSmaller)
open TiedPaperSourceResidue (rowZero row_zero_paper)

abbrev parentAt (s : ℕ) := 72154+34992*s
abbrev origin (s : ℕ) := 288615+139968*s
abbrev small (s : ℕ) := 270271+131072*s
abbrev common (s : ℕ) := 730559+354294*s
abbrev cofactor (s : ℕ) := 500+243*s

theorem paper_coordinates (s : ℕ) :
    source rowZero (cofactor s)=origin s ∧ parent rowZero (cofactor s)=parentAt s ∧ origin s=4*parentAt s-1 := by
  change 615+576*(500+243*s)=288615+139968*s ∧ 154+144*(500+243*s)=72154+34992*s ∧
    288615+139968*s=4*(72154+34992*s)-1
  omega

private theorem upper_eq (s : ℕ) : upper (parentAt s)=649385+314928*s := by unfold upper parentAt; omega

/-- The affine paths meet before any later excursion of the ordinary orbit. -/
theorem clocks (s : ℕ) : shortcutStep^[3] (upper (parentAt s))=common s ∧
    shortcutStep^[16] (small s)=common s ∧ shortcutStep^[5] (origin s)=common s := by
  rw [upper_eq]
  unfold small origin common
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^3 ∣ 314928),
      ForwardSourceReduction.iterate_on_ray (by decide : 2^16 ∣ 131072),
      ForwardSourceReduction.iterate_on_ray (by decide : 2^5 ∣ 139968)]
  exact ⟨rfl,rfl,rfl⟩

theorem smaller_source (s : ℕ) : HasSmaller (origin s) := by
  have h := clocks s
  exact ⟨small s,by unfold small; omega,by unfold small origin; omega,5,16,h.2.2.trans h.2.1.symm⟩

theorem at_source (s : ℕ) : AdaptiveMixedSourceRule.AtSource rowZero (cofactor s) := by
  obtain ⟨src,par,_⟩ := paper_coordinates s
  unfold AdaptiveMixedSourceRule.AtSource
  rw [src,par]
  have h := clocks s
  exact ⟨parentAt s,small s,by unfold parentAt; omega,by unfold parentAt origin; omega,
    by unfold small; omega,by unfold small origin; omega,⟨0,0,rfl⟩,3,16,h.1.trans h.2.1.symm⟩

/-- The largest value on the exhibited two-prefix receipt is attained at clock nine on y. -/
theorem peak_at_nine (s : ℕ) : shortcutStep^[9] (small s)=48*parentAt s-4 := by
  unfold small
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^9 ∣ 131072)]
  change 3463388+1679616*s=48*(72154+34992*s)-4
  omega

private theorem affine_cap {A D k : ℕ} (div : 2^k ∣ D)
    (rows : ∀ j : Fin (k+1), shortcutStep^[j.val] A+4≤48*72154 ∧
       shortcutSlope j.val A*(D/2^j.val)≤48*34992)
    (s i : ℕ) (bound : i≤ k) : shortcutStep^[i] (A+D*s)≤48*parentAt s-4 := by
  obtain ⟨base,stride⟩ := rows ⟨i,by omega⟩
  change shortcutStep^[i] A+4≤48*72154 at base
  change shortcutSlope i A*(D/2^i)≤48*34992 at stride
  rw [ForwardSourceReduction.iterate_on_ray ((Nat.pow_dvd_pow 2 bound).trans div)]
  have coeff := Nat.mul_le_mul_right s stride
  change shortcutStep^[i] A+(shortcutSlope i A*(D/2^i))*s≤48*(72154+34992*s)-4
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- This is the optimal height for these specified two ordinary prefixes. -/
theorem receipt_fits_iff (s H : ℕ) :
    ((∀ i ≤ 3, shortcutStep^[i] (upper (parentAt s))≤ H) ∧
     (∀ i ≤ 16, shortcutStep^[i] (small s)≤ H)) ↔ 48*parentAt s-4≤ H := by
  constructor
  · intro fits
    simpa only [peak_at_nine] using fits.2 9 (by decide)
  · intro cap
    have loRows : ∀ i : Fin 4, shortcutStep^[i.val] 649385+4≤48*72154 ∧
        shortcutSlope i.val 649385*(314928/2^i.val)≤48*34992 := by decide +kernel
    have smRows : ∀ i : Fin 17, shortcutStep^[i.val] 270271+4≤48*72154 ∧
        shortcutSlope i.val 270271*(131072/2^i.val)≤48*34992 := by decide +kernel
    constructor
    · intro i bound
      rw [upper_eq]
      exact (affine_cap (by decide : 2^3∣314928) loRows s i bound).trans cap
    · intro i bound
      exact (affine_cap (by decide : 2^16∣131072) smRows s i bound).trans cap

/-- The same ordinary comparison is accepted at every height containing those exact prefixes. -/
theorem accepts_at_cap (s H : ℕ) (cap : 48*parentAt s-4≤ H) : SourceWalletOrbit.Accept (origin s) (parentAt s) H := by
  have physical : 0<parentAt s := by unfold parentAt; omega
  have lowerCap : parentAt s≤ H := by omega
  obtain ⟨uc,sc⟩ := (receipt_fits_iff s H).mpr cap
  have pu : 0<upper (parentAt s) := by unfold upper; omega
  have upperCap : upper (parentAt s)≤ H := uc 0 (by decide)
  have ps : 0<small s := by unfold small; omega
  have smallCap : small s≤ H := sc 0 (by decide)
  let a : Fin H := vertex (parentAt s) physical lowerCap
  let b : Fin H := vertex (upper (parentAt s)) pu upperCap
  let y : Fin H := vertex (small s) ps smallCap
  have av : value a=parentAt s := value_vertex physical lowerCap
  have bv : value b=upper (parentAt s) := value_vertex pu upperCap
  have yv : value y=small s := value_vertex ps smallCap
  have h := clocks s
  have hb : value (stopped^[3] b)=common s := by
    rw [value_iterate_stopped b 3 (fun i lt => by rw [bv]; exact uc i lt),bv]
    exact h.1
  have hy : value (stopped^[16] y)=common s := by
    rw [value_iterate_stopped y 16 (fun i lt => by rw [yv]; exact sc i lt),yv]
    exact h.2.1
  have same := value_injective (hb.trans hy.symm)
  refine ⟨a,b,av,bv,Or.inr ⟨⟨a,?_,SimpleGraph.Reachable.refl _⟩,y,?_,?_⟩⟩
  · rw [av]; unfold parentAt origin; omega
  · rw [yv]; unfold small origin; omega
  · exact (reaches_iterate_stopped b 3).trans (same.symm ▸ (reaches_iterate_stopped y 16).symm)

theorem square_accepts (s : ℕ) : SourceWalletOrbit.Accept (origin s) (parentAt s) (parentAt s^2) := by
  apply accepts_at_cap
  have limit : 48≤ parentAt s := by unfold parentAt; omega
  exact (Nat.sub_le _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul_right (parentAt s) limit)

theorem at_cap_callback (s : ℕ) {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : ∀ y, 0<y → y<origin s → (P y ↔ P 1)) : Q P (parentAt s) :=
  SourceWalletOrbit.compare_below_source hp below (accepts_at_cap s (48*parentAt s-4) le_rfl)

private theorem size_eq {n : ℕ} (pos : 0<n) : n.size=n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))

/-- The family contains arbitrarily large genuine paper survivors, with original sparse
    parents and the bounded ordinary source comparison at the very same parents. -/
theorem cofinal_live (K : ℕ) : ∃ s, K<parentAt s ∧
    MarkedBandSources.LiveAt paperRequests (origin s) (parentAt s) ∧ S (parentAt s) ∧
    SourceWalletOrbit.Accept (origin s) (parentAt s) (parentAt s^2) := by
  have pre : ∀ i ≤ (139968:ℕ).factorization 2, 2^i≤ shortcutSlope i 288615 := by
    rw [show (139968:ℕ).factorization 2=6 by decide +kernel]
    have facts : ∀ j : Fin 7, 2^j.val≤ shortcutSlope j.val 288615 := by decide +kernel
    exact fun i hi => facts ⟨i,by omega⟩
  obtain ⟨n,far,congruence,alive⟩ := (progression_iff 288615 139968 (by decide)).mpr pre (288615+139968*K)
  let s := (n-288615)/139968
  have d : 139968 ∣ n-288615 := (Nat.modEq_iff_dvd' (by omega : 288615≤ n)).mp congruence.symm
  have eq : n=origin s := by
    have prod := Nat.mul_div_cancel' d
    unfold origin s
    omega
  rw [eq] at far alive
  have drop : drops (origin s) (origin s).size (origin s)=false := by
    rw [size_eq alive.1]
    exact (live_iff_drops alive.1).mp alive
  obtain ⟨src,par,_⟩ := paper_coordinates s
  have occ : MarkedBandSources.LiveAt paperRequests (origin s) (parentAt s) := ⟨rowZero,row_zero_paper,cofactor s,src,par,drop⟩
  refine ⟨s,?_,occ,(MarkedBandSources.sparse_iff_live_source _).mpr ⟨_,occ⟩,square_accepts s⟩
  unfold origin at far
  unfold parentAt
  omega

#print axioms clocks
#print axioms at_source
#print axioms receipt_fits_iff
#print axioms at_cap_callback
#print axioms square_accepts
#print axioms cofinal_live
end CollatzConjecture.HardSquareReceiptFamily

/-! An original-relative population for the live row-zero square-wallet receipts on the
    72154 family. The denominator is every original sparse parent at the same cutoff. -/
namespace CollatzConjecture.HardSquareReceiptShare

open Function Finset FullHorizonOccupancy
open TriplingMersenneSupport (S paperRequests)
open HardSquareReceiptFamily (origin parentAt cofactor paper_coordinates square_accepts)
open AffineSourceWalletShare (PaidVia)

/-- Use one earlier source and parent as the numerical anchor; the counted tail starts at one. -/
theorem bounds : AffinePhysicalShare.Bounds 148647 6 2187 13 22 37162 34992 40 := by
  refine ⟨⟨1093,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have finite : ∀ i : Fin 7, 2^i.val≤ shortcutSlope i.val 148647 := by decide +kernel
  exact fun i hi => finite ⟨i,by omega⟩

noncomputable abbrev membersUpTo (X : ℕ) := AffineSourceWalletShare.paidUpTo 148647 139968 37162 34992 1 X

private theorem occurrence {s : ℕ} (live : Live (origin s)) : MarkedBandSources.LiveAt paperRequests (origin s) (parentAt s) := by
  obtain ⟨src,par,_⟩ := paper_coordinates s
  have size : (origin s).size=(origin s).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))
  refine ⟨TiedPaperSourceResidue.rowZero,TiedPaperSourceResidue.row_zero_paper,cofactor s,src,par,?_⟩
  rw [size]
  exact (live_iff_drops live.1).mp live

/-- Exact contents of the numerator, including the first original cofactor s=0. -/
theorem mem_membersUpTo {B X : ℕ} : B∈membersUpTo X ↔ 0<B ∧ B≤ X ∧
    ∃ s, B=parentAt s ∧ Live (origin s) := by
  classical
  constructor
  · intro h
    obtain ⟨orig,t,late,par,live,_⟩ := mem_filter.mp h
    obtain ⟨band,_⟩ := mem_filter.mp orig
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    have src : 148647+139968*(s+1)=origin s := by unfold origin; ring
    exact ⟨(mem_Icc.mp band).1,(mem_Icc.mp band).2,s,by unfold parentAt; omega,src ▸ live⟩
  · rintro ⟨pos,cap,s,rfl,live⟩
    have occ := occurrence live
    have sparse : S (parentAt s) := (MarkedBandSources.sparse_iff_live_source _).mpr ⟨_,occ⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,cap⟩,sparse⟩,s+1,by omega,?_,?_,?_,?_⟩
    · unfold parentAt; omega
    all_goals rw [show 148647+139968*(s+1)=origin s by unfold origin; omega]
    · exact live
    · exact occ
    · exact square_accepts s

/-- Every X≥2^40 has at least a 1/(18822·24·2^45) share of its original sparse parents
    in the live 72154 family, carrying the bounded ordinary source-induction payment. -/
theorem positive_share (X : ℕ) (large : 2^40≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^45*(membersUpTo X).card := by
  apply AffineSourceWalletShare.paid_lift_share (lag:=0) bounds (by decide) _ large
    ((by decide : 51208120046≤2^40).trans large)
  intro t late live
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  have src : 148647+(2^6*2187)*(s+1)=origin s := by unfold origin; ring
  have par : 37162+34992*(s+1)=parentAt s := by unfold parentAt; ring
  rw [src] at live
  rw [src,par]
  exact ⟨occurrence live,square_accepts s⟩

/-- This class is outside the deep ternary hypothesis used for the original-wallet classifier. -/
theorem not_deep_ternary (s : ℕ) : ¬3^29 ∣ parentAt s-1 := by
  intro deep
  have shallow : 27 ∣ parentAt s-1 := dvd_trans (pow_dvd_pow (3:ℕ) (by decide : 3≤29)) deep
  unfold parentAt at shallow
  omega

open TriplingOrbitComponentResidual

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The old square also accepts a genuine member of the counted numerator. Its two
    ordinary arms meet at 323 after 33 and 52 shortcuts. -/
theorem old_square_overlap : 1716778∈membersUpTo 1716778 ∧ Join 1716778 (1716778^2) := by
  constructor
  · apply mem_membersUpTo.mpr
    refine ⟨by decide,le_rfl,47,rfl,?_⟩
    exact (live_iff_drops (by decide)).mpr (by decide +kernel)
  · have lo : ∀ i : Fin 34, shortcutStep^[i.val] 1716778≤1716778^2 := by decide +kernel
    have hi : ∀ i : Fin 53, shortcutStep^[i.val] (upper 1716778)≤1716778^2 := by decide +kernel
    have first : shortcutStep^[33] 1716778=323 := by decide +kernel
    have second : shortcutStep^[52] (upper 1716778)=323 := by decide +kernel
    obtain ⟨a,b,aC,bU,reach⟩ := AffineSourceWalletShare.capped_ordinary
      (by decide : 0<1716778) (by decide : 0<upper 1716778)
      (fun i h => lo ⟨i,by omega⟩) (fun i h => hi ⟨i,by omega⟩) (first.trans second.symm)
    exact ⟨a,b,aC,bU,bounded_of_ordinary reach⟩

#print axioms old_square_overlap
#print axioms bounds
#print axioms mem_membersUpTo
#print axioms positive_share
#print axioms not_deep_ternary
end CollatzConjecture.HardSquareReceiptShare
