import Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection

/-! # Two variable ordinary blocks give a fully affordable lower arm

For either positive ternary center, an arbitrarily long even tail can be
chosen first. Every sufficiently large odd prefix divisible in length by
three then occurs on genuine terminal parents of the two previous runs.
The upper child follows the signed three-cycle through that prefix. -/
namespace CollatzConjecture.OriginalPositiveCenterTwoBlock

open Function
open OriginalSinglePairReduction (upper Coupled)
open OriginalParentReturnWords (Meet)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallIterationTariff (tariff)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route itinerary odds)
open private true_tower route_append odds_append odds_true from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private even_route from Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open private sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep

def word (n m : ℕ) := List.replicate n true ++ List.replicate m false

theorem word_counts (n m : ℕ) : (word n m).length=n+m ∧ odds (word n m)=n := by
  have no (i : ℕ) : odds (List.replicate i false)=0 := by
    induction i with
    | zero => rfl
    | succ i ih => simpa only [List.replicate_succ,odds] using ih
  exact ⟨by simp [word],by simp only [word,odds_append,odds_true,no,Nat.add_zero]⟩

/-- The literal chronological word comprises n odd moves followed by m
halvings. -/
theorem lower_route {m n v Y : ℕ} (vp : 0<v) (eqn : 3^n*v=2^m*Y+1) :
    Route (word n m) (2^n*v-1) Y := by
  apply (route_append ..).mpr
  exact ⟨2^m*Y,by simpa only [eqn,Nat.add_sub_cancel] using true_tower n v vp,even_route m Y⟩

/-- The primitive root selects the even clock beyond any given bound. -/
theorem even_clock (H b M : ℕ) (hp : 0<H) (unit : ¬3∣b) :
    ∃ m>M, 2^m*b+1 ≡ 0 [MOD 3^H] := by
  have div : 3∣3^H := dvd_pow_self 3 hp.ne'
  have pp : 0<(3:ℕ)^H := by positivity
  obtain ⟨m,large,ph⟩:=Monks.two_power_unit_multiple H b (3^H-1) (M+1) unit (by omega)
  have same:=ph.add_right 1
  rw [Nat.sub_add_cancel pp] at same
  exact ⟨m,by omega,same.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)⟩

/-- At every larger ternary precision n+2, a single residue supplies
the tower cofactor and admission of the smaller child. -/
theorem address_class {m n H b : ℕ} (depth : H≤n) (base : 2^m*b+1 ≡ 0 [MOD 3^H]) :
    ∃ a<3^(n+2), a ≡ b [MOD 3^H] ∧
      ∀ Y, Y ≡ a [MOD 3^(n+2)] → ∃ v>0, 3^n*v=2^m*Y+1 ∧ (2^n*v-1)%9=1 := by
  obtain ⟨v₀,_,pick⟩:=linear_class (p:=9) (a:=2^n) (b:=0) (t:=2) (by decide)
    ((by decide : Nat.Coprime 9 2).pow_right _)
  have vbase : 2^n*v₀ ≡ 2 [MOD 9] := by simpa only [zero_add] using (pick v₀).mpr (Nat.ModEq.refl v₀)
  obtain ⟨a,small,get⟩:=linear_class (p:=3^(n+2)) (a:=2^m) (b:=1) (t:=3^n*v₀)
    (by positivity) ((by decide : Nat.Coprime 3 2).pow _ _)
  have select {Y : ℕ} (phase : Y ≡ a [MOD 3^(n+2)]) :
      2^m*Y+1 ≡ 3^n*v₀ [MOD 3^(n+2)] := by
    simpa only [Nat.add_comm 1] using (get Y).mpr phase
  have vanishes : 3^n*v₀ ≡ 0 [MOD 3^H] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 3 depth).trans (dvd_mul_right _ _))
  have near := ((select (Nat.ModEq.refl a)).of_dvd (pow_dvd_pow 3 (by omega : H≤n+2))).trans vanishes
  refine ⟨a,small,Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow H m)
    (Nat.ModEq.add_right_cancel' 1 (near.trans base.symm)),?_⟩
  intro Y input
  have exact := select input
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp
    ((exact.of_dvd (pow_dvd_pow 3 (by omega : n≤n+2))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (3^n) v₀)))
  rw [hv,pow_add (3:ℕ) n 2,show (3:ℕ)^2=9 by decide] at exact
  have rem := Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^n≠0) exact
  have ad := (rem.mul_left (2^n)).trans vbase
  change (2^n*v)%9=2 at ad
  have pos : 0<v := by by_contra! no;rw [show v=0 by omega,Nat.mul_zero] at hv;omega
  exact ⟨v,pos,hv.symm,by omega⟩

private theorem triple {a : ℕ} (room : 2≤a) : T^[3] (8*a-10)=9*a-10 := by
  rw [show 8*a-10=6+2^3*(a-2) by omega,shortcutIterate_add_pow,
    show T^[3] 6=8 by decide,show shortcutSlope 3 6=9 by decide]
  omega

private theorem triples (k v : ℕ) (vp : 0<v) :
    T^[3*k] (9*(2^(3*k)*v)-10)=9*(3^(2*k)*v)-10 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have big : 0<2^(3*k)*v := by positivity
    rw [show 3*(k+1)=3*k+3 by omega,iterate_add_apply,
      show 9*(2^(3*k+3)*v)=8*(9*(2^(3*k)*v)) by rw [pow_add];ring,
      triple (by omega),show 9*(9*(2^(3*k)*v))=9*(2^(3*k)*(9*v)) by ring,
      ih (9*v) (by omega),show 2*(k+1)=2*k+2 by omega,pow_add]
    congr 1
    ring

/-- The child's upper arm follows the signed cycle −10, −5, −7 through
the same 3k-step prefix, ending at the upper arm of an auxiliary label. -/
theorem upper_route (k v : ℕ) (vp : 0<v) :
    T^[3*k] (upper (2^(3*k)*v-1))=upper (3^(2*k)*v-1) := by
  have raw (x : ℕ) : upper (x-1)=9*x-10 := by unfold upper;omega
  simpa only [raw] using triples k v vp

private theorem triple_prefix {a : ℕ} (room : 2≤a) (i : ℕ) (small : i≤2) :
    T^[i] (8*a-10)≤9*a-10 := by
  have half : T (2*(4*a-5))=4*a-5 := TriplingProfile214ThickOriginalS.even_step _
  have rise : T (2*(2*a-3)+1)=3*(2*a-3)+2 := TriplingProfile214ThickOriginalS.odd_step _
  interval_cases i
  · change 8*a-10≤9*a-10
    omega
  · change T (8*a-10)≤9*a-10
    rw [show 8*a-10=2*(4*a-5) by omega,half]
    omega
  · change T (T (8*a-10))≤9*a-10
    rw [show 8*a-10=2*(4*a-5) by omega,half,show 4*a-5=2*(2*a-3)+1 by omega,rise]
    omega

private theorem triple_peak (k v : ℕ) (vp : 0<v) :
    ∀ i≤3*k, T^[i] (9*(2^(3*k)*v)-10)≤9*(3^(2*k)*v)-10 := by
  induction k generalizing v with
  | zero =>
    intro i lim
    have hi : i=0 := by omega
    simp [hi]
  | succ k ih =>
    let a:=9*(2^(3*k)*v)
    have ap : 2≤a := by
      have : 0<2^(3*k)*v := by positivity
      dsimp only [a];omega
    have start : 9*(2^(3*(k+1))*v)-10=8*a-10 := by
      dsimp only [a];rw [show 3*(k+1)=3*k+3 by omega,pow_add];congr 1;ring
    have last : 9*(3^(2*(k+1))*v)-10=9*(3^(2*k)*(9*v))-10 := by
      rw [show 2*(k+1)=2*k+2 by omega,pow_add];congr 1;ring
    have next : 9*a-10=9*(2^(3*k)*(9*v))-10 := by dsimp only [a];congr 1;ring
    intro i hi
    rw [start,last]
    by_cases early : i≤2
    · have rest:=ih (9*v) (by omega) 0 (by omega)
      change 9*(2^(3*k)*(9*v))-10≤_ at rest
      rw [←next] at rest
      exact (triple_prefix ap i early).trans rest
    · rw [show i=i-3+3 by omega,iterate_add_apply,triple ap,next]
      exact ih (9*v) (by omega) (i-3) (by omega)

private theorem growth (i z : ℕ) : T^[i] z+1≤2^i*(z+1) := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    have step : T z+1≤2*(z+1) := by rw [shortcutStep];split <;> omega
    calc
      _≤2^i*(T z+1) := ih _
      _≤2^i*(2*(z+1)) := Nat.mul_le_mul_left _ step
      _=_ := by rw [pow_succ,Nat.mul_assoc]

structure Return (k m Y C D : ℕ) : Prop where
  cofactor : ∃ v>0, 3^(3*k)*v=2^m*Y+1 ∧ C=2^(3*k)*v-1 ∧ D=3^(2*k)*v-1
  admitted : C%9=1
  lower_price : tariff*C<Y
  auxiliary_price : tariff*D<Y
  auxiliary_phase : D%9=8
  lower : Route (word (3*k) m) C Y
  upper_arm : T^[3*k] (upper C)=upper D

theorem Return.paid {k m Y C D : ℕ} (h : Return k m Y C D) : V C<V Y :=
  (rank_bounds C).2.trans_lt (h.lower_price.trans_le (rank_bounds Y).1)

/-- Through the full clock of the successful lower return, the upper
child stays strictly below even the lower parent endpoint. -/
theorem Return.upper_window {k m Y C D : ℕ} (h : Return k m Y C D) (room : 2*m+2≤k) :
    ∀ i≤3*k+m, T^[i] (upper C)<Y := by
  obtain ⟨v,vp,mass,hC,hD⟩:=h.cofactor
  have raw (x : ℕ) : upper (x-1)=9*x-10 := by unfold upper;omega
  have cmp : upper D<Y := calc
    _≤9*D := Nat.sub_le ..
    _≤tariff*D := Nat.mul_le_mul_right _ (by decide : 9≤tariff)
    _<_ := h.auxiliary_price
  intro i lim
  by_cases early : i≤3*k
  · have peak:=triple_peak k v vp i early
    rw [hC,raw]
    rw [hD,raw] at cmp
    exact peak.trans_lt cmp
  · let t:=i-3*k
    have tm : t ≤ m := by dsimp only [t];omega
    have factor : 1<3^k := Nat.one_lt_pow (by omega : k≠0) (by decide)
    have dp : 0<3^(2*k)*v := by positivity
    have label : 3^k*(D+1)=2^m*Y+1 := calc
      _=3^k*(3^(2*k)*v) := by rw [hD,Nat.sub_add_cancel dp]
      _=3^(3*k)*v := by rw [show 3*k=k+2*k by omega,pow_add];ring
      _=_ := mass
    rw [Nat.mul_add,Nat.mul_one] at label
    have coeff : 9*(2^t*2^m)≤3^k := calc
      _=3^2*2^(t+m) := by rw [pow_add];norm_num
      _≤3^2*3^(t+m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _=3^(2+(t+m)) := (pow_add ..).symm
      _≤3^k := Nat.pow_le_pow_right (by decide) (by omega)
    have bound : 2^t*(9*D)<Y := Nat.lt_of_mul_lt_mul_left (a:=2^m) <| calc
      2^m*(2^t*(9*D))=(9*(2^t*2^m))*D := by ring
      _≤3^k*D := Nat.mul_le_mul_right _ coeff
      _<2^m*Y := by omega
    have pos : 0<D := by have := h.auxiliary_phase;omega
    have plus : upper D+1=9*D := by unfold upper;omega
    have gt:=growth t (upper D)
    rw [plus] at gt
    rw [show i=t+3*k by dsimp only [t];omega,iterate_add_apply,h.upper_arm]
    omega

/-- With the lower-arm meeting proved, the entire coupling is equivalent
to precisely this one remaining, independent ordinary meeting. -/
theorem Return.coupled_iff {k m Y C D : ℕ} (h : Return k m Y C D) :
    Coupled Y C ↔ Meet (upper Y) (upper D) := by
  have low : Meet Y C := ⟨0,_,(itinerary h.lower).1.symm⟩
  have hi : Meet (upper C) (upper D) := ⟨3*k,0,h.upper_arm⟩
  constructor
  · rintro (⟨_,q⟩|⟨a,b⟩)
    · exact trans q hi
    · exact trans b (trans (sym low) (trans a hi))
  · intro q
    exact .inl ⟨low,trans q (sym hi)⟩

/-- The same outstanding upper comparison decides coupling of the paid
child to the original sparse parent before both previous runs. -/
theorem Return.original_coupled_iff {d k₀ w B C₀ Z r k m Y C D : ℕ}
    (chain : ExactChain d k₀ w B C₀ Z) (run : TerminalRun r Z Y) (h : Return k m Y C D) :
    Coupled B C ↔ Meet (upper Y) (upper D) := by
  have initial := (run.original chain).1
  exact ⟨fun link => h.coupled_iff.mp (initial.symm.trans link),
    fun meet => initial.trans (h.coupled_iff.mpr meet)⟩

/-- Each k at least m+21 pays the full numerical tariff for both labels. -/
theorem at_cofactor {k m Y v : ℕ} (long : m+21≤k) (vp : 0<v) (mass : 3^(3*k)*v=2^m*Y+1)
    (ad : (2^(3*k)*v-1)%9=1) : Return k m Y (2^(3*k)*v-1) (3^(2*k)*v-1) := by
  let C:=2^(3*k)*v-1
  let D:=3^(2*k)*v-1
  have dp : 0<3^(2*k)*v := by positivity
  have label : 3^k*(D+1)=2^m*Y+1 := calc
    _=3^k*(3^(2*k)*v) := by dsimp only [D];rw [Nat.sub_add_cancel dp]
    _=3^(3*k)*v := by rw [show 3*k=k+2*k by omega,pow_add];ring
    _=_ := mass
  have rate : tariff*2^m≤3^k := calc
    _≤2^21*2^m := Nat.mul_le_mul_right _ (by decide : tariff≤2^21)
    _=2^(m+21) := by rw [pow_add];ring
    _≤3^(m+21) := Nat.pow_le_pow_left (by decide) _
    _≤3^k := Nat.pow_le_pow_right (by decide) long
  have factor : 1<3^k := Nat.one_lt_pow (by omega : k≠0) (by decide)
  rw [Nat.mul_add,Nat.mul_one] at label
  have auxCost : tariff*D<Y := Nat.lt_of_mul_lt_mul_left (a:=2^m) <| calc
    2^m*(tariff*D)=(tariff*2^m)*D := by ring
    _≤3^k*D := Nat.mul_le_mul_right _ rate
    _<2^m*Y := by omega
  have order : C≤D := by
    apply Nat.sub_le_sub_right
    apply Nat.mul_le_mul_right
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have mult : 9∣3^(2*k)*v := dvd_mul_of_dvd_left (show 3^2∣3^(2*k) from pow_dvd_pow 3 (by omega)) v
  have rem : D%9=8 := by dsimp only [D];omega
  exact ⟨⟨v,vp,mass,rfl,rfl⟩,ad,(Nat.mul_le_mul_left tariff order).trans_lt auxCost,auxCost,rem,
    lower_route vp mass,upper_route k v vp⟩

/-- Every requested ternary depth admits arbitrarily large even clocks.
For every sufficiently large odd-block length 3k after such a choice,
one fixed class realizes the ordinary return at arbitrarily large genuine
terminal parents and children, preserving both prior runs and the delay. -/
theorem cofinal (d k₀ r H b delay M : ℕ) (deep : 244≤d) (sector : b=1 ∨ b=19) :
    ∃ m>M, ∀ k≥m+21, ∃ a<3^(3*k+2), a ≡ b [MOD 3^H] ∧ ∀ L,
      ∃ w>L, Odd w ∧ ∃ B C₀ Z Y C D, L<B ∧ S B ∧ S C₀ ∧
        ExactChain d k₀ w B C₀ Z ∧ Apart B delay ∧ TerminalRun r Z Y ∧
        L<Y ∧ L<C ∧ Y ≡ a [MOD 3^(3*k+2)] ∧ Return k m Y C D := by
  let h:=max H 3
  have minH : 3≤h := le_max_right ..
  have bu : ¬3∣b := by rcases sector with rfl|rfl <;> decide
  obtain ⟨m,large,win⟩:=even_clock h b (max M h) (by omega) bu
  refine ⟨m,(le_max_left ..).trans_lt large,?_⟩
  intro k long
  have covered : h≤3*k := by have := (le_max_right ..).trans_lt large;omega
  obtain ⟨a,small,near,all⟩:=address_class (n:=3*k) covered win
  refine ⟨a,small,near.of_dvd (pow_dvd_pow 3 (le_max_left ..)),?_⟩
  intro L
  have g:=grade_of_class minH (grade_centers sector) near
  let cutoff:=L+3^(3*k)*(L+1)
  have low : L≤cutoff := Nat.le_add_right ..
  obtain ⟨w,big,odd,B,C₀,Z,Y,outer,chain,apart,term,far,phase⟩:=
    OriginalSignedWallExitTerminalClass.cofinal_final d k₀ r (3*k+2) a delay cutoff deep (by omega) g
  obtain ⟨v,vp,mass,ad⟩:=all Y phase
  have Cbig : L<2^(3*k)*v-1 := by
    by_contra! no
    have vsmall:=Nat.le_mul_of_pos_left v (by positivity : 0<(2:ℕ)^(3*k))
    have eq : v≤L+1 := by omega
    have cover:=Nat.mul_le_mul_left (3^(3*k)) eq
    have yl:=Nat.le_mul_of_pos_left Y (by positivity : 0<(2:ℕ)^m)
    dsimp only [cutoff] at far
    omega
  exact ⟨w,low.trans_lt big,odd,B,C₀,Z,Y,_,_,low.trans_lt outer,chain.first.parent_sparse,
    chain.first.child_sparse,chain,apart,term,low.trans_lt far,Cbig,phase,at_cofactor long vp mass ad⟩

#print axioms lower_route
#print axioms Return.coupled_iff
#print axioms Return.original_coupled_iff
#print axioms Return.upper_window
#print axioms at_cofactor
#print axioms cofinal
end CollatzConjecture.OriginalPositiveCenterTwoBlock
