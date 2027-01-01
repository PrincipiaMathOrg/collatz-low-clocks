import Collatz.Community.Ledger.OriginalDisjointCycleChart
import Collatz.Community.Ledger.OriginalTwoDonorInterval

/-! # Paying both original arms on the distinct-cycle descent

The terminal label and its row-zero source reach different ordinary
components of the outer comparison. Their two original tariffs are
crossed at exact, different depths on the 290-step return.
-/
namespace CollatzConjecture.OriginalDisjointCyclePrice

open Function
open OriginalDisjointCycleChart (period odds intercept den mass)
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalTwoDonorInterval (Affordable)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 14000

private abbrev A : ℕ := 2^period
private abbrev G : ℕ := 3^odds
def Balance (k P Z : ℕ) : Prop := G^k*mass Z=A^k*mass P

private theorem ratio_from {r k t : ℕ} (atCut : t*A^r ≤ G^r) (depth : r ≤ k) :
    t*A^k ≤ G^k := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le depth
  simpa only [pow_add,Nat.mul_assoc] using Nat.mul_le_mul atCut
    (Nat.pow_le_pow_left (by decide +kernel : A ≤ G) s)

private theorem ratio_until {r k t : ℕ} (atCut : G^r ≤ t*A^r) (depth : k ≤ r) :
    G^k ≤ t*A^k := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le depth
  apply Nat.le_of_mul_le_mul_right (c:=A^s) _ (by positivity)
  calc
    G^k*A^s ≤ G^k*G^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel) _)
    _ = G^(k+s) := (pow_add ..).symm
    _ ≤ t*A^(k+s) := atCut
    _ = _ := by rw [pow_add,Nat.mul_assoc]

private theorem lower {k P Z t : ℕ} (balance : Balance k P Z) (tp : 0<t)
    (ratio : t*A^k ≤ G^k) : t*Z ≤ P := by
  have scaled : A^k*(t*mass Z) ≤ A^k*mass P := by
    rw [←show G^k*mass Z=A^k*mass P from balance,Nat.mul_left_comm]
    exact (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (mass Z) ratio)
  have cut:=Nat.le_of_mul_le_mul_left scaled (by positivity : 0 < A^k)
  have shift:=Nat.le_mul_of_pos_left intercept tp
  apply Nat.le_of_mul_le_mul_left (c:=den) _ (by decide +kernel)
  unfold mass at cut
  rw [Nat.mul_add,show t*(den*Z)=den*(t*Z) by ring] at cut
  omega

private theorem higher {k P Z t : ℕ} (balance : Balance k P Z)
    (ratio : G^k ≤ t*A^k) : P ≤ t*(Z+292) := by
  have scaled : A^k*mass P ≤ A^k*(t*mass Z) := calc
    _ = G^k*mass Z := balance.symm
    _ ≤ (t*A^k)*mass Z := Nat.mul_le_mul_right _ ratio
    _ = _ := by ring
  have cut:=Nat.le_of_mul_le_mul_left scaled (by positivity : 0 < A^k)
  have bound : mass Z ≤ den*(Z+292) := by
    unfold mass
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (by decide +kernel : intercept ≤ den*292) _
  apply Nat.le_of_mul_le_mul_left (c:=den) _ (by decide +kernel)
  calc
    den*P ≤ mass P := Nat.le_add_right .. 
    _ ≤ t*mass Z := cut
    _ ≤ t*(den*(Z+292)) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

/-- The two different same-chain donors each pass at a sharp depth. -/
theorem thresholds {k P Z : ℕ} (balance : Balance k P Z) (large : 30000 ≤ Z) :
    (196609*Z ≤ P ↔ 366 ≤ k) ∧ (196609*(4*Z-1) ≤ P ↔ 407 ≤ k) := by
  constructor
  · constructor
    · intro affordable
      by_contra! short
      have bound:=higher balance (ratio_until (by decide +kernel : G^365 ≤ 194612*A^365) (by omega))
      omega
    · exact fun long=>lower balance (by decide) (ratio_from (by decide +kernel : 196609*A^366 ≤ G^366) long)
  · constructor
    · intro affordable
      by_contra! short
      have bound:=higher balance (ratio_until (by decide +kernel : G^406 ≤ 764353*A^406) (by omega))
      omega
    · intro long
      have paid:=lower balance (by decide) (ratio_from (by decide +kernel : 786436*A^407 ≤ G^407) long)
      omega

private theorem reserve {k P Z : ℕ} (balance : Balance k P Z) :
    ∃ u, mass Z=A^k*u ∧ mass P=G^k*u := by
  have cop : Nat.Coprime (A^k) (G^k) := ((by decide +kernel : Nat.Coprime A G).pow k k)
  have div : A^k ∣ G^k*mass Z := ⟨mass P,balance⟩
  obtain ⟨u,eqn⟩:=cop.dvd_of_dvd_mul_left div
  have pos : 0 < A^k := by positivity
  refine ⟨u,eqn,Nat.eq_of_mul_eq_mul_left pos ?_⟩
  rw [←show G^k*mass Z=A^k*mass P from balance,eqn,Nat.mul_left_comm]

/-- At two or more steps the binary factor already forces the large
terminal needed for the sharp tariff comparisons. -/
theorem large_terminal {k P Z : ℕ} (balance : Balance k P Z) (two : 2 ≤ k) : 30000 ≤ Z := by
  obtain ⟨u,eqn,_⟩:=reserve balance
  have nonzero : 0 < mass Z := Nat.add_pos_right _ (by decide +kernel)
  have multiple : A^k ∣ mass Z := ⟨u,eqn⟩
  have needed:=(Nat.pow_le_pow_right (by decide) two).trans (Nat.le_of_dvd nonzero multiple)
  by_contra! small
  have limit : mass Z ≤ mass 30000 := Nat.add_le_add_right (Nat.mul_le_mul_left den small.le) _
  exact (by decide +kernel : ¬A^2 ≤ mass 30000) (needed.trans limit)

/-- The first paying raw donor takes 118032 steps. One modular residue
at depth 407 puts that entire clock inside the actual parent's horizon. -/
theorem first_horizon {P Z : ℕ} (balance : Balance 407 P Z) : period*407+2 ≤ P.log2+1 := by
  let u₀ : ℕ := 5354577028249621993118288197871298155037732483669692924869537729214619134924340545296
  obtain ⟨u,terminal,outer⟩:=reserve balance
  have actual : A^407*u ≡ intercept [MOD den] := by
    rw [←terminal]
    exact Nat.ModEq.modulus_mul_add
  have ref : A^407*u₀ ≡ intercept [MOD den] := by decide +kernel
  have near:=Nat.ModEq.cancel_left_of_coprime ((by decide +kernel : den.Coprime A).pow_right 407)
    (actual.trans ref.symm)
  have rep : u%den=u₀ := Eq.trans near (Nat.mod_eq_of_lt (by decide +kernel))
  have floor : den ≤ 30000*u := (by decide +kernel : den ≤ 30000*u₀).trans
    (Nat.mul_le_mul_left 30000 (rep ▸ Nat.mod_le u den))
  have gain : 90000*A^407 ≤ G^407 := by decide +kernel
  have lowerBound : 3*(den*A^407) ≤ mass P := calc
    _ = (3*A^407)*den := by ring
    _ ≤ (3*A^407)*(30000*u) := Nat.mul_le_mul_left _ floor
    _ = (90000*A^407)*u := by ring
    _ ≤ mass P := (Nat.mul_le_mul_right u gain).trans_eq outer.symm
  have shift : intercept ≤ den*A^407 := (by decide +kernel : intercept ≤ den*A).trans
    (Nat.mul_le_mul_left den (by simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0<A) (by decide : 1 ≤ 407))))
  have wide : 2^(period*407+1) ≤ P := by
    rw [pow_succ,pow_mul,Nat.mul_comm]
    apply Nat.le_of_mul_le_mul_left (c:=den) _ (by decide +kernel)
    unfold mass at lowerBound
    change den*(2*A^407) ≤ den*P
    rw [show den*(2*A^407)=2*(den*A^407) by ring]
    omega
  have time:=(Nat.le_log2 (by have := (by positivity : 0 < (2:ℕ)^(period*407+1)).trans_le wide;omega)).mpr wide
  omega

/-- These donors close the original comparison using only cheaper
inductive labels. The terminal comparison is unnecessary at this depth. -/
theorem donors {k P Z : ℕ} (balance : Balance k P Z) (large : 30000 ≤ Z) (deep : 407 ≤ k)
    (lo : T^[period*k+2] Z=T^[2] P) (hi : T^[period*k] (upper Z)=upper P) :
    Affordable P P ∧ Affordable P (upper P) := by
  obtain ⟨lowPrice,highPrice⟩:=thresholds balance large
  have visit : T^[period*k+2] (4*Z-1)=upper P := by
    rw [iterate_add_apply,show T^[2] (4*Z-1)=upper Z from OriginalRowZeroInheritedCallback.source_upper Z,hi]
  exact ⟨⟨Z,by omega,lowPrice.mpr (by omega),period*k+2,2,lo⟩,
    ⟨4*Z-1,by omega,highPrice.mpr deep,period*k+2,0,visit⟩⟩

theorem step {k P Z : ℕ} (balance : Balance k P Z) (large : 30000 ≤ Z) (deep : 407 ≤ k)
    (lo : T^[period*k+2] Z=T^[2] P) (hi : T^[period*k] (upper Z)=upper P)
    (sparse : S P) {I : ℕ→Prop} (inv : Invariant I) (below : TriplingAgreementBelowWith V I P) :
    (I P ↔ I 1) ∧ (I (upper P) ↔ I 1) ∧ Q I P := by
  obtain ⟨low,high⟩:=donors balance large deep lo hi
  have left:=low.label sparse inv below
  have right:=high.label sparse inv below
  exact ⟨left,right,left.trans right.symm⟩

#print axioms thresholds
#print axioms first_horizon
#print axioms donors
#print axioms step
end CollatzConjecture.OriginalDisjointCyclePrice
