import Collatz.Community.Ledger.OriginalSharedTowerDonorSurvival

/-! # A repeatable three-step nonfalling predecessor

The relation is linear after adding five to both ends. It yields arbitrarily
many consecutive inverse blocks when the source has the corresponding trits.
-/
namespace CollatzConjecture.OriginalSharedTowerThreeStepPredecessors

open Function FullHorizonOccupancy
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem one (k : ℕ) :
    T^[3] (3+8*k)=4+9*k ∧ ∀ i≤3, 3+8*k≤T^[i] (3+8*k) := by
  constructor
  · change T^[3] (3+2^3*k)=_
    rw [shortcutIterate_add_pow, show T^[3] 3=4 by decide +kernel,
      show shortcutSlope 3 3=9 by decide +kernel]
  · have phase : 3+8*k ≡ 3 [MOD 2^3] := by change (3+8*k)%8=3;omega
    have rates : ∀ i : Fin 4, 2^i.val ≤ shortcutSlope i.val 3 := by decide +kernel
    intro i hi
    exact prefix_no_drop (phase.of_dvd (pow_dvd_pow 2 hi)) (rates ⟨i,by omega⟩)

structure Run (r Y Z : ℕ) : Prop where
  pos : 0<Z
  contact : T^[3*r] Z=Y
  head : ∀ i≤3*r, Z≤T^[i] Z
  balance : 9^r*(Z+5)=8^r*(Y+5)

/-- The complete ordinary inverse chain at the signed point minus five. -/
theorem run (r Y : ℕ) (pos : 0<Y) (room : 9^r∣Y+5) :
    ∃ Z, Run r Y Z := by
  induction r generalizing Y with
  | zero =>
    refine ⟨Y,pos,rfl,?_,by simp⟩
    intro i hi
    have eq : i=0 := by omega
    rw [eq]
    rfl
  | succ r ih =>
    obtain ⟨v,hv⟩:=room
    have positive : 0<v := by
      by_contra! neg
      rw [show v=0 by omega,Nat.mul_zero] at hv
      omega
    let q:=9^r*v
    have qp : 0<q := by dsimp only [q];positivity
    let z:=3+8*(q-1)
    have yp : Y=4+9*(q-1) := by
      have value : Y+5=9*q := by rw [hv,pow_succ];dsimp only [q];ring
      omega
    have zh : z+5=8*q := by dsimp only [z];omega
    have zroom : 9^r∣z+5 := ⟨8*v,by rw [zh];dsimp only [q];ring⟩
    obtain ⟨Z,s⟩:=ih z (by dsimp only [z];omega) zroom
    obtain ⟨h,keep⟩:=one (q-1)
    have bridge : T^[3] z=Y := by rw [yp];exact h
    have zle := s.head (3*r) le_rfl
    rw [s.contact] at zle
    have measure : 9*(z+5)=8*(Y+5) := by rw [zh,yp];omega
    refine ⟨Z,s.pos,?_,?_,?_⟩
    · rw [show 3*(r+1)=3+3*r by omega,iterate_add_apply,s.contact,bridge]
    · intro i hi
      by_cases lo : i≤3*r
      · exact s.head i lo
      · have decomp : i=(i-3*r)+3*r := by omega
        have rem : i-3*r≤3 := by omega
        conv_rhs => rw [decomp,iterate_add_apply,s.contact]
        exact zle.trans (keep _ rem)
    · calc
        _ = 9*(9^r*(Z+5)) := by rw [pow_succ];ring
        _ = 8^r*(9*(z+5)) := by rw [s.balance];ring
        _ = 8^(r+1)*(Y+5) := by rw [measure,pow_succ];ring

theorem Run.smaller {r Y Z : ℕ} (s : Run r Y Z) (nonempty : 0<r) : Z<Y := by
  have rates : 8^r<9^r := Nat.pow_lt_pow_left (by decide) nonempty.ne'
  have strict := Nat.mul_lt_mul_of_pos_right rates (show 0<Z+5 by omega)
  rw [s.balance] at strict
  have := Nat.lt_of_mul_lt_mul_left strict
  omega

theorem Run.inherit {r Y Z : ℕ} (s : Run r Y Z) (nonempty : 0<r)
    (old : TriplingOneFamilySparseRequests.drops Y Y.size Y=false) :
    TriplingOneFamilySparseRequests.drops Z Z.size Z=false := by
  have small:=s.smaller nonempty
  have size:=Nat.size_le_size small.le
  exact OriginalRowZeroInheritedCallback.inherited (j:=3*r) (t:=0) small old s.contact s.head (by omega)

private theorem price {B u Y Z : ℕ} (mass : 8192*B+25=3^50*u)
    (donor : Y+1=562949953421312*u) (balance : 81*(Z+5)=64*(Y+5)) : 196609*Z≤B := by
  norm_num1 at mass
  linarith only [mass,donor,balance,Nat.zero_le u]

/-- Two successive inverse blocks are already paid. Their six ordinary
steps lead into the previously certified donor route. -/
theorem paid_two {B u : ℕ} (binary : B%128=106) (mass : 8192*B+25=3^50*u) (trits : u%81=34) :
    ∃ Z, Run 2 (OriginalFourthSharedTowerReduction.upperStart 50 u) Z ∧
      196609*Z≤B ∧ T^[72] Z=T^[4] (9*B-1) := by
  let Y:=OriginalFourthSharedTowerReduction.upperStart 50 u
  have cup : 0<u := Nat.pos_of_ne_zero (by
    rintro rfl
    exact (by decide : ¬((0:ℕ)%81=34)) trits)
  have mul : 0<562949953421312*u := Nat.mul_pos (by decide) cup
  have yline : Y+1=562949953421312*u := Nat.sub_add_cancel mul
  have yp : 0<Y := by
    change 0<562949953421312*u-1
    have bound : 562949953421312≤562949953421312*u := by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left 562949953421312 (show 1≤u from cup))
    exact Nat.sub_pos_of_lt ((by decide : 1<562949953421312).trans_le bound)
  have room : 9^2∣Y+5 := by
    apply Nat.modEq_zero_iff_dvd.mp
    change (Y+5)%81=0
    rw [show Y+5=(Y+1)+4 by rfl,yline,Nat.add_mod,Nat.mul_mod,trits]
  obtain ⟨Z,s⟩:=run 2 Y yp room
  have bridge:=OriginalFourthSharedTowerReduction.paired binary (by decide : 8≤50) mass
  refine ⟨Z,s,price mass yline s.balance,?_⟩
  rw [show 72=66+(3*2) by decide,iterate_add_apply,s.contact]
  exact bridge.upper_hit

#print axioms run
#print axioms Run.inherit
#print axioms paid_two
end CollatzConjecture.OriginalSharedTowerThreeStepPredecessors
