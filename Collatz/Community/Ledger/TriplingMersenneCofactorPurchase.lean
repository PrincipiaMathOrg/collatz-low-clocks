import Collatz.Community.Ledger.TriplingProfile214MersennePurchase
import Mathlib.Data.Nat.Factorization.Basic

namespace CollatzConjecture.TriplingProfile214MersennePurchase
open TriplingProfile214CompensatedReceiver

abbrev cofactorX (z : ℕ) := 745472+53747712*z
abbrev binaryOrder (z : ℕ) := (cofactorX z).factorization 2
abbrev oddUnit (z : ℕ) := cofactorX z / 2^(binaryOrder z)

theorem split_cofactor (z : ℕ) :
    13 ≤ binaryOrder z ∧ 0 < oddUnit z ∧ oddUnit z%2=1 ∧
    2^(binaryOrder z)*oddUnit z=cofactorX z := by
  have pos : cofactorX z ≠ 0 := by unfold cofactorX; omega
  have div : 2^13 ∣ cofactorX z := ⟨91+6561*z,by unfold cofactorX; ring⟩
  have no : ¬2 ∣ oddUnit z := Nat.not_dvd_ordCompl Nat.prime_two pos
  exact ⟨(Nat.prime_two.pow_dvd_iff_le_factorization pos).mp div,
    Nat.ordCompl_pos 2 pos,by omega,Nat.ordProj_mul_ordCompl_eq_self _ _⟩

theorem cofactor_tower_bridge {P : ℕ → Prop} (L : OrdinaryLaws P) (n u : ℕ)
    (hu : 0 < u) (phase : 3^n*u%4=3) :
    P (2^n*u-1) ↔ P (2^(n+1)*u-1) := by
  have positive : 0 < 3^n*u := Nat.mul_pos (by positivity) hu
  have middle := crest_companion L (3^n*u-1) (by omega)
  have last : 3*(3^n*u-1)+2=3^(n+1)*u-1 := by
    rw [pow_succ,show 3^n*3*u=3*(3^n*u) by ring]; omega
  rw [last] at middle
  exact (odd_tower L n u hu).trans (middle.trans (odd_tower L (n+1) u hu).symm)

/-- Only the helper comparison is purchased. All remaining equivalences
are ordinary walks for the same shortcut-invariant predicate. -/
theorem cofactor_purchase {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ)
    (phase : 3^(binaryOrder z-4)*oddUnit z%4=3)
    (gate : P (helper z) ↔ P (9*helper z-1)) :
    P (parent z) ↔ P (9*parent z-1) := by
  obtain ⟨height,up,_,shape⟩ := split_cofactor z
  let n := binaryOrder z-4
  have ex : binaryOrder z=n+4 := by dsimp [n]; omega
  have lower : 16*(2^n*oddUnit z)=cofactorX z := by
    conv_rhs => rw [←shape]
    rw [show 2^(binaryOrder z)=2^n*16 by rw [ex,pow_add]; rfl]
    ring
  change 16*(2^n*oddUnit z)=745472+53747712*z at lower
  have l : 2^n*oddUnit z-1=46591+3359232*z := by omega
  have r : 2^(n+1)*oddUnit z-1=93183+6718464*z := by
    rw [pow_succ,show 2^n*2*oddUnit z=2*(2^n*oddUnit z) by ring]; omega
  have b := cofactor_tower_bridge (TriplingProfile214LowFive.ordinary_of_hp hp) n (oddUnit z) up phase
  rw [l,r] at b
  exact (iterate_label hp 5 _ _ (parent_orbit z)).trans <|
    (iterate_label hp 12 _ _ (helper_orbit z)).symm.trans <| gate.trans <|
    (iterate_label hp 21 _ _ (helper_right_orbit z)).trans <|
    (iterate_label hp 5 _ _ (lower_mersenne_orbit z)).symm.trans <| b.trans <|
    (iterate_label hp 5 _ _ (upper_mersenne_orbit z)).trans
    (iterate_label hp 13 _ _ (parent_right_orbit z)).symm

theorem cofactor_from_below {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ)
    (phase : 3^(binaryOrder z-4)*oddUnit z%4=3)
    (below : TriplingAgreementBelowWith V P (parent z))
    (price : V (helper z)<V (parent z)) :
    P (parent z) ↔ P (9*parent z-1) := by
  obtain ⟨pos,profile,_⟩ := helper_physical_and_smaller z
  exact cofactor_purchase hp z phase (below _ pos (by omega) price)

end CollatzConjecture.TriplingProfile214MersennePurchase
