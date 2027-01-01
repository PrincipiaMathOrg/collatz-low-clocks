import Collatz.Ledger.PowerPairedContactList
import Collatz.Community.Ledger.AllProgressionDensity

/-!
# Exact inverse prices for the progression 2^63 p - 5

Reuse Kudeba's realization of a ternary unit by powers of two. Once
the first 63 letters are known, the price of each suffix is exact.
Taking the least exponent removes all larger lifts of this same suffix.
-/
namespace CollatzConjecture.PowerPairedGaps
open PowerCofactorJoins (A B left right)
open PowerPairedContact (Frame Contact)

open PowerLeftRay (iterate)
open PowerTradedPrice (factor)
open Row314CriticalTransfer (Inv)

set_option maxHeartbeats 4500000
set_option maxRecDepth 64000

variable {P : ℕ → Prop} {d b m x y k l n p q : ℕ}

structure Price (d m p : ℕ) : Prop where
  pos : 0<p
  small : 2^40*p ≤ m
  right : ∀ v, 0<v → d=PowerCofactorJoins.right v → p<4608*factor v*v

theorem Price.down (a : Price d m p) (o : 0<q) (l : q≤p) : Price d m q :=
  ⟨o,(Nat.mul_le_mul_left _ l).trans a.small,fun v j e => lt_of_le_of_lt l (a.right v j e)⟩

theorem Price.scale (a : Frame P d b m) (o : 0<p) (l : 2^63*p≤74016*m) :
    Price d m p := by
  refine ⟨o,by omega,?_⟩
  intro v j e
  exact a.scale j e (l.trans (Nat.mul_le_mul_right _ (by
    have := PowerTradedPrice.band v
    omega)))

def Land (x k p : ℕ) := 2^k*x+5=3^42*p

theorem Land.pos (s : Land x k p) : 0<p := by unfold Land at s; omega

theorem Land.hit (s : Land x k p) :
    shortcutStep^[k+63] (B p)=x := by
  have h:=PowerLeftRay.second_clock s.pos
  unfold Land at s
  rw [Function.iterate_add_apply,
    show shortcutStep^[63] (B p)=2^k*x by omega]
  exact Monks.shortcut_two_pow_iterate x k

theorem Land.labels (s : Land x k p) (i : Inv P) : P (B p) ↔ P x := by
  rw [iterate i (k+63) (B p),s.hit]

theorem Land.order (s : Land x k p) (t : Land x l q) (g : k≤l) : p≤q := by
  have a:=Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) g)
  unfold Land at *
  omega

/-- Every positive ternary unit has a least such suffix. This deliberately
    keeps the size of the lift visible. -/
theorem least (o : ¬3 ∣ x) :
    ∃ k p, Land x k p ∧ ∀ l q, Land x l q → k≤l ∧ p≤q := by
  classical
  have ex : ∃ k p, Land x k p := by
    obtain ⟨k,_,h⟩:=Monks.two_power_unit_multiple 42 x (3^42-5) 0 o (by decide)
    refine ⟨k,(2^k*x+5)/3^42,?_⟩
    unfold Nat.ModEq at h
    unfold Land
    omega
  obtain ⟨p,s⟩:=Nat.find_spec ex
  refine ⟨_,p,s,fun l q t => ?_⟩
  have a:=Nat.find_min' ex (m:=l) ⟨q,t⟩
  exact ⟨a,s.order t a⟩

theorem Land.ceiling (s : Land x k p) (a : Price d m p) (z : m≤x) : k≤26 := by
  by_contra! no
  have h : 2^27*x≤2^k*x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 27≤k))
  have c:=a.small
  unfold Land at s
  omega

theorem Land.uniform_ceiling (s : Land x k p) (a : 2^63*p≤74016*m) (z : m≤x) :
    k≤19 := by
  by_contra! no
  have h : 2^20*x≤2^k*x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 20≤k))
  unfold Land at s
  omega

/-- At the first odd omission divisible by three the suffix is fixed mod 6. -/
theorem Land.trit (s : Land x k p) (a : 3*m+1=2*x) (z : m%3=0) : k%6=3 := by
  have h : 2^(6*(k/6))%9=1 := by
    rw [pow_mul]
    generalize k/6=j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]; decide
  have v : 2^k%9=2^(k%6)%9 := by
    calc
      _ = 2^(6*(k/6)+k%6)%9 := by rw [Nat.div_add_mod]
      _ = _ := by rw [pow_add,Nat.mul_mod,h]; simp
  have b₀ : (2^k*x)%9=4 := by unfold Land at s; omega
  rw [Nat.mul_mod,v,show x%9=5 by omega] at b₀
  have h₀ : k%6<6:=Nat.mod_lt _ (by decide)
  generalize k%6=j at b₀ h₀ ⊢
  interval_cases j <;> norm_num at b₀; decide

theorem Land.first (s : Land x k p) (f : Frame P d b m) (a : 3*m+1=2*x)
    (h : k≤19 ∨ (k≤21 ∧ ∀ v, 0<v → d=right v → 1025≤factor v)) :
    Price d m p := by
  have y:=PowerTriplingBand.large f.inv f.first
  rcases h with h|⟨h,c⟩
  · have r : 2^k*x≤2^19*x :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)
    apply Price.scale f s.pos
    unfold Land at s
    omega
  have r : 2^k*x≤2^21*x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)
  have u:=s.pos
  unfold Land at s
  refine ⟨u,by omega,?_⟩
  intro v o e
  have h₀ := Nat.mul_le_mul_right m (show 288*1025≤288*factor v by
    have := c v o e
    omega)
  exact f.scale o e (by omega)

#print axioms Price.down
#print axioms Price.scale
#print axioms Land.pos
#print axioms Land.hit
#print axioms Land.labels
#print axioms Land.order
#print axioms least
#print axioms Land.ceiling
#print axioms Land.uniform_ceiling
#print axioms Land.trit
#print axioms Land.first
end CollatzConjecture.PowerPairedGaps
