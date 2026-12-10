import Collatz.Community.Ledger.OriginalPositiveCenterUnrestrictedBarrier
import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Community.Ledger.OriginalPositiveCycleSlopes

/-! # Large excursions forced on every ordinary incoming route

Let a be any positive integer. At
sufficiently deep ternary precision about a, an entire interval of inverse
levels of a positive target X lies above M*X. The number M is arbitrary.
The statement applies to all parity words and all positive ancestors.
-/
namespace CollatzConjecture.OriginalPositiveCenterExcursion

open Function
open OriginalSinglePairReduction (upper)
open TriplingPhysicalBitHorizonWords (Route odds odds_le itinerary route_iff)
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
open private upper_phase from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
local notation "T" => shortcutStep

/-- The full j-th inverse level is above M*X at every clock in [J,H].
The lower bound J depends only on M and the positive center. -/
theorem inverse_levels (M a : ℕ) (ap : 0<a) :
    ∃ J, ∀ {X H j z : ℕ}, 2*a≤X → X ≡ a [MOD 3^(H+2)] →
      J≤j → j≤H → 0<z → T^[j] z=X → M*X<z := by
  obtain ⟨J,cut⟩ := OriginalPositiveCycleSlopes.finite_gain a (a*M) (2*M) ap
  refine ⟨J,?_⟩
  intro X H j z wide near late short zp hit
  by_contra! small
  obtain ⟨w,clock,path⟩ := words j z
  rw [hit] at path
  have count : odds w≤H := (odds_le w).trans (clock ▸ short)
  obtain ⟨v,vp,center,_,ratio⟩ :=
    OriginalGradeTwoInverseBarrier.pull ap (by omega) near zp path count
  have scaled : X*v≤X*(a*M) := calc
    X*v ≤ a*z := ratio
    _ ≤ a*(M*X) := Nat.mul_le_mul_left _ small
    _ = X*(a*M) := by ring
  have bound : v≤a*M := Nat.le_of_mul_le_mul_left scaled (by omega)
  obtain ⟨toA,tally⟩ := itinerary center
  have gains := cut v bound j late (clock ▸ toA)
  rw [←clock,shortcutSlope_eq_three_pow,tally] at gains
  have large : (2*M*3^odds w)*X<2^w.length*X :=
    Nat.mul_lt_mul_of_pos_right gains (by omega)
  have pa := (route_iff w v a).mp center
  have px := (route_iff w z X).mp path
  have base : (2^w.length*a)*2 ≤ 2^w.length*X := by
    rw [Nat.mul_assoc,Nat.mul_comm a 2]
    exact Nat.mul_le_mul_left _ wide
  have cost : 2*(3^odds w*z)≤(2*M*3^odds w)*X := calc
    _ ≤ 2*(3^odds w*(M*X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
    _ = _ := by ring
  omega

/-- If the center itself is below the unit price, then every affordable
ancestor needs more odd steps than the available ternary precision. -/
theorem price_cost {K a X H c : ℕ} {w : List Bool} (ap : 0<a) (price : a<K)
    (scope : a≤X) (near : X ≡ a [MOD 3^(H+2)]) (cp : 0<c) (paid : K*c≤X)
    (path : Route w c X) : H<odds w := by
  by_contra! short
  obtain ⟨v,vp,_,_,bound⟩ := OriginalGradeTwoInverseBarrier.pull ap scope near cp path short
  have low := (Nat.le_mul_of_pos_right X vp).trans bound
  exact (Nat.not_lt_of_ge (paid.trans low)) (Nat.mul_lt_mul_of_pos_right price cp)

/-- All positive centers below the price admit the same excursion
conclusion, irrespective of the subsequent orbit of the center. -/
theorem paid (K M a : ℕ) (ap : 0<a) (price : a<K) :
    ∃ J, ∀ {X H t c : ℕ}, 2*a≤X → X ≡ a [MOD 3^(H+2)] → J≤H →
      0<c → K*c≤X → T^[t] c=X →
      H<t ∧ ∀ j, J≤j → j≤H → M*X<T^[t-j] c := by
  obtain ⟨J,levels⟩ := inverse_levels M a ap
  refine ⟨J,?_⟩
  intro X H t c wide near _ cp cheap hit
  obtain ⟨w,clock,path⟩ := words t c
  rw [hit] at path
  have late := ((price_cost ap price (by omega) near cp cheap path).trans_le (odds_le w)).trans_eq clock
  refine ⟨late,?_⟩
  intro j large short
  have back : T^[j] (T^[t-j] c)=X := by rw [←iterate_add_apply,show j+(t-j)=t by omega,hit]
  have positive (i n : ℕ) (np : 0<n) : 0<T^[i] n := by
    induction i generalizing n with
    | zero => exact np
    | succ i ih =>
      rw [iterate_succ_apply]
      apply ih
      rw [shortcutStep]
      split
      · rename_i even
        rw [Nat.even_iff] at even
        omega
      · omega
  exact levels wide near large short (positive _ _ cp) back

/-- An original budget K*c ≤ B controls both literal arms uniformly at
every positive center b<K. The upper arm is priced against the same B. -/
theorem paid_pair (K M b : ℕ) (bp : 0<b) (price : b<K) :
    ∃ J, ∀ {B H c X t : ℕ}, 2*b≤B → B ≡ b [MOD 3^(H+2)] → J≤H →
      0<c → K*c≤B → (X=B ∨ X=upper B) → T^[t] c=X →
      H<t ∧ ∀ j, J≤j → j≤H → M*B<T^[t-j] c := by
  obtain ⟨J,lows⟩ := paid K M b bp price
  obtain ⟨U,highs⟩ := paid (9*K-1) M (upper b) (by unfold upper;omega) (by unfold upper;omega)
  refine ⟨max J U,?_⟩
  intro B H c X t wide near depth cp cash arm hit
  rcases arm with rfl|rfl
  · obtain ⟨late,band⟩ := lows wide near ((le_max_left ..).trans depth) cp cash hit
    exact ⟨late,fun j low high => band j ((le_max_left ..).trans low) high⟩
  · have priceUpper : (9*K-1)*c≤upper B := by
      have discounted : (9*K-1)*c+c=9*(K*c) := calc
        _ = (9*K-1)*c+1*c := by rw [Nat.one_mul]
        _ = (9*K-1+1)*c := (Nat.add_mul ..).symm
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤9*K),Nat.mul_assoc]
      have scaled := Nat.mul_le_mul_left 9 cash
      unfold upper
      omega
    obtain ⟨late,band⟩ := highs (by unfold upper;omega) (upper_phase bp (by omega) near)
      ((le_max_right ..).trans depth) cp priceUpper hit
    have increasing : B≤upper B := by unfold upper;omega
    exact ⟨late,fun j low high => (Nat.mul_le_mul_left M increasing).trans_lt
      (band j ((le_max_right ..).trans low) high)⟩

/-- A prescribed factor works on both literal terminal arms. Every positive
smaller donor must cross that factor at a specified distance from its target,
and at every earlier inverse level through the available ternary precision. -/
theorem both (M b : ℕ) (sector : b=1 ∨ b=19) :
    ∃ J, ∀ {Y H c X t : ℕ}, 2*b≤Y → Y ≡ b [MOD 3^(H+2)] → J≤H →
      0<c → c<Y → (X=Y ∨ X=upper Y) → T^[t] c=X →
      H<t ∧ ∀ j, J≤j → j≤H → M*X<T^[t-j] c := by
  have bp : 0<b := by omega
  have up : 0<upper b := by unfold upper;omega
  obtain ⟨J,lows⟩ := inverse_levels M b bp
  obtain ⟨K,highs⟩ := inverse_levels M (upper b) up
  refine ⟨max J K,?_⟩
  intro Y H c X t wide near enough cp cheaper arm hit
  obtain ⟨w,clock,path⟩ := words t c
  rw [hit] at path
  have many := OriginalPositiveCenterUnrestrictedBarrier.odd_cost sector (by omega) near cp cheaper arm path
  have late : H<t := (many.trans_le (odds_le w)).trans_eq clock
  refine ⟨late,?_⟩
  intro j left right
  have back : T^[j] (T^[t-j] c)=X := by rw [←iterate_add_apply,show j+(t-j)=t by omega,hit]
  have pos : 0<T^[t-j] c := by
    by_contra! zero
    have fixed (i : ℕ) : T^[i] 0=0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply',ih];decide
    rw [show T^[t-j] c=0 by omega,fixed] at back
    rcases arm with h|h <;> unfold upper at * <;> omega
  rcases arm with rfl|rfl
  · exact lows wide near ((le_max_left ..).trans left) right pos back
  · exact highs (by unfold upper;omega) (upper_phase bp (by omega) near)
      ((le_max_right ..).trans left) right pos back

#print axioms inverse_levels
#print axioms paid
#print axioms paid_pair
#print axioms both
end CollatzConjecture.OriginalPositiveCenterExcursion
