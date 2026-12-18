import Collatz.Community.Ledger.Ray40OddAbsoluteBudget

/-! # Selector-three quarter contacts on the ray-40 phase `q ≡ 1 (mod 8)` (n-ff3d6ffd32)

On the ray-40 chart `x = terminal v = 1 + 4^k w`, `q = 3^k w = 1 + 8u`, the original arms of `B = buyer v`
reach `a = 2 + 8u` and `3a - 1` at clock `33 + 2k` (`Ray40IntervalGeometry.deep_endpoints`). The selector-three
fork (`Ray40PricedSelectorFork.fork_mod_three`, `e = 1`, `m = 1 + 4u`) joins `3a - 1` to `q`, and with separate
ordinary clocks `T a = 1 + 4u`, `T² q = 1 + 6u` (`quarter_contact`, @kelvinleung). Both endpoints lie in
`[1, N]`, `N = 1 + 6u`, with `4N ≤ 3a`, so the row-10 interval of `EvenCoverCert.invariant_below_of_low0` is
needed only up to `N` (`support_quarter_of_room`).

* `old_support`: for `k ≥ 4239`, `Supports old B (old B)` (both arms connected to `1` at the original
  buyer budget; one level below the uniform depth 8480).
* `helper_support`, `new_purchase`: for `k ≥ 5129`, `Supports old c c` at the fixed odd helper
  `c = Ray40OddAbsoluteBudget.c v`, hence `Row314PrepaidFrontier.NewPurchase B`.
* `cofinal_8478`: cofinal exact-depth-8478 parameters (`w ≡ 3 mod 8`, `q ≡ 1 mod 8`) with `old_support`.

The rank is unchanged. Nothing here concerns the other phases. -/

namespace CollatzConjecture.Ray40QuarterContact
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A row_fee coefficient_pos)
open Row314CostedPointed (K)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
open Ray40OddAbsoluteBudget (c)
open private labels_of_meet a_le_mul buyer_size_lt from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private support_bridge wallet_chart old_buyer cofinal_chart from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

/-- The two ordinary contacts (n-ff3d6ffd32). -/
theorem quarter_contact (u : ℕ) :
    shortcutStep (2+8*u)=1+4*u ∧ shortcutStep^[2] (1+8*u)=1+6*u ∧
    1+4*u≤1+6*u ∧ 4*(1+6*u)≤3*(2+8*u) := by
  have first : shortcutStep (2+8*u)=1+4*u := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_left (show (2+8*u)%2=0 by omega)]
    omega
  have odd : shortcutStep (1+8*u)=2+12*u := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_right (show (1+8*u)%2≠0 by omega)]
    omega
  have even : shortcutStep (2+12*u)=1+6*u := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_left (show (2+12*u)%2=0 by omega)]
    omega
  exact ⟨first,by rw [show 2=1+1 by decide,iterate_add_apply,iterate_one,odd,even],by omega,by omega⟩

theorem old_threshold :
    3*A*196609*(3^4239+1) ≤ 4*2^30*5387*4^4239 ∧
    4*2^30*5387*4^4238 < 3*A*196609*(3^4238+1) :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem physical_threshold :
    9*(3*(K*A*196609))*(3^5129+1) ≤ 128*4^5129 ∧
    128*4^5128 < 9*(3*(K*A*196609))*(3^5128+1) :=
  ⟨by decide +kernel,by decide +kernel⟩

/-- With room for the row-10 interval up to `N = 1 + 6u`, both arms are joined. -/
theorem support_quarter_of_room {B k v w u : ℕ} (hk : 0<k)
    (addr : terminal v=1+4^k*w) (hq : 3^k*w=1+8*u)
    (room : K*A*(196609*(1+6*u)) ≤ B) : Supports old (buyer v) B := by
  intro P inv below
  obtain ⟨lo,hi⟩ := Ray40IntervalGeometry.deep_endpoints hk addr
  obtain ⟨c1,c2,le46,_⟩ := quarter_contact u
  have lo' : shortcutStep^[33+2*k] (buyer v)=2+8*u := by
    rw [lo,hq]
    omega
  have hi' : shortcutStep^[33+2*k] (9*buyer v-1)=3*(2+8*u)-1 := by
    rw [hi,pow_succ',Nat.mul_assoc,hq]
    omega
  have ha : 2+8*u=2^1*(1+4*u) := by
    rw [pow_one]
    ring
  have hC : (3^1*(1+4*u))%4=3 := by
    rw [pow_one]
    omega
  have fork := Ray40PricedSelectorFork.fork_mod_three ha (by omega) hC
  have e1 : 2+8*u-1=1+8*u := by omega
  rw [e1] at fork
  have labels := EvenCoverCert.invariant_below_of_low0 inv (1+6*u) (fun j address =>
    below _ (by omega) (by omega) (by
      rw [row_fee]
      exact (Nat.mul_lt_mul_of_pos_left address coefficient_pos).trans_le room))
  have h4 : P (1+4*u) ↔ P 1 := labels (1+4*u) (by omega) le46
  have h6 : P (1+6*u) ↔ P 1 := labels (1+6*u) (by omega) le_rfl
  have lhs : P (buyer v) ↔ P (2+8*u) := labels_of_meet inv (j:=0) lo'
  have rhs : P (9*buyer v-1) ↔ P (3*(2+8*u)-1) := labels_of_meet inv (j:=0) hi'
  have step : P (2+8*u) ↔ P (1+4*u) :=
    labels_of_meet inv (i:=1) (j:=0) (show shortcutStep^[1] (2+8*u)=shortcutStep^[0] (1+4*u) from c1)
  have twice : P (1+8*u) ↔ P (1+6*u) := labels_of_meet inv (j:=0) c2
  have forked : P (3*(2+8*u)-1) ↔ P (1+8*u) := labels_of_meet inv fork
  exact lhs.trans (step.trans (h4.trans (h6.symm.trans (twice.symm.trans (forked.symm.trans rhs.symm)))))

/-- The original-buyer room for every `k ≥ 4239`. -/
theorem old_room {k v w u : ℕ} (hk : 4239≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) (hq : 3^k*w=1+8*u) :
    K*A*(196609*(1+6*u)) ≤ old (buyer v) := by
  have quarter : 4*(1+6*u) ≤ 3*(1+3^k*w) := by
    rw [hq]
    omega
  have bound : 3*A*196609*(3^k+1) ≤ 4*2^30*5387*4^k :=
    Ray40PricedSelectorFork.monotone_pow_bound old_threshold.1 hk
  have key : 4*(K*A*(196609*(1+6*u))) ≤ 4*old (buyer v) := by
    calc
      4*(K*A*(196609*(1+6*u))) = K*A*(196609*(4*(1+6*u))) := by ac_rfl
      _ ≤ K*A*(196609*(3*(1+3^k*w))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ quarter)
      _ ≤ K*A*(196609*(3*((3^k+1)*w))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (a_le_mul wp)))
      _ = K*((3*A*196609*(3^k+1))*w) := by ac_rfl
      _ ≤ K*((4*2^30*5387*4^k)*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w bound)
      _ = 4*(K*(2^30*(5387*4^k*w))) := by ac_rfl
      _ ≤ 4*(K*(2^30*buyer v)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (buyer_size_lt addr).le))
      _ = 4*old (buyer v) := by rw [old_buyer]
  exact Nat.le_of_mul_le_mul_left key (by decide)

private theorem final_aux {X Z C : ℕ} (key : 9*(4*X) ≤ 128*Z) (chart : 9*C=27+32*Z) : X ≤ C := by
  omega

/-- The fixed odd helper's room for every `k ≥ 5129`. -/
theorem helper_room {k v w u : ℕ} (hk : 5129≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) (hq : 3^k*w=1+8*u) :
    K*A*(196609*(1+6*u)) ≤ c v := by
  have quarter : 4*(1+6*u) ≤ 3*(1+3^k*w) := by
    rw [hq]
    omega
  have bound : 9*(3*(K*A*196609))*(3^k+1) ≤ 128*4^k :=
    Ray40PricedSelectorFork.monotone_pow_bound physical_threshold.1 hk
  have key : 9*(4*(K*A*(196609*(1+6*u)))) ≤ 128*(4^k*w) := by
    calc
      9*(4*(K*A*(196609*(1+6*u)))) = 9*(K*A*(196609*(4*(1+6*u)))) := by ac_rfl
      _ ≤ 9*(K*A*(196609*(3*(1+3^k*w)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ quarter))
      _ ≤ 9*(K*A*(196609*(3*((3^k+1)*w)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (a_le_mul wp))))
      _ = (9*(3*(K*A*196609))*(3^k+1))*w := by ac_rfl
      _ ≤ (128*4^k)*w := Nat.mul_le_mul_right w bound
      _ = 128*(4^k*w) := by ac_rfl
  exact final_aux key (wallet_chart addr)

theorem old_support {k v w : ℕ} (hk : 4239≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) (phase : (3^k*w)%8=1) :
    Supports old (buyer v) (old (buyer v)) := by
  have hq : 3^k*w=1+8*(3^k*w/8) := by omega
  exact support_quarter_of_room (by omega) addr hq (old_room hk wp addr hq)

theorem helper_support {k v w : ℕ} (hk : 5129≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) (phase : (3^k*w)%8=1) :
    Supports old (c v) (c v) := by
  have hq : 3^k*w=1+8*(3^k*w/8) := by omega
  exact (support_bridge v _).mp (support_quarter_of_room (by omega) addr hq (helper_room hk wp addr hq))

theorem new_purchase {k v w : ℕ} (hk : 5129≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) (phase : (3^k*w)%8=1) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  (Ray40OddAbsoluteBudget.prepaid_fixed (helper_support hk wp addr phase)).2.2

/-- Cofinal exact depth 8478 on the phase `q ≡ 1 (mod 8)` (`w ≡ 3 mod 8`). -/
theorem cofinal_8478 (N : ℕ) : ∃ v w : ℕ, N≤v ∧ 0<w ∧ terminal v=1+4^4239*w ∧
    w%2=1 ∧ (3^4239*w)%8=1 ∧ Supports old (buyer v) (old (buyer v)) := by
  obtain ⟨v,w,large,wp,addr,odd,phase⟩ := cofinal_chart (4^4239) (3^4239) N 8 121852708875 8 1
    (by positivity) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨v,w,large,wp,addr,odd,phase,old_support le_rfl wp addr phase⟩

#print axioms quarter_contact
#print axioms support_quarter_of_room
#print axioms old_support
#print axioms helper_support
#print axioms new_purchase
#print axioms cofinal_8478
end CollatzConjecture.Ray40QuarterContact
