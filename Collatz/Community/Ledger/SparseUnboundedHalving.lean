import Collatz.Community.Ledger.UpperTowerBypass50
import Collatz.Community.Ledger.LowerCash150

/-! Payment at a height-dependent clock, n-4ee0ace044 §1.
Neither a precomputed equal-clock certificate nor a new gate at B is needed. -/
namespace CollatzConjecture.SparseUnboundedHalving
set_option maxHeartbeats 3000000

theorem upper {h w k r : ℕ} (hv : 2^h*w = 17+243*k)
    (budget : 18*196609*3^h ≤ 2^(h+r)) (run : 2^r ∣ 3^(h+2)*w-1) :
    196609 * shortcutStep^[h+4+r] (9*(10+144*k)-1) ≤ 10+144*k := by
  obtain ⟨u,eu⟩ := run
  have E : 2^(h+2)*w = 4*(2^h*w) := by rw [pow_add]; ring
  have reach : shortcutStep^[h+4+r] (9*(10+144*k)-1) = u := by
    rw [show h+4+r=r+(h+2)+2 by omega,Function.iterate_add_apply,
      Function.iterate_add_apply,UpperTowerBypass50.entry,
      show 67+972*k=2^(h+2)*w-1 by omega,shortcutIterate_two_pow_mul_sub_one,
      eu,shortcutIterate_two_pow_mul]
  rw [reach]
  have F : 2^r*u ≤ 3^(h+2)*w := by rw [← eu]; exact Nat.sub_le _ _
  have P : 2^r*(2*(196609*u)) ≤ 2^r*(2^h*w) := by
    calc
      _ = 2*196609*(2^r*u) := by ring
      _ ≤ 2*196609*(3^(h+2)*w) := Nat.mul_le_mul_left _ F
      _ = 18*196609*3^h*w := by rw [pow_add]; ring
      _ ≤ 2^(h+r)*w := Nat.mul_le_mul_right w budget
      _ = _ := by rw [pow_add]; ring
  have := Nat.le_of_mul_le_mul_left P (by positivity : 0 < 2^r)
  omega

/-- Both payments, before applying the sparse interval lemma. -/
theorem both {h w k r : ℕ} (hh : 230 ≤ h) (hv : 2^h*w = 17+243*k)
    (budget : 18*196609*3^h ≤ 2^(h+r)) (run : 2^r ∣ 3^(h+2)*w-1) :
    196609 * shortcutStep^[150] (10+144*k) ≤ 10+144*k ∧
    196609 * shortcutStep^[h+4+r] (9*(10+144*k)-1) ≤ 10+144*k := by
  refine ⟨LowerCash150.lower_cash ?_, upper hv budget run⟩
  rw [← hv]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hh) _

/-- Apply with TriplingOneFamilySparseRequests.interval and B ≤ rank B. -/
theorem gate_of_interval {h w k r : ℕ} (hh : 230 ≤ h) (hv : 2^h*w = 17+243*k)
    (budget : 18*196609*3^h ≤ 2^(h+r)) (run : 2^r ∣ 3^(h+2)*w-1)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (small : ∀ x, 0 < x → 196609*x ≤ 10+144*k → (P x ↔ P 1)) :
    P (10+144*k) ↔ P (9*(10+144*k)-1) := by
  obtain ⟨low,high⟩ := both hh hv budget run
  have paid (x j : ℕ) (px : 0 < x) (le : 196609*shortcutStep^[j] x ≤ 10+144*k) :
      P x ↔ P 1 :=
    (invariantLabel_iterate hp j x).trans (small _ (shortcutIterate_pos px j) le)
  exact (paid (10+144*k) 150 (by omega) low).trans
    (paid (9*(10+144*k)-1) (h+4+r) (by omega) high).symm

#print axioms upper
#print axioms both
#print axioms gate_of_interval
end CollatzConjecture.SparseUnboundedHalving
