import Collatz.Community.Ledger.ProjectedVisitorClock

/-! An additive overhead on a mixed target may be lost completely
by integer rounding. In particular C9's single-halving bound comes
at no clock cost for the shifted ternary classes. -/
namespace CollatzConjecture.ProjectedVisitorClock
open Function CommonContinuation ExactArrival
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem rounding {f K n e j : ℕ} (hk : 0 < K) (he : e*3^K < n+1+e)
    (hb : 2^f*3^K*(n+1) ≤ 2^j*(n+1+e)) : 2^(f+1)*3^K < 2^(j+1) := by
  have hp : 3 ≤ 3^K := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤K by omega)
  have hs : (3^K-1)*(n+1+e) < 3^K*(n+1) := by
    rw [Nat.sub_mul,one_mul]
    have hv : 3^K*(n+1+e) = 3^K*(n+1)+e*3^K := by ring
    have hu := Nat.mul_pos (show 0<3^K by omega) (show 0<n+1 by omega)
    omega
  have hi : 2^f*(3^K-1) < 2^j := by
    have hx := Nat.mul_lt_mul_of_pos_left hs (show 0<2^f by positivity)
    rw [← mul_assoc,← mul_assoc] at hx
    by_contra! hno
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ hno)) (hx.trans_le hb)
  have hf : f≤j := by
    by_contra! hno
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<2) hno.le).trans
      (Nat.le_mul_of_pos_right _ (show 0<3^K-1 by omega)))) hi
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [pow_add] at hi
  have hc : 3^K-1 < 2^d := Nat.lt_of_mul_lt_mul_left hi
  have ne : 3^K ≠ 2^d := by
    intro hd
    apply (by decide : ¬(3:ℕ)∣2)
    have hh : 3 ∣ 2^d := by rw [← hd];exact dvd_pow_self 3 hk.ne'
    exact (by decide : Nat.Prime 3).dvd_of_dvd_pow hh
  rw [pow_succ,pow_succ,pow_add,mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
    (show 3^K < 2^d by omega) (by positivity)) (by decide)

theorem mixed {n f k K e : ℕ} (hk : 0 < K)
    (cap : 2^f*(shortcutStep^[f] n+1) ≤ 3^k*(n+1+e))
    (budget : e*3^K < n+1+e)
    (bound : ∀ m j, 0 < m → m < n → shortcutStep^[j] m=shortcutStep^[f] n →
      k+K < shortcutOddCount j m)
    {m j : ℕ} (hm : 0 < m) (hlt : m < n) (hv : shortcutStep^[j] m=shortcutStep^[f] n) :
    2^(f+1)*3^K < 2^j := by
  induction j generalizing m with
  | zero =>
    have ht := bound m 0 hm hlt hv
    have hu := shortcutOddCount_le 0 m
    omega
  | succ j ih =>
    have ht := bound m (j+1) hm hlt hv
    rw [iterate_succ_apply] at hv
    rcases lt_or_ge (shortcutStep m) n with hl|hl
    · have hp : 0 < shortcutStep m := by
        unfold shortcutStep
        by_cases hx : Even m <;> simp only [hx,if_true,if_false] <;> rw [Nat.even_iff] at hx <;> omega
      exact (ih hp hl hv).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [add_comm j 1,shortcutOddCount_iterate_add,iterate_one] at ht
    have hc := shortcutOddCount_le 1 m
    have hk' : k+K ≤ shortcutOddCount j (shortcutStep m) := by omega
    have le : 3^(k+K)*(n+1) ≤ 2^j*(shortcutStep^[f] n+1) := by
      apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk') (Nat.add_le_add_right hl 1)).trans
      have hh := shift j (shortcutStep m)
      rwa [hv] at hh
    apply rounding hk budget
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^k)
    calc
      _ = 2^f*(3^(k+K)*(n+1)) := by rw [pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_left _ le
      _ = 2^j*(2^f*(shortcutStep^[f] n+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cap
      _ = _ := by ring

theorem one_halving {n f k K c : ℕ} (hk : 0 < K) (hn : c < n) (hd : 3^K ∣ n-c)
    (cap : 2^f*(shortcutStep^[f] n+1) ≤ 3^k*(n+2))
    (bound : ∀ m j, 0 < m → m < n → shortcutStep^[j] m=shortcutStep^[f] n →
      k+K < shortcutOddCount j m)
    {m j : ℕ} (hm : 0 < m) (hlt : m < n) (hv : shortcutStep^[j] m=shortcutStep^[f] n) :
    2^(f+1)*3^K < 2^j := by
  have ha := Nat.le_of_dvd (show 0 < n-c by omega) hd
  exact mixed (e:=1) hk cap (by omega) bound hm hlt hv

#print axioms rounding
#print axioms mixed
#print axioms one_halving
end CollatzConjecture.ProjectedVisitorClock
