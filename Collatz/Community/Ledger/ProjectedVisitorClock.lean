import Collatz.Community.Ledger.OddForkProjection
import Collatz.Community.Ledger.LateArrivalBarrier

/-! Convert C9's projected odd-count obstruction into an incoming
clock lower bound. Work with the first successor that is at least n.
Every earlier visitor, without any optimality convention, is covered. -/
namespace CollatzConjecture.ProjectedVisitorClock
open Function NegativePrefix OddForkIncoming CommonContinuation ExactArrival
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem shift (t y : ℕ) :
    3^shortcutOddCount t y*(y+1) ≤ 2^t*(shortcutStep^[t] y+1) := by
  induction t with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    rw [shortcutOddCount_succ_last,pow_add,iterate_succ_apply',pow_succ (2:ℕ) t]
    let z := shortcutStep^[t] y
    have a : 3^(z%2)*(z+1) ≤ 2*(shortcutStep z+1) := by
      unfold shortcutStep
      by_cases he : Even z
      · rw [if_pos he,Nat.even_iff.mp he,pow_zero,one_mul]
        omega
      · rw [if_neg he,show z%2=1 by rw [Nat.even_iff] at he; omega,pow_one]
        have hx : (3*z+1)%2=0 := by rw [Nat.even_iff] at he; omega
        have hd := Nat.mod_add_div (3*z+1) 2
        rw [hx,zero_add] at hd
        rw [mul_add 2 ((3*z+1)/2),hd]
        omega
    calc
      _ = 3^(z%2)*(3^shortcutOddCount t y*(y+1)) := by unfold z;ring
      _ ≤ 3^(z%2)*(2^t*(z+1)) := Nat.mul_le_mul_left _ ih
      _ = 2^t*(3^(z%2)*(z+1)) := by ring
      _ ≤ 2^t*(2*(shortcutStep z+1)) := Nat.mul_le_mul_left _ a
      _ = _ := by unfold z;ring

theorem translate {n h K : ℕ} (ho : 2^h ∣ n+1) (hk : 0<K)
    (bound : ∀ m j, 0 < m → m < n → shortcutStep^[j] m=shortcutStep^[h] n →
      h+K < shortcutOddCount j m)
    {m j : ℕ} (hm : 0 < m) (hlt : m < n) (he : shortcutStep^[j] m=shortcutStep^[h] n) :
    2^(h+1)*3^K < 2^j := by
  have eq : 2^h*(shortcutStep^[h] n+1)=3^h*(n+1) := by
    obtain ⟨v,hv⟩ := ho
    have hp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
    have et : shortcutStep^[h] n = 3^h*v-1 := by
      rw [show n=2^h*v-1 by omega,shortcutIterate_two_pow_mul_sub_one]
    rw [et,Nat.sub_add_cancel (by positivity : 0 < 3^h*v),hv]
    ring
  induction j generalizing m with
  | zero =>
    have ht := bound m 0 hm hlt he
    have hu := shortcutOddCount_le 0 m
    omega
  | succ j ih =>
    have ht := bound m (j+1) hm hlt he
    rw [iterate_succ_apply] at he
    rcases lt_or_ge (shortcutStep m) n with hl|hl
    · have hp : 0<shortcutStep m := by
        unfold shortcutStep
        by_cases hx : Even m <;> simp only [hx,if_true,if_false] <;> rw [Nat.even_iff] at hx <;> omega
      exact (ih hp hl he).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [add_comm j 1,shortcutOddCount_iterate_add,iterate_one] at ht
    have hc := shortcutOddCount_le 1 m
    have hk' : h+K ≤ shortcutOddCount j (shortcutStep m) := by omega
    have le : 3^(h+K)*(n+1) ≤ 2^j*(shortcutStep^[h] n+1) := by
      apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk') (Nat.add_le_add_right hl 1)).trans
      have hh := shift j (shortcutStep m)
      rwa [he] at hh
    have cmp : 2^h*3^K ≤ 2^j := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^h*(n+1))
      calc
        _ = 2^h*(3^(h+K)*(n+1)) := by rw [pow_add];ring
        _ ≤ _ := Nat.mul_le_mul_left _ le
        _ = _ := by rw [← eq];ring
    have ne : 2^h*3^K ≠ 2^j := by
      intro h1
      have hd : 3 ∣ 2^j := by rw [← h1]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hk.ne') _
      exact (by decide : ¬(3:ℕ)∣2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    rw [pow_succ,pow_succ, mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne cmp ne) (by decide)

theorem shifted {h n c K j m : ℕ} (ho : 2^h ∣ n+1) (hc : c=3 ∨ c=6)
    (hn : c < n) (hk : 0<K) (hd : 3^K ∣ n-c)
    (hm : 0 < m) (hlt : m < n) (hs : shortcutStep^[j] m=shortcutStep^[h] n) :
    2^(h+1)*3^K < 2^j :=
  translate ho hk (fun _ _ a b e => OddForkProjection.shifted ho hc hn hk hd a b e) hm hlt hs

#print axioms translate
#print axioms shifted
end CollatzConjecture.ProjectedVisitorClock
