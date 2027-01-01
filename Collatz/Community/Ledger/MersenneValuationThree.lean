import Collatz.Community.Ledger.MersenneSharpMeeting
import Collatz.Community.Ledger.MersennePairTest

/-!
# Arbitrarily delayed first meetings at a single index valuation

For each L at least six, an infinite index class of exact two-adic
valuation three first meets an earlier positive repunit at L. The lower
bound excludes every earlier index and even permits independent clocks.
-/
namespace CollatzConjecture.MersenneResidues

/-- Prescribe the two low bits left after dividing `X m + 8` by `2^(d+3)`.
Every index in the resulting class has exactly three factors of two. -/
theorem deep_class (d : ℕ) (hd : 0 < d) :
    ∃ r : ℕ, r < 2^(d+5) ∧ ∀ m : ℕ, m % 2^(d+5) = r →
      ExactTwos m 3 ∧ ∃ v : ℕ, X m + 8 = 2^(d+3)*v ∧ (3^d*v)%4 = 3 := by
  have choice : ∃ c : ℕ, 0 < c ∧ c < 4 ∧ (3^d*c)%4 = 3 := by
    have odd : 3^d % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    by_cases h : 3^d % 4 = 1
    · exact ⟨3, by decide, by decide, by omega⟩
    · exact ⟨1, by decide, by decide, by omega⟩
  obtain ⟨c, hc, hsmall, hthree⟩ := choice
  have scale : 2^(d+5) = 2^(d+3)*4 := by
    exact pow_add 2 (d+3) 2
  have lower : 8 ≤ 2^(d+3)*c :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ d+3)).trans
      (Nat.le_mul_of_pos_right _ hc)
  have upper : 2^(d+3)*c - 8 < 2^(d+5) := by
    rw [scale]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_left hsmall (by positivity))
  obtain ⟨r, hr, hx⟩ := X_exists (d+5) (2^(d+3)*c - 8)
  rw [Nat.mod_eq_of_lt upper] at hx
  refine ⟨r, hr, ?_⟩
  intro m hm
  have he := Nat.mod_add_div (X m) (2^(d+5))
  rw [(X_mod_iff _ m r).mpr (hm.trans (Nat.mod_eq_of_lt hr).symm), hx] at he
  let t := X m / 2^(d+5)
  have hv : X m + 8 = 2^(d+3)*(c + 4*t) := by
    rw [mul_add, ← mul_assoc, ← scale]
    dsimp [t]
    omega
  refine ⟨?_, _, hv, ?_⟩
  · obtain ⟨a, ha⟩ := Nat.pow_dvd_pow 2 (by omega : 4 ≤ d+3)
    rw [ha, mul_assoc] at hv
    rw [ExactTwos, ← X_dvd_iff 3 m, ← X_dvd_iff (3+1) m]
    norm_num at hv ⊢
    omega
  · rw [mul_add, mul_left_comm _ 4, Nat.add_mul_mod_self_left, hthree]

end CollatzConjecture.MersenneResidues


namespace CollatzConjecture.MersenneResidues
open Function

private theorem shortcut_growth (a x : ℕ) :
    2 ^ a * (shortcutStep^[a] x + 1) ≤ 3 ^ a * (x + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have step (y : ℕ) : 2 * (shortcutStep y + 1) ≤ 3 * (y + 1) := by
      unfold shortcutStep
      split <;> omega
    rw [iterate_succ_apply', pow_succ, pow_succ' 3, mul_assoc, mul_assoc]
    refine (Nat.mul_le_mul_left _ (step _)).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left 3 ih

/-- For a gap of two the first step halves the earlier repunit.
    Larger gaps absorb four steps of unrestricted growth. -/
theorem distant_bound {m j : ℕ} (d : ℕ) (vm : ExactTwos m 3) (p : 0 < j)
    (lt : j + 2 ≤ m) :
    2 ^ (d + 4) * (shortcutStep^[d + 4] (X j) + 1) ≤ 3 ^ d * X m := by
  by_cases he : m = j + 2
  · have ev : Even (X j) := by
      have dv : 8 ∣ m := vm.1
      have ej : 2 ∣ X j := (X_dvd_iff 1 j).mpr (by norm_num; omega)
      exact Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd ej)
    have pos : 0 < X j := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      change 0 < 9 * X k + 1
      omega
    rw [show d + 4 = d + 3 + 1 by rfl, iterate_succ_apply, pow_succ', mul_assoc]
    refine (Nat.mul_le_mul_left 2 (shortcut_growth (d + 3) (shortcutStep (X j)))).trans ?_
    rw [pow_add, mul_assoc, mul_left_comm, he, show X (j+2) = 9*(9*X j+1)+1 by rfl, shortcutStep, ite_eq_left ev]
    apply Nat.mul_le_mul_left
    norm_num
    omega
  · have le : X (j + 3) ≤ X m := by
      have e : j + 3 + (m - (j + 3)) = m := by omega
      rw [← e, X_add (j + 3)]
      exact Nat.le_add_right _ _
    change 9*(9*(9*X j+1)+1)+1 ≤ X m at le
    refine (shortcut_growth (d + 4) (X j)).trans ?_
    rw [pow_add, mul_assoc]
    apply Nat.mul_le_mul_left
    norm_num
    omega

end CollatzConjecture.MersenneResidues


namespace CollatzConjecture.MersenneResidues
open Function
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {m j d v : ℕ}

/-- The later start has three halvings followed by an odd prefix. -/
theorem tail_value (e : X m+8=2^(d+3)*v) :
    T^[d+3] (X m) = 3^d*v-1 := by
  have p : 0 < v := by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at e
    omega
  have a : X m = 8*(2^d*v-1) := by
    rw [pow_add, mul_comm (2^d), mul_assoc] at e
    omega
  rw [a,iterate_add_apply,MersennePairTest.halve_three,
    TriplingSparseWitness.tower _ _ p]

theorem tail_previous (e : X (j+1)+8=2^(d+3)*v) :
    T^[d+3] (X j) = 3*(3^d*v)-1 := by
  have a : 9*(X j+1) = 2^(d+3)*v := by
    change 9*X j+1+8=_ at e
    omega
  have dv : 2^(d+3) ∣ X j+1 :=
    ((by decide : Nat.Coprime 2 9).pow_left (d+3)).dvd_of_dvd_mul_left ⟨v,a⟩
  obtain ⟨u,b⟩ := dv
  rw [b,mul_left_comm] at a
  have vu : 9*u=v := Nat.eq_of_mul_eq_mul_left (by positivity) a
  have p : 0 < u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at b
    omega
  have z := TriplingSparseWitness.tower (d+3) u p
  rw [← b,Nat.add_sub_cancel] at z
  rw [z,← vu,pow_add]
  congr 1
  ring

theorem tail_wait (e : X (j+1)+8=2^(d+3)*v) :
    T^[d+4] (X j) ≠ T^[d+4] (X (j+1)) := by
  have p : 0 < v := by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at e
    omega
  have w : 0 < 3^d*v := by positivity
  rw [show d+4=(d+3)+1 by omega,iterate_succ_apply',iterate_succ_apply' T (d+3) (X (j+1)),
    tail_previous e,tail_value e]
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem tail_join (e : X (j+1)+8=2^(d+3)*v) (mod : (3^d*v)%4=3) :
    T^[d+5] (X j) = T^[d+5] (X (j+1)) := by
  rw [show d+5=2+(d+3) by omega,iterate_add_apply,tail_previous e,iterate_add_apply,
    tail_value e]
  exact MersennePairTest.join_two mod

theorem tail_lower (e : X m+8=2^(d+3)*v) :
    3^d*X m < 2^(d+4)*(T^[d+4] (X m)+1) := by
  have b : 3^d*v ≤ 2*(T (3^d*v-1)+1) := by
    unfold shortcutStep
    split <;> omega
  rw [show d+4=(d+3)+1 by omega,iterate_succ_apply',tail_value e,pow_succ (2:ℕ) (d+3),mul_assoc]
  calc
    _ < 3^d*(X m+8) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2^(d+3)*(3^d*v) := by rw [e,mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ b

/-- The square window is disjoint from every positive earlier start.
    The two clocks may be different. -/
def Avoids (m n : ℕ) : Prop :=
  ∀ j a b : ℕ, 0 < j → j < m → a ≤ n → b ≤ n → T^[a] (X j) ≠ T^[b] (X m)

theorem tail_window (vm : ExactTwos m 3) (big : d+6 ≤ m)
    (e : X m+8=2^(d+3)*v) : Avoids m (d+4) := by
  intro i a b p lt ha hb meet
  have same := short_synchrony lt (by omega : max a b+2 ≤ m) meet
  subst b
  have fin : T^[d+4] (X i)=T^[d+4] (X m) := by
    rw [← Nat.sub_add_cancel ha,iterate_add_apply,iterate_add_apply,meet]
  by_cases adj : m=i+1
  · subst m
    exact tail_wait e fin
  have far := distant_bound d vm p (by omega : i+2 ≤ m)
  rw [fin] at far
  exact (tail_lower e).not_ge far

theorem delayed_class (d : ℕ) (hd : 0 < d) :
    ∃ r : ℕ, r < 2^(d+5) ∧ ∀ m : ℕ, m % 2^(d+5) = r → d+6 ≤ m →
      ExactTwos m 3 ∧ Avoids m (d+4) ∧
      T^[d+5] (X (m-1))=T^[d+5] (X m) := by
  obtain ⟨r,hr,c⟩ := deep_class d hd
  refine ⟨r,hr,?_⟩
  intro n p big
  obtain ⟨vm,u,e,mod⟩ := c n p
  refine ⟨vm,tail_window vm big e,?_⟩
  have a := tail_join (j:=n-1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]) mod
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at a

/-- Even fixing the valuation at three, *each* time from six onward
    occurs as the first possible meeting on arbitrarily large indices. -/
theorem every_delay (L B : ℕ) (p : 6 ≤ L) :
    ∃ m : ℕ, B < m ∧ ExactTwos m 3 ∧ Avoids m (L-1) ∧
      T^[L] (X (m-1))=T^[L] (X m) := by
  obtain ⟨r,hr,c⟩ := delayed_class (L-5) (by omega)
  let k := 2^(L-5+5)
  let z := r+k*(B+L+1)
  have hk : 0 < k := by unfold k; positivity
  have ge : B+L+1 ≤ z := (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_left _ _)
  have res : z%k=r := by
    unfold z
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  obtain ⟨v,b,s⟩ := c z res (by omega)
  rw [Nat.sub_add_cancel (by omega : 5 ≤ L)] at s
  rw [show L-5+4=L-1 by omega] at b
  exact ⟨z,by omega,v,b,s⟩

#print axioms deep_class
#print axioms distant_bound
#print axioms tail_window
#print axioms delayed_class
#print axioms every_delay
end CollatzConjecture.MersenneResidues
