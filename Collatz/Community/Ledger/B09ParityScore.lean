import Collatz.Community.Ledger.B09PairLift

/-! A length-free sufficient condition on the parity word. -/
namespace CollatzConjecture.B09ParityScore
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 12000

private theorem multiplier : (1500001:ℕ)^306 < 2^485 * 500000^306 := by decide +kernel

def Cross (x r k : ℕ) : Prop :=
  11 < k ∧ 3366 + 485*(shortcutOddCount k x+r) ≤ 306*k

theorem strict {a k : ℕ} (k0 : 11 < k) (score : 3366 + 485*a ≤ 306*k) :
    2048*1500001^a < 2^k*500000^a := by
  by_cases ha : a=0
  · simp only [ha,pow_zero,mul_one]
    exact lt_of_le_of_lt (show 2048 ≤ (2:ℕ)^11 by decide) (Nat.pow_lt_pow_right (by decide) k0)
  suffices ht : (2048*1500001^a)^306 < (2^k*500000^a)^306 by
    exact lt_of_not_ge (fun c => (Nat.pow_le_pow_left c 306).not_gt ht)
  calc
    (2048*1500001^a)^306 = 2^3366 * (1500001^306)^a := by
      rw [mul_pow,←pow_mul, Nat.mul_comm a 306,pow_mul]
      rfl
    _ < 2^3366 * (2^485 * 500000^306)^a :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left multiplier ha) (by positivity)
    _ = 2^(3366+485*a) * 500000^(306*a) := by rw [mul_pow,←pow_mul,←pow_mul,pow_add,mul_assoc]
    _ ≤ 2^(306*k) * 500000^(306*a) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) score)
    _ = (2^k*500000^a)^306 := by rw [mul_pow, Nat.mul_comm 306 k, Nat.mul_comm 306 a,pow_mul,pow_mul]

theorem upper {x k : ℕ} (big : ∀ i ≤ k, 500000 ≤ shortcutStep^[i] x) :
    2^k * 500000^shortcutOddCount k x * shortcutStep^[k] x ≤ 1500001^shortcutOddCount k x * x := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have prev := ih (fun i h => big i (by omega))
    have h := big k (by omega)
    rw [shortcutOddCount_succ_last, Function.iterate_succ_apply']
    set y := shortcutStep^[k] x
    by_cases even : y%2=0
    · rw [even, Nat.add_zero, pow_succ]
      have e : y=2*shortcutStep y := by simp [shortcutStep,Nat.even_iff,even];omega
      calc
        _ = 2^k * 500000^shortcutOddCount k x * (2*shortcutStep y) := by ring
        _ ≤ _ := by rwa [←e]
    · have e : 2*500000*shortcutStep y ≤ 1500001*y := by
        simp [shortcutStep,Nat.even_iff,even]
        omega
      rw [show y%2=1 by omega,pow_succ,pow_succ,pow_succ]
      calc
        _ = 2^k * 500000^shortcutOddCount k x * (2*500000*shortcutStep y) := by ring
        _ ≤ 2^k * 500000^shortcutOddCount k x * (1500001*y) := Nat.mul_le_mul_left _ e
        _ = 1500001 * (2^k * 500000^shortcutOddCount k x * y) := by ring
        _ ≤ 1500001 * (1500001^shortcutOddCount k x * x) := Nat.mul_le_mul_left _ prev
        _ = _ := by ring

theorem hit {H x r k : ℕ} (large : 1024000000 ≤ H) (base : x ≤ 3^r*H)
    (score : Cross x r k) : ∃ i ≤ k, 2048*shortcutStep^[i] x < H := by
  by_contra! fail
  have b := upper (x:=x) (k:=k) (fun i h => by have := fail i h;omega)
  have c := strict score.1 score.2
  set s := shortcutOddCount k x
  have hp : 0 < H := by omega
  have grow : 500000^r * 3^r ≤ 1500001^r := by
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply (Nat.mul_lt_mul_of_pos_right c hp).not_ge
  calc
    _ ≤ (2^k * 500000^(s+r)) * (2048*shortcutStep^[k] x) :=
        Nat.mul_le_mul_left _ (fail _ le_rfl)
    _ = 2048*500000^r*(2^k*500000^s*shortcutStep^[k] x) := by rw [pow_add];ring
    _ ≤ 2048*500000^r*(1500001^s*x) := Nat.mul_le_mul_left _ b
    _ ≤ 2048*500000^r*(1500001^s*(3^r*H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ base)
    _ = 2048*1500001^s*(500000^r*3^r)*H := by ring
    _ ≤ 2048*1500001^s*1500001^r*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ grow)
    _ = _ := by rw [pow_add];ring

theorem close {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {H l r D : ℕ} (large : 1024000000 ≤ H) (hl : Cross H 0 l) (hr : Cross (9*H-1) 2 r)
    (hd : 2^(max l r) ∣ D) (paid : Paid P (H+D)) : Q P (H+D) := by
  obtain ⟨i,hi,L⟩ := hit large (by simp) hl
  obtain ⟨j,hj,R⟩ := hit large (by norm_num) hr
  exact B09PairLift.pair inv L R (dvd_trans (pow_dvd_pow 2 (max_le_max hi hj)) hd) paid

end CollatzConjecture.B09ParityScore
