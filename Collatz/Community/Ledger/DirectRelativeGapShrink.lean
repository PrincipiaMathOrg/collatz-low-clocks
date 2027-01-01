import Collatz.Community.Ledger.DirectNearDiagonalClockSync

namespace CollatzConjecture.DirectRelativeGapShrink
open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem base_le {a b : ℕ} (h : a ≤ b) (q : ℕ) : a^q ≤ b^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ]; exact Nat.mul_le_mul ih h

private theorem exp_le (a m n : ℕ) (ha : 0<a) (h : m ≤ n) : a^m ≤ a^n := by
  rw [show n=m+(n-m) by omega,pow_add]
  have hp : 1 ≤ a^(n-m) := by
    have hh : 0<a^(n-m) := by positivity
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (a^m) hp

private theorem cancel_le {a b c : ℕ} (hc : 0<c) (h : a*c ≤ b*c) : a ≤ b := by
  by_contra! hn
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hn hc)

/-- The nonnegative count-sensitive carry forces the *actual* dyadic-
ternary deficit to be small if a preimage shrinks despite its slope. -/
theorem deficit_bound {H d C B : ℕ}
    (hit : shortcutStep^[H] C=B)
    (shr : 2^d*C<B)
    (hs : 3^shortcutOddCount H C ≤ 2^(H+d)) :
    (2^(H+d)-3^shortcutOddCount H C)*B*2^shortcutOddCount H C ≤
      3^shortcutOddCount H C*2^(H+d) := by
  let o := shortcutOddCount H C
  let A := (2:ℕ)^(H+d)
  let S := (3:ℕ)^o
  let D := A-S
  let E := (2:ℕ)^(H-o+d)
  have ho : o ≤ H := shortcutOddCount_le H C
  have hAS : S ≤ A := hs
  have hDA : D+S=A := by dsimp [D];omega
  have hAE : E*2^o=A := by
    dsimp only [E,A]
    rw [←pow_add,show H-o+d+o=H+d by omega]
  have lc := DirectCountSensitiveCarry.carry H C
  rw [hit] at lc
  change 2^H*(B+1) ≤ S*(C+2^(H-o)) at lc
  have ha : A=2^d*2^H := by dsimp [A];rw [pow_add];ring
  have he : E=2^d*2^(H-o) := by dsimp [E];rw [pow_add];ring
  have hcarry : A*(B+1) ≤ S*(2^d*C)+S*E := calc
    _ = 2^d*(2^H*(B+1)) := by rw [ha];ring
    _ ≤ 2^d*(S*(C+2^(H-o))) := Nat.mul_le_mul_left _ lc
    _ = _ := by rw [he];ring
  have hC : S*(2^d*C) ≤ S*B := Nat.mul_le_mul_left _ (Nat.le_of_lt shr)
  have hDB : D*B ≤ S*E := by
    have hAB : A*B+A ≤ S*B+S*E := by
      rw [Nat.mul_add,Nat.mul_one] at hcarry
      omega
    rw [←hDA,Nat.add_mul] at hAB
    omega
  change D*B*2^o ≤ S*A
  calc
    _ ≤ (S*E)*2^o := Nat.mul_le_mul_right _ hDB
    _ = _ := by rw [←hAE];ring

/-- A relative deficit certificate, rather than an absolute clock cap,
turns the count-sensitive carry into a bound on the parent. -/
theorem relative_bound {H d C B L : ℕ}
    (hit : shortcutStep^[H] C=B)
    (shr : 2^d*C<B)
    (hs : 3^shortcutOddCount H C ≤ 2^(H+d))
    (sep : (2:ℕ)^(H+d) ≤ 2^L*(2^(H+d)-3^shortcutOddCount H C)) :
    B^41 ≤ (2:ℕ)^(41*L+24*H) := by
  let o := shortcutOddCount H C
  let A := (2:ℕ)^(H+d)
  let D := A-3^o
  have ho : o ≤ H := shortcutOddCount_le H C
  have hd := deficit_bound hit shr hs
  change D*B*2^o ≤ 3^o*A at hd
  change A ≤ 2^L*D at sep
  have hB : B*2^o ≤ 2^L*3^o := by
    have hh : (B*2^o)*A ≤ (2^L*3^o)*A := calc
      _ = A*(B*2^o) := by ring
      _ ≤ (2^L*D)*(B*2^o) := Nat.mul_le_mul_right _ sep
      _ = 2^L*(D*B*2^o) := by ring
      _ ≤ 2^L*(3^o*A) := Nat.mul_le_mul_left _ hd
      _ = _ := by ring
    exact cancel_le (by dsimp [A];positivity) hh
  have hpow := base_le hB 41
  simp only [mul_pow] at hpow
  have h3 : ((3:ℕ)^o)^41 ≤ ((2:ℕ)^o)^41 * 2^(24*o) := by
    rw [←pow_mul,←pow_mul,←pow_add]
    have hh := base_le (by decide +kernel : (3:ℕ)^41 ≤ 2^65) o
    rw [←pow_mul,←pow_mul] at hh
    convert hh using 1 <;> congr 1 <;> omega
  have h2 : ((2:ℕ)^L)^41 * 2^(24*o)=2^(41*L+24*o) := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have he : B^41*((2:ℕ)^o)^41 ≤ 2^(41*L+24*o)*(2^o)^41 := calc
    _ ≤ (2^L)^41*(3^o)^41 := hpow
    _ ≤ (2^L)^41*((2^o)^41*2^(24*o)) := Nat.mul_le_mul_left _ h3
    _ = _ := by rw [←h2];ring
  have hb := cancel_le (by positivity : 0<((2:ℕ)^o)^41) he
  exact hb.trans (exp_le 2 _ _ (by decide) (by omega))

/-- Exact strict-shrink criterion with an explicit relative separation
hypothesis. The finite-grade log-ratio certificate is separate. -/
theorem shrink_iff {H d C B L : ℕ}
    (hit : shortcutStep^[H] C=B) (hb : 0<B)
    (head : (2:ℕ)^(41*L+24*H)<B^41)
    (sep : 3^shortcutOddCount H C ≤ 2^(H+d) →
      (2:ℕ)^(H+d) ≤ 2^L*(2^(H+d)-3^shortcutOddCount H C)) :
    2^d*C<B ↔ 2^(H+d)<3^shortcutOddCount H C := by
  constructor
  · intro shr
    by_contra! hs
    exact (not_lt_of_ge (relative_bound hit shr hs (sep hs))) head
  · exact DirectPreimageShrinkSlope.sufficient hit hb

#print axioms deficit_bound
#print axioms relative_bound
#print axioms shrink_iff
end CollatzConjecture.DirectRelativeGapShrink
