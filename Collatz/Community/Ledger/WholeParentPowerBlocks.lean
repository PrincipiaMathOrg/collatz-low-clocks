import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace CollatzConjecture.WholeParentPowerBlocks
def period : ℕ := 2^680
def gain : ℕ := 2^34
def rest : ℕ := 2^646
def cutoff : ℕ := period^2600
def constant : ℕ := (26*gain)^20

theorem gain_rest : gain*rest=period := by unfold gain rest period;rw [←pow_add]
theorem gain_pow : gain^20=period := by unfold gain period;rw [←pow_mul]
theorem rest_pow : rest^20=period^19 := by unfold rest period;rw [←pow_mul,←pow_mul]

private theorem pp : 0<period := Nat.two_pow_pos _
private theorem gp : 0<gain := Nat.two_pow_pos _
private theorem pgt : 1<period := by decide +kernel
private theorem rgt : 2≤rest := by decide +kernel

private theorem split (n : ℕ) : gain^n*(gain*rest^(n+1))=period^(n+1) := by
  rw [←gain_rest,mul_pow,pow_succ gain];ring

/-- A period boundary includes the initial segment and the geometric sum of completed blocks. -/
private theorem grid (f : ℕ → ℕ) (small : ∀ X, f X≤X)
    (step : ∀ n ≥ 2420, ∀ X ≥ period^n,
      gain^n*f X ≤ gain^n*f (period^n)+6*X) (n : ℕ) :
    f (period^n) ≤ period^2420+12*gain*rest^n := by
  induction n with
  | zero =>
    have h:=small (period^0)
    have p:=Nat.pow_pos pp (n:=2420)
    simp only [pow_zero] at h ⊢
    omega
  | succ n ih =>
    by_cases low : n<2420
    · have a := (small (period^(n+1))).trans (Nat.pow_le_pow_right pp (by omega : n+1≤2420))
      omega
    have pg:=Nat.pow_pos gp (n:=n)
    have le : period^n ≤ period^(n+1) := Nat.pow_le_pow_right pp (by omega)
    have first := step n (by omega) _ le
    have put : f (period^(n+1)) ≤ f (period^n)+6*gain*rest^(n+1) := by
      apply Nat.le_of_mul_le_mul_left _ pg
      calc
        _ ≤ _ := first
        _ = _ := by rw [←split n];ring
    have double : 2*rest^n ≤ rest^(n+1) := by
      rw [pow_succ'];exact Nat.mul_le_mul_right _ rgt
    have thin:=Nat.mul_le_mul_left (6*gain) double
    nlinarith only [put,ih,thin]

/-- Bound the final partial block at its actual endpoint. -/
theorem power (f : ℕ → ℕ) (small : ∀ X, f X≤X)
    (step : ∀ n ≥ 2420, ∀ X ≥ period^n,
      gain^n*f X ≤ gain^n*f (period^n)+6*X) {X : ℕ} (large : cutoff ≤ X) :
    (f X)^20 ≤ constant*X^19 := by
  let n:=Nat.log period X
  have px : 0<X := (Nat.pow_pos pp (n:=2600)).trans_le large
  have pn : 2600 ≤ n := Nat.le_log_of_pow_le pgt large
  have left : period^n ≤ X := Nat.pow_log_le_self _ px.ne'
  have right : X ≤ period^(n+1) := (Nat.lt_pow_succ_log_self pgt X).le
  have stepX:=step n (by omega) X left
  have init : period^2420 ≤ rest^n := by
    unfold rest period
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
  have front:=grid f small step n
  have powers : (rest^n)^20 ≤ X^19 := by
    calc
      _ = (rest^20)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n]
      _ = (period^n)^19 := by rw [rest_pow,←pow_mul,←pow_mul,Nat.mul_comm 19]
      _ ≤ _ := Nat.pow_le_pow_left left 19
  by_cases most : f X ≤ 2*f (period^n)
  · have one : rest^n ≤ gain*rest^n := Nat.le_mul_of_pos_left _ gp
    have top : f X ≤ (26*gain)*rest^n := by nlinarith only [most,front,init,one]
    exact (Nat.pow_le_pow_left top 20).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ powers)
  · have minor:=Nat.mul_le_mul_left (gain^n) (by omega : 2*f (period^n)≤ f X)
    have price : gain^n*f X≤26*X := by nlinarith only [stepX,minor,Nat.zero_le X]
    have raised:=Nat.pow_le_pow_left price 20
    rw [mul_pow,mul_pow] at raised
    have fact : (gain^n)^20=period^n := by rw [←pow_mul,Nat.mul_comm n,pow_mul,gain_pow]
    have upper : X ≤ (gain^n)^20*gain^20 := by rw [fact,gain_pow];exact right.trans_eq (pow_succ ..)
    have scaled:=Nat.mul_le_mul_left ((26:ℕ)^20*X^19) upper
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos gp (n:=n)) (n:=20))
    change (gain^n)^20*(f X)^20 ≤ (gain^n)^20*((26*gain)^20*X^19)
    calc
      _ ≤ _ := raised
      _ = (26^20*X^19)*X := by ring
      _ ≤ _ := scaled
      _ = _ := by rw [mul_pow];ring

end CollatzConjecture.WholeParentPowerBlocks
