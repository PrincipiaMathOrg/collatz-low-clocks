import Collatz.Community.Ledger.CommonRankParentTail
namespace CollatzConjecture.WholeParentSharpEndpoint
open Function CommonRankParentTail

/-- A passing affine word can pay as soon as its binary period is at most B. -/
theorem of_factor {k o B x : ℕ} (size : 2^k≤B) (px : 0<x) (bound : x≤9*B)
    (odds : shortcutOddCount k x≤o) (mul : (18*budget)*3^o ≤ 2^k) :
    0<shortcutStep^[k] x ∧ budget*shortcutStep^[k] x < B := by
  let M:=2^k
  let A:=3^o
  have mp : 0<M := Nat.two_pow_pos k
  have add : (2*budget)*A ≤ B := (Nat.mul_le_mul_right A (by omega : 2*budget ≤ 18*budget)).trans (mul.trans size)
  have cap : x < M*(x/M+1) := by
    rw [Nat.mul_add,Nat.mul_one];have eq:=Nat.mod_add_div x M;have lt:=Nat.mod_lt x mp;omega
  have close:=(shortcutIterate_lt_slope_mul_iff k x (x/M+1)).mpr cap
  rw [shortcutSlope_eq_three_pow] at close
  have more:=close.trans_le (Nat.mul_le_mul_right (x/M+1) (Nat.pow_le_pow_right (by decide) odds))
  have quotient : (2*budget)*A*(x/M) ≤ B := by
    have h1:=Nat.mul_le_mul_left ((2*budget)*A) (Nat.div_mul_le_self x M)
    have h2:=Nat.mul_le_mul_left ((2*budget)*A) bound
    have h3:=Nat.mul_le_mul_right B mul
    change (18*budget)*A*B ≤ M*B at h3
    apply Nat.le_of_mul_le_mul_right _ mp
    nlinarith only [h1,h2,h3]
  constructor
  · obtain ⟨i,hi⟩:=exists_collatzIterate_eq_shortcutIterate k x
    rw [←hi];exact iterate_collatzStep_pos px i
  · have paid : budget*(shortcutStep^[k] x)<budget*(A*(x/M+1)) :=
      Nat.mul_lt_mul_of_pos_left more (by decide)
    nlinarith only [paid,add,quotient]

private theorem extend {w c n n₀ : ℕ} (large : n₀ ≤ n)
    (base : (18*budget)*3^(c*n₀) ≤ 2^(w*n₀)) (step : 3^c ≤ 2^w) :
    (18*budget)*3^(c*n) ≤ 2^(w*n) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le large
  have h:=Nat.pow_le_pow_left step t
  rw [←pow_mul,←pow_mul] at h
  rw [Nat.mul_add,Nat.mul_add,pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul base h

theorem endpoint {n B x : ℕ} (large : 32 ≤ n) (size : 2^(100*n)≤B)
    (px : 0<x) (bound : x≤9*B) (odds : shortcutOddCount (100*n) x≤60*n) :
    0<shortcutStep^[100*n] x ∧ budget*shortcutStep^[100*n] x < B :=
  of_factor size px bound odds (extend large (by decide +kernel) (by decide +kernel))

theorem strong_endpoint {n B x : ℕ} (large : 2420 ≤ n) (size : 2^(680*n)≤B)
    (px : 0<x) (bound : x≤9*B) (odds : shortcutOddCount (680*n) x≤429*n) :
    0<shortcutStep^[680*n] x ∧ budget*shortcutStep^[680*n] x < B := by
  apply of_factor size px bound odds
  apply extend large _ (by decide +kernel)
  have a : (18*budget) ≤ 2^121 := by decide +kernel
  have b:=Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^8580 ≤ 2^13599) 121
  rw [←pow_mul,←pow_mul] at b
  have seed:=Nat.mul_le_mul a b
  rw [show 429*2420=8580*121 by decide,show 680*2420=121+13599*121 by decide,pow_add (2:ℕ) 121]
  exact seed

end CollatzConjecture.WholeParentSharpEndpoint
