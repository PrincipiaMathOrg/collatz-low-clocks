import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row224AnalyticEntrance

open Function
local notation "T" => shortcutStep

/-- Two finite computations, an endpoint equality and an equality of
slopes, extend the arm comparison to its entire dyadic progression. -/
theorem arms {b n m c : ℕ} (positive : 0 < b)
    (meet : T^[n+m] (9*b-1) = T^[m] (c*T^[n] b+1))
    (slopes : 9*shortcutSlope (n+m) (9*b-1) =
      shortcutSlope m (c*T^[n] b+1)*c*shortcutSlope n b)
    (t : ℕ) :
    let B := b+2^(n+m)*t
    let Y := T^[n] b+shortcutSlope n b*(2^m*t)
    T^[n] B = Y ∧ T^[n+m] (9*B-1) = T^[m] (c*Y+1) := by
  dsimp only
  constructor
  · rw [pow_add, Nat.mul_assoc, shortcutIterate_add_pow]
  · have upper : 9*(b+2^(n+m)*t)-1 = (9*b-1)+2^(n+m)*(9*t) := by
      rw [Nat.mul_add, show 9*(2^(n+m)*t)=2^(n+m)*(9*t) by ring]
      omega
    have target : c*(T^[n] b+shortcutSlope n b*(2^m*t))+1 =
        (c*T^[n] b+1)+2^m*(c*shortcutSlope n b*t) := by ring
    rw [upper, target, shortcutIterate_add_pow, shortcutIterate_add_pow, meet,
      show shortcutSlope (n+m) (9*b-1)*(9*t) =
        (9*shortcutSlope (n+m) (9*b-1))*t by ring, slopes]
    ring

theorem arms19 (t : ℕ) :
    let B := 111149076 + 2^30*t
    let Y := 3907585 + (9*2^22)*t
    T^[8] B = Y ∧ T^[30] (9*B-1) = T^[22] (3^7*Y+1) := by
  have h := arms (b:=111149076) (n:=8) (m:=22) (c:=3^7)
    (by decide) (by decide +kernel) (by decide +kernel) t
  simpa only [show T^[8] 111149076=3907585 by decide +kernel,
    show shortcutSlope 8 111149076=9 by decide +kernel, ← Nat.mul_assoc] using h

/-- Both outstanding physical heights enter the same two-arm comparison
when the ternary equation selects the inverse parent. -/
theorem inverse_arms {B Y : ℕ} (binary : B % 4096 = 20)
    (mass : 243*Y+485 = 512*B) :
    T^[9] Y = B ∧ T^[21] (81*Y+1) = T^[12] (9*B-1) := by
  have ternary : B ≡ 880660 [MOD 243] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : (243 : ℕ).Coprime 512)
    have h : 512*B % 243 = 485 % 243 := by rw [← mass, Nat.mul_comm 243]; simp
    exact h.trans (by decide : 485 % 243 = (512*880660) % 243)
  have two : B ≡ 880660 [MOD 4096] :=
    binary.trans (by decide : 20 = 880660 % 4096)
  have full : B ≡ 880660 [MOD 4096*243] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨two, ternary⟩
  let t := B/(4096*243)
  have bform : B = 880660+4096*243*t := by
    have h : B % (4096*243) = 880660 := Eq.trans full (by decide : 880660 % (4096*243) = 880660)
    simpa only [t, h] using (Nat.mod_add_div B (4096*243)).symm
  have yform : Y = 1855545+2^21*t := by rw [bform] at mass; omega
  have lower : T^[9] Y = B := by
    have start : Y = 1855545+2^9*(2^12*t) := by rw [yform, ← Nat.mul_assoc]; rfl
    rw [start, shortcutIterate_add_pow,
      show T^[9] 1855545 = 880660 by decide +kernel,
      show shortcutSlope 9 1855545 = 243 by decide +kernel, bform]
    ring
  have lhs : 81*Y+1 = 150299146+2^21*(81*t) := by rw [yform]; ring
  have rhs : 9*B-1 = 7925939+2^12*(2187*t) := by rw [bform]; omega
  refine ⟨lower, ?_⟩
  rw [lhs, rhs, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show T^[21] 150299146 = 470216 by decide +kernel,
    show T^[12] 7925939 = 470216 by decide +kernel,
    show shortcutSlope 21 150299146 = 6561 by decide +kernel,
    show shortcutSlope 12 7925939 = 243 by decide +kernel]
  ring

#print axioms inverse_arms

#print axioms arms
#print axioms arms19
end CollatzConjecture.Row224AnalyticEntrance
