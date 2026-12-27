import Mathlib

/-!
# Replay of n-b34d344e48 at e = 352, J = 107, H = 2, K = 41, R = 97

Concrete CRT representative `j`: the least nonnegative solution of the dyadic conditions
(`3^K u ≡ 1 + 2^R mod 2^(R+1)`, then `t`, `m`, `j` modulo `2^(347+249)`) and `8j + 5 ≡ 0 mod 3^12`,
with `B = 1531 + 2304 j`, `v = 5167 + 7776 j`, `v + 17 = 2^352 m`, `m` odd, `3^12 ∣ 8j + 5`.
Upper departure `D_U = 3^224 m - 17` (x_0 = -17, U = 224); lower departure `D_L = 3^234 m - 7`
(y_1 = -7, L = 234). `T` is the shortcut map. The upper arm runs exactly
1 halving, 107 odd, 2 halvings, 41 odd, 97 halvings; the lower arm takes 66 + 2·21 steps.
Both landings have 38-price below `B`: `⌊380000 · landing / B⌋ = 953` and `1369`.
-/

namespace ShortSecondHalvingReplay

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def j : ℕ := 76014254976324248554560400445106450742850292575797363221326460027172032348943066904381982752446026710566538484780715934429119622235404263667360193868031360773695418447652943310533339818
def B : ℕ := 1531 + 2304 * j
def v : ℕ := 5167 + 7776 * j
def m : ℕ := (v + 17) / 2 ^ 352
def DU : ℕ := 3 ^ 224 * m - 17
def DL : ℕ := 3 ^ 234 * m - 7
def upperLanding : ℕ := 439299442925884697349306975858777053555320266633938251968887031129642491628598455853418152105756434729396416804474301166381866791798140264958567757497184198089743592687754730932984589993
def lowerLanding : ℕ := 631378269076556159790912430204494273372771716877993302844482654933250943214729764086829861399220398758111612233731250338037716977467555155087697693946114072710782958671913989162379269048

theorem exact_depth : (v + 17) % 2 ^ 352 = 0 ∧ m % 2 = 1 := by decide +kernel

theorem ternary : (8 * j + 5) % 3 ^ 12 = 0 := by decide +kernel

theorem wallet : 27 * (B + 5) = 2 ^ 355 * m := by decide +kernel

/-- Exact parity runs of the upper arm: 1 halving, 107 odd, 2 halvings, 41 odd, 97 halvings. -/
theorem upper_runs :
    T DU % 2 = 1 ∧
    (∀ i < 107, (T^[1 + i] DU) % 2 = 1) ∧
    (T^[108] DU) % 2 = 0 ∧ (T^[109] DU) % 2 = 0 ∧
    (∀ i < 41, (T^[110 + i] DU) % 2 = 1) ∧
    (∀ i < 97, (T^[151 + i] DU) % 2 = 0) ∧
    DU % 2 = 0 := by decide +kernel

theorem upper_landing : T^[248] DU = upperLanding := by decide +kernel

theorem lower_landing : T^[108] DL = lowerLanding := by decide +kernel

theorem prices :
    380000 * upperLanding / B = 953 ∧ 380000 * lowerLanding / B = 1369 ∧
    38 * upperLanding < B ∧ 38 * lowerLanding < B := by decide +kernel

end ShortSecondHalvingReplay

#print axioms ShortSecondHalvingReplay.upper_runs
#print axioms ShortSecondHalvingReplay.upper_landing
#print axioms ShortSecondHalvingReplay.lower_landing
#print axioms ShortSecondHalvingReplay.prices
