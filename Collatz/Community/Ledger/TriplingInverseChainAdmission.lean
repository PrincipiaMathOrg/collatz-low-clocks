import Mathlib

/-! Admission criterion for an inverse-odd chain `I^j` after a native odd run
and a halving exit (n-00f0cff6b9, part lean-f47867f0ea2d).

`I` is the step letter of the tower-fork grammar on values: `x ↦ (2x-1)/3`,
legal when `x ≡ 2 (mod 3)` (op 3 of `TriplingTowerForkRoute.stepForm`).
For `j ≥ 1`, `n ≥ j+4`, `Y` odd and `3^n*m = 1 + 2^h*Y`, the chain `I^j Y`
lands on `Q = 9c-1` with `c ≡ 1 (mod 9)` and `128 ∣ c` iff
`2^h(2^j-3^(j+2)) ≡ 2^j [ZMOD 3^(j+4)]` and `2^max(1,7-j) ∣ Y+1`. -/

namespace CollatzConjecture.TriplingInverseChainAdmission

/-- One inverse odd step `I`. -/
def iStep (x : ℕ) : Option ℕ := if x % 3 = 2 then some ((2*x-1)/3) else none

/-- `j` consecutive inverse odd steps. -/
def iChain : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | j+1, x => (iStep x).bind (iChain j)

private theorem ncancel {k n x : ℕ} (H : Nat.Coprime k n) (h : k ∣ n * x) : k ∣ x := by
  exact H.dvd_of_dvd_mul_left h

private theorem icancel {k n x : ℤ} (H : IsCoprime k n) (h : k ∣ n * x) : k ∣ x := by
  exact H.dvd_of_dvd_mul_left h

private theorem coprime32 (k l : ℕ) : Nat.Coprime (3^k) (2^l) :=
  Nat.Coprime.pow k l (by norm_num)

private theorem icoprime32 (k l : ℕ) : IsCoprime ((3:ℤ)^k) ((2:ℤ)^l) :=
  IsCoprime.pow (show IsCoprime (3:ℤ) 2 from ⟨1, -1, by norm_num⟩)

/-- A legal `I^j` chain from `x` to `Q` is exactly `3^j ∣ x+1` together with
`3^j (Q+1) = 2^j (x+1)`. Every intermediate value is then `≡ 2 (mod 3)`;
for odd `x` all intermediates are positive and odd. -/
theorem chain_iff (j : ℕ) : ∀ x Q : ℕ,
    iChain j x = some Q ↔ (3^j ∣ x+1 ∧ 3^j*(Q+1) = 2^j*(x+1)) := by
  induction j with
  | zero =>
    intro x Q
    simp only [iChain, pow_zero, one_dvd, one_mul, true_and, Option.some.injEq]
    constructor <;> intro hh <;> omega
  | succ j ih =>
    intro x Q
    by_cases hx : x % 3 = 2
    · show (iStep x).bind (iChain j) = some Q ↔ _
      rw [show iStep x = some ((2*x-1)/3) from if_pos hx]
      show iChain j ((2*x-1)/3) = some Q ↔ _
      rw [ih]
      obtain ⟨t, ht⟩ : ∃ t, x + 1 = 3*t := ⟨(x+1)/3, by omega⟩
      have hy : (2*x-1)/3 + 1 = 2*t := by omega
      rw [hy, ht]
      have c3 : Nat.Coprime (3^j) 2 := Nat.Coprime.pow_left j (by norm_num)
      constructor
      · rintro ⟨hd, he⟩
        refine ⟨?_, ?_⟩
        · rw [pow_succ, Nat.mul_comm 3 t]
          exact mul_dvd_mul_right (ncancel c3 hd) 3
        · rw [pow_succ, pow_succ]
          calc 3^j*3*(Q+1) = 3*(3^j*(Q+1)) := by ring
            _ = 3*(2^j*(2*t)) := by rw [he]
            _ = 2^j*2*(3*t) := by ring
      · rintro ⟨hd, he⟩
        refine ⟨?_, ?_⟩
        · rw [pow_succ, Nat.mul_comm 3 t] at hd
          exact Dvd.dvd.mul_left (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hd) 2
        · rw [pow_succ, pow_succ] at he
          have h3 : 3*(3^j*(Q+1)) = 3*(2^j*(2*t)) := by
            calc 3*(3^j*(Q+1)) = 3^j*3*(Q+1) := by ring
              _ = 2^j*2*(3*t) := he
              _ = 3*(2^j*(2*t)) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) h3
    · have hnone : iChain (j+1) x = none := by
        show (iStep x).bind (iChain j) = none
        rw [show iStep x = none from if_neg hx]
        rfl
      rw [hnone]
      constructor
      · intro hh
        cases hh
      · rintro ⟨hd, -⟩
        exfalso
        apply hx
        have : 3 ∣ x+1 := (dvd_pow_self 3 (Nat.succ_ne_zero j)).trans hd
        omega

/-- The admission criterion for `I^j` after the native odd run and halving exit. -/
theorem admission {j n m h Y : ℕ} (hj : 1 ≤ j) (hn : j + 4 ≤ n) (oddY : Y % 2 = 1)
    (eqn : 3^n*m = 1 + 2^h*Y) :
    (∃ Q c, iChain j Y = some Q ∧ Q = 9*c - 1 ∧ c % 9 = 1 ∧ 128 ∣ c) ↔
    ((2:ℤ)^h*(2^j - 3^(j+2)) ≡ 2^j [ZMOD 3^(j+4)] ∧ 2^(max 1 (7-j)) ∣ Y+1) := by
  have hK : ((3:ℤ)^(j+4)) ∣ (2:ℤ)^h*((Y:ℤ)+1) - (2^h - 1) := by
    have e : (2:ℤ)^h*((Y:ℤ)+1) - (2^h - 1) = 3^n*m := by
      have e' : ((3^n*m : ℕ) : ℤ) = ((1 + 2^h*Y : ℕ) : ℤ) := by rw [eqn]
      push_cast at e'
      linear_combination -e'
    rw [e]
    exact Dvd.dvd.mul_right (pow_dvd_pow (3:ℤ) (by omega : j+4 ≤ n)) _
  have core : ((2:ℤ)^h*(2^j - 3^(j+2)) ≡ 2^j [ZMOD 3^(j+4)]) ↔
      ((3:ℤ)^(j+4) ∣ 2^j*((Y:ℤ)+1) - 3^(j+2)) := by
    rw [Int.modEq_iff_dvd]
    have iden : (2:ℤ)^h*(2^j*((Y:ℤ)+1) - 3^(j+2)) =
        2^j*((2:ℤ)^h*((Y:ℤ)+1) - (2^h - 1)) - (2^j - 2^h*(2^j - 3^(j+2))) := by ring
    constructor
    · intro hD
      have hT : (3:ℤ)^(j+4) ∣ (2:ℤ)^h*(2^j*((Y:ℤ)+1) - 3^(j+2)) := by
        rw [iden]
        exact dvd_sub (Dvd.dvd.mul_left hK _) hD
      exact icancel (icoprime32 (j+4) h) hT
    · intro hT
      have hT' : (3:ℤ)^(j+4) ∣ (2:ℤ)^h*(2^j*((Y:ℤ)+1) - 3^(j+2)) := Dvd.dvd.mul_left hT _
      rw [iden] at hT'
      have hh := dvd_sub (Dvd.dvd.mul_left hK ((2:ℤ)^j)) hT'
      rwa [sub_sub_cancel] at hh
  constructor
  · rintro ⟨Q, c, hQ, hQc, hc9, h128⟩
    obtain ⟨-, hch⟩ := (chain_iff j Y Q).mp hQ
    have hQ1 : Q + 1 = 9*c := by omega
    have hE : 3^(j+2)*c = 2^j*(Y+1) := by
      calc 3^(j+2)*c = 3^j*(9*c) := by ring
        _ = 3^j*(Q+1) := by rw [hQ1]
        _ = 2^j*(Y+1) := hch
    refine ⟨core.mpr ?_, ?_⟩
    · have hE' : (2:ℤ)^j*((Y:ℤ)+1) = 3^(j+2)*c := by exact_mod_cast hE.symm
      obtain ⟨k, hk⟩ : ∃ k, c = 1 + 9*k := ⟨c/9, by omega⟩
      rw [hE', hk]
      push_cast
      exact ⟨k, by ring⟩
    · by_cases hj6 : j ≤ 6
      · rw [max_eq_right (by omega : 1 ≤ 7 - j)]
        have h2 : 2^j*2^(7-j) ∣ 2^j*(Y+1) := by
          rw [← pow_add, show j + (7-j) = 7 by omega, show (2:ℕ)^7 = 128 by norm_num, ← hE]
          exact Dvd.dvd.mul_left h128 _
        exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h2
      · rw [max_eq_left (by omega : 7 - j ≤ 1), pow_one]
        exact Nat.dvd_of_mod_eq_zero (by omega)
  · rintro ⟨hcong, h2⟩
    have hT := core.mp hcong
    have h3a : (3:ℤ)^(j+2) ∣ 2^j*((Y:ℤ)+1) := by
      have h1 : (3:ℤ)^(j+2) ∣ 2^j*((Y:ℤ)+1) - 3^(j+2) := (pow_dvd_pow (3:ℤ) (by omega : j+2 ≤ j+4)).trans hT
      have h1' := dvd_add h1 (dvd_refl ((3:ℤ)^(j+2)))
      rwa [sub_add_cancel] at h1'
    have h3n : 3^(j+2) ∣ 2^j*(Y+1) := by exact_mod_cast h3a
    obtain ⟨t, ht⟩ := ncancel (coprime32 (j+2) j) h3n
    have ht1 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.mul_zero] at ht
        omega
      · exact h0
    obtain ⟨c, hc⟩ : ∃ c, 2^j*t = c := ⟨_, rfl⟩
    have hcpos : 0 < c := by
      rw [← hc]
      exact Nat.mul_pos (by positivity) ht1
    refine ⟨9*c - 1, c, ?_, rfl, ?_, ?_⟩
    · rw [chain_iff]
      refine ⟨⟨3^2*t, by rw [ht]; ring⟩, ?_⟩
      rw [Nat.sub_add_cancel (show 1 ≤ 9*c by omega), ht, ← hc]
      ring
    · have e : (2:ℤ)^j*((Y:ℤ)+1) - 3^(j+2) = 3^(j+2)*((c:ℤ) - 1) := by
        have hY : ((Y:ℤ)+1) = 3^(j+2)*(t:ℤ) := by exact_mod_cast ht
        rw [hY, ← hc]
        push_cast
        ring
      rw [e, show (3:ℤ)^(j+4) = 3^(j+2)*9 by ring] at hT
      have h9 : (9:ℤ) ∣ (c:ℤ) - 1 := (mul_dvd_mul_iff_left (by positivity)).mp hT
      omega
    · by_cases hj6 : j ≤ 6
      · rw [max_eq_right (by omega : 1 ≤ 7 - j), ht] at h2
        have h2t : 2^(7-j) ∣ t := ncancel (coprime32 (j+2) (7-j)).symm h2
        rw [← hc, show (128:ℕ) = 2^j*2^(7-j) by
          rw [← pow_add, show j + (7-j) = 7 by omega] <;> norm_num]
        exact mul_dvd_mul_left _ h2t
      · rw [← hc]
        have h7 : 128 ∣ 2^j := by
          rw [show (128:ℕ) = 2^7 by norm_num]
          exact pow_dvd_pow 2 (by omega : 7 ≤ j)
        exact Dvd.dvd.mul_right h7 t

private theorem budget_core (a b p s r m Q Y : ℤ) (ha : 3 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p)
    (hs : 16 ≤ s) (hm : 1 ≤ m)
    (eqn : a*r*m = 1 + p*Y) (chain : a*(Q+1) = b*(Y+1)) (suff : r ≤ 5*(s*p)) :
    3*(Q+1) + 14 < 16*(b*s*m) := by
  have hap : 0 < a*p := mul_pos (by linarith) (by linarith)
  have h1 : a*p*(3*(Q+1)) = 3*b*(a*r*m - 1 + p) := by
    linear_combination (3*p)*chain - (3*b)*eqn
  have h2 : a*r*m ≤ a*(5*(s*p))*m := by
    have hh := mul_le_mul_of_nonneg_left suff (by linarith : (0:ℤ) ≤ a)
    exact mul_le_mul_of_nonneg_right hh (by linarith)
  have h3 : 3*b*(a*r*m) ≤ 3*b*(a*(5*(s*p))*m) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hsm : 16 ≤ s*m := by nlinarith
  have habp : 0 ≤ a*b*p := by
    have hh := mul_pos (mul_pos (show (0:ℤ) < a by linarith) (show (0:ℤ) < b by linarith))
      (show (0:ℤ) < p by linarith)
    exact hh.le
  have h4 : 16*(a*b*p) ≤ (s*m)*(a*b*p) := mul_le_mul_of_nonneg_right hsm habp
  have hq : 0 ≤ p*(16*a-3) := mul_nonneg (by linarith) (by linarith)
  have h5 : p*(16*a-3) ≤ b*(p*(16*a-3)) := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) hq]
  have h6 : 3*p ≤ a*p := by nlinarith
  refine lt_of_mul_lt_mul_left ?_ hap.le
  nlinarith [h1, h3, h4, h5, h6]

/-- Sufficient budget: if `3^(n-j) ≤ 5*2^(n-j+h)`, the landing `Q` of the chain
satisfies `3(Q+1) < 16X - 14` for `X = 2^n m`. -/
theorem budget {j n m h Y Q : ℕ} (hj : 1 ≤ j) (hn : j + 4 ≤ n) (eqn : 3^n*m = 1 + 2^h*Y)
    (chain : 3^j*(Q+1) = 2^j*(Y+1)) (suff : 3^(n-j) ≤ 5*2^(n-j+h)) :
    3*(Q+1) < 16*(2^n*m) - 14 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = j + N := ⟨n - j, by omega⟩
  rw [show j + N - j = N by omega] at suff
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [Nat.mul_zero] at eqn
      omega
    · exact h0
  have hs : 16 ≤ 2^N :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 4 ≤ N by omega))
  have ha : 3 ≤ 3^j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
  have hb : 1 ≤ 2^j := Nat.one_le_two_pow
  have hp : 1 ≤ 2^h := Nat.one_le_two_pow
  have eqn' : (3:ℤ)^j*3^N*m = 1 + 2^h*Y := by
    have e := eqn
    rw [pow_add] at e
    exact_mod_cast e
  have suff' : (3:ℤ)^N ≤ 5*(2^N*2^h) := by
    have e := suff
    rw [pow_add] at e
    exact_mod_cast e
  have key := budget_core ((3:ℤ)^j) (2^j) (2^h) (2^N) (3^N) m Q Y
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp)
    (by exact_mod_cast hs) (by exact_mod_cast hm) eqn' (by exact_mod_cast chain) suff'
  have keyN : 3*(Q+1) + 14 < 16*(2^(j+N)*m) := by
    rw [pow_add]
    exact_mod_cast key
  omega

/-- The two requested examples satisfy the congruence half of the criterion. -/
theorem example_j1_h36 : (2:ℤ)^36*(2^1 - 3^(1+2)) ≡ 2^1 [ZMOD 3^(1+4)] := by
  unfold Int.ModEq
  norm_num

theorem example_j2_h54 : (2:ℤ)^54*(2^2 - 3^(2+2)) ≡ 2^2 [ZMOD 3^(2+4)] := by
  unfold Int.ModEq
  norm_num

#print axioms chain_iff
#print axioms admission
#print axioms budget
#print axioms example_j1_h36
#print axioms example_j2_h54
end CollatzConjecture.TriplingInverseChainAdmission
