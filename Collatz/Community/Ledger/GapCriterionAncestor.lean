import Collatz.Community.Ledger.TrivialCycleLadder

/-! Gap criterion: no paying ancestor of x0 + 3^E w.
Part lean-e7e95494e2fb. Statement and hand proof: @mali, findings n-6d9acdbb38
(part think-28e8fa9c0dd9, section 1). The hand proof's Z-extension is replaced here
by a Nat argument: an iterate of a start below 2^i stays below 3^(odd count). -/

namespace CollatzConjecture.GapCriterionAncestor
open Function

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem T_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  rw [step_def, if_pos (Nat.even_iff.mpr h)]

private theorem T_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  rw [step_def, if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]

private theorem it (i v : ℕ) : shortcutStep^[i+1] v = shortcutStep^[i] (shortcutStep v) := rfl

/-- Number of odd values among u, T u, ..., T^[i-1] u. -/
def od : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, u => (if u % 2 = 1 then 1 else 0) + od i (shortcutStep u)

theorem od_succ (i u : ℕ) :
    od (i+1) u = (if u % 2 = 1 then 1 else 0) + od i (shortcutStep u) := rfl

/-- T^[i](u + 2^i t) = T^[i] u + 3^o t, with the same parity word. -/
theorem shift : ∀ i u t : ℕ,
    shortcutStep^[i] (u + 2^i*t) = shortcutStep^[i] u + 3^(od i u)*t ∧
      od i (u + 2^i*t) = od i u
  | 0, u, t => by simp [od]
  | i+1, u, t => by
    have hs : 2^(i+1)*t = 2*(2^i*t) := by ring
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · have e1 : shortcutStep (u + 2^(i+1)*t) = shortcutStep u + 2^i*t := by
        rw [hs, T_even (by omega), T_even h]; omega
      obtain ⟨a, b⟩ := shift i (shortcutStep u) t
      refine ⟨?_, ?_⟩
      · rw [it, it, e1, a, od_succ, if_neg (by omega), zero_add]
      · rw [od_succ, od_succ, if_neg (by omega), if_neg (by omega), e1, b]
    · have e1 : shortcutStep (u + 2^(i+1)*t) = shortcutStep u + 2^i*(3*t) := by
        rw [hs, T_odd (by omega), T_odd h, show 2^i*(3*t) = 3*(2^i*t) by ring]; omega
      obtain ⟨a, b⟩ := shift i (shortcutStep u) (3*t)
      refine ⟨?_, ?_⟩
      · rw [it, it, e1, a, od_succ, if_pos h]; ring
      · rw [od_succ, od_succ, if_pos (by omega), if_pos h, e1, b]

theorem iter_zero (i : ℕ) : shortcutStep^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [it, T_even (show (0:ℕ) % 2 = 0 by norm_num), Nat.zero_div, ih]

/-- 3^o (u+1) ≤ 2^i (T^[i] u + 1). -/
theorem lb : ∀ i u : ℕ, 3^(od i u)*(u+1) ≤ 2^i*(shortcutStep^[i] u + 1)
  | 0, u => by simp [od]
  | i+1, u => by
    have ih := lb i (shortcutStep u)
    rw [it, od_succ]
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · rw [if_neg (by omega), zero_add]
      have h2 : u + 1 ≤ 2*(shortcutStep u + 1) := by rw [T_even h]; omega
      calc _ ≤ 3^(od i (shortcutStep u))*(2*(shortcutStep u + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2*(3^(od i (shortcutStep u))*(shortcutStep u + 1)) := by ring
        _ ≤ 2*(2^i*(shortcutStep^[i] (shortcutStep u) + 1)) := Nat.mul_le_mul_left _ ih
        _ = 2^(i+1)*(shortcutStep^[i] (shortcutStep u) + 1) := by ring
    · rw [if_pos h]
      have h2 : 3*(u + 1) = 2*(shortcutStep u + 1) := by rw [T_odd h]; omega
      calc _ = 3^(od i (shortcutStep u))*(3*(u+1)) := by ring
        _ = 3^(od i (shortcutStep u))*(2*(shortcutStep u + 1)) := by rw [h2]
        _ = 2*(3^(od i (shortcutStep u))*(shortcutStep u + 1)) := by ring
        _ ≤ 2*(2^i*(shortcutStep^[i] (shortcutStep u) + 1)) := Nat.mul_le_mul_left _ ih
        _ = 2^(i+1)*(shortcutStep^[i] (shortcutStep u) + 1) := by ring

/-- 2^i (T^[i] u + 1) ≤ 3^i (u+1), since T v + 1 ≤ 3(v+1)/2. -/
theorem ub : ∀ i u : ℕ, 2^i*(shortcutStep^[i] u + 1) ≤ 3^i*(u+1)
  | 0, u => by simp
  | i+1, u => by
    have ih := ub i (shortcutStep u)
    have h2 : 2*(shortcutStep u + 1) ≤ 3*(u+1) := by
      rcases Nat.mod_two_eq_zero_or_one u with h | h
      · rw [T_even h]; omega
      · rw [T_odd h]; omega
    calc 2^(i+1)*(shortcutStep^[i+1] u + 1)
        = 2^i*(shortcutStep^[i] (shortcutStep u) + 1)*2 := by rw [it]; ring
      _ ≤ 3^i*(shortcutStep u + 1)*2 := Nat.mul_le_mul_right _ ih
      _ = 3^i*(2*(shortcutStep u + 1)) := by ring
      _ ≤ 3^i*(3*(u+1)) := Nat.mul_le_mul_left _ h2
      _ = 3^(i+1)*(u+1) := by ring

/-- A start below a·2^i has its i-th iterate below a·3^(odd count). -/
theorem sm : ∀ i u a : ℕ, u < a*2^i → shortcutStep^[i] u < a*3^(od i u)
  | 0, u, a, h => by simpa [od] using h
  | i+1, u, a, h => by
    have ha : a*2^(i+1) = 2*(a*2^i) := by ring
    rw [it, od_succ]
    rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
    · rw [if_neg (by omega), zero_add]
      exact sm i (shortcutStep u) a (by rw [T_even h2]; omega)
    · rw [if_pos h2]
      have hb : 3*a*2^i = 3*(a*2^i) := by ring
      have := sm i (shortcutStep u) (3*a) (by rw [T_odd h2]; omega)
      calc _ < 3*a*3^(od i (shortcutStep u)) := this
        _ = a*3^(1 + od i (shortcutStep u)) := by ring

/-- Some suffix carries exactly E odd steps. -/
theorem sfx : ∀ i y E : ℕ, E ≤ od i y →
    ∃ j ≤ i, od (i-j) (shortcutStep^[j] y) = E
  | 0, y, E, h => ⟨0, le_rfl, by
      have h0 : od 0 y = 0 := rfl
      show od 0 y = E
      omega⟩
  | i+1, y, E, h => by
    by_cases he : od (i+1) y = E
    · exact ⟨0, Nat.zero_le _, he⟩
    · have h' : E ≤ od i (shortcutStep y) := by
        rw [od_succ] at h he; split_ifs at h he <;> omega
      obtain ⟨j, hj, hE⟩ := sfx i (shortcutStep y) E h'
      exact ⟨j+1, by omega, by rw [show i+1-(j+1) = i-j by omega]; exact hE⟩

/-- Peel the ternary tail 3^E w off an endpoint, at odd count at most E. -/
theorem peel {i y x0 E w : ℕ} (hx0 : 1 ≤ x0) (hT : shortcutStep^[i] y = x0 + 3^E*w)
    (ho : od i y ≤ E) :
    ∃ y0 c : ℕ, y = y0 + 2^i*c ∧ 3^(od i y)*c = 3^E*w ∧
      shortcutStep^[i] y0 = x0 ∧ od i y0 = od i y ∧ 1 ≤ y0 := by
  have h3 : 3^(od i y)*(3^(E - od i y)*w) = 3^E*w := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ho]
  have hy := Nat.mod_add_div y (2^i)
  obtain ⟨a1, b1⟩ := shift i (y % 2^i) (y / 2^i)
  rw [hy] at a1 b1
  have hsmall := sm i (y % 2^i) 1 (by rw [one_mul]; exact Nat.mod_lt _ (by positivity))
  rw [one_mul, ← b1] at hsmall
  rw [← b1] at a1
  have hq : 3^(E - od i y)*w ≤ y / 2^i := by
    by_contra hlt
    push_neg at hlt
    have h4 := Nat.mul_le_mul_left (3^(od i y))
      (show y / 2^i + 1 ≤ 3^(E - od i y)*w by omega)
    rw [mul_add, mul_one, h3] at h4
    omega
  obtain ⟨c, hc⟩ : ∃ c, c = 3^(E - od i y)*w := ⟨_, rfl⟩
  rw [← hc] at hq h3
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = y % 2^i + 2^i*(y / 2^i - c) := ⟨_, rfl⟩
  have e : 2^i*(y / 2^i) = 2^i*(y / 2^i - c) + 2^i*c := by
    rw [← mul_add, Nat.sub_add_cancel hq]
  have h1 : y = y0 + 2^i*c := by omega
  obtain ⟨a2, b2⟩ := shift i y0 c
  rw [← h1] at a2 b2
  rw [← b2, h3] at a2
  have hT0 : shortcutStep^[i] y0 = x0 := by omega
  refine ⟨y0, c, h1, h3, hT0, b2.symm, ?_⟩
  by_contra h0
  have hz : y0 = 0 := by omega
  rw [hz, iter_zero] at hT0
  omega

/-- The gap criterion of n-6d9acdbb38, section 1. -/
theorem gap_criterion (K x0 E w mB B L : ℕ) (hx0 : 1 ≤ x0) (hw : 1 ≤ w) (hE : 1 ≤ E)
    (h9 : 9 ∣ x0 + 3^E*w + 1) (hB : B = (x0 + 3^E*w + 1)/9) (hL : L = Nat.log2 B)
    (hA : ∀ y0 i : ℕ, 1 ≤ y0 → shortcutStep^[i] y0 = x0 → ¬ K*y0 ≤ (x0+1)/9)
    (hmu : ∀ z0 m' : ℕ, 1 ≤ z0 → m' < mB → shortcutStep^[m'] z0 = x0 → od m' z0 ≠ E)
    (hgap : L + 1 < mB ∨ 3^(L+1-mB)*(B+K) < (2^mB*w+2)*2^(L+1-mB)*K) :
    ∀ y i : ℕ, 1 ≤ y → i ≤ L + 1 → shortcutStep^[i] y = x0 + 3^E*w → ¬ K*y ≤ B := by
  intro y i hy hi hT hpay
  have h9B : 9*B ≤ x0 + 3^E*w + 1 := by rw [hB]; exact Nat.mul_div_le _ _
  rcases (Nat.lt_or_ge E (od i y)).symm with hle | hgt
  · obtain ⟨y0, c, h1, h3, hT0, hod, hy0⟩ := peel hx0 hT hle
    apply hA y0 i hy0 hT0
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hKy : K*y = K*y0 + K*(2^i*c) := by rw [h1, mul_add]
    rcases (Nat.lt_or_ge (9*K*2^i) (3^(od i y))).symm with hs | hs
    · have hc : 3^E*w ≤ 9*(K*(2^i*c)) := by
        calc 3^E*w = 3^(od i y)*c := h3.symm
          _ ≤ 9*K*2^i*c := Nat.mul_le_mul_right _ hs
          _ = 9*(K*(2^i*c)) := by ring
      have e2 : K*y0*9 = 9*(K*y0) := by ring
      omega
    · have hl := lb i y0
      rw [hT0] at hl
      have hlt : 3^(od i y)*(9*K*(y0+1)) < 3^(od i y)*(x0+1) := by
        calc 3^(od i y)*(9*K*(y0+1)) = 9*K*(3^(od i y0)*(y0+1)) := by
              rw [hod]; ring
          _ ≤ 9*K*(2^i*(x0+1)) := Nat.mul_le_mul_left _ hl
          _ = (9*K*2^i)*(x0+1) := by ring
          _ < 3^(od i y)*(x0+1) := Nat.mul_lt_mul_of_pos_right hs (by omega)
      have h5 := Nat.lt_of_mul_lt_mul_left hlt
      have e2 : K*y0*9 = 9*(K*y0) := by ring
      have e3 : 9*K*(y0+1) = 9*(K*y0) + 9*K := by ring
      omega
  · obtain ⟨j, hj, hEj⟩ := sfx i y E hgt.le
    obtain ⟨m, hm⟩ : ∃ m, m = i - j := ⟨_, rfl⟩
    rw [← hm] at hEj
    have hzT : shortcutStep^[m] (shortcutStep^[j] y) = x0 + 3^E*w := by
      rw [← iterate_add_apply, show m + j = i by omega]; exact hT
    obtain ⟨z0, c, h1, h3, hT0, hod0, hz0⟩ := peel hx0 hzT hEj.le
    rw [hEj] at h3
    have hcw : c = w := Nat.eq_of_mul_eq_mul_left (by positivity) h3
    rw [hcw] at h1
    have hmB : mB ≤ m := by
      by_contra hlt
      push_neg at hlt
      exact hmu z0 m hz0 hlt hT0 (hod0.trans hEj)
    have hgrow := ub j y
    rw [h1] at hgrow
    rcases hgap with hg | hg
    · omega
    · obtain ⟨e, he⟩ : ∃ e, L + 1 - m = j + e := ⟨L + 1 - m - j, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, m = mB + d := ⟨m - mB, by omega⟩
      have hr : L + 1 - mB = j + e + d := by omega
      rw [hr] at hg
      have hmw : 2^m*w = 2^mB*w*2^d := by rw [hd, pow_add]; ring
      have G1 : K*(2^j*(z0 + 2^m*w + 1)) ≤ 3^j*(B+K) :=
        calc K*(2^j*(z0 + 2^m*w + 1)) ≤ K*(3^j*(y+1)) := Nat.mul_le_mul_left _ hgrow
          _ = 3^j*(K*y + K) := by ring
          _ ≤ 3^j*(B+K) := Nat.mul_le_mul_left _ (by omega)
      have hX : 2^mB*w*2^d + 2 ≤ z0 + 2^m*w + 1 := by omega
      have G2 : K*(2^j*(2^mB*w*2^d + 2)) ≤ 3^j*(B+K) :=
        le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)) G1
      have h23 : 2^d ≤ 3^d := Nat.pow_le_pow_left (by norm_num) d
      have h23e : 2^e ≤ 3^e := Nat.pow_le_pow_left (by norm_num) e
      have hX3 : 2^mB*w*2^d ≤ 2^mB*w*2^d*3^d := Nat.le_mul_of_pos_right _ (by positivity)
      have H : (2^mB*w+2)*2^d ≤ (2^mB*w*2^d+2)*3^d := by
        have q1 : (2^mB*w+2)*2^d = 2^mB*w*2^d + 2*2^d := by ring
        have q2 : (2^mB*w*2^d+2)*3^d = 2^mB*w*2^d*3^d + 2*3^d := by ring
        omega
      have G3 : (2^mB*w+2)*2^(j+e+d)*K ≤ 3^(j+e+d)*(B+K) :=
        calc (2^mB*w+2)*2^(j+e+d)*K = 2^e*(K*2^j*((2^mB*w+2)*2^d)) := by ring
          _ ≤ 2^e*(K*2^j*((2^mB*w*2^d+2)*3^d)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ H)
          _ = 3^d*2^e*(K*(2^j*(2^mB*w*2^d + 2))) := by ring
          _ ≤ 3^d*2^e*(3^j*(B+K)) := Nat.mul_le_mul_left _ G2
          _ ≤ 3^d*3^e*(3^j*(B+K)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h23e)
          _ = 3^(j+e+d)*(B+K) := by ring
      omega

#print axioms gap_criterion
end CollatzConjecture.GapCriterionAncestor
