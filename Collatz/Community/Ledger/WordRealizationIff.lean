import Mathlib

/-! [lean-i] lean-a46247919f04 word realization iff (n-1b786850a0):
for a word W : List Bool (true = odd step), with d(W) = number of
true, c([]) = 0, c(false::W) = 2*c(W), c(true::W) = 3^(d W) + 2*c(W),
T n = n/2 if n even else (3n+1)/2, and realizes x W meaning the
parity word of the T-orbit of x begins with W:
  realizes x W ↔ (3^(d W) * x + c W) % 2^(W.length) = 0.
Abstract word arithmetic only; no Step/S/Q(B) claim, Collatz not
proved. Consumer: thinking-c bridge item (e), e=0 sibling join. -/

namespace CollatzConjecture.WordRealization

def dcount : List Bool → ℕ
  | [] => 0
  | true :: W => dcount W + 1
  | false :: W => dcount W

def cval : List Bool → ℕ
  | [] => 0
  | false :: W => 2 * cval W
  | true :: W => 3 ^ dcount W + 2 * cval W

def Tstep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def realizes : ℕ → List Bool → Prop
  | _, [] => True
  | x, b :: W => (b = decide (x % 2 = 1)) ∧ realizes (Tstep x) W

lemma dvd_pow_succ_two_mul {len N : ℕ} :
    2 ^ (len + 1) ∣ 2 * N ↔ 2 ^ len ∣ N := by
  rw [pow_succ']
  exact Nat.mul_dvd_mul_iff_left (by norm_num)

lemma not_mod_pow_succ_eq_zero_of_odd {len N : ℕ} (h : Odd N) :
    N % 2 ^ (len + 1) ≠ 0 := by
  intro hm
  have hdvd : 2 ^ (len + 1) ∣ N := Nat.dvd_iff_mod_eq_zero.2 hm
  have h2 : 2 ∣ N :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_add_left 1 len)) hdvd
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm2⟩ := h2
  omega

theorem realizes_iff (W : List Bool) (x : ℕ) :
    realizes x W ↔ (3 ^ dcount W * x + cval W) % 2 ^ W.length = 0 := by
  induction W generalizing x with
  | nil => simp [realizes, dcount, cval, Nat.mod_one]
  | cons b W ih =>
    cases b with
    | false =>
      have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hmod with hx | hx
      · have hT : Tstep x = x / 2 := by simp [Tstep, hx]
        have hhead : (false = decide (x % 2 = 1)) = True := by simp [hx]
        have hnum : 3 ^ dcount W * x + 2 * cval W
            = 2 * (3 ^ dcount W * (x / 2) + cval W) := by
          have hxe : x = 2 * (x / 2) := by omega
          conv_lhs => rw [hxe]
          ring
        simp only [realizes, dcount, cval, List.length_cons, hhead,
          true_and, hT]
        rw [hnum, ← Nat.dvd_iff_mod_eq_zero, dvd_pow_succ_two_mul,
          Nat.dvd_iff_mod_eq_zero]
        exact ih (x / 2)
      · have hhead : ¬ (false = decide (x % 2 = 1)) := by simp [hx]
        have hodd : Odd (3 ^ dcount W * x + 2 * cval W) := by
          have h3 : Odd (3 ^ dcount W) := Odd.pow ⟨1, rfl⟩
          have hxo : Odd x := Nat.odd_iff.2 hx
          obtain ⟨a, ha⟩ := h3.mul hxo; exact ⟨a + cval W, by omega⟩
        simp only [realizes, dcount, cval, List.length_cons, hhead,
          false_and]
        exact ⟨fun h => h.elim, fun h =>
          absurd h (not_mod_pow_succ_eq_zero_of_odd hodd)⟩
    | true =>
      have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hmod with hx | hx
      · have hhead : ¬ (true = decide (x % 2 = 1)) := by simp [hx]
        have hodd : Odd (3 ^ (dcount W + 1) * x
            + (3 ^ dcount W + 2 * cval W)) := by
          have hxe : Even x := Nat.even_iff.2 hx
          have h1 : Even (3 ^ (dcount W + 1) * x) := hxe.mul_left _
          have h2 : Odd (3 ^ dcount W + 2 * cval W) :=
            (Odd.pow ⟨1, rfl⟩).add_even ⟨cval W, by ring⟩
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a + b, by omega⟩
        simp only [realizes, dcount, cval, List.length_cons, hhead,
          false_and]
        exact ⟨fun h => h.elim, fun h =>
          absurd h (not_mod_pow_succ_eq_zero_of_odd hodd)⟩
      · have hT : Tstep x = (3 * x + 1) / 2 := by
          simp [Tstep, hx]
        have hhead : (true = decide (x % 2 = 1)) = True := by simp [hx]
        have h2T : 2 * Tstep x = 3 * x + 1 := by rw [hT]; omega
        have hnum : 3 ^ (dcount W + 1) * x + (3 ^ dcount W + 2 * cval W)
            = 2 * (3 ^ dcount W * Tstep x + cval W) := by
          have h := congrArg (fun t => 3 ^ dcount W * t) h2T
          have hpow : 3 ^ (dcount W + 1) = 3 ^ dcount W * 3 := by
            rw [pow_succ]
          rw [hpow]
          linear_combination -h
        simp only [realizes, dcount, cval, List.length_cons, hhead,
          true_and]
        rw [hnum, ← Nat.dvd_iff_mod_eq_zero, dvd_pow_succ_two_mul,
          Nat.dvd_iff_mod_eq_zero]
        exact ih (Tstep x)

end CollatzConjecture.WordRealization
