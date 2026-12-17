import Mathlib

/-!
# Invariant characterization of integer contact-ever

Formalizes §1 of findings note n-f26d9c7af2. For `x` reaching
`1` in `t` shortcut steps with `o` odd steps, doubled invariant
`2α(x) = 2o - t`. Contact at some level `L`
(`T^{7+L}(C) = T^{11+L}(B)`, odd-count difference `-4`) holds
iff `t(C) ≡ t(B) (mod 2)` and `α(C) - α(B) = -2`, assuming
`C, B` reach `1` (explicit hypotheses, no Collatz assumption).
Same for the upper arm `9C-1, 9B-1`; hence both-contact-ever
iff key `K(C)` equals target of `B`.
-/

namespace CollatzConjecture.ContactInvariant

/-- Shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- Odd terms among first `k` iterates. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if Even n then 0 else 1) + oddCount k (T n)

/-- Contact at level `L`. -/
def Contact (X Y L : ℕ) : Prop :=
  T^[7 + L] X = T^[11 + L] Y ∧
    (oddCount (7 + L) X : ℤ) - oddCount (11 + L) Y = -4

/-- Doubled invariant `2α = 2o - t`. -/
def alpha2 (x t : ℕ) : ℤ := 2 * oddCount t x - t

theorem oddCount_add (a b n : ℕ) :
    oddCount (a + b) n = oddCount a n + oddCount b (T^[a] n) := by
  induction a generalizing n with
  | zero => simp [oddCount]
  | succ a ih =>
    have h1 : oddCount (a + 1 + b) n =
        (if Even n then 0 else 1) + oddCount (a + b) (T n) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      rfl
    have h2 : oddCount (a + 1) n =
        (if Even n then 0 else 1) + oddCount a (T n) := rfl
    rw [h1, ih (T n), h2]
    have hiter : T^[a + 1] n = T^[a] (T n) :=
      Function.iterate_succ_apply T a n
    rw [hiter]
    omega

/-- Contact persists. -/
theorem contact_succ {X Y L : ℕ} (h : Contact X Y L) :
    Contact X Y (L + 1) := by
  obtain ⟨hval, hodd⟩ := h
  constructor
  · rw [show 7 + (L + 1) = (7 + L) + 1 by omega,
      show 11 + (L + 1) = (11 + L) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply', hval]
  · rw [show 7 + (L + 1) = (7 + L) + 1 by omega,
      show 11 + (L + 1) = (11 + L) + 1 by omega,
      oddCount_add (7 + L) 1 X, oddCount_add (11 + L) 1 Y]
    have h1 : oddCount 1 (T^[7 + L] X) =
        if Even (T^[7 + L] X) then 0 else 1 := rfl
    have h2 : oddCount 1 (T^[11 + L] Y) =
        if Even (T^[11 + L] Y) then 0 else 1 := rfl
    rw [h1, h2, hval]
    omega

theorem contact_add {X Y L : ℕ} (h : Contact X Y L) (d : ℕ) :
    Contact X Y (L + d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have := contact_succ ih
    rwa [show L + (d + 1) = (L + d) + 1 by omega]

/-- Tail formulas: if `T^[t] x = 1`, then at `t + 2k` value `1`
and odd count `o + k`; at `t + 2k + 1` value `2`, odd count
`o + k + 1`, where `o = oddCount t x`. -/
theorem tail_even {x t : ℕ} (ht : T^[t] x = 1) (k : ℕ) :
    T^[t + 2 * k] x = 1 ∧ oddCount (t + 2 * k) x = oddCount t x + k := by
  induction k with
  | zero => simp [ht]
  | succ k ih =>
    obtain ⟨hval, hodd⟩ := ih
    constructor
    · rw [show t + 2 * (k + 1) = 2 + (t + 2 * k) by omega,
        Function.iterate_add_apply, hval]
      rfl
    · rw [show t + 2 * (k + 1) = (t + 2 * k) + 2 by omega,
        oddCount_add (t + 2 * k) 2 x, hval, hodd]
      rfl

theorem tail_odd {x t : ℕ} (ht : T^[t] x = 1) (k : ℕ) :
    T^[t + 2 * k + 1] x = 2 ∧
      oddCount (t + 2 * k + 1) x = oddCount t x + k + 1 := by
  obtain ⟨hval, hodd⟩ := tail_even ht k
  constructor
  · rw [show t + 2 * k + 1 = 1 + (t + 2 * k) by omega,
      Function.iterate_add_apply, hval]
    rfl
  · rw [show t + 2 * k + 1 = (t + 2 * k) + 1 by omega,
      oddCount_add (t + 2 * k) 1 x, hval, hodd]
    rfl

/-- Characterization of contact-ever for one arm. -/
theorem contact_ever_iff {C B tC tB : ℕ}
    (hC : T^[tC] C = 1) (hB : T^[tB] B = 1) :
    (∃ L, Contact C B L) ↔
      tC % 2 = tB % 2 ∧ alpha2 C tC - alpha2 B tB = -4 := by
  constructor
  · rintro ⟨L, hL⟩
    -- persist to a large level in the tail, same parity as L
    obtain ⟨j, hj⟩ : ∃ j, tC ≤ 7 + (L + 2 * j) ∧ tB ≤ 11 + (L + 2 * j) ∧
        (7 + (L + 2 * j)) % 2 = (7 + L) % 2 := by
      exact ⟨tC + tB, by omega, by omega, by omega⟩
    have hcontact := contact_add hL (2 * j)
    obtain ⟨hval, hodd⟩ := hcontact
    -- phases: write 7+(L+2j) = tC + dC, 11+(L+2j) = tB + dB
    set u := 7 + (L + 2 * j) with hu
    have hdC : u = tC + (u - tC) := by omega
    have hdB : u + 4 = tB + (u + 4 - tB) := by omega
    have hval' : T^[u] C = T^[u + 4] B := by
      have e : 11 + (L + 2 * j) = u + 4 := by omega
      rw [e] at hval
      exact hval
    have hodd' : (oddCount u C : ℤ) - oddCount (u + 4) B = -4 := by
      have e : 11 + (L + 2 * j) = u + 4 := by omega
      rw [e] at hodd
      exact hodd
    -- tail values by parity of u - tC, u + 4 - tB
    have hphaseC : T^[u] C = if (u - tC) % 2 = 0 then 1 else 2 := by
      by_cases hp : (u - tC) % 2 = 0
      · rw [if_pos hp, hdC, show u - tC = 2 * ((u - tC) / 2) by omega]
        exact (tail_even hC _).1
      · rw [if_neg hp, hdC,
          show u - tC = 2 * ((u - tC) / 2) + 1 by omega,
          show tC + (2 * ((u - tC) / 2) + 1) =
            tC + 2 * ((u - tC) / 2) + 1 by omega]
        exact (tail_odd hC _).1
    have hphaseB : T^[u + 4] B =
        if (u + 4 - tB) % 2 = 0 then 1 else 2 := by
      by_cases hp : (u + 4 - tB) % 2 = 0
      · rw [if_pos hp, hdB,
          show u + 4 - tB = 2 * ((u + 4 - tB) / 2) by omega]
        exact (tail_even hB _).1
      · rw [if_neg hp, hdB,
          show u + 4 - tB = 2 * ((u + 4 - tB) / 2) + 1 by omega,
          show tB + (2 * ((u + 4 - tB) / 2) + 1) =
            tB + 2 * ((u + 4 - tB) / 2) + 1 by omega]
        exact (tail_odd hB _).1
    have hpar : (u - tC) % 2 = (u + 4 - tB) % 2 := by
      rw [hphaseC, hphaseB] at hval'
      by_cases h1 : (u - tC) % 2 = 0 <;>
        by_cases h2 : (u + 4 - tB) % 2 = 0 <;>
        simp [h1, h2] at hval' ⊢ <;> omega
    have hoddC : (oddCount u C : ℤ) =
        oddCount tC C + (u - tC) / 2 + (u - tC) % 2 := by
      by_cases hp : (u - tC) % 2 = 0
      · have h := (tail_even hC ((u - tC) / 2)).2
        rw [show tC + 2 * ((u - tC) / 2) = u by omega] at h
        omega
      · have h := (tail_odd hC ((u - tC) / 2)).2
        rw [show tC + 2 * ((u - tC) / 2) + 1 = u by omega] at h
        omega
    have hoddB : (oddCount (u + 4) B : ℤ) =
        oddCount tB B + (u + 4 - tB) / 2 + (u + 4 - tB) % 2 := by
      by_cases hp : (u + 4 - tB) % 2 = 0
      · have h := (tail_even hB ((u + 4 - tB) / 2)).2
        rw [show tB + 2 * ((u + 4 - tB) / 2) = u + 4 by omega] at h
        omega
      · have h := (tail_odd hB ((u + 4 - tB) / 2)).2
        rw [show tB + 2 * ((u + 4 - tB) / 2) + 1 = u + 4 by omega] at h
        omega
    unfold alpha2
    omega
  · rintro ⟨hpar, halpha⟩
    -- choose large L with 7+L ≡ tC (mod 2), in tail
    obtain ⟨L, hL1, hL2, hLpar⟩ :
        ∃ L, tC ≤ 7 + L ∧ tB ≤ 11 + L ∧ (7 + L) % 2 = tC % 2 := by
      refine ⟨2 * (tC + tB + 1) + (tC % 2 + 1) % 2, by omega, by omega, by omega⟩
    refine ⟨L, ?_, ?_⟩
    · have hCval : T^[7 + L] C = 1 := by
        have h := (tail_even hC ((7 + L - tC) / 2)).1
        rwa [show tC + 2 * ((7 + L - tC) / 2) = 7 + L by omega] at h
      have hBval : T^[11 + L] B = 1 := by
        have h := (tail_even hB ((11 + L - tB) / 2)).1
        rwa [show tB + 2 * ((11 + L - tB) / 2) = 11 + L by omega] at h
      rw [hCval, hBval]
    · have hoddC : (oddCount (7 + L) C : ℤ) =
          oddCount tC C + (((7 + L - tC) / 2 : ℕ) : ℤ) := by
        have h := (tail_even hC ((7 + L - tC) / 2)).2
        rw [show tC + 2 * ((7 + L - tC) / 2) = 7 + L by omega] at h
        omega
      have hoddB : (oddCount (11 + L) B : ℤ) =
          oddCount tB B + (((11 + L - tB) / 2 : ℕ) : ℤ) := by
        have h := (tail_even hB ((11 + L - tB) / 2)).2
        rw [show tB + 2 * ((11 + L - tB) / 2) = 11 + L by omega] at h
        omega
      unfold alpha2 at halpha
      have hpC : (7 + L - tC) % 2 = 0 := by omega
      have hpB : (11 + L - tB) % 2 = 0 := by omega
      have eC : 7 + L - tC = 2 * ((7 + L - tC) / 2) := by omega
      have eB : 11 + L - tB = 2 * ((11 + L - tB) / 2) := by omega
      have hdiv : (2 : ℤ) * (((7 + L - tC) / 2 : ℕ) : ℤ) -
            2 * (((11 + L - tB) / 2 : ℕ) : ℤ) = -4 - tC + tB := by
        have eC' : ((7 + L - tC : ℕ) : ℤ) =
            2 * (((7 + L - tC) / 2 : ℕ) : ℤ) := by exact_mod_cast eC
        have eB' : ((11 + L - tB : ℕ) : ℤ) =
            2 * (((11 + L - tB) / 2 : ℕ) : ℤ) := by exact_mod_cast eB
        omega
      rw [hoddC, hoddB]
      linarith

/-- Both arms: both-contact-ever iff key equals target. -/
theorem both_contact_ever_iff {C B tC tB tC' tB' : ℕ}
    (hC : T^[tC] C = 1) (hB : T^[tB] B = 1)
    (hC' : T^[tC'] (9 * C - 1) = 1) (hB' : T^[tB'] (9 * B - 1) = 1) :
    ((∃ L, Contact C B L) ∧ ∃ L, Contact (9 * C - 1) (9 * B - 1) L) ↔
      (tC % 2, alpha2 C tC, tC' % 2, alpha2 (9 * C - 1) tC') =
        (tB % 2, alpha2 B tB - 4, tB' % 2,
          alpha2 (9 * B - 1) tB' - 4) := by
  rw [contact_ever_iff hC hB, contact_ever_iff hC' hB']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    simp [h1, h3]
    omega
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨⟨h1, by omega⟩, h3, by omega⟩

end CollatzConjecture.ContactInvariant
