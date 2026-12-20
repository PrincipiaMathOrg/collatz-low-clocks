/-
Arithmetic core of the sixty-fold external transpose in kelvinleung's
findings n-d4ded331ba (part lean-f69a66deac13).

For `B = 82 + 576 * 2^23 * t` with `3^302 ∣ 16141 * B - 1930`, iterating
`next b = b + (16141 * b - 1930) / 243` sixty times gives `C` with
`2^360 * B ≤ C`, `iter 840 C = B` and `iter 840 (9 * C - 1) = 9 * B - 1`.
Hence `Q C ↔ Q B` for every shortcut-invariant predicate.

The Source premise, the phase/Guard/previous-fee facts at `C`, the
Supports transfer, `budget_iff`, `failed_retains`, the tie-break theorem
and the two-gate contact certificate are explicit hypotheses of the
abstract consumer `strict_inversion_of_interfaces`; they are not proved
here.  No callback is discharged.
-/

import Mathlib.Tactic.Ring

namespace BridgeStrictInversionCore

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount n (T x)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter m (iter n x) := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
      have h : m + (n + 1) = (m + n) + 1 := by omega
      rw [h]
      show iter (m + n) (T x) = iter m (iter n (T x))
      exact ih (x := T x)

theorem iter_add_pow (n a t : Nat) :
    iter n (a + 2 ^ n * t) = iter n a + 3 ^ oddCount n a * t := by
  induction n generalizing a t with
  | zero => simp [iter, oddCount]
  | succ n ih =>
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [pow_succ]; ring
      by_cases ha : a % 2 = 0
      · have hT : T (a + 2 ^ (n + 1) * t) = T a + 2 ^ n * t := by
          unfold T
          rw [hpow]
          have hpar : (a + 2 * 2 ^ n * t) % 2 = 0 := by rw [Nat.mul_assoc]; omega
          rw [if_pos hpar, if_pos ha]
          set u := 2 ^ n * t with hu
          have h1 : 2 * 2 ^ n * t = 2 * u := by rw [hu, Nat.mul_assoc]
          rw [h1]
          omega
        show iter n (T (a + 2 ^ (n + 1) * t)) = iter n (T a) + 3 ^ oddCount (n + 1) a * t
        rw [hT, ih]
        have hoc : oddCount (n + 1) a = oddCount n (T a) := by
          show (if a % 2 = 0 then 0 else 1) + oddCount n (T a) = _
          rw [if_pos ha]; omega
        rw [hoc]
      · have hT : T (a + 2 ^ (n + 1) * t) = T a + 2 ^ n * (3 * t) := by
          unfold T
          rw [hpow]
          have hpar : ¬ (a + 2 * 2 ^ n * t) % 2 = 0 := by rw [Nat.mul_assoc]; omega
          rw [if_neg hpar, if_neg ha]
          set u := 2 ^ n * t with hu
          have h1 : 2 * 2 ^ n * t = 2 * u := by rw [hu, Nat.mul_assoc]
          have h2 : 2 ^ n * (3 * t) = 3 * u := by rw [hu]; ring
          rw [h1, h2]
          omega
        show iter n (T (a + 2 ^ (n + 1) * t)) = iter n (T a) + 3 ^ oddCount (n + 1) a * t
        rw [hT, ih]
        have hoc : oddCount (n + 1) a = 1 + oddCount n (T a) := by
          show (if a % 2 = 0 then 0 else 1) + oddCount n (T a) = _
          rw [if_neg ha]
        rw [hoc, show 1 + oddCount n (T a) = oddCount n (T a) + 1 from by omega, pow_succ]
        have : 3 ^ oddCount n (T a) * (3 * t)
            = (3 ^ oddCount n (T a) * 3) * t := by
          rw [Nat.mul_assoc, Nat.mul_comm 3 t, ← Nat.mul_assoc]
        rw [this]

/-- The transpose numerator. -/
def delta (b : Nat) : Nat := 16141 * b - 1930

/-- One external transpose step. -/
def next (b : Nat) : Nat := b + delta b / 243

/-- Sixty-fold transpose, as a recursion in the number of steps. -/
def seq : Nat → Nat → Nat
  | 0, b => b
  | n + 1, b => next (seq n b)



set_option maxRecDepth 8192 in
theorem delta_next {b q : Nat} (h : delta b = 243 * q) :
    delta (next b) = 16384 * q ∧ 243 * next b = 16384 * b - 1930 := by
  have hnext : next b = b + q := by
    unfold next
    rw [h, Nat.mul_div_cancel_left q (by omega : 0 < 243)]
  constructor
  · rw [hnext]; unfold delta at h ⊢; omega
  · rw [hnext]; unfold delta at h; omega


theorem delta_c_form (i d : Nat) :
    16384 * (243 ^ (59 - i) * d) = 243 ^ (60 - (i + 1)) * (16384 * d) := by
  have hexp2 : 60 - (i + 1) = 59 - i := by omega
  rw [hexp2]; ring

theorem parametrize {b c : Nat} (hb : 82 ≤ b)
    (h : 243 * c = 16384 * b - 1930) :
    ∃ k, c = 4914 + 16384 * k ∧ b = 73 + 243 * k := by
  obtain ⟨k, r, hr, hk⟩ :
      ∃ k r, r < 16384 ∧ c = 16384 * k + r :=
    ⟨c / 16384, c % 16384, Nat.mod_lt _ (by omega),
     (Nat.div_add_mod c 16384).symm⟩
  have hr4914 : r = 4914 := by omega
  exact ⟨k, by omega, by omega⟩

theorem seq_spec (B : Nat) (hB : 82 ≤ B) (h9 : B % 9 = 1)
    (hdvd : 3 ^ 302 ∣ delta B) :
    ∀ i ≤ 60,
      82 ≤ seq i B ∧ seq i B % 9 = 1 ∧
      (∃ d, delta (seq i B) = 243 ^ (60 - i) * d ∧ 9 ∣ d) ∧
      64 ^ i * B ≤ seq i B ∧
      iter (14 * i) (seq i B) = B ∧
      iter (14 * i) (9 * seq i B - 1) = 9 * B - 1 := by
  intro i
  induction i with
  | zero =>
      intro _
      obtain ⟨e, he⟩ := hdvd
      refine ⟨hB, h9, ⟨9 * e, ?_, ⟨e, rfl⟩⟩, by simp [seq], rfl, rfl⟩
      have hpow : 3 ^ 302 = 243 ^ 60 * 9 := by decide
      show delta B = 243 ^ (60 - 0) * (9 * e)
      rw [he, hpow]
      simp only [Nat.sub_zero]
      rw [Nat.mul_assoc]
  | succ i ih =>
      intro hi
      have hi60 : i < 60 := by omega
      obtain ⟨hb82, hb9, ⟨d, hd, hd9⟩, hgrow, hcontact, hcontact9⟩ :=
        ih (by omega)
      set b := seq i B with hbdef
      set c := next b with hcdef
      -- Split off one factor 243 from the invariant.
      have hexp : 60 - i = (59 - i) + 1 := by omega
      rw [hexp, pow_succ] at hd
      -- q = delta b / 243, with delta b = 243 * q.
      set q := 243 ^ (59 - i) * d with hqdef
      have hdelta : delta b = 243 * q := by
        rw [hd]; unfold q; ring
      have hq9 : 9 ∣ q := by
        obtain ⟨d', hd'⟩ := hd9
        exact ⟨243 ^ (59 - i) * d', by rw [hqdef, hd']; ring⟩
      have hc_eq : c = b + q := by
        unfold c next
        rw [hdelta, Nat.mul_div_cancel_left q (by omega : 0 < 243)]
      have h243c : 243 * c = 16384 * b - 1930 := by
        unfold delta at hdelta
        omega
      have hc64 : 64 * b ≤ c := by omega
      have hc82 : 82 ≤ c := by omega
      have hc9 : c % 9 = 1 := by
        obtain ⟨q', hq'⟩ := hq9
        omega
      obtain ⟨k, hk, hbform⟩ := parametrize hb82 h243c
      -- One-step contacts, by affine shadowing from the base point.
      have hstep : iter 14 c = b := by
        have h1 : c = 4914 + 2 ^ 14 * k := hk
        rw [h1, iter_add_pow]
        have hbase : iter 14 4914 = 73 := by decide
        have hoc : oddCount 14 4914 = 5 := by decide
        rw [hbase, hoc, hbform]
        rfl
      have hstep9 : iter 14 (9 * c - 1) = 9 * b - 1 := by
        have h1 : 9 * c - 1 = 44225 + 2 ^ 14 * (9 * k) := by
          rw [hk]; omega
        rw [h1, iter_add_pow]
        have hbase : iter 14 44225 = 656 := by decide
        have hoc : oddCount 14 44225 = 5 := by decide
        rw [hbase, hoc, hbform]
        clear_value b c q; omega
      have hdelta_c : delta c = 243 ^ (60 - (i + 1)) * (16384 * d) := by
        have h2 : delta c = 16384 * q := (delta_next hdelta).1
        rw [h2, hqdef]
        exact delta_c_form i d
      refine ⟨hc82, hc9, ⟨16384 * d, hdelta_c, ?_⟩, ?_, ?_, ?_⟩
      · obtain ⟨d', hd'⟩ := hd9
        exact ⟨16384 * d', by rw [hd']; ring⟩
      · -- growth
        have h1 : 64 ^ (i + 1) * B = 64 * (64 ^ i * B) := by
          rw [pow_succ]; ring
        rw [h1]
        calc 64 * (64 ^ i * B) ≤ 64 * b :=
              Nat.mul_le_mul_left 64 hgrow
          _ ≤ c := hc64
      · -- lower contact composition
        have h1 : 14 * (i + 1) = 14 * i + 14 := by omega
        show iter (14 * (i + 1)) c = B
        rw [h1, iter_add, hstep]
        exact hcontact
      · have h1 : 14 * (i + 1) = 14 * i + 14 := by omega
        show iter (14 * (i + 1)) (9 * c - 1) = 9 * B - 1
        rw [h1, iter_add, hstep9]
        exact hcontact9

/-- The sixty-fold transpose at the refined buyer. -/
theorem bridge_arithmetic (t : Nat)
    (hdvd : 3 ^ 302 ∣ delta (82 + 576 * 2 ^ 23 * t)) :
    let B := 82 + 576 * 2 ^ 23 * t
    let C := seq 60 B
    82 ≤ C ∧ C % 9 = 1 ∧ 2 ^ 360 * B ≤ C ∧
    iter 840 C = B ∧ iter 840 (9 * C - 1) = 9 * B - 1 := by
  intro B C
  have hB : 82 ≤ B := by unfold B; omega
  have h9 : B % 9 = 1 := by unfold B; omega
  obtain ⟨hC82, hC9, -, hgrow, hcontact, hcontact9⟩ :=
    seq_spec B hB h9 hdvd 60 (le_refl 60)
  refine ⟨hC82, hC9, ?_, ?_, ?_⟩
  · have hpow : 2 ^ 360 = 64 ^ 60 := by rw [show (64:Nat) = 2^6 by decide, ← pow_mul]
    rw [hpow]; exact hgrow
  · have h : 14 * 60 = 840 := by decide
    rwa [h] at hcontact
  · have h : 14 * 60 = 840 := by decide
    rwa [h] at hcontact9

/-- `Q C ↔ Q B` for every shortcut-invariant predicate, from the contacts. -/
theorem q_equiv_of_contacts (P : Nat → Prop)
    (hP : ∀ x, P (T x) ↔ P x) (B C : Nat)
    (h1 : iter 840 C = B) (h2 : iter 840 (9 * C - 1) = 9 * B - 1) :
    (P C ↔ P (9 * C - 1)) ↔ (P B ↔ P (9 * B - 1)) := by
  have hiter : ∀ n x, P (iter n x) ↔ P x := by
    intro n
    induction n with
    | zero => intro x; exact Iff.rfl
    | succ n ih =>
        intro x
        show P (iter n (T x)) ↔ P x
        exact (ih (T x)).trans (hP x)
  have e1 : P B ↔ P C := by rw [← h1]; exact hiter 840 C
  have e2 : P (9 * B - 1) ↔ P (9 * C - 1) := by
    rw [← h2]; exact hiter 840 (9 * C - 1)
  constructor
  · intro h; exact e1.trans (h.trans e2.symm)
  · intro h; exact e1.symm.trans (h.trans e2)

/-- Abstract strict-inversion consumer.  The hypotheses are exactly the
interfaces supplied in n-d4ded331ba by the Source premise, the
Supports transfer through the transpose, `budget_iff` /
`failed_retains`, `Row314SuccessorTieBreak.same_rank_at_retained_live`
(equal-rank exclusion) and the two-gate contact certificate
(both helpers strictly below gives Supports, contradicting Source). -/
theorem strict_inversion_of_interfaces (rank : Nat → Nat) (B H J : Nat)
    (hHne : rank H ≠ rank B) (hJne : rank J ≠ rank B)
    (hboth : rank H < rank B → rank J < rank B → False) :
    rank B < rank H ∨ rank B < rank J := by
  by_cases hH : rank B < rank H
  · exact Or.inl hH
  · by_cases hJ : rank B < rank J
    · exact Or.inr hJ
    · exfalso
      apply hboth <;> omega

#print axioms seq_spec
#print axioms bridge_arithmetic
#print axioms q_equiv_of_contacts
#print axioms strict_inversion_of_interfaces

end BridgeStrictInversionCore
