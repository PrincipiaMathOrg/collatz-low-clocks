import Mathlib

/-!
# Lemma P: the coupled visitor automaton with owner runs ≥ 2 never exits

The automaton of note n-6681877032 §2 (part think-dd1e3b0d0d75), in its own coordinates.
State `(e, r, c)`, start `(1, 1, 2)`. The owner steps backward `S` (always) or `D` (only when
`c ≥ 2`; afterwards `c = 0`); after an owner `S` the counter increases. The visitor may step `S`
when `r ≡ 2 (mod 3)` for `e ≥ 1`, and when `r ≡ 0 (mod 3)` at `e = 0` under an owner `S`.
Transitions: `(S,D) : (e+1, 3^e + 2r)`, `(S,S) : (e, (3^e + 2r - 1)/3)`, `(D,D) : (e, 2r)`,
`(D,S) : (e-1, (2r-1)/3)`.

An exit to `e = -1` is an owner `D` at `e = 0` (so `c ≥ 2`) with a visitor `S`, which needs
`r ≡ 1 (mod 3)`. `no_exit` shows that this never happens.

Proof: with `σ = r - 3^e + 1` the scaled size `s = σ / 3^e` satisfies `-1/3 ≤ s` and
`s < 9, 6, 4` for `c = 0, 1, ≥ 2`. A state at `e = 0` with `c ≥ 2` can only come from an
`(S,S)` step, so its `r = 2r'/3` is even. At such a state `0 ≤ r < 4` and `r` is even, so
`r % 3 ≠ 1`.
-/

namespace CollatzConjecture.VisitorAutomatonLemmaP

/-- One coupled backward step `(e, r, c) → (e', r', c')`: owner `S`/visitor `D`, owner `S`/visitor
`S`, owner `D`/visitor `D`, owner `D`/visitor `S` (the last from level `e' + 1 ≥ 1`). -/
def Step (a b : ℕ × ℤ × ℕ) : Prop :=
  (b = (a.1 + 1, 3 ^ a.1 + 2 * a.2.1, a.2.2 + 1)) ∨
  ((1 ≤ a.1 → a.2.1 % 3 = 2) ∧ (a.1 = 0 → a.2.1 % 3 = 0) ∧
    b = (a.1, (3 ^ a.1 + 2 * a.2.1 - 1) / 3, a.2.2 + 1)) ∨
  (2 ≤ a.2.2 ∧ b = (a.1, 2 * a.2.1, 0)) ∨
  (2 ≤ a.2.2 ∧ a.2.1 % 3 = 2 ∧ 1 ≤ a.1 ∧ b = (a.1 - 1, (2 * a.2.1 - 1) / 3, 0))

/-- Reachable states of the coupled automaton with owner runs `≥ 2`, from `(1, 1, 2)`. -/
def Reach (e : ℕ) (r : ℤ) (c : ℕ) : Prop := Relation.ReflTransGen Step (1, 1, 2) (e, r, c)

/-- Size bound by counter: `9, 6, 4` for `c = 0, 1, ≥ 2`. -/
def bound (c : ℕ) : ℤ := if c = 0 then 9 else if c = 1 then 6 else 4

/-- The closed invariant, with `P = 3^e` and `σ = r - P + 1`. -/
def Inv (e : ℕ) (r : ℤ) (c : ℕ) : Prop :=
  -(3 ^ e : ℤ) ≤ 3 * (r - 3 ^ e + 1) ∧ r - 3 ^ e + 1 < bound c * 3 ^ e ∧
    (e = 0 → 2 ≤ c → r % 2 = 0)

theorem bound_succ (c : ℕ) : 2 * bound c ≤ 3 * bound (c + 1) := by
  unfold bound; rcases c with _ | _ | c <;> simp

theorem bound_le_four (c : ℕ) (hc : 2 ≤ c) : bound c = 4 := by
  simp [bound, show c ≠ 0 by omega, show c ≠ 1 by omega]

theorem bound_pos (c : ℕ) : 4 ≤ bound c := by
  unfold bound; split_ifs <;> norm_num

theorem pow_cases (e : ℕ) : (3 ^ e : ℤ) = 1 ∧ e = 0 ∨ 3 ≤ (3 ^ e : ℤ) ∧ 1 ≤ e := by
  rcases e with _ | e
  · simp
  · right; refine ⟨?_, by omega⟩
    have : (1 : ℤ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith

theorem inv_sd {e : ℕ} {r : ℤ} {c : ℕ} (ih : Inv e r c) : Inv (e + 1) (3 ^ e + 2 * r) (c + 1) := by
    obtain ⟨h1, h2, -⟩ := ih
    set P : ℤ := 3 ^ e with hP
    have hP' : (3 : ℤ) ^ (e + 1) = 3 * P := by rw [pow_succ, hP]; ring
    have hb := bound_succ c
    have hb4 := bound_pos c
    refine ⟨?_, ?_, by omega⟩
    · rw [hP']
      rcases pow_cases e with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [← hP] at h
      · rw [h] at h1 ⊢; omega
      · nlinarith
    · rw [hP']
      have : 0 < P := by positivity
      nlinarith

theorem inv_ss {e : ℕ} {r : ℤ} {c : ℕ} (ih : Inv e r c) (h3 : 1 ≤ e → r % 3 = 2) (h0 : e = 0 → r % 3 = 0) :
    Inv e ((3 ^ e + 2 * r - 1) / 3) (c + 1) := by
    obtain ⟨h1, h2, -⟩ := ih
    set P : ℤ := 3 ^ e with hP
    have hb := bound_succ c
    have hb4 := bound_pos c
    have hPpos : 0 < P := by positivity
    -- σ = r - P + 1 is divisible by 3
    have hdiv : (3 : ℤ) ∣ r - P + 1 := by
      rcases pow_cases e with ⟨h, he⟩ | ⟨h, he⟩
      · have := h0 he; rw [← hP] at h; rw [h]; omega
      · have h3' := h3 he
        have : (3 : ℤ) ∣ P := by
          rw [hP]; exact dvd_pow_self 3 (by omega)
        omega
    obtain ⟨k, hk⟩ := hdiv
    have hr' : (P + 2 * r - 1) / 3 = 2 * k + P - 1 := by
      have : P + 2 * r - 1 = 3 * (2 * k + P - 1) := by linarith
      rw [this]; simp
    rw [hr']
    refine ⟨by nlinarith, ?_, ?_⟩
    · nlinarith
    · intro he _
      have : P = 1 := by rw [hP, he]; simp
      omega

theorem inv_dd {e : ℕ} {r : ℤ} {c : ℕ} (ih : Inv e r c) (hc : 2 ≤ c) : Inv e (2 * r) 0 := by
    obtain ⟨h1, h2, -⟩ := ih
    rw [bound_le_four c hc] at h2
    set P : ℤ := 3 ^ e with hP
    refine ⟨?_, ?_, by omega⟩
    · rcases pow_cases e with ⟨h, -⟩ | ⟨h, -⟩
      · have hP1 : P = 1 := by rw [hP]; exact h
        rw [hP1] at h1; rw [h]; omega
      · rw [← hP] at h ⊢; nlinarith
    · simp only [bound]; norm_num; nlinarith

theorem inv_ds {e : ℕ} {r : ℤ} {c : ℕ} (ih : Inv (e + 1) r c) (hc : 2 ≤ c) (h3 : r % 3 = 2) :
    Inv e ((2 * r - 1) / 3) 0 := by
    obtain ⟨h1, h2, -⟩ := ih
    rw [bound_le_four c hc] at h2
    set P : ℤ := 3 ^ e with hP
    have hP' : (3 : ℤ) ^ (e + 1) = 3 * P := by rw [pow_succ, hP]; ring
    rw [hP'] at h1 h2
    have hPpos : 0 < P := by positivity
    obtain ⟨k, hk⟩ : (3 : ℤ) ∣ 2 * r - 1 := by omega
    have hr' : (2 * r - 1) / 3 = k := by rw [hk]; simp
    rw [hr']
    refine ⟨by nlinarith, ?_, by omega⟩
    simp only [bound]; norm_num; nlinarith

theorem inv_of_reach {e : ℕ} {r : ℤ} {c : ℕ} (h : Reach e r c) : Inv e r c := by
  unfold Reach at h
  suffices H : ∀ b, Relation.ReflTransGen Step (1, 1, 2) b → Inv b.1 b.2.1 b.2.2 from H _ h
  intro b hb
  induction hb with
  | refl => exact ⟨by norm_num, by simp [bound], by omega⟩
  | @tail a b _ hab ih =>
    obtain ⟨e, r, c⟩ := a
    rcases hab with rfl | ⟨h3, h0, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, h3, he, rfl⟩
    · exact inv_sd ih
    · exact inv_ss ih h3 h0
    · exact inv_dd ih hc
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by simp at he; omega⟩
      simpa using inv_ds ih hc h3

/-- **Lemma P.** No reachable state at level `0` admits the exit move: whenever the owner may
step `D` there (`c ≥ 2`), the visitor's `S` condition `r ≡ 1 (mod 3)` fails. -/
theorem no_exit {r : ℤ} {c : ℕ} (h : Reach 0 r c) (hc : 2 ≤ c) : r % 3 ≠ 1 := by
  obtain ⟨h1, h2, h3⟩ := inv_of_reach h
  rw [bound_le_four c hc] at h2
  have he := h3 rfl hc
  norm_num at h1 h2
  omega

end CollatzConjecture.VisitorAutomatonLemmaP
