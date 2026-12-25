import Mathlib

/-! Covering-or-nested-avoidance dichotomy from n-91459903a4, sec. 3 (abstract core).

`Adm C t` stands for "some stage-`C` candidate is admissible at `t`". It is assumed
periodic modulo `M C` on the tail `t ≥ T C`. Lemma S(C), CRT/family compatibility and the
link from candidates to genuine Paid donors are NOT formalized here: they are hypotheses of
the intended application. Progressions are pairs `(a, m)`, standing for `{a + m n}`. -/

namespace CollatzConjecture.FixedPaddingNested

/-- Membership in the progression `{P.1 + P.2 * n}`. -/
def InProg (P : ℕ × ℕ) (t : ℕ) : Prop := ∃ n, t = P.1 + P.2 * n

/-- `Q` is a subprogression of `P`. -/
def Sub (Q P : ℕ × ℕ) : Prop := ∀ t, InProg Q t → InProg P t

/-- Finite covering dichotomy for residues modulo `M`. -/
theorem cover_or_miss (Cov : ℕ → Prop) (M : ℕ) : (∀ r < M, Cov r) ∨ ∃ r < M, ¬ Cov r := by
  by_cases h : ∀ r < M, Cov r
  · exact Or.inl h
  · push Not at h; exact Or.inr h

lemma per_iter {A : ℕ → Prop} {M T : ℕ} (hper : ∀ t, T ≤ t → (A (t + M) ↔ A t))
    (t : ℕ) (ht : T ≤ t) : ∀ k, A (t + M * k) ↔ A t
  | 0 => by simp
  | k + 1 => by
    rw [mul_add, mul_one, ← add_assoc, hper _ (by omega)]
    exact per_iter hper t ht k

/-- One stage: a periodic tail predicate either covers the tail of `P` or misses a whole
subprogression of `P`. -/
theorem stage (A : ℕ → Prop) (M T : ℕ) (hM : 0 < M) (hper : ∀ t, T ≤ t → (A (t + M) ↔ A t))
    (P : ℕ × ℕ) (hP : 0 < P.2) :
    (∀ t, InProg P t → T ≤ t → A t) ∨
      ∃ Q : ℕ × ℕ, 0 < Q.2 ∧ Sub Q P ∧ ∀ t, InProg Q t → ¬ A t := by
  have base : ∀ j, T ≤ P.1 + P.2 * (T + j) := fun j => by nlinarith
  rcases cover_or_miss (fun j => A (P.1 + P.2 * (T + j))) M with h | ⟨j, hj, hn⟩
  · left
    rintro t ⟨n, rfl⟩ ht
    have h1 := per_iter hper _ ht (P.2 * T)
    have e1 : P.1 + P.2 * n + M * (P.2 * T)
        = P.1 + P.2 * (T + (n + M * T - T) % M) + M * (P.2 * ((n + M * T - T) / M)) := by
      have hd := Nat.mod_add_div (n + M * T - T) M
      have hT : T ≤ n + M * T := by nlinarith
      generalize (n + M * T - T) % M = r at hd ⊢
      generalize (n + M * T - T) / M = q at hd ⊢
      have key : T + r + M * q = n + M * T := by omega
      have k2 : P.2 * (T + r + M * q) = P.2 * (n + M * T) := by rw [key]
      nlinarith
    rw [← h1, e1, per_iter hper _ (base _)]
    exact h _ (Nat.mod_lt _ hM)
  · right
    refine ⟨(P.1 + P.2 * (T + j), P.2 * M), Nat.mul_pos hP hM, ?_, ?_⟩
    · rintro t ⟨k, rfl⟩
      exact ⟨T + j + M * k, by simp only; ring⟩
    · rintro t ⟨k, rfl⟩ ha
      rw [show P.2 * M * k = M * (P.2 * k) by ring, per_iter hper _ (base _)] at ha
      exact hn ha

/-- Nested dichotomy: either some stage `C ≥ C0` covers the tail of a subprogression of
`P0`, or there are nested subprogressions `Ps i`, with `Ps (i+1)` avoiding stage `C0 + i`
entirely (hence so does every later `Ps j`). -/
theorem nested (Adm : ℕ → ℕ → Prop) (M T : ℕ → ℕ) (hM : ∀ C, 0 < M C)
    (hper : ∀ C t, T C ≤ t → (Adm C (t + M C) ↔ Adm C t)) (P0 : ℕ × ℕ) (hP0 : 0 < P0.2)
    (C0 : ℕ) :
    (∃ C ≥ C0, ∃ Q : ℕ × ℕ, 0 < Q.2 ∧ Sub Q P0 ∧ ∀ t, InProg Q t → T C ≤ t → Adm C t) ∨
      ∃ Ps : ℕ → ℕ × ℕ, Ps 0 = P0 ∧ ∀ i, 0 < (Ps i).2 ∧ Sub (Ps (i + 1)) (Ps i) ∧
        ∀ t, InProg (Ps (i + 1)) t → ¬ Adm (C0 + i) t := by
  classical
  by_cases hc : ∃ C ≥ C0, ∃ Q : ℕ × ℕ, 0 < Q.2 ∧ Sub Q P0 ∧
      ∀ t, InProg Q t → T C ≤ t → Adm C t
  · exact Or.inl hc
  right
  push Not at hc
  let R : ℕ → ℕ × ℕ → ℕ × ℕ := fun C P =>
    if h : ∃ Q : ℕ × ℕ, 0 < Q.2 ∧ Sub Q P ∧ ∀ t, InProg Q t → ¬ Adm C t then h.choose else P
  let Ps : ℕ → ℕ × ℕ := fun i => Nat.rec P0 (fun i P => R (C0 + i) P) i
  have miss : ∀ i, 0 < (Ps i).2 → Sub (Ps i) P0 →
      ∃ Q : ℕ × ℕ, 0 < Q.2 ∧ Sub Q (Ps i) ∧ ∀ t, InProg Q t → ¬ Adm (C0 + i) t := by
    intro i hpos hsub
    rcases stage (Adm (C0 + i)) (M (C0 + i)) (T (C0 + i)) (hM _) (hper _) (Ps i) hpos with
      h | h
    · obtain ⟨t, ht, hT, hn⟩ := hc (C0 + i) (by omega) (Ps i) hpos hsub
      exact absurd (h t ht hT) hn
    · exact h
  have step : ∀ i, 0 < (Ps i).2 → Sub (Ps i) P0 →
      0 < (Ps (i + 1)).2 ∧ Sub (Ps (i + 1)) (Ps i) ∧
        ∀ t, InProg (Ps (i + 1)) t → ¬ Adm (C0 + i) t := by
    intro i hpos hsub
    have hex := miss i hpos hsub
    have hR : Ps (i + 1) = hex.choose := by
      show R (C0 + i) (Ps i) = _
      simp only [R, hex, ↓reduceDIte]
    rw [hR]
    exact hex.choose_spec
  have inv : ∀ i, 0 < (Ps i).2 ∧ Sub (Ps i) P0 := by
    intro i
    induction i with
    | zero => exact ⟨hP0, fun t h => h⟩
    | succ i ih =>
      obtain ⟨a, b, -⟩ := step i ih.1 ih.2
      exact ⟨a, fun t h => ih.2 t (b t h)⟩
  refine ⟨Ps, rfl, fun i => ?_⟩
  obtain ⟨a, b, c⟩ := step i (inv i).1 (inv i).2
  exact ⟨(inv i).1, b, c⟩

end CollatzConjecture.FixedPaddingNested
