import Collatz.Ledger.ReturnCertificate

/-! Executable versions of the finite predicates in the return-certificate reduction. -/

namespace CollatzConjecture

def exitCandidateCheck (X H x : ℕ) : Bool :=
  decide (x ≤ X ∧ x % 4 = 3 ∧ 2 * X < 3 * x + 1) &&
    (List.range H).all (fun k => decide (X < collatzStep^[k + 1] x))

theorem exitCandidateCheck_spec (X H x : ℕ) :
    exitCandidateCheck X H x = true ↔ ExitCandidate X H x := by
  unfold exitCandidateCheck ExitCandidate
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hX, hmod, hgt⟩, hs⟩
    exact ⟨hX, hmod, hgt, fun k hk => of_decide_eq_true (hs k (List.mem_range.2 hk))⟩
  · rintro ⟨hX, hmod, hgt, hs⟩
    exact ⟨⟨hX, hmod, hgt⟩, fun k hk => decide_eq_true (hs k (List.mem_range.1 hk))⟩

def returnOrRepeatCheck (X C x : ℕ) : Bool :=
  (List.range C).any (fun k => decide (collatzStep^[k + 1] x ≤ X)) ||
    (List.range C).any (fun k =>
      (List.range (k + 1)).any (fun i => decide (collatzStep^[i] x = collatzStep^[k + 1] x)))

theorem returnOrRepeatCheck_spec (X C x : ℕ) :
    returnOrRepeatCheck X C x = true ↔ ReturnOrRepeat X C x := by
  simp only [returnOrRepeatCheck, ReturnOrRepeat, Bool.or_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro (⟨k, hk, hr⟩ | ⟨k, hk, i, hi, heq⟩)
    · exact Or.inl ⟨k + 1, by omega, by omega, hr⟩
    · exact Or.inr ⟨i, k + 1, hi, by omega, heq⟩
  · rintro (⟨j, hj, hjC, hr⟩ | ⟨i, j, hij, hjC, heq⟩)
    · have hpos : 1 ≤ j := by omega
      exact Or.inl ⟨j - 1, by omega, by rwa [Nat.sub_add_cancel hpos]⟩
    · have hpos : 1 ≤ j := by omega
      exact Or.inr ⟨j - 1, by omega, i, by rwa [Nat.sub_add_cancel hpos],
        by rwa [Nat.sub_add_cancel hpos]⟩

/-- Check only the states that pass the exit filter, with all clocks bounded. -/
def exitCertificateCheck (X H C : ℕ) : Bool :=
  (List.range (X + 1)).all (fun x => !exitCandidateCheck X H x || returnOrRepeatCheck X C x)

theorem exitCertificateCheck_spec (X H C : ℕ) :
    exitCertificateCheck X H C = true ↔
      ∀ x, ExitCandidate X H x → ReturnOrRepeat X C x := by
  simp only [exitCertificateCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · intro h x hx
    rcases h x (Nat.lt_succ_of_le hx.1) with hno | hyes
    · simp [(exitCandidateCheck_spec X H x).2 hx] at hno
    · exact (returnOrRepeatCheck_spec X C x).1 hyes
  · intro h x _
    by_cases hx : exitCandidateCheck X H x = true
    · exact Or.inr ((returnOrRepeatCheck_spec X C x).2 (h x ((exitCandidateCheck_spec X H x).1 hx)))
    · exact Or.inl (by cases hc : exitCandidateCheck X H x <;> simp_all)

/-- A successful Boolean check certifies boundedness below its cutoff. -/
theorem orbit_le_of_exitCertificateCheck {X H C : ℕ} (hX : 0 < X)
    (h : exitCertificateCheck X H C = true) :
    ∀ m n, n ≤ X → collatzStep^[m] n ≤ 3 ^ (max (max 3 H) C) * (X + 1) :=
  orbit_le_of_exit_checks hX ((exitCertificateCheck_spec X H C).1 h)

theorem noDivergentOrbit_iff_unbounded_exit_checks (H : ℕ → ℕ) :
    NoDivergentOrbit ↔ ∀ R, ∃ X C, R ≤ X ∧ 0 < X ∧ exitCertificateCheck X (H X) C = true := by
  simp only [exitCertificateCheck_spec]
  exact noDivergentOrbit_iff_unbounded_exit_certificates H

end CollatzConjecture
