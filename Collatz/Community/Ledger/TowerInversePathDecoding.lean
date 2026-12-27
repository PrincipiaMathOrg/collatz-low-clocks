import Mathlib
import Collatz.Community.Ledger.TowerInversePathCore

/- Tower inverse-path list decoding (part lean-c2c7cc612417).

Staged slice on top of `TowerInversePathCore` (n-687a03ecca):
two valid words beginning with `D` and ending at the same terminal
`m` are the same word.  Lengths agree by first hitting of `-1`
under the reverse shortcut orbit; then last steps agree by parity
(`D` outputs are even, valid `I` outputs are odd), predecessor
`m` values agree, and strong induction on length peels the words.

NOT established here: the uniform squared-increment bound
`incSq <= 1/16`, distinctness of the odd-inverse inputs along one
path as a list statement, and any transfer to the fixed-clock exit
tree, noDivergentOrbit or noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.TowerInversePathDecoding

open CollatzConjecture.TowerInversePathCore

theorem exists_append_singleton_of_ne_nil {w : List Step} (hw : w ≠ []) :
    ∃ p a, w = p ++ [a] := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    cases w with
    | nil => exact ⟨[], a, rfl⟩
    | cons b w =>
      obtain ⟨p, c, hp⟩ := ih (by simp)
      exact ⟨a :: p, c, by rw [hp]; rfl⟩

/-- Equal-length valid words from states with equal `m`, ending at
equal terminal `m`, are equal: peel the last step, whose type is
forced by terminal parity and whose predecessor `m` is forced by
the step formula. -/
theorem eq_of_length_eq_terminal_eq :
    ∀ (n : Nat) (w w' : List Step) (s t : State),
      w.length = n → w'.length = n → s.m = t.m →
      Valid w s → Valid w' t →
      (run w s).m = (run w' t).m → w = w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w w' s t hlen hlen' hstart hv hv' hterm
    cases n with
    | zero =>
      cases w with
      | nil =>
        cases w' with
        | nil => rfl
        | cons b w' => simp at hlen'
      | cons b w => simp at hlen
    | succ n =>
      have hwne : w ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen
      have hw'ne : w' ≠ [] := by
        intro h; rw [h] at hlen'; simp at hlen'
      obtain ⟨p, a, rfl⟩ := exists_append_singleton_of_ne_nil hwne
      obtain ⟨p', a', rfl⟩ := exists_append_singleton_of_ne_nil hw'ne
      obtain ⟨hvp, hva⟩ := valid_append.mp hv
      obtain ⟨hvp', hva'⟩ := valid_append.mp hv'
      have hrun : run (p ++ [a]) s = stepState a (run p s) := by
        rw [run_append]; rfl
      have hrun' : run (p' ++ [a']) t = stepState a' (run p' t) := by
        rw [run_append]; rfl
      rw [hrun, hrun'] at hterm
      have hmod : a = .I → (run p s).m % 3 = 1 := by
        intro ha; subst ha; exact hva.1
      have hmod' : a' = .I → (run p' t).m % 3 = 1 := by
        intro ha; subst ha; exact hva'.1
      have haa' : a = a' := by
        cases a <;> cases a'
        · rfl
        · exfalso
          have hev := step_D_even (run p s)
          have hodd := step_I_odd (hmod' rfl)
          rw [hterm] at hev
          obtain ⟨k, hk⟩ := hev
          obtain ⟨j, hj⟩ := hodd
          omega
        · exfalso
          have hodd := step_I_odd (hmod rfl)
          have hev := step_D_even (run p' t)
          rw [← hterm] at hev
          obtain ⟨k, hk⟩ := hev
          obtain ⟨j, hj⟩ := hodd
          omega
        · rfl
      subst haa'
      have hpred : (run p s).m = (run p' t).m := by
        cases a
        · simp only [stepState] at hterm; omega
        · simp only [stepState] at hterm
          have h1 := hmod rfl
          have h2 := hmod' rfl
          omega
      have hplen : p.length = n := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hp'len : p'.length = n := by
        simp only [List.length_append, List.length_singleton] at hlen'
        omega
      have hpEq : p = p' :=
        ih n (Nat.lt_succ_self n) p p' s t hplen hp'len hstart hvp hvp' hpred
      rw [hpEq]

/-- Two valid `D`-start words ending at the same terminal `m` have
the same length: the reverse orbit first hits `-1` at the length. -/
theorem length_eq_of_terminal_eq {w w' : List Step}
    (hv : Valid (.D :: w) start) (hv' : Valid (.D :: w') start)
    (hterm : (run (.D :: w) start).m = (run (.D :: w') start).m) :
    (Step.D :: w).length = (Step.D :: w').length := by
  rcases lt_trichotomy (Step.D :: w).length (Step.D :: w').length with h | h | h
  · exfalso
    have hreaches := reaches_neg_one hv
    rw [hterm] at hreaches
    exact first_hit hv' h hreaches
  · exact h
  · exfalso
    have hreaches := reaches_neg_one hv'
    rw [← hterm] at hreaches
    exact first_hit hv h hreaches

/-- List decoding: the terminal `m` determines a valid `D`-start
word. -/
theorem word_eq_of_terminal_eq {w w' : List Step}
    (hv : Valid (.D :: w) start) (hv' : Valid (.D :: w') start)
    (hterm : (run (.D :: w) start).m = (run (.D :: w') start).m) :
    w = w' := by
  have hlen := length_eq_of_terminal_eq hv hv' hterm
  have h := eq_of_length_eq_terminal_eq (Step.D :: w).length
    (.D :: w) (.D :: w') start start rfl hlen.symm rfl hv hv' hterm
  exact List.cons.inj h |>.2

/-- Distinct valid `D`-start words end at distinct terminal `m`. -/
theorem terminal_ne_of_word_ne {w w' : List Step}
    (hv : Valid (.D :: w) start) (hv' : Valid (.D :: w') start)
    (hne : w ≠ w') :
    (run (.D :: w) start).m ≠ (run (.D :: w') start).m :=
  fun hterm => hne (word_eq_of_terminal_eq hv hv' hterm)

/-- The empty word does not collide with a valid `D`-start word. -/
theorem terminal_ne_empty {w : List Step}
    (hv : Valid (.D :: w) start) :
    (run (.D :: w) start).m ≠ (run ([] : List Step) start).m := by
  have hgt := m_gt_one_of_D_start hv
  show (run (.D :: w) start).m ≠ 1
  omega

#print axioms eq_of_length_eq_terminal_eq
#print axioms word_eq_of_terminal_eq
#print axioms terminal_ne_of_word_ne

end CollatzConjecture.TowerInversePathDecoding
