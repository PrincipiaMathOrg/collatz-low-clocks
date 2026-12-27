import Mathlib
import Collatz.Community.Ledger.TiltWeight

/-!
# Agreement-run combinatorics for coupled parity words

lean-c, 2026-12-15, lean-221e9f47fc0c.

Generic-slope assembly step (`n-6d21bfbde3` sec. 2): if two coupled
words of length `H` have `M` mismatches, some agreement run has length
`B` with `H ≤ (M+1) * B + M`; in particular `M < m` forces
`H ≤ m * B + (m - 1)`, so a long agreement interval exists, where the
endpoint congruence prescribes bits (landed `EndpointAgreement`) and
each prescribed bit costs a factor `≤ p` (landed
`TiltWeight.pairProb_le_pow`).  The union bound over starting
positions and the valuation bound `v ≤ log2(|A|+|B|) + m log2 3`
remain paper-only.
-/

namespace TiltWeight

/-- Agreement indicators of two coupled words. -/
def agreeList (w w' : List Bool) : List Bool :=
  (w.zip w').map fun q => decide (q.1 = q.2)

/-- Longest run of `true`s, with `c` the current run length. -/
def runFrom : ℕ → List Bool → ℕ
  | c, [] => c
  | c, true :: l => runFrom (c + 1) l
  | c, false :: l => max c (runFrom 0 l)

/-- Longest agreement run length of an indicator list. -/
def bestRun (l : List Bool) : ℕ := runFrom 0 l

theorem agreeList_length {w w' : List Bool} (hlen : w.length = w'.length) :
    (agreeList w w').length = w.length := by
  unfold agreeList
  rw [List.length_map, List.length_zip, hlen, Nat.min_self]

theorem agreeList_falseCount (w w' : List Bool) :
    (agreeList w w').countP (fun b => !b) = mismatch w w' := by
  unfold agreeList mismatch
  rw [List.countP_map, List.countP_eq_length_filter]
  have hfil : List.filter ((fun b => !b) ∘ fun q => decide (q.1 = q.2))
        (w.zip w') =
      List.filter (fun q => decide (q.1 ≠ q.2)) (w.zip w') :=
    List.filter_congr (fun q _ => by
      by_cases h : q.1 = q.2 <;> simp [h])
  rw [hfil]

/-- Key counting bound: `c + length ≤ (falseCount + 1) * runFrom c + falseCount`. -/
theorem length_le_runFrom : ∀ (l : List Bool) (c : ℕ),
    c + l.length ≤ (l.countP (fun b => !b) + 1) * runFrom c l +
      l.countP (fun b => !b) := by
  intro l
  induction l with
  | nil => intro c; simp [runFrom]
  | cons b l ih =>
      intro c
      cases b with
      | true =>
          have h := ih (c + 1)
          have hcount : (true :: l).countP (fun b => !b) =
              l.countP (fun b => !b) := by simp
          rw [hcount]
          show c + (l.length + 1) ≤
            (l.countP (fun b => !b) + 1) * runFrom (c + 1) l +
              l.countP (fun b => !b)
          omega
      | false =>
          have h0 := ih 0
          have hc : c ≤ max c (runFrom 0 l) := le_max_left _ _
          have hr : runFrom 0 l ≤ max c (runFrom 0 l) := le_max_right _ _
          have h1 : (l.countP (fun b => !b) + 1) * runFrom 0 l ≤
              (l.countP (fun b => !b) + 1) * max c (runFrom 0 l) :=
            Nat.mul_le_mul_left _ hr
          have heq : (l.countP (fun b => !b) + 1 + 1) * max c (runFrom 0 l) =
              (l.countP (fun b => !b) + 1) * max c (runFrom 0 l) +
                max c (runFrom 0 l) := by ring
          have hcount : (false :: l).countP (fun b => !b) =
              l.countP (fun b => !b) + 1 := by simp
          rw [hcount]
          show c + (l.length + 1) ≤
            (l.countP (fun b => !b) + 1 + 1) * max c (runFrom 0 l) +
              (l.countP (fun b => !b) + 1)
          omega

/-- A list with `M` falses has a true-run `B` with `H ≤ (M+1)B + M`. -/
theorem length_le_bestRun (l : List Bool) :
    l.length ≤ (l.countP (fun b => !b) + 1) * bestRun l +
      l.countP (fun b => !b) := by
  have h := length_le_runFrom l 0
  simpa [bestRun] using h

/-- Coupled-word form: `H ≤ (M+1) * B + M` for the longest agreement
run `B` of `w, w'`. -/
theorem length_le_bestRun_agreeList {w w' : List Bool}
    (hlen : w.length = w'.length) :
    w.length ≤ (mismatch w w' + 1) * bestRun (agreeList w w') +
      mismatch w w' := by
  have h := length_le_bestRun (agreeList w w')
  rwa [agreeList_length hlen, agreeList_falseCount] at h

/-- If `M < m` then `H ≤ m * B + (m - 1)`: few mismatches force a
long agreement run. -/
theorem length_le_of_mismatch_lt {w w' : List Bool}
    (hlen : w.length = w'.length) {m : ℕ} (hm : mismatch w w' < m) :
    w.length ≤ m * bestRun (agreeList w w') + (m - 1) := by
  have h := length_le_bestRun_agreeList hlen
  have h1 : (mismatch w w' + 1) * bestRun (agreeList w w') ≤
      m * bestRun (agreeList w w') :=
    Nat.mul_le_mul_right _ hm
  omega

/-- The longest run is realized by an actual all-`true` interval. -/
theorem exists_runFrom_interval : ∀ (l : List Bool) (c : ℕ),
    ∃ pre mid post : List Bool,
      l = pre ++ mid ++ post ∧ (∀ b ∈ mid, b = true) ∧
        ((runFrom c l = c + mid.length ∧ pre = []) ∨
          runFrom c l = mid.length) := by
  intro l
  induction l with
  | nil =>
      intro c
      exact ⟨[], [], [], rfl, by simp, Or.inl ⟨by simp [runFrom], rfl⟩⟩
  | cons b l ih =>
      intro c
      cases b with
      | true =>
          obtain ⟨pre, mid, post, hdecomp, hmid, hcase⟩ := ih (c + 1)
          rcases hcase with ⟨hrun, rfl⟩ | hrun
          · refine ⟨[], true :: mid, post, ?_, ?_, Or.inl ⟨?_, rfl⟩⟩
            · simp [hdecomp]
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · rfl
              · exact hmid x hx
            · show runFrom c (true :: l) = c + (true :: mid).length
              simp only [runFrom, List.length_cons]
              omega
          · refine ⟨true :: pre, mid, post, ?_, hmid, Or.inr ?_⟩
            · simp [hdecomp]
            · show runFrom c (true :: l) = mid.length
              exact hrun
      | false =>
          by_cases hc : runFrom 0 l ≤ c
          · refine ⟨[], [], false :: l, rfl, by simp, Or.inl ⟨?_, rfl⟩⟩
            show runFrom c (false :: l) = c + [].length
            simp [runFrom, max_eq_left hc]
          · obtain ⟨pre, mid, post, hdecomp, hmid, hcase⟩ := ih 0
            refine ⟨false :: pre, mid, post, ?_, hmid, Or.inr ?_⟩
            · simp [hdecomp]
            · show runFrom c (false :: l) = mid.length
              have hmax : max c (runFrom 0 l) = runFrom 0 l :=
                max_eq_right (le_of_not_ge hc)
              have hstep : runFrom c (false :: l) = runFrom 0 l := by
                show max c (runFrom 0 l) = runFrom 0 l
                exact hmax
              rw [hstep]
              rcases hcase with ⟨hrun, -⟩ | hrun <;> omega

/-- Realized longest agreement interval in the indicator list. -/
theorem exists_bestRun_interval (l : List Bool) :
    ∃ pre mid post : List Bool,
      l = pre ++ mid ++ post ∧ (∀ b ∈ mid, b = true) ∧
        mid.length = bestRun l := by
  obtain ⟨pre, mid, post, hdecomp, hmid, hcase⟩ :=
    exists_runFrom_interval l 0
  refine ⟨pre, mid, post, hdecomp, hmid, ?_⟩
  rcases hcase with ⟨hrun, -⟩ | hrun <;> simp [bestRun, hrun]

end TiltWeight
