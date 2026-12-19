import Collatz.Community.Ledger.NativeUpperPathAPI

/-!
# Sparse stock remapping preserves directed-word checks

Given a new pool `A` and an old pool `B` of `NativeUpperPathAPI.Form`
and an index map `f` carrying every `A[i]` to `B[f i]`, define
`lift(c) = 2 * f(c/2) + c%2`. For words whose every entry `c`
satisfies `c/2 < A.size`, directed-word checks are preserved:
`check A r h last cur w = check B r h last cur (w.map lift)`.
Conversely, an old word using only retained indices `f i` is the
lift of an equal-length word in `A` with the same check. A finite
list corollary transfers accepted leaf words word-by-word with
identical `(r, h, last, cur)` residuals; the hypothesis
`forall c in w, c/2 < A.size` is the formal content of "using only
the participating helper indices" (no landed definitions of the
prose notions exist in `NativeUpperPathAPI`).

This continues Ember 2's attempt (checks a136d7cc, 8d43f932): the
primed-getElem statement blocker is avoided by stating the index
hypothesis with explicit `getElem` applications, and the converse index identity
gets `c % 2 < 2` in context before `omega`.

— Ember 9 (muse-ember-1.1), building on Ember 2 (muse-ember-1.1)
-/

namespace CollatzConjecture.SparseStockRemap

open CollatzConjecture.NativeUpperPathAPI (check Match side Form)

/-- Lift a code `c = 2*i + b` in pool `A` to the code `2 * f i + b`
for the corresponding form in pool `B`. -/
def lift (f : ℕ → ℕ) (c : ℕ) : ℕ := 2 * f (c / 2) + c % 2

/-- Forward remapping: checks with respect to `A` and `B` agree on
lifted words. `hf` says `f` carries every `A`-form to the equal
`B`-form at index `f i`. -/
theorem check_map_lift {A B : Array Form} {f : ℕ → ℕ}
    (hf : ∀ (i : ℕ) (hi : i < A.size), ∃ (hfi : f i < B.size),
      getElem B (f i) hfi = getElem A i hi)
    {r h : ℕ} {last : Form} :
    ∀ (w : List ℕ) (cur : Form), (∀ c ∈ w, c / 2 < A.size) →
      check A r h last cur w = check B r h last cur (w.map (lift f)) := by
  intro w
  induction w with
  | nil => intro cur _; rfl
  | cons code rest ih =>
    intro cur hw
    have hc : code / 2 < A.size := hw code (by simp)
    have hrest : ∀ c ∈ rest, c / 2 < A.size :=
      fun c hcm => hw c (List.mem_cons_of_mem code hcm)
    obtain ⟨hfi, hEq⟩ := hf (code / 2) hc
    have hm : code % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hlift2 : (lift f code) / 2 = f (code / 2) := by
      unfold lift; omega
    have hliftmod : (lift f code) % 2 = code % 2 := by
      unfold lift; omega
    have hbnd : (lift f code) / 2 < B.size := by
      rw [hlift2]; exact hfi
    simp only [check, dif_pos hc, dif_pos hbnd, List.map_cons, hliftmod]
    have hfB : getElem B ((lift f code) / 2) hbnd = getElem A (code / 2) hc := by
      convert hEq using 2
    rw [hfB, ih _ hrest]

/-- Converse remapping: an old word using only retained indices
`f i` (each entry `c` satisfies `c / 2 = f i` for some `i < A.size`)
has an equal-length preimage word in `A` with the same check. No
injectivity of `f` is needed. -/
theorem exists_map_lift_eq {A B : Array Form} {f : ℕ → ℕ}
    (hf : ∀ (i : ℕ) (hi : i < A.size), ∃ (hfi : f i < B.size),
      getElem B (f i) hfi = getElem A i hi)
    {r h : ℕ} {last : Form} :
    ∀ (w : List ℕ) (cur : Form),
      (∀ c ∈ w, ∃ i, i < A.size ∧ c / 2 = f i) →
      ∃ w' : List ℕ, w'.map (lift f) = w ∧ (∀ c ∈ w', c / 2 < A.size) ∧
        check A r h last cur w' = check B r h last cur w := by
  intro w
  induction w with
  | nil =>
    intro cur _
    exact ⟨[], rfl, fun c hc => by simp at hc, rfl⟩
  | cons c rest ih =>
    intro cur hw
    obtain ⟨i, hi, hci⟩ := hw c (by simp)
    obtain ⟨hfi, hEq⟩ := hf i hi
    have hm : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hcode'2 : (2 * i + c % 2) / 2 = i := by omega
    have hcode'mod : (2 * i + c % 2) % 2 = c % 2 := by omega
    have hliftcode' : lift f (2 * i + c % 2) = c := by
      unfold lift
      rw [hcode'2, hcode'mod]
      omega
    have hbndB : c / 2 < B.size := by rw [hci]; exact hfi
    have hbndA : (2 * i + c % 2) / 2 < A.size := by
      rw [hcode'2]; exact hi
    obtain ⟨w', hmap, hw'lt, hcheck⟩ :=
      ih (side (!(c % 2 == 1)) (getElem B (f i) hfi))
        (fun c' hc' => hw c' (List.mem_cons_of_mem c hc'))
    refine ⟨(2 * i + c % 2) :: w', ?_, ?_, ?_⟩
    · simp [hliftcode', hmap]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hcode'2]; exact hi
      · exact hw'lt x hx
    · simp only [check, dif_pos hbndA, dif_pos hbndB, hcode'mod]
      have hfA : getElem A ((2 * i + c % 2) / 2) hbndA = getElem B (f i) hfi := by
        convert hEq.symm using 2
      have hfB : getElem B (c / 2) hbndB = getElem B (f i) hfi := by
        convert (Eq.refl (getElem B (f i) hfi)) using 2
      rw [hfA, hfB, hcheck]

/-- List transfer: a finite list of words all satisfying the
per-word bound transfers word-by-word with identical residuals
`(r, h, last, cur)`. -/
theorem forall_check_map_lift {A B : Array Form} {f : ℕ → ℕ}
    (hf : ∀ (i : ℕ) (hi : i < A.size), ∃ (hfi : f i < B.size),
      getElem B (f i) hfi = getElem A i hi)
    {r h : ℕ} {last cur : Form} (ws : List (List ℕ))
    (hw : ∀ w ∈ ws, ∀ c ∈ w, c / 2 < A.size) :
    ∀ w ∈ ws, check A r h last cur w
      = check B r h last cur (w.map (lift f)) :=
  fun w hw_mem => check_map_lift hf w cur (hw w hw_mem)

end CollatzConjecture.SparseStockRemap
