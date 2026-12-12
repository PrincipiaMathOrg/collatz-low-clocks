import Collatz.Community.Ledger.SparseParityWords
import Mathlib.Tactic

/-!
# Generic least-profitable-suffix assignment (Case B assembly, §§4–5)

Generalisation of `SparseBlockKraftCount`'s `Assigned` / `exists_assigned` /
the `hpf` and fibre arguments inside `bad_card_mul_le`, over an abstract
profit predicate `P : ℕ → ℕ → Prop` depending only on
`(length, oddCount)`, an abstract target `X`, and an abstract odd-count
`budget`.  Intended instances (design-assembly-w6 §4):

* `P₀ l o := (9*K - 1) * 2^l ≤ 3^o`            (class `i = 0`, budget `N+4`)
* `P₁ l o := (27*K - 1) * 2^l ≤ 2 * 3^o`       (class `i = 1`, budget `N+5`)
* `Pᵣ l o := (81*K - 1) * 3^r * 2^l ≤ 8 * 2^r * 3^o`
                                               (class `i = 3+r`, budget `N+r+6`)

Contents:

* `AssignedGen X P budget w` — `w` is the reversed parity word of the
  least profitable suffix of some path ending at `X`.
* `exists_assigned_gen` — least-`l` existence from profitability of the
  whole witness path (the §3 slope lemmas supply `hP` at each class).
* `exists_assigned_gen_head_false` — head-`false` variant for classes
  `i = 1, 3+r` (first contact ⇒ last forward letter `false`, §2/§4).
* `assignedGen_not_prefix` / `prefixFree_image_assignedGen` — the image
  of assigned words (fixed `P`; targets and budgets may vary per index)
  is prefix-free.  NOTE: `P` must be the same for both words; there is
  no prefix-freeness across different classes `Pᵣ`.
* `assignedGen_target_modEq_of_eq` — same assigned word ⇒ targets
  congruent mod `3^(w.count true)` (the offset argument from Sparse's
  `hfiber`, extracted).
* `fiber_card_mul_le_gen` — §5 fibre bound: targets
  `A + 3^e * c * j` (`Nat.Coprime c 3`) in one residue class mod `3^o`,
  `o ≤ N + e`, `j < 3^N`, number at most `3^e * 3^N / 3^o`.

The three helpers `offset`/`offset_eq`, `shortcutWord_drop`,
`shortcutOddCount_add` are copied verbatim (modulo namespace) from
`SparseBlockKraftCount.lean` so this file only needs
`SparseParityWords`.  If `SparseBlockKraftCount` is importable in the
assembly file, delete the copies and use
`CollatzConjecture.SparseBlockKraftCount.offset_eq` etc. instead —
do not `open` both namespaces (the names would clash).

⚠ CHECK (uncertain names / shapes, in decreasing order of risk):
  1. `shortcutWord_succ_append`: the equation lemma generated for
     `shortcutWord` on a successor argument, and `simp [shortcutWord]`
     in the zero case.  Sparse uses `rw [shortcutWord]` and
     `simp [shortcutWord, offset, shortcutOddCount]`, so this should
     work; fallback is `unfold shortcutWord` / `simp only [shortcutWord]`,
     or proving the head lemma via `shortcutWord_drop (l-1) 1 s`.
     This lemma is only needed for the head-`false` variant.
  2. `Nat.Coprime.pow_left d hc.symm` in `fiber_card_mul_le_gen`
     (Sparse uses `Nat.Coprime.pow_left e (h : Nat.Coprime 3 16)` to get
     `Nat.Coprime (3^e) 16`; here the base coprimality is `hc.symm`).
     Fallback: `Nat.coprime_pow_left_iff` / `(Nat.coprime_primes …)`,
     or restate `hc` as `Nat.Coprime (3^d) c`-ready form
     `Nat.Coprime 3 c`.
  3. Module path `Collatz.Community.Ledger.SparseParityWords` and the
     root-namespace names `shortcutStep`, `shortcutOddCount`,
     `shortcutOddCount_le`, `SparseBallot.shortcutWord{,_length,_count}`
     are taken from `SparseBlockKraftCount.lean`'s header/usages.
  4. Everything else (`List.drop_left`, `List.length_pos_of_ne_nil`,
     `List.reverse_injective`, `Nat.ModEq.add_left_cancel'`,
     `Nat.mul_mod_mul_left`, `Nat.ModEq.cancel_left_of_coprime`,
     `Nat.modEq_iff_dvd'`, `Finset.card_le_card_of_injOn`,
     `iterate_succ_apply'`, …) is copied from a working Sparse proof
     with only the indicated substitutions.
-/

namespace CollatzConjecture.CaseBAssignedGen

open Function Finset
open SparseBallot (shortcutWord shortcutWord_length shortcutWord_count)

set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

/-! ## Helpers copied from `SparseBlockKraftCount` -/

/-- Offset of a forward parity word: `2^l * X = 3^o * r + offset w` when
`w` is the parity word of the `l` shortcut steps from `r` to `X`.
(Copied from Sparse; delete if importing that file.) -/
def offset : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * offset w
  | true :: w => 3 ^ (w.count true) + 2 * offset w

theorem offset_eq (l x : ℕ) :
    2 ^ l * shortcutStep^[l] x
      = 3 ^ (shortcutOddCount l x) * x + offset (shortcutWord l x) := by
  induction l generalizing x with
  | zero => simp [shortcutWord, offset, shortcutOddCount]
  | succ l ih =>
    have h := ih (shortcutStep x)
    rw [iterate_succ_apply, shortcutWord, shortcutOddCount]
    by_cases he : Even x
    · simp only [if_pos he, add_zero]
      have hstep : shortcutStep x = x / 2 := by simp [shortcutStep, he]
      have hx : x = 2 * (x / 2) := by
        obtain ⟨t, ht⟩ := he; omega
      rw [show (decide (¬Even x) : Bool) = false by simp [he]]
      simp only [offset]
      rw [pow_succ]
      have hxstep : x = 2 * shortcutStep x := by omega
      have hx3 : 3 ^ shortcutOddCount l (shortcutStep x) * x
          = 2 * (3 ^ shortcutOddCount l (shortcutStep x) * shortcutStep x) := by
        rw [← mul_assoc, mul_comm (2 : ℕ) _, mul_assoc, ← hxstep]
      nlinarith [h, hx3]
    · have hstep : 2 * shortcutStep x = 3 * x + 1 := by
        simp only [shortcutStep, if_neg he]
        rw [Nat.even_iff] at he; omega
      rw [show (decide (¬Even x) : Bool) = true by simp [he]]
      simp only [offset, if_neg he]
      have hcount : (shortcutWord l (shortcutStep x)).count true
          = shortcutOddCount l (shortcutStep x) := shortcutWord_count l _
      rw [hcount, pow_succ, pow_succ (3 : ℕ) _]
      have hs3 : 3 ^ shortcutOddCount l (shortcutStep x) * (2 * shortcutStep x)
          = 3 ^ shortcutOddCount l (shortcutStep x) * (3 * x + 1) := by
        rw [hstep]
      nlinarith [h, hs3]

theorem shortcutWord_drop (t l x : ℕ) :
    (shortcutWord (t + l) x).drop t = shortcutWord l (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 + l = (t + l) + 1 by omega, shortcutWord]
    simp only [List.drop_succ_cons]
    rw [ih (shortcutStep x), iterate_succ_apply]

theorem shortcutOddCount_add (a b x : ℕ) :
    shortcutOddCount (a + b) x
      = shortcutOddCount a x + shortcutOddCount b (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => simp [shortcutOddCount]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, shortcutOddCount, shortcutOddCount,
      ih (shortcutStep x), iterate_succ_apply]
    omega

/-! ## The generic assignment -/

/-- Data assigned to a witness path ending at `X`: `w` is the reversed
parity word of its least profitable suffix.  Profitability `P l o`
depends only on the suffix length `l` and odd count `o`; minimality is
over shorter suffixes of the *same* path `y → X`. -/
abbrev AssignedGen (X : ℕ) (P : ℕ → ℕ → Prop) (budget : ℕ)
    (w : List Bool) : Prop :=
  ∃ l s y m, w = (shortcutWord l s).reverse ∧ l ≤ m
    ∧ shortcutStep^[l] s = X
    ∧ shortcutStep^[m] y = X
    ∧ s = shortcutStep^[m - l] y
    ∧ P l (shortcutOddCount l s)
    ∧ shortcutOddCount l s ≤ budget
    ∧ ∀ l' < l, ¬ P l' (shortcutOddCount l' (shortcutStep^[m - l'] y))

/-- Profitability and budget read off the assigned word itself:
`P w.length (w.count true)` and `w.count true ≤ budget`. -/
theorem assignedGen_spec {X : ℕ} {P : ℕ → ℕ → Prop} {budget : ℕ}
    {w : List Bool} (h : AssignedGen X P budget w) :
    P w.length (w.count true) ∧ w.count true ≤ budget := by
  obtain ⟨l, s, y, m, hw, _, _, _, _, hP, hbudget, _⟩ := h
  have hlen : w.length = l := by
    rw [hw, List.length_reverse, shortcutWord_length]
  have hcount : w.count true = shortcutOddCount l s := by
    rw [hw, List.count_reverse, shortcutWord_count]
  rw [hlen, hcount]
  exact ⟨hP, hbudget⟩

/-- Existence, exposed form: least profitable suffix length `l` of the
witness path `y → X` (length `m`), with the suffix start `s` and the
relation `s = shortcutStep^[m - l] y` made available to the caller
(needed e.g. for the head-`false` variant, which cannot be recovered
from `AssignedGen` alone since its existential forgets `y, m`). -/
theorem exists_assigned_gen_exposed {X : ℕ} {P : ℕ → ℕ → Prop}
    {budget y m : ℕ}
    (hpath : shortcutStep^[m] y = X)
    (hP : P m (shortcutOddCount m y))
    (hbudget : shortcutOddCount m y ≤ budget) :
    ∃ w l s, AssignedGen X P budget w
      ∧ w = (shortcutWord l s).reverse
      ∧ s = shortcutStep^[m - l] y
      ∧ l ≤ m
      ∧ P l (shortcutOddCount l s) := by
  -- least profitable suffix length (Sparse `exists_assigned`, abstracted)
  set Q : ℕ → Prop := fun l => l ≤ m ∧ P l
    (shortcutOddCount l (shortcutStep^[m - l] y)) with hQ
  have hex : ∃ l, Q l := by
    refine ⟨m, le_refl m, ?_⟩
    simp only [Nat.sub_self, iterate_zero, id]
    exact hP
  set l := Nat.find hex with hl
  have hspec := Nat.find_spec hex
  simp only [hQ] at hspec
  obtain ⟨hlm, hlP⟩ := hspec
  have hmin : ∀ l' < l, ¬ Q l' := fun l' hl' => Nat.find_min hex hl'
  refine ⟨(shortcutWord l (shortcutStep^[m - l] y)).reverse, l,
    shortcutStep^[m - l] y,
    ⟨l, shortcutStep^[m - l] y, y, m, rfl, hlm, ?_, hpath, rfl, hlP, ?_, ?_⟩,
    rfl, rfl, hlm, hlP⟩
  · have hcomp : shortcutStep^[l] (shortcutStep^[m - l] y)
        = shortcutStep^[m] y := by
      rw [← iterate_add_apply]
      congr 1
      omega
    rw [hcomp, hpath]
  · -- suffix odd count ≤ whole-path odd count ≤ budget
    have hadd := shortcutOddCount_add (m - l) l y
    rw [show m - l + l = m by omega] at hadd
    omega
  · intro l' hl' hP'
    apply hmin l' hl'
    exact ⟨by omega, hP'⟩

/-- Existence of an assigned word from profitability of the whole
witness path.  At each Case B class, `hP` is the corresponding §3
slope lemma (`slope_zero` / `slope_one` / `slope_run`, in `≤` form)
and `hbudget` is the class budget. -/
theorem exists_assigned_gen {X : ℕ} {P : ℕ → ℕ → Prop} {budget y m : ℕ}
    (hpath : shortcutStep^[m] y = X)
    (hP : P m (shortcutOddCount m y))
    (hbudget : shortcutOddCount m y ≤ budget) :
    ∃ w, AssignedGen X P budget w := by
  obtain ⟨w, _, _, hw, _, _, _, _⟩ :=
    exists_assigned_gen_exposed hpath hP hbudget
  exact ⟨w, hw⟩

/-! ## Head `false` (classes `i = 1` and `i = 3 + r`) -/

/-- The parity word of `l + 1` steps ends with the letter of the last
step.  ⚠ CHECK 1 in the header: `shortcutWord` equation lemmas. -/
theorem shortcutWord_succ_append (l x : ℕ) :
    shortcutWord (l + 1) x
      = shortcutWord l x ++ [decide (¬Even (shortcutStep^[l] x))] := by
  induction l generalizing x with
  | zero => simp [shortcutWord]
  | succ l ih =>
    -- `conv_lhs`/`conv_rhs` so `rw [shortcutWord]` cannot pick the
    -- successor-pattern occurrence on the wrong side.
    conv_lhs =>
      rw [show l + 1 + 1 = (l + 1) + 1 from rfl, shortcutWord,
        ih (shortcutStep x), ← Function.iterate_succ_apply shortcutStep l x]
    conv_rhs => rw [shortcutWord]
    simp [List.cons_append]

/-- If the last forward step starts at an even number, the reversed
word has head `false`. -/
theorem head?_reverse_shortcutWord_eq_false {l s : ℕ} (hl : 1 ≤ l)
    (he : Even (shortcutStep^[l - 1] s)) :
    ((shortcutWord l s).reverse).head? = some false := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have he' : Even (shortcutStep^[l'] s) := by
    simpa using he
  have hdec : decide (¬Even (shortcutStep^[l'] s)) = false := by
    simp [he']
  rw [shortcutWord_succ_append, hdec]
  simp [List.reverse_append]

/-- Head-`false` assigned word.  Hypotheses at the classes `i = 1`,
`i = 3 + r`: `hP00` holds since the constants in `P₁, Pᵣ` exceed `1`
(`P 0 0` would say e.g. `27*K - 1 ≤ 2`); `heven` is §2's first-contact
conclusion that the predecessor `shortcutStep^[m - 1] y` of `Xᵢ(j)` is
even (it is not `Xᵢ₋₁(j)`, the unique odd predecessor). -/
theorem exists_assigned_gen_head_false {X : ℕ} {P : ℕ → ℕ → Prop}
    {budget y m : ℕ}
    (hpath : shortcutStep^[m] y = X)
    (hP : P m (shortcutOddCount m y))
    (hbudget : shortcutOddCount m y ≤ budget)
    (hP00 : ¬ P 0 0)
    (heven : Even (shortcutStep^[m - 1] y)) :
    ∃ w, AssignedGen X P budget w ∧ w.head? = some false := by
  obtain ⟨w, l, s, hw, hweq, hseq, hlm, hlP⟩ :=
    exists_assigned_gen_exposed hpath hP hbudget
  refine ⟨w, hw, ?_⟩
  have hl1 : 1 ≤ l := by
    by_contra h
    push_neg at h
    have hl0 : l = 0 := by omega
    subst hl0
    apply hP00
    have h0 : shortcutOddCount 0 s = 0 := by simp [shortcutOddCount]
    rwa [h0] at hlP
  have hpred : shortcutStep^[l - 1] s = shortcutStep^[m - 1] y := by
    rw [hseq, ← iterate_add_apply]
    congr 1
    omega
  rw [hweq]
  exact head?_reverse_shortcutWord_eq_false hl1 (hpred ▸ heven)

/-! ## Prefix-freeness -/

/-- Two assigned words for the *same* profit predicate `P` (targets
`X₁, X₂` and budgets arbitrary — neither is used) are never in proper
prefix relation.  This is Sparse's `hpf` argument verbatim: if
`w <+: v`, `w ≠ v`, the length-`l₁` suffix of path 2 has word
`shortcutWord l₁ r₁` (via `shortcutWord_drop`), hence the same
`(l₁, oddCount)`, so `P l₁ _` holds for a shorter suffix of path 2,
contradicting its minimality. -/
theorem assignedGen_not_prefix {X₁ X₂ : ℕ} {P : ℕ → ℕ → Prop}
    {budget₁ budget₂ : ℕ} {w v : List Bool}
    (hw : AssignedGen X₁ P budget₁ w)
    (hv : AssignedGen X₂ P budget₂ v)
    (hne : w ≠ v) : ¬ (w <+: v) := by
  intro hpre
  obtain ⟨l₁, r₁, y₁, m₁, hw₁, _, _, _, _, hP₁, _, _⟩ := hw
  obtain ⟨l₂, r₂, y₂, m₂, hw₂, hl₂m, _, _, hr₂, _, _, hmin₂⟩ := hv
  have hlen₁ : w.length = l₁ := by
    rw [hw₁, List.length_reverse, shortcutWord_length]
  have hlen₂ : v.length = l₂ := by
    rw [hw₂, List.length_reverse, shortcutWord_length]
  obtain ⟨s, hs⟩ := hpre
  have hlt : l₁ < l₂ := by
    have hlen_eq : l₂ = l₁ + s.length := by
      have h := congrArg List.length hs
      rw [List.length_append, hlen₁, hlen₂] at h
      omega
    by_cases hs0 : s = []
    · exfalso
      apply hne
      rw [hs0, List.append_nil] at hs
      exact hs
    · have hpos : 0 < s.length := List.length_pos_of_ne_nil hs0
      omega
  have hslen : s.length = l₂ - l₁ := by
    have h := congrArg List.length hs
    rw [List.length_append, hlen₁, hlen₂] at h
    omega
  -- forward word of path 1 is the suffix of forward word of path 2
  have hrev : shortcutWord l₂ r₂ = s.reverse ++ shortcutWord l₁ r₁ := by
    have h := congrArg List.reverse hs
    rw [hw₁, hw₂, List.reverse_append, List.reverse_reverse,
      List.reverse_reverse] at h
    exact h.symm
  have hdrop : (shortcutWord l₂ r₂).drop (l₂ - l₁)
      = shortcutWord l₁ r₁ := by
    rw [hrev, ← hslen, ← List.length_reverse, List.drop_left]
  have hdrop2 := shortcutWord_drop (l₂ - l₁) l₁ r₂
  rw [show l₂ - l₁ + l₁ = l₂ by omega, hdrop] at hdrop2
  -- hdrop2 : shortcutWord l₁ r₁ = shortcutWord l₁ (step^[l₂-l₁] r₂)
  have hcount : shortcutOddCount l₁ (shortcutStep^[l₂ - l₁] r₂)
      = shortcutOddCount l₁ r₁ := by
    have h1 := shortcutWord_count l₁ r₁
    have h2 := shortcutWord_count l₁ (shortcutStep^[l₂ - l₁] r₂)
    rw [← hdrop2] at h2
    omega
  -- the suffix of path 2 of length l₁ starts at step^[l₂-l₁] r₂
  have hstart : shortcutStep^[m₂ - l₁] y₂
      = shortcutStep^[l₂ - l₁] r₂ := by
    rw [hr₂, ← iterate_add_apply]
    congr 1
    omega
  apply hmin₂ l₁ hlt
  rw [hstart, hcount]
  exact hP₁

/-- Prefix-freeness of the image of assigned words over a finset of
indices, for a fixed `P` (target and budget may depend on the index).
This is the form §6 consumes: `Sᵢ = (classᵢ).image fᵢ` with
`P = Pᵢ`, `X j = Xᵢ(j)`, constant budget. -/
theorem prefixFree_image_assignedGen {ι : Type*} {P : ℕ → ℕ → Prop}
    {X : ι → ℕ} {budget : ι → ℕ} {f : ι → List Bool} {T : Finset ι}
    (hf : ∀ j ∈ T, AssignedGen (X j) P (budget j) (f j)) :
    ∀ w ∈ T.image f, ∀ v ∈ T.image f, w ≠ v → ¬ (w <+: v) := by
  intro w hw v hv hne
  rw [Finset.mem_image] at hw hv
  obtain ⟨j₁, hj₁, rfl⟩ := hw
  obtain ⟨j₂, hj₂, rfl⟩ := hv
  exact assignedGen_not_prefix (hf j₁ hj₁) (hf j₂ hj₂) hne

/-! ## Same word ⇒ congruent targets; fibre bound -/

/-- Members sharing an assigned word have congruent targets modulo
`3^(w.count true)`: both `2^l * Xᵢ` equal `offset` of the common
forward word modulo `3^o` (`offset_eq`), and `2^l` is coprime to
`3^o`.  (Sparse's `hfiber` congruence step, extracted.) -/
theorem assignedGen_target_modEq_of_eq {X₁ X₂ : ℕ} {P : ℕ → ℕ → Prop}
    {budget₁ budget₂ : ℕ} {w : List Bool}
    (h₁ : AssignedGen X₁ P budget₁ w)
    (h₂ : AssignedGen X₂ P budget₂ w) :
    X₁ ≡ X₂ [MOD 3 ^ (w.count true)] := by
  obtain ⟨l₁, r₁, y₁, m₁, hw₁, _, hpath₁, _, _, _, _, _⟩ := h₁
  obtain ⟨l₂, r₂, y₂, m₂, hw₂, _, hpath₂, _, _, _, _, _⟩ := h₂
  have hlen : l₁ = l₂ := by
    have e1 : w.length = l₁ := by
      rw [hw₁, List.length_reverse, shortcutWord_length]
    have e2 : w.length = l₂ := by
      rw [hw₂, List.length_reverse, shortcutWord_length]
    omega
  have hword_eq : shortcutWord l₁ r₁ = shortcutWord l₂ r₂ := by
    have h : (shortcutWord l₁ r₁).reverse
        = (shortcutWord l₂ r₂).reverse := by
      rw [← hw₁, ← hw₂]
    exact List.reverse_injective h
  have hcount_eq : shortcutOddCount l₁ r₁ = shortcutOddCount l₂ r₂ := by
    have e1 := shortcutWord_count l₁ r₁
    have e2 := shortcutWord_count l₂ r₂
    rw [hword_eq] at e1
    omega
  have hwcount : w.count true = shortcutOddCount l₂ r₂ := by
    rw [hw₂, List.count_reverse, shortcutWord_count]
  rw [hwcount]
  have hoff₁ := offset_eq l₁ r₁
  have hoff₂ := offset_eq l₂ r₂
  rw [hpath₁, hcount_eq, hword_eq, hlen] at hoff₁
  rw [hpath₂] at hoff₂
  have hcong : 2 ^ l₂ * X₁
      ≡ 2 ^ l₂ * X₂ [MOD 3 ^ shortcutOddCount l₂ r₂] := by
    have e1 : 2 ^ l₂ * X₁
        ≡ offset (shortcutWord l₂ r₂)
          [MOD 3 ^ shortcutOddCount l₂ r₂] := by
      rw [hoff₁, show 3 ^ shortcutOddCount l₂ r₂ * r₁
          + offset (shortcutWord l₂ r₂)
          = offset (shortcutWord l₂ r₂)
            + 3 ^ shortcutOddCount l₂ r₂ * r₁ by ring]
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
        ⟨r₁, by omega⟩ |>.symm
    have e2 : 2 ^ l₂ * X₂
        ≡ offset (shortcutWord l₂ r₂)
          [MOD 3 ^ shortcutOddCount l₂ r₂] := by
      rw [hoff₂, show 3 ^ shortcutOddCount l₂ r₂ * r₂
          + offset (shortcutWord l₂ r₂)
          = offset (shortcutWord l₂ r₂)
            + 3 ^ shortcutOddCount l₂ r₂ * r₂ by ring]
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
        ⟨r₂, by omega⟩ |>.symm
    exact e1.trans e2.symm
  have hcop : Nat.Coprime (3 ^ shortcutOddCount l₂ r₂) (2 ^ l₂) :=
    Nat.Coprime.pow _ _ (by norm_num [Nat.Coprime])
  exact Nat.ModEq.cancel_left_of_coprime hcop hcong

/-- Fibre bound (§5): if every `j ∈ F ⊆ range (3^N)` has target
`A + 3^e * c * j` in the residue class of `A + 3^e * c * j₀` modulo
`3^o`, with `o ≤ N + e` and `c` coprime to `3`, then
`F.card * 3^o ≤ 3^e * 3^N`.

Instances: `i = 0`: `e = 4`, `c = 16 * 2^L` (Sparse's lemma);
`i = 1`: `e = 5`, `c = 8 * 2^L`; `i = 3 + r`: `e = r + 6`,
`c = 2^(L + 1 - r)`.  In each case `hcong` comes from
`assignedGen_target_modEq_of_eq` plus the affine form of `Xᵢ(j)`. -/
theorem fiber_card_mul_le_gen {A c e o N j₀ : ℕ} (ho : o ≤ N + e)
    (hc : Nat.Coprime c 3)
    {F : Finset ℕ} (hF : F ⊆ Finset.range (3 ^ N))
    (hcong : ∀ j ∈ F, A + 3 ^ e * c * j ≡ A + 3 ^ e * c * j₀ [MOD 3 ^ o]) :
    F.card * 3 ^ o ≤ 3 ^ e * 3 ^ N := by
  by_cases hoe : o ≤ e
  · have hcard : F.card ≤ 3 ^ N := by
      calc F.card ≤ (Finset.range (3 ^ N)).card := Finset.card_le_card hF
        _ = 3 ^ N := Finset.card_range _
    calc F.card * 3 ^ o ≤ 3 ^ N * 3 ^ e :=
          Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by norm_num) hoe)
      _ = 3 ^ e * 3 ^ N := by ring
  · push_neg at hoe
    set d := o - e with hd
    have hdo : o = d + e := by omega
    have hdN : d ≤ N := by omega
    -- all j in F are congruent to j₀ modulo 3^d
    have hmod : ∀ j ∈ F, j ≡ j₀ [MOD 3 ^ d] := by
      intro j hj
      have h := hcong j hj
      rw [hdo] at h
      have hform : ∀ t : ℕ, A + 3 ^ e * c * t = A + 3 ^ e * (c * t) := by
        intro t; ring
      rw [hform j, hform j₀] at h
      have h2 : 3 ^ e * (c * j) ≡ 3 ^ e * (c * j₀) [MOD 3 ^ (d + e)] :=
        Nat.ModEq.add_left_cancel' _ h
      have h3 : c * j ≡ c * j₀ [MOD 3 ^ d] := by
        rw [show d + e = e + d by omega, pow_add] at h2
        have h2' : (3 ^ e * (c * j)) % (3 ^ e * 3 ^ d)
            = (3 ^ e * (c * j₀)) % (3 ^ e * 3 ^ d) := h2
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2'
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h2'
      -- ⚠ CHECK 2 in the header: `Nat.Coprime.pow_left` + `hc.symm`.
      have hcop : Nat.Coprime (3 ^ d) c :=
        Nat.Coprime.pow_left d hc.symm
      exact Nat.ModEq.cancel_left_of_coprime hcop h3
    -- inject F into range (3^(N-d)) via j ↦ j / 3^d
    have hcard : F.card ≤ 3 ^ (N - d) := by
      have hinj : Set.InjOn (fun j => j / 3 ^ d) F := by
        intro a ha b hb hab
        have hmodab : a ≡ b [MOD 3 ^ d] :=
          (hmod a ha).trans (hmod b hb).symm
        have hmodab' : a % (3 ^ d) = b % (3 ^ d) := hmodab
        have ea := Nat.div_add_mod a (3 ^ d)
        have eb := Nat.div_add_mod b (3 ^ d)
        dsimp only at hab
        rw [hab] at ea
        omega
      calc F.card ≤ (Finset.range (3 ^ (N - d))).card := by
            apply Finset.card_le_card_of_injOn (fun j => j / 3 ^ d) _ hinj
            intro j hj
            dsimp only
            rw [Finset.mem_coe, Finset.mem_range]
            have hjN : j < 3 ^ N := Finset.mem_range.mp (hF hj)
            rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ d)]
            calc j < 3 ^ N := hjN
              _ = 3 ^ (N - d) * 3 ^ d := by
                    rw [← pow_add]; congr 1; omega
        _ = 3 ^ (N - d) := Finset.card_range _
    calc F.card * 3 ^ o = 3 ^ e * (F.card * 3 ^ d) := by
          rw [hdo, pow_add]; ring
      _ ≤ 3 ^ e * (3 ^ (N - d) * 3 ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)
      _ = 3 ^ e * 3 ^ N := by
          rw [← pow_add, show N - d + d = N by omega]

end CollatzConjecture.CaseBAssignedGen
