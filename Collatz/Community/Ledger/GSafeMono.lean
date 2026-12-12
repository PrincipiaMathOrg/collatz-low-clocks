import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingIntervalM96Coordinates

/-! # The cover test is antitone in the charged class list

Removing charged classes only enlarges the set of permitted gate forms, so every word, fork
and cover accepted by `gSafe bl` is accepted by `gSafe bl'` whenever every class of `bl'` is a
class of `bl`. In particular a cover certificate checked at a rank with more classes (e.g. the
97-class mask of n-7aae115653) transfers verbatim to any sub-list (e.g. M96, n-8da5b2e30c). -/

namespace CollatzConjecture.GSafeMono
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private stepForm follow finish from Collatz.Community.Ledger.TriplingTowerForkRoute

theorem stepForm_mono {f g : Form → Bool} (hfg : ∀ x, f x = true → g x = true)
    (x : Form) (op : ℕ) (y : Form) (h : stepForm f x op = some y) : stepForm g x op = some y := by
  match op, h with
  | 0, h => exact h
  | 1, h => exact h
  | 2, h => exact h
  | 3, h => exact h
  | 4, h =>
    simp only [stepForm] at h ⊢
    split at h
    · rename_i hc
      split
      · exact h
      · rename_i hn; exact (hn ⟨hc.1, hc.2.1, hfg _ hc.2.2⟩).elim
    · simp at h
  | 5, h =>
    simp only [stepForm] at h ⊢
    split at h
    · rename_i hc
      split
      · exact h
      · rename_i hn; exact (hn ⟨hc.1, hc.2.1, hfg _ hc.2.2⟩).elim
    · simp at h
  | _+6, h => simp [stepForm] at h

theorem follow_mono {f g : Form → Bool} (hfg : ∀ x, f x = true → g x = true) :
    ∀ (w : List ℕ) (x y : Form), follow f x w = some y → follow g x w = some y
  | [], _, _, h => h
  | op :: rest, x, y, h => by
    change (stepForm f x op).bind (fun z => follow f z rest) = some y at h
    change (stepForm g x op).bind (fun z => follow g z rest) = some y
    cases e : stepForm f x op with
    | none => rw [e] at h; simp at h
    | some z =>
      rw [e] at h
      rw [stepForm_mono hfg x op z e]
      exact follow_mono hfg rest z y h

theorem finish_follow_mono {f g : Form → Bool} (hfg : ∀ x, f x = true → g x = true)
    {A S den : ℕ} {x : Form} {w : List ℕ} (h : finish A S den (follow f x w) = true) :
    finish A S den (follow g x w) = true := by
  cases ho : follow f x w with
  | none => rw [ho] at h; simp [finish] at h
  | some y => rw [ho] at h; rw [follow_mono hfg w x y ho]; exact h

theorem pay_mono {bl bl' : List (ℕ × ℕ)} (hsub : ∀ c ∈ bl', c ∈ bl) (A S : ℕ) :
    ∀ x, pay bl A S x = true → pay bl' A S x = true := by
  intro x h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr (fun c hc => List.all_eq_true.mp h1 c (hsub c hc)), h2⟩

theorem gPlain_mono {bl bl' : List (ℕ × ℕ)} (hsub : ∀ c ∈ bl', c ∈ bl) {a s F den : ℕ}
    {w : List ℕ} (h : gPlain bl a s F den w = true) : gPlain bl' a s F den w = true :=
  finish_follow_mono (pay_mono hsub _ _) h

theorem gFork_mono {bl bl' : List (ℕ × ℕ)} (hsub : ∀ c ∈ bl', c ∈ bl) {a s F den : ℕ}
    {pre l r : List ℕ} (h : gFork bl a s F den pre l r = true) :
    gFork bl' a s F den pre l r = true := by
  delta gFork at h ⊢
  dsimp only at h ⊢
  cases ho : follow (pay bl (F*a) (F*s)) (a,s) pre with
  | none => rw [ho] at h; simp at h
  | some x =>
    rw [ho] at h
    rw [follow_mono (pay_mono hsub _ _) pre (a,s) x ho]
    dsimp only at h ⊢
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨h1, finish_follow_mono (pay_mono hsub _ _) h2⟩, finish_follow_mono (pay_mono hsub _ _) h3⟩

/-- `gSafe` is antitone in the list of charged classes. -/
theorem gSafe_mono {bl bl' : List (ℕ × ℕ)} (hsub : ∀ c ∈ bl', c ∈ bl) {F den : ℕ} :
    ∀ (t : NCover) (a s : ℕ), gSafe bl F den t a s = true → gSafe bl' F den t a s = true
  | .word w, a, s, h => by
    simp only [gSafe] at h ⊢; exact gPlain_mono hsub h
  | .fork p l r, a, s, h => by
    simp only [gSafe] at h ⊢; exact gFork_mono hsub h
  | .two l r, a, s, h => by
    simp only [gSafe, Bool.and_eq_true] at h ⊢
    exact ⟨gSafe_mono hsub l _ _ h.1, gSafe_mono hsub r _ _ h.2⟩
  | .three l m r, a, s, h => by
    simp only [gSafe, Bool.and_eq_true] at h ⊢
    exact ⟨⟨gSafe_mono hsub l _ _ h.1.1, gSafe_mono hsub m _ _ h.1.2⟩,
      gSafe_mono hsub r _ _ h.2⟩

/-- An accepted 38-interval cover at a class list gives the interval at every sub-list. -/
theorem interval_of_sub {bl bl' : List (ℕ × ℕ)} (hsub : ∀ c ∈ bl', c ∈ bl) {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) : gSafe bl' 38 38 t 2 1 = true :=
  gSafe_mono hsub t 2 1 ht

#print axioms gSafe_mono
#print axioms interval_of_sub
end CollatzConjecture.GSafeMono

/-! # Every cover accepted at the 97-class rank is accepted at M96

`m97` is the 97-class mask of n-7aae115653 (`TriplingIntervalSelectiveTernary.marks`): the 35
retained classes, the ternary residue 1 charged off 28 mod 32, and 3^14-17 charged off 28 mod 32.
M96 (`TriplingIntervalM96Coordinates.marks`) additionally frees 30 mod 32 for the residue 1, so it
is a sub-list, and by `GSafeMono.gSafe_mono` every certificate transfers, in particular the paid
3^19 cylinder and any future global 38-interval cover at m97. -/

namespace CollatzConjecture.TriplingIntervalM96Transfer
open TriplingChargedClassRank TriplingIntervalM96Coordinates
open TriplingLowClockTree (NCover)

/-- The 97-class mask of n-7aae115653, written with the M96 building blocks. -/
def m97 : List (ℕ × ℕ) := retained ++ selective 1 [28] ++ selective 4782952 [28]

theorem m97_length : m97.length = 97 := by decide +kernel

theorem sub : ∀ c ∈ marks, c ∈ m97 := by
  have h : marks.all (fun c => decide (c ∈ m97)) = true := by decide +kernel
  intro c hc
  simpa using List.all_eq_true.mp h c hc

/-- Any cover test passed at the 97-class mask is passed at M96. -/
theorem transfer {F den : ℕ} (t : NCover) (a s : ℕ) (h : gSafe m97 F den t a s = true) :
    gSafe marks F den t a s = true :=
  GSafeMono.gSafe_mono sub t a s h

/-- A global 38-interval cover at the 97-class mask is one at M96. -/
theorem interval {t : NCover} (h : gSafe m97 38 38 t 2 1 = true) :
    gSafe marks 38 38 t 2 1 = true :=
  transfer t 2 1 h

#print axioms transfer
end CollatzConjecture.TriplingIntervalM96Transfer
