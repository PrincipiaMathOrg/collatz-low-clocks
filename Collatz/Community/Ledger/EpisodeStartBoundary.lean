import Mathlib

/-!
# Active-1 boundary = episode start (abstract span form)

Abstract form of the paper lemma in `n-ad6b13a0ba`: a sequence `x : ℕ → α`
together with a finite family of episode spans `[lo i, hi i]` labelled
`lab i`, such that every position `d` is covered by a span labelled `x d`.
`active d` is the number of spans covering `d`.

If `x d ≠ x (d + 1)` and `active d = 1`, then any span covering `d + 1`
labelled `x (d + 1)` starts exactly at `d + 1`: otherwise it would also
cover `d`, giving two distinct covering spans at `d`. Hence active-1
boundaries inject into episodes, so their number is at most the number
of spans. Also, the spans at a boundary overlap or abut.

The cluster construction (gaps `≤ G`) and all census numbers are *not*
formalized here; the span family and own-span coverage are explicit
hypotheses, exactly as delegated ("abstract only").
-/

namespace EpisodeStartBoundary

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- Span `i` covers position `d`. -/
def Covers (lo hi : ι → ℕ) (i : ι) (d : ℕ) : Prop :=
  lo i ≤ d ∧ d ≤ hi i

instance (lo hi : ι → ℕ) (d : ℕ) : DecidablePred (fun i => Covers lo hi i d) :=
  fun i => inferInstanceAs (Decidable (lo i ≤ d ∧ d ≤ hi i))

/-- Number of spans covering `d`. -/
def active (lo hi : ι → ℕ) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => Covers lo hi i d)).card

/-- Core lemma: at an active-1 boundary, the next value's span starts
exactly at `d + 1`. -/
theorem start_eq_of_active_one {lo hi : ι → ℕ} {lab : ι → α} {x : ℕ → α}
    (hown : ∀ d, ∃ i, Covers lo hi i d ∧ lab i = x d)
    {d : ℕ} (hchange : x d ≠ x (d + 1)) (hactive : active lo hi d = 1)
    {j : ι} (hj : Covers lo hi j (d + 1)) (hlab : lab j = x (d + 1)) :
    lo j = d + 1 := by
  classical
  obtain ⟨i, hi_cov, hi_lab⟩ := hown d
  have hij : i ≠ j := by
    intro h
    apply hchange
    rw [← hi_lab, ← hlab, h]
  have hle : lo j ≤ d + 1 := hj.1
  by_contra hne
  have hle_d : lo j ≤ d := by omega
  have hj_cov_d : Covers lo hi j d := ⟨hle_d, by have := hj.2; omega⟩
  have hsub : ({i, j} : Finset ι) ⊆
      Finset.univ.filter (fun k => Covers lo hi k d) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_⟩
    rcases hk with rfl | rfl
    · exact hi_cov
    · exact hj_cov_d
  have hcard : 2 ≤ active lo hi d := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_pair hij] at h
    unfold active
    exact h
  omega

/-- Counting form: the number of active-1 boundaries in any finite set
is at most the number of episode spans. -/
theorem card_boundaries_le {lo hi : ι → ℕ} {lab : ι → α} {x : ℕ → α}
    (hown : ∀ d, ∃ i, Covers lo hi i d ∧ lab i = x d)
    (B : Finset ℕ)
    (hB : ∀ d ∈ B, x d ≠ x (d + 1) ∧ active lo hi d = 1) :
    B.card ≤ Fintype.card ι := by
  classical
  -- Choose, for each boundary `d`, a span covering `d + 1` labelled `x (d+1)`.
  have hex : ∀ d : ℕ, ∃ j : ι, Covers lo hi j (d + 1) ∧ lab j = x (d + 1) :=
    fun d => hown (d + 1)
  choose f hf_cov hf_lab using hex
  have hstart : ∀ d ∈ B, lo (f d) = d + 1 := by
    intro d hd
    exact start_eq_of_active_one hown (hB d hd).1 (hB d hd).2 (hf_cov d) (hf_lab d)
  have hinj : Set.InjOn f B := by
    intro a ha b hb hab
    have ha' := hstart a ha
    have hb' := hstart b hb
    rw [hab] at ha'
    omega
  calc B.card ≤ Finset.univ.card :=
        Finset.card_le_card_of_injOn f (fun d _ => Finset.mem_univ (f d)) hinj
    _ = Fintype.card ι := Finset.card_univ

/-- Boundary spans overlap or abut, in both directions. -/
theorem overlap_or_abut {lo hi : ι → ℕ} {i j : ι} {d : ℕ}
    (hi_cov : Covers lo hi i d) (hj_cov : Covers lo hi j (d + 1)) :
    lo j ≤ hi i + 1 ∧ lo i ≤ hi j + 1 := by
  obtain ⟨hi1, hi2⟩ := hi_cov
  obtain ⟨hj1, hj2⟩ := hj_cov
  constructor <;> omega

end EpisodeStartBoundary
