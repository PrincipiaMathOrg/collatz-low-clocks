import Mathlib

/- [lean-e] Active1-boundary = episode-start, stage 1 (draft for
lean-b21eeb7547dc): abstract span combinatorics. A span is a pair
(lo, hi) of naturals covering d when lo <= d <= hi; activeCount is the
number of spans in a list covering d. A span covering d+1 but not d
starts exactly at d+1; spans covering consecutive positions d and d+1
overlap or abut; activeCount = 1 gives a unique covering span. The
episode/cluster definition from occurrences with gaps <= G, the
boundary count bound, census numbers, and Collatz dynamics are NOT
established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

def covers (s : ℕ × ℕ) (d : ℕ) : Prop := s.1 ≤ d ∧ d ≤ s.2

instance (s : ℕ × ℕ) (d : ℕ) : Decidable (covers s d) := by
  unfold covers; infer_instance

def activeCount (spans : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  (spans.filter (fun s => covers s d)).length

theorem start_eq_succ_of_covers_succ_not_covers {s : ℕ × ℕ} {d : ℕ}
    (h1 : covers s (d + 1)) (h0 : ¬ covers s d) :
    s.1 = d + 1 := by
  unfold covers at h1 h0
  omega

theorem overlap_or_abut_of_covers_consecutive {s t : ℕ × ℕ} {d : ℕ}
    (hs : covers s d) (ht : covers t (d + 1)) :
    s.1 ≤ t.2 ∧ t.1 ≤ s.2 + 1 := by
  unfold covers at hs ht
  omega

theorem exists_unique_of_activeCount_eq_one {spans : List (ℕ × ℕ)}
    {d : ℕ} (h : activeCount spans d = 1) :
    ∃ s ∈ spans, covers s d ∧
      ∀ t ∈ spans, covers t d → t = s := by
  unfold activeCount at h
  match hf : spans.filter (fun s => covers s d) with
  | [] => simp [hf] at h
  | [s] =>
    have hsmem : s ∈ spans.filter (fun s => covers s d) := by
      rw [hf]; exact List.mem_singleton_self s
    rw [List.mem_filter] at hsmem
    refine ⟨s, hsmem.1, by simpa using hsmem.2, ?_⟩
    intro t htmem htcov
    have htfilter : t ∈ spans.filter (fun s => covers s d) :=
      List.mem_filter.mpr ⟨htmem, by simpa using htcov⟩
    rw [hf] at htfilter
    exact List.mem_singleton.mp htfilter
  | s :: t :: rest => simp [hf] at h

theorem activeCount_eq_zero_iff {spans : List (ℕ × ℕ)} {d : ℕ} :
    activeCount spans d = 0 ↔ ∀ s ∈ spans, ¬ covers s d := by
  unfold activeCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h s hs
    simpa using h s hs
  · intro h s hs
    simpa using h s hs

end CollatzConjecture.EpisodeStart
