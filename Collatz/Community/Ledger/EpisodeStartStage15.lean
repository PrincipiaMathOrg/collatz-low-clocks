import Collatz.Community.Ledger.EpisodeStartStage14

/- [lean-e] Episode-start stage 15 (draft, do-not-submit until stage 14
lands): membership characterizations for lean-b21eeb7547dc. A start
is a boundary successor iff some boundary precedes it; an excess
start is exactly a start no boundary precedes. Cluster
construction, census numbers and Collatz dynamics are NOT
established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem mem_successor_image_iff {boundaries : Finset ℕ} {s : ℕ} :
    s ∈ boundaries.image (fun d => d + 1) ↔
      ∃ d ∈ boundaries, d + 1 = s := by
  constructor
  · intro hs
    obtain ⟨d, hd, hds⟩ := Finset.mem_image.mp hs
    exact ⟨d, hd, hds⟩
  · rintro ⟨d, hd, rfl⟩
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩

theorem mem_excess_starts_iff {boundaries starts : Finset ℕ}
    {s : ℕ} :
    s ∈ starts \ boundaries.image (fun d => d + 1) ↔
      s ∈ starts ∧ ∀ d ∈ boundaries, d + 1 ≠ s := by
  rw [Finset.mem_sdiff, mem_successor_image_iff]
  constructor
  · rintro ⟨hs, hnot⟩
    exact ⟨hs, fun d hd hds => hnot ⟨d, hd, hds⟩⟩
  · rintro ⟨hs, hne⟩
    exact ⟨hs, fun ⟨d, hd, hds⟩ => hne d hd hds⟩

theorem excess_start_not_successor {boundaries starts : Finset ℕ}
    {s : ℕ}
    (hs : s ∈ starts \ boundaries.image (fun d => d + 1))
    {d : ℕ} (hd : d ∈ boundaries) : d + 1 ≠ s :=
  (mem_excess_starts_iff.mp hs).2 d hd

end CollatzConjecture.EpisodeStart
