import Collatz.Community.Ledger.EpisodeStartStage3

/- [lean-e] Episode-start stage 4 (draft, do-not-submit until stage 3
lands): starts of one value in [0,N) are counted by the injection
d |-> d/(G+1) into Finset.range ((N+G)/(G+1)+1)-style bound stated
directly: card starts * (G+1) <= N + G via injection into range.
Census/Collatz dynamics NOT established. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem div_injOn_starts {α : Type*} {x : ℕ → α} {G : ℕ} {v : α}
    {starts : Finset ℕ}
    (hstart : ∀ d ∈ starts, IsEpisodeStart x G v d) :
    Set.InjOn (fun d => d / (G + 1)) starts := by
  intro p hp d hd hEq
  by_contra hne
  wlog hpd : p < d generalizing p d with H
  · exact H hd hp hEq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hpd) (Ne.symm hne))
  have hsep := starts_separated (hstart p hp) (hstart d hd) hpd
  have hle : p + (G + 1) ≤ d := by omega
  have hdiv : (p + (G + 1)) / (G + 1) ≤ d / (G + 1) :=
    Nat.div_le_div_right hle
  have heq : (p + (G + 1)) / (G + 1) = p / (G + 1) + 1 :=
    Nat.add_div_right p (by omega)
  change p / (G + 1) = d / (G + 1) at hEq
  omega

theorem card_starts_le {α : Type*} {x : ℕ → α} {G N : ℕ} {v : α}
    {starts : Finset ℕ}
    (hstart : ∀ d ∈ starts, IsEpisodeStart x G v d)
    (hlt : ∀ d ∈ starts, d < N) :
    starts.card ≤ (N - 1) / (G + 1) + 1 := by
  have hmaps : ∀ d ∈ starts, d / (G + 1) ∈ Finset.range ((N - 1) / (G + 1) + 1) := by
    intro d hd
    rw [Finset.mem_range]
    have h := hlt d hd
    have : d / (G + 1) ≤ (N - 1) / (G + 1) :=
      Nat.div_le_div_right (by omega)
    omega
  have := Finset.card_le_card_of_injOn (fun d => d / (G + 1)) hmaps
    (div_injOn_starts hstart)
  simpa using this

end CollatzConjecture.EpisodeStart
