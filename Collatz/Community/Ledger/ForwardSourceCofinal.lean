import Collatz.Community.Ledger.ForwardSourceReduction
import Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

/-! A progression containing arbitrarily large surviving row-326 parents
whose other two incident sources both have an ordinary descent. -/

namespace CollatzConjecture.ForwardSourceCofinal

open Function TriplingOneFamilySparseRequests FullHorizonOccupancy
open ForwardSourceReduction (forwardTest row326)

abbrev parentAt (s : ℕ) := 20375434+1528823808*s
abbrev origin (s : ℕ) := 537243+40310784*s
abbrev rowZero : RequestRay := ⟨615,576,154,144⟩
abbrev rowTwentySeven : RequestRay := ⟨64071,41472,911242,589824⟩
abbrev remaining := SourcePriceReduction.retained.filter (fun r => !(forwardTest 30 r))

def Incidence : Prop :=
  ∀ r ∈ TriplingMersenneSupport.paperRequests, ∀ j s,
    parent r j = parentAt s → r = rowZero ∨ r = rowTwentySeven ∨ r = row326

private theorem binary_length {n : ℕ} (hn : 0 < n) : n.size = n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le hn.ne'))

private theorem drops_at {n j : ℕ} (pn : 0 < n) (time : j ≤ n.size)
    (lt : shortcutStep^[j] n < n) : drops n n.size n = true := by
  cases test : drops n n.size n with
  | true => rfl
  | false =>
    rw [binary_length pn] at test time
    have live := (FullHorizonOccupancy.live_iff_drops pn).mpr test
    exact False.elim (Nat.not_lt_of_ge (live.2 j time) lt)

/-- At every cofactor the row-zero source drops at clock eight. -/
theorem zero_drop (s : ℕ) :
    let n := 81501735+6115295232*s
    drops n n.size n = true := by
  dsimp only
  apply drops_at (j := 8) (by omega)
  · exact Nat.le_trans (by decide : 8 ≤ (81501735 : ℕ).size) (Nat.size_le_size (Nat.le_add_right ..))
  · rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^8 ∣ 6115295232)]
    change 77362976+5804752896*s < 81501735+6115295232*s
    omega

/-- The row-27 source drops at clock twelve on the same progression. -/
theorem twentySeven_drop (s : ℕ) :
    let n := 1432647+107495424*s
    drops n n.size n = true := by
  dsimp only
  apply drops_at (j := 12) (by omega)
  · exact Nat.le_trans (by decide : 12 ≤ (1432647 : ℕ).size) (Nat.size_le_size (Nat.le_add_right ..))
  · rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^12 ∣ 107495424)]
    change 764942+57395628*s < 1432647+107495424*s
    omega

theorem row326_forced : ∀ i ≤ (40310784 : ℕ).factorization 2, 2^i ≤ shortcutSlope i 537243 := by
  have order : (40310784 : ℕ).factorization 2 = 11 := by decide +kernel
  have all : ∀ i : Fin 12, 2^(i : ℕ) ≤ shortcutSlope (i : ℕ) 537243 := by decide +kernel
  intro i hi
  exact all ⟨i, by omega⟩

theorem cofinal_origins (K : ℕ) : ∃ s, K < parentAt s ∧ FullHorizonOccupancy.Live (origin s) := by
  have supply := (FullHorizonOccupancy.progression_iff 537243 40310784 (by decide)).mpr row326_forced
  obtain ⟨n, large, congruence, live⟩ := supply (K+537243)
  have hn : 537243 ≤ n := by omega
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hn).mp congruence.symm
  have eq : n = origin s := by dsimp [origin]; omega
  rw [eq] at large live
  exact ⟨s, by unfold parentAt origin at *; omega, live⟩

theorem prior_support {s : ℕ} (live : FullHorizonOccupancy.Live (origin s)) :
    SourcePriceReduction.Support (parentAt s) := by
  apply sparse_iff.mpr
  refine ⟨row326, List.mem_filter.mpr
    ⟨List.mem_of_getElem? ForwardSourceReduction.paper_row326, ForwardSourceReduction.row326_old_keep⟩,
    81*s, by decide, ?_, ?_, ?_⟩
  · change 20375434+18874368*(81*s) = 20375434+1528823808*s
    omega
  · unfold parentAt
    omega
  · have eq : source row326 (81*s) = origin s := by
      change 537243+497664*(81*s) = 537243+40310784*s
      omega
    rw [eq, binary_length live.1]
    exact (FullHorizonOccupancy.live_iff_drops live.1).mp live

theorem removed_at (inc : Incidence) (s : ℕ) : sparse Nat.size remaining (parentAt s) = false := by
  cases test : sparse Nat.size remaining (parentAt s) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨r, mem, j, _, hit, _, survives⟩ := sparse_iff.mp test
    obtain ⟨prior, kept⟩ := List.mem_filter.mp mem
    have original := (List.mem_filter.mp prior).1
    rcases inc r original j s hit with zero | twentySeven | last
    · subst r
      change 154+144*j = 20375434+1528823808*s at hit
      have eq : source rowZero j = 81501735+6115295232*s := by
        change 615+576*j = _
        omega
      rw [eq, zero_drop s] at survives
      exact Bool.noConfusion survives
    · subst r
      change 911242+589824*j = 20375434+1528823808*s at hit
      have eq : source rowTwentySeven j = 1432647+107495424*s := by
        change 64071+41472*j = _
        omega
      rw [eq, twentySeven_drop s] at survives
      exact Bool.noConfusion survives
    · subst r
      simp [ForwardSourceReduction.row326_test] at kept

/-- The support lost to the forward filter is unbounded inside the support
    left by the first nineteen deletions. -/
theorem cofinal_removed (inc : Incidence) (K : ℕ) :
    ∃ B, K < B ∧ SourcePriceReduction.Support B ∧ sparse Nat.size remaining B = false := by
  obtain ⟨s, far, live⟩ := cofinal_origins K
  exact ⟨parentAt s, far, prior_support live, removed_at inc s⟩

#print axioms zero_drop
#print axioms twentySeven_drop
#print axioms row326_forced
#print axioms cofinal_origins
#print axioms cofinal_removed

end CollatzConjecture.ForwardSourceCofinal
