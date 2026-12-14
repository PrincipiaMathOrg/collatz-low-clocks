import Collatz.Community.Ledger.ForwardSourceCofinal
import Collatz.Community.Ledger.MixedAffineSourceRule

/-! Genuine deletions caused by the mixed-word filter at row 5755. -/
namespace CollatzConjecture.MixedWordSourceFamily

open Function TriplingOneFamilySparseRequests FullHorizonOccupancy
open MixedAffineSourceRule (row5755)

abbrev zeroRow := ForwardSourceCofinal.rowZero
abbrev parentAt (s : ℕ) := 3304810+7962624*s
abbrev origin (s : ℕ) := 4957215+11943936*s
abbrev Earlier (B : ℕ) := sparse Nat.size ForwardSourceCofinal.remaining B = true

def Incidence (B M : ℕ) : Prop := ∀ {r : RequestRay}, r ∈ TriplingMersenneSupport.paperRequests →
  ∀ j s, parent r j = B+M*s → r = zeroRow ∨ r = row5755

private theorem row_prior : row5755 ∈ ForwardSourceCofinal.remaining :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨List.mem_of_getElem? MixedAffineSourceRule.paper_row5755, by decide⟩, by decide +kernel⟩

private theorem binary_length {n : ℕ} (hn : 0 < n) : n.size = n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le hn.ne'))

/-- Row zero is the only other row meeting the progression. Its tenth iterate
is below its own source for every cofactor. -/
theorem zero_drop (s : ℕ) : let n := 13219239+31850496*s; drops n n.size n = true := by
  dsimp only
  let n := 13219239+31850496*s
  change drops n n.size n = true
  have pos : 0 < n := by dsimp [n]; omega
  have time : 10 ≤ n.size := Nat.le_trans (by decide : 10 ≤ (13219239:ℕ).size)
    (Nat.size_le_size (Nat.le_add_right ..))
  have low : shortcutStep^[10] n < n := by
    dsimp only [n]
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^10 ∣ 31850496)]
    change 9410963+22674816*s < 13219239+31850496*s
    omega
  cases test : drops n n.size n with
  | true => rfl
  | false =>
    rw [binary_length pos] at test time
    exact False.elim (Nat.not_lt_of_ge (((live_iff_drops pos).mpr test).2 10 time) low)

private theorem absent {B : ℕ}
    (incident : ∀ {r : RequestRay}, r ∈ TriplingMersenneSupport.paperRequests →
        ∀ j, parent r j = B → r = zeroRow ∨ r = row5755)
    (dies : let n := 4*B-1; drops n n.size n = true) :
    sparse Nat.size MixedAffineSourceRule.remaining B = false := by
  cases test : sparse Nat.size MixedAffineSourceRule.remaining B with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨r, mem, j, _, hit, _, survives⟩ := sparse_iff.mp test
    obtain ⟨earlier, kept⟩ := List.mem_filter.mp mem
    have original := (List.mem_filter.mp (List.mem_filter.mp earlier).1).1
    rcases incident original j hit with first | removed
    · subst r
      have eq : source zeroRow j = 4*B-1 := by
        change 154+144*j = B at hit
        change 615+576*j = 4*B-1
        omega
      rw [eq, dies] at survives
      exact Bool.noConfusion survives
    · subst r
      change !MixedAffineSourceRule.covered MixedAffineSourceRule.catalog row5755 = true at kept
      rw [MixedAffineSourceRule.covered_row5755] at kept
      exact Bool.noConfusion kept

/-- The base parent has a live row-5755 source and no surviving incident row after its deletion. -/
theorem base_strict (inc : Incidence 650602 107495424) :
    Earlier 650602 ∧ sparse Nat.size MixedAffineSourceRule.remaining 650602 = false := by
  constructor
  · exact List.any_eq_true.mpr ⟨row5755, row_prior, by decide +kernel⟩
  · apply absent (fun mem j hit => inc mem j 0 hit)
    decide +kernel

theorem removed_at (inc : Incidence 3304810 7962624) (s : ℕ) :
    sparse Nat.size MixedAffineSourceRule.remaining (parentAt s) = false := by
  apply absent (fun mem j hit => inc mem j s hit)
  have shape : 4*parentAt s-1 = 13219239+31850496*s := by unfold parentAt; omega
  dsimp only
  rw [shape]
  exact zero_drop s

theorem forced : ∀ i, i ≤ 14 → 2^i ≤ shortcutSlope i 4957215 := by
  have finite : ∀ i : Fin 15, 2^(i:ℕ) ≤ shortcutSlope (i:ℕ) 4957215 := by decide +kernel
  exact fun i hi => finite ⟨i, by omega⟩

theorem earlier_of_live {s : ℕ} (live : Live (origin s)) : Earlier (parentAt s) := by
  apply sparse_iff.mpr
  refine ⟨row5755, row_prior, 8+24*s, by decide, ?_, ?_, ?_⟩
  · change 650602+331776*(8+24*s) = 3304810+7962624*s
    omega
  · unfold parentAt
    omega
  · have shape : source row5755 (8+24*s) = origin s := by
      change 975903+497664*(8+24*s) = 4957215+11943936*s
      omega
    rw [shape, binary_length live.1]
    exact (live_iff_drops live.1).mp live

theorem cofinal_removed (inc : Incidence 3304810 7962624) (K : ℕ) :
    ∃ B, K < B ∧ Earlier B ∧ sparse Nat.size MixedAffineSourceRule.remaining B = false := by
  have order : (11943936 : ℕ).factorization 2 = 14 := by decide +kernel
  have pre : ∀ i ≤ (11943936:ℕ).factorization 2, 2^i ≤ shortcutSlope i 4957215 := by
    simpa only [order] using forced
  obtain ⟨n, far, res, live⟩ := (progression_iff 4957215 11943936 (by decide)).mpr pre (2*K+4957215)
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' (by omega : 4957215 ≤ n)).mp res.symm
  have eq : n = origin s := by unfold origin; omega
  rw [eq] at far live
  refine ⟨parentAt s, ?_, earlier_of_live live, removed_at inc s⟩
  unfold origin at far
  unfold parentAt
  omega

#print axioms zero_drop
#print axioms base_strict
#print axioms cofinal_removed
end CollatzConjecture.MixedWordSourceFamily
