import Collatz.Community.Ledger.SymmetricShare
import Collatz.Community.Ledger.TriplingSparsePaidBankShell

/-!
# A sharper upper count of the sparse set `S`

`SymmetricShare.sparse_le_tot` bounds `#{c ≤ X : S c}` by
`18822 * (6 * tot dyadicBarrier (X.log2 + 5))`.  Measured against the exact count of `S`
below `2 ^ 34` (12,634,218) that bound overshoots by `2 ^ 25.3`, and since every proved share
of `S` is a quotient against it, the overshoot caps every share constant.

Two sharpenings, both in the length of the barrier word counted:

* `sparse_le_sharp` (unconditional): the geometric sum over the dyadic shells is summed with
  `FullHorizonShare.totV_shift_sum` instead of `sumV_le_six`, which lands on
  `tot dyadicBarrier (X.log2 + 3)` rather than `tot dyadicBarrier (X.log2 + 5)`.  Two
  barrier levels, hence a factor `2 ^ 2` in every downstream share constant (the share proofs
  convert levels to powers of two with `FullHorizonShare.tot_add_le`).

* `sparse_le_sharp_tern` (one finite table hypothesis): a sparse parent on the ray `r` has its
  live source in the fixed class `r.sourceBase` modulo the odd part of `r.sourceStride`, so
  `FullHorizonOccupancy.live_odd_modulus_ballot` counts it with barrier words of length
  `m - Q.log2` on the shell `m`, not `m`.  With `Q = 9`, which divides the source stride of
  every one of the 18,822 rows (checked outside Lean, see the note), the bound becomes
  `112933 * tot dyadicBarrier X.log2`: five levels below `sparse_le_tot`, hence a factor
  `2 ^ 5`.

Nothing here touches the lower counts, so the gain passes to every share theorem that divides
by this upper count.  Measured at `X = 2 ^ 34 - 1`: `sparse_le_tot` gives `2 ^ 48.93`,
`sparse_le_sharp_tern` gives `2 ^ 43.93` against the exact `2 ^ 23.59`.
-/

namespace CollatzConjecture.SparseUpperCount

set_option maxRecDepth 8000

open Finset
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open CollatzConjecture.FullHorizonOccupancy
open CollatzConjecture.FullHorizonShare

/-! ## The barrier word count along the dyadic shells -/

private theorem totE (j : ℕ) :
    ∑ k ∈ range (j + 1), ballotCount dyadicBarrier j k = tot dyadicBarrier j := rfl

/-- `tot dyadicBarrier` summed along the shells `0, 1, …, M - 1` with a fixed shift `e`.
Two levels tighter than `sumV_le_six`, which bounds the unshifted sum by
`6 * tot dyadicBarrier (M + 1)`. -/
theorem shift_sum_le (e M : ℕ) :
    ∑ m ∈ range M, tot dyadicBarrier (m - e) ≤
      6 * tot dyadicBarrier (M - 1 - e) + 2 * M := by
  have key := totV_shift_sum (M - 1 - e) 0 M
  have hre : ∑ d ∈ range M, tot dyadicBarrier (M - 1 - e - (0 + d)) =
      ∑ m ∈ range M, tot dyadicBarrier (m - e) := by
    rw [← Finset.sum_range_reflect (fun m => tot dyadicBarrier (m - e)) M]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd' : d < M := mem_range.mp hd
    congr 1
    omega
  rw [hre] at key
  simpa using key

/-- Every live number below `2 ^ M` lies in the dyadic shell of its binary logarithm. -/
theorem live_shell_cover (M : ℕ) (p : ℕ → Prop) [DecidablePred Live] [DecidablePred p] :
    (range (2 ^ M)).filter (fun n => Live n ∧ p n) ⊆
      (range M).biUnion (fun m =>
        (Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n => Live n ∧ p n)) := by
  intro n hn
  obtain ⟨hr0, hlive, hp⟩ := mem_filter.mp hn
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hlive.1
  have hlt : n < 2 ^ M := mem_range.mp hr0
  have hlog : n.log2 < M := by
    by_contra h
    have h1 : (2 : ℕ) ^ M ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ n.log2 ≤ n := Nat.log2_self_le hn0
    omega
  refine mem_biUnion.mpr ⟨n.log2, mem_range.mpr hlog, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,
    hlive, hp⟩⟩
  · exact Nat.log2_self_le hn0
  · exact (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)

/-- **Live numbers below a power of two in one odd residue class.**  The class cuts the
barrier length by `Q.log2` on every shell. -/
theorem live_class_below_pow (M Q r : ℕ) (cop : Nat.Coprime 2 Q) (qp : 0 < Q)
    [DecidablePred Live] :
    ((range (2 ^ M)).filter (fun n => Live n ∧ n ≡ r [MOD Q])).card ≤
      6 * tot dyadicBarrier (M - 1 - Q.log2) + 2 * M := by
  refine (card_le_card (live_shell_cover M (fun n => n ≡ r [MOD Q]))).trans
    (card_biUnion_le.trans ?_)
  have hterm : ∀ m ∈ range M,
      ((Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n => Live n ∧ n ≡ r [MOD Q])).card ≤
        tot dyadicBarrier (m - Q.log2) := by
    intro m _
    have h : ((Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n => Live n ∧ n ≡ r [MOD Q])).card ≤
        ∑ k ∈ range (m - Q.log2 + 1), ballotCount dyadicBarrier (m - Q.log2) k :=
      live_odd_modulus_ballot m Q r cop qp
    rw [totE] at h
    exact h
  exact (Finset.sum_le_sum hterm).trans (shift_sum_le Q.log2 M)

/-- All live numbers below a power of two, two levels tighter than
`live_below_pow_le` composed with `sumV_le_six`. -/
theorem live_below_pow_sharp (M : ℕ) [DecidablePred Live] :
    ((range (2 ^ M)).filter Live).card ≤ 6 * tot dyadicBarrier (M - 1) + 2 * M := by
  have h := live_class_below_pow M 1 0 (by decide) (by decide)
  have e : ∀ n : ℕ, n ≡ 0 [MOD 1] := fun _ => Nat.modEq_one
  have hset : (range (2 ^ M)).filter Live =
      (range (2 ^ M)).filter (fun n => Live n ∧ n ≡ 0 [MOD 1]) := by
    apply Finset.filter_congr
    intro n _
    exact ⟨fun h => ⟨h, e n⟩, fun h => h.1⟩
  rw [hset]
  simpa using h

/-! ## The affine step: a source is in the class of its ray -/

theorem source_mod (r : RequestRay) (Q : ℕ) (h : Q ∣ r.sourceStride) (t : ℕ) :
    source r t ≡ r.sourceBase [MOD Q] := by
  obtain ⟨d, hd⟩ := h
  show (r.sourceBase + r.sourceStride * t) % Q = r.sourceBase % Q
  have e : r.sourceBase + r.sourceStride * t = r.sourceBase + Q * (d * t) := by
    rw [hd, Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]

/-! ## An affine bound against the barrier counts -/

private theorem lin_pow (u : ℕ) (hu : 26 ≤ u) : 112932 * u + 225864 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have e : (2 : ℕ) ^ (u + 1) = 2 * 2 ^ u := by ring
    rw [e]
    omega

/-- The additive remainder of the shell sum is below one barrier count. -/
theorem remainder_le_tot (L : ℕ) (hL : 100 ≤ L) :
    37644 * (L + 4) ≤ tot dyadicBarrier L := by
  obtain ⟨u, hu⟩ : ∃ u, u = L / 3 := ⟨_, rfl⟩
  have h3 : 3 * u ≤ L := by omega
  have hL3 : L ≤ 3 * u + 2 := by omega
  have hu26 : 26 ≤ u := by omega
  have h1 : 2 ^ u ≤ tot dyadicBarrier (3 * u) := two_pow_le_totV u
  have h2 : tot dyadicBarrier (3 * u) ≤ tot dyadicBarrier L := totV_mono_le h3
  have h3' := lin_pow u hu26
  have h4 : 37644 * (L + 4) ≤ 112932 * u + 225864 := by omega
  omega

/-! ## The sharper upper counts -/

/-- **Unconditional.**  Two barrier levels below `SymmetricShare.sparse_le_tot`. -/
theorem sparse_le_sharp (X : ℕ) (hX : 2 ^ 100 ≤ X) [DecidablePred Live] :
    (SymmetricShare.sparseUpTo X).card ≤ 112933 * tot dyadicBarrier (X.log2 + 3) := by
  have hX0 : X ≠ 0 := by
    have : (0 : ℕ) < 2 ^ 100 := by positivity
    omega
  have hL : 100 ≤ X.log2 := (Nat.le_log2 hX0).mpr hX
  have h51 : 51208120046 ≤ X := by
    have h1 : (2 : ℕ) ^ 36 ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h2 : (51208120046 : ℕ) ≤ 2 ^ 36 := by norm_num
    omega
  have h1 : (SymmetricShare.sparseUpTo X).card ≤ 18822 * (SparseShare.liveUpTo (5 * X)).card :=
    SparseShare.sparse_count X h51
  have hlt : X < 2 ^ (X.log2 + 1) := (Nat.log2_lt hX0).mp (Nat.lt_succ_self _)
  have hsub : SparseShare.liveUpTo (5 * X) ⊆ (range (2 ^ (X.log2 + 4))).filter Live := by
    intro n hn
    obtain ⟨⟨hn1, hn2⟩, hd⟩ := SparseShare.mem_liveUpTo.1 hn
    refine mem_filter.mpr ⟨mem_range.mpr ?_, (live_iff_drops (by omega)).mpr hd⟩
    have e : (2 : ℕ) ^ (X.log2 + 4) = 2 ^ (X.log2 + 1) * 2 * 2 * 2 := by
      rw [pow_succ, pow_succ, pow_succ]
    omega
  have h2 := Finset.card_le_card hsub
  have h3 := live_below_pow_sharp (X.log2 + 4)
  have e4 : X.log2 + 4 - 1 = X.log2 + 3 := by omega
  rw [e4] at h3
  have h5 : 37644 * (X.log2 + 4) ≤ tot dyadicBarrier (X.log2 + 3) := by
    have h6 := remainder_le_tot X.log2 hL
    have h7 : tot dyadicBarrier X.log2 ≤ tot dyadicBarrier (X.log2 + 3) :=
      totV_mono_le (by omega)
    omega
  have h8 : 18822 * (6 * tot dyadicBarrier (X.log2 + 3) + 2 * (X.log2 + 4)) =
      112932 * tot dyadicBarrier (X.log2 + 3) + 37644 * (X.log2 + 4) := by ring
  have h9 : 18822 * (SparseShare.liveUpTo (5 * X)).card ≤
      18822 * (6 * tot dyadicBarrier (X.log2 + 3) + 2 * (X.log2 + 4)) :=
    Nat.mul_le_mul_left 18822 (h2.trans h3)
  omega

/-- **With the ternary row fact.**  Every one of the 18,822 source strides of the original
table is divisible by `9` (`sourceStride = 2 ^ a * 3 ^ b` with `b ≥ 2` on every row), so each
ray's live sources are confined to one class modulo `9` and the barrier length drops by
`(9 : ℕ).log2 = 3` more.  Five levels below `SymmetricShare.sparse_le_tot`. -/
theorem sparse_le_sharp_tern (X : ℕ) (hX : 2 ^ 100 ≤ X)
    (tern : ∀ r ∈ paperRequests, 9 ∣ r.sourceStride) [DecidablePred Live] :
    (SymmetricShare.sparseUpTo X).card ≤ 112933 * tot dyadicBarrier X.log2 := by
  have hX0 : X ≠ 0 := by
    have : (0 : ℕ) < 2 ^ 100 := by positivity
    omega
  have hL : 100 ≤ X.log2 := (Nat.le_log2 hX0).mpr hX
  have h51 : 51208120046 ≤ X := by
    have h1 : (2 : ℕ) ^ 36 ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h2 : (51208120046 : ℕ) ≤ 2 ^ 36 := by norm_num
    omega
  have hlt : X < 2 ^ (X.log2 + 1) := (Nat.log2_lt hX0).mp (Nat.lt_succ_self _)
  have hpow : (2 : ℕ) ^ (X.log2 + 4) = 2 ^ (X.log2 + 1) * 2 * 2 * 2 := by
    rw [pow_succ, pow_succ, pow_succ]
  -- the per-ray class of live sources
  have hFcard : ∀ i : ℕ, ((range (2 ^ (X.log2 + 4))).filter
      (fun n => Live n ∧ n ≡ (paperRequests[i]?.getD ⟨0, 0, 0, 0⟩).sourceBase [MOD 9])).card ≤
      6 * tot dyadicBarrier X.log2 + 2 * (X.log2 + 4) := by
    intro i
    have h := live_class_below_pow (X.log2 + 4) 9
      (paperRequests[i]?.getD ⟨0, 0, 0, 0⟩).sourceBase (by decide) (by decide)
    have e : X.log2 + 4 - 1 - (9 : ℕ).log2 = X.log2 := by
      have h9 : (9 : ℕ).log2 = 3 := by decide
      omega
    rw [e] at h
    exact h
  -- the injection: a sparse parent goes to its ray index and its live source.
  -- `18822` is kept as a variable: with the numeral in place, elaboration tries to
  -- evaluate the closed term `range 18822` in the membership goal.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 18822 := ⟨_, rfl⟩
  have hInj : (SymmetricShare.sparseUpTo X).card ≤
      ((range N).biUnion (fun i => ((range (2 ^ (X.log2 + 4))).filter
        (fun n => Live n ∧ n ≡ (paperRequests[i]?.getD ⟨0, 0, 0, 0⟩).sourceBase [MOD 9])).image
          (Prod.mk i))).card := by
    have : Inhabited RequestRay := ⟨⟨0, 0, 0, 0⟩⟩
    choose! I T R hI hget hpar hdrop using SparseShare.sparse_data
    apply Finset.card_le_card_of_injOn (fun c => (I c, source (R c) (T c)))
    · intro c hc
      obtain ⟨hcI, hS⟩ := mem_filter.mp hc
      have hcX : c ≤ X := (mem_Icc.1 hcI).2
      have hmem : R c ∈ paperRequests := List.mem_of_getElem? (hget c hS)
      have hrow := SparseShare.paper_row_bounds hmem
      have hb0 : 0 < (R c).sourceBase := hrow.1
      have hratio : 27 * (R c).sourceStride ≤ 128 * (R c).parentStride := hrow.2.2.1
      have hp : (R c).parentBase + (R c).parentStride * T c = c := hpar c hS
      have hmul : 27 * ((R c).sourceStride * T c) ≤ 128 * ((R c).parentStride * T c) := by
        calc 27 * ((R c).sourceStride * T c) = (27 * (R c).sourceStride) * T c := by ring
          _ ≤ (128 * (R c).parentStride) * T c := Nat.mul_le_mul_right _ hratio
          _ = 128 * ((R c).parentStride * T c) := by ring
      have h5 : source (R c) (T c) ≤ 5 * X := by
        show (R c).sourceBase + (R c).sourceStride * T c ≤ 5 * X
        omega
      have h1 : 1 ≤ source (R c) (T c) := by
        show 1 ≤ (R c).sourceBase + (R c).sourceStride * T c
        omega
      have hlive : Live (source (R c) (T c)) :=
        (live_iff_drops (by omega)).mpr (hdrop c hS)
      have hbase : (paperRequests[I c]?.getD ⟨0, 0, 0, 0⟩).sourceBase = (R c).sourceBase := by
        rw [hget c hS]
        rfl
      have hcl : source (R c) (T c) ≡
          (paperRequests[I c]?.getD ⟨0, 0, 0, 0⟩).sourceBase [MOD 9] := by
        rw [hbase]
        exact source_mod (R c) 9 (tern (R c) hmem) (T c)
      refine mem_biUnion.mpr ⟨I c, mem_range.mpr (by rw [hN]; exact hI c hS), ?_⟩
      refine Finset.mem_image.mpr ⟨source (R c) (T c), ?_, rfl⟩
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hlive, hcl⟩
      omega
    · intro c1 hc1 c2 hc2 heq
      have hS1 : sparse Nat.size paperRequests c1 = true := (mem_filter.mp hc1).2
      have hS2 : sparse Nat.size paperRequests c2 = true := (mem_filter.mp hc2).2
      have hi : I c1 = I c2 := congrArg Prod.fst heq
      have hsrc : source (R c1) (T c1) = source (R c2) (T c2) := congrArg Prod.snd heq
      have hR : R c1 = R c2 := by
        have h1 := hget c1 hS1
        have h2 := hget c2 hS2
        rw [hi] at h1
        exact Option.some.inj (h1.symm.trans h2)
      have hmem : R c2 ∈ paperRequests := List.mem_of_getElem? (hget c2 hS2)
      have hs0 : 0 < (R c2).sourceStride := (SparseShare.paper_row_bounds hmem).2.1
      rw [hR] at hsrc
      have hT : T c1 = T c2 := by
        have h : (R c2).sourceBase + (R c2).sourceStride * T c1 =
            (R c2).sourceBase + (R c2).sourceStride * T c2 := hsrc
        exact Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel h)
      have h1 := hpar c1 hS1
      rw [hR, hT] at h1
      exact h1.symm.trans (hpar c2 hS2)
  -- sum the 18,822 classes
  have hsum : ((range N).biUnion (fun i => ((range (2 ^ (X.log2 + 4))).filter
      (fun n => Live n ∧ n ≡ (paperRequests[i]?.getD ⟨0, 0, 0, 0⟩).sourceBase [MOD 9])).image
        (Prod.mk i))).card ≤
      18822 * (6 * tot dyadicBarrier X.log2 + 2 * (X.log2 + 4)) := by
    refine card_biUnion_le.trans ?_
    have hb : ∀ i ∈ range N, (((range (2 ^ (X.log2 + 4))).filter
        (fun n => Live n ∧ n ≡ (paperRequests[i]?.getD ⟨0, 0, 0, 0⟩).sourceBase [MOD 9])).image
          (Prod.mk i)).card ≤
        6 * tot dyadicBarrier X.log2 + 2 * (X.log2 + 4) :=
      fun i _ => (Finset.card_image_le).trans (hFcard i)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, card_range, smul_eq_mul, hN]
  have h5 : 37644 * (X.log2 + 4) ≤ tot dyadicBarrier X.log2 := remainder_le_tot X.log2 hL
  have h8 : 18822 * (6 * tot dyadicBarrier X.log2 + 2 * (X.log2 + 4)) =
      112932 * tot dyadicBarrier X.log2 + 37644 * (X.log2 + 4) := by ring
  omega

#print axioms shift_sum_le
#print axioms live_class_below_pow
#print axioms sparse_le_sharp
#print axioms sparse_le_sharp_tern

end CollatzConjecture.SparseUpperCount
