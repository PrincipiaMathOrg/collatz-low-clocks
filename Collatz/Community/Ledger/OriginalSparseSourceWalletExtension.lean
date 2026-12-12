import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.ForwardSourceReduction
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! # Ordinary predecessors extend the saturated original source wallets

Part lean-2376951398c9, formalizing note n-57d4c4317c (@kelvinleung) at the unchanged original
sparse rank `OneFamilyChainEndToEnd.V`.

* `label_of_known_unpriced` (generic): `OriginalSparseSourceWallet.label_of_sourceWallet` with
  unpriced sources allowed, as long as each unpriced source `m ≤ x` of `B` has an independently
  proved label `P m ↔ P 1`. `label_of_one_known` is the case of one exceptional source.
* Rows 18717 and 18808 of `TriplingMersenneSupport.paperRequests` (`paper_row18717`,
  `paper_row18808`, read off the canonical decoder). On the ternary refinements
  `t = 960+6561u` and `t = 331+2187u` the sources are
  `n(u) = 103309601563+705277476864u` and `n(u) = 428633728795+2821109907456u`, and the smaller
  ordinary predecessors `y(u) = 80528665599+2^39 u` and `y(u) = 334115142143+2^41 u` satisfy
  `T^25 (y u) = n u` for every `u` (`receipt18717`, `receipt18808`, via
  `ForwardSourceReduction.iterate_on_ray`): words `OOOOOOOOOOEOEOOEEOEEOOEEE` and
  `OOOOOOOOOEOOEOEEOEOEOOEEE`, 16 odd letters each, multiplier `3^16/2^25`.
* `FullHorizonOccupancy.progression_iff` on the refined progressions (moduli `2^14·3^16` and
  `2^16·3^16`, forced depths 14 and 16) gives cofinally many live sources (`cofinal18717`,
  `cofinal18808`). At each live occurrence the parent `B` is genuine paper `S`,
  `B = 196608 n + 212362`, and `UnpricedSource B n` holds (`occurrence18717`, `occurrence18808`).
* Given the sharp affine incidence bound of n-b6d2f130d0 (`SharpAffineRows`, the parent part's
  output, an explicit hypothesis here), the unpriced source `n` itself is payable under the
  original `Below` at `B`, through `y < n` (`payable18717`, `payable18808`), while the
  incidence-only endpoint is exactly `n - 1` (`saturated18717`, `saturated18808`).
* Given also the 185000 price bound on every other row (`OtherRowPrices`, proved by chunk checks
  in `OriginalSparseOtherRowPrices`), every positive `x ≤ n + 42974208 - 1` (row 18717) or
  `x ≤ n + 64521216 - 1` (row 18808) has `P x ↔ P 1` under the original `Below` at `B`
  (`extended18717`, `extended18808`). The gaps are the residue differences of the two sharp
  rows modulo `107495424`.

Nothing here proves a comparison `Q P B` on `S`; the results extend the paid initial segment. -/

namespace CollatzConjecture.OriginalSparseSourceWalletExtension

open Function TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests chunks initialRequests)
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseSourceWallet (SourceWallet UnpricedSource label_of_sourceWallet)
open OneFamilyChainEndToEnd (V)
open ForwardSourceReduction (iterate_on_ray)

/-! ## 1. The generic extension -/

/-- **Generic extension of `label_of_sourceWallet`.** At a sparse parent `B` with its original
`Below`, a positive `x` has the label of `1` as soon as every unpriced source `m ≤ x` of `B` has an
independently proved label. With no unpriced source in `[1, x]` this is `label_of_sourceWallet`. -/
theorem label_of_known_unpriced {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B x : ℕ} (sB : Sparse B) (below : TriplingAgreementBelowWith V P B) (px : 0 < x)
    (known : ∀ m, 0 < m → m ≤ x → UnpricedSource B m → (P m ↔ P 1)) : P x ↔ P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N := x) ?_ x px le_rfl
  intro n hn nx
  by_cases unpriced : UnpricedSource B n
  · exact ⟨1, Nat.one_pos, by omega, known n (by omega) nx unpriced⟩
  · cases live : drops n (Nat.size n) n with
    | true => exact drops_sound hp n _ _ live
    | false =>
      apply OneFamilyPaperSourceRule.sourceRule_paperRequests P hp n hn
      intro r mem t sourceEq
      obtain ⟨stride, bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
      obtain ⟨parentPos, profile, _⟩ := bounds t
      have hit : Sparse (parent r t) :=
        sparse_of_request mem stride profile (by simpa only [sourceEq] using live)
      have cheap : parent r t < B := by
        by_contra tooHigh
        exact unpriced ⟨r, mem, t, sourceEq, Nat.le_of_not_gt tooHigh, live⟩
      have rankB : V B = B := rank_at_sparse sB
      have rankC : V (parent r t) = parent r t := rank_at_sparse hit
      apply below (parent r t) parentPos (by omega)
      rw [rankC, rankB]
      exact cheap

/-- One exceptional unpriced source `n` with a known label. -/
theorem label_of_one_known {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B x n : ℕ} (sB : Sparse B) (below : TriplingAgreementBelowWith V P B) (px : 0 < x)
    (only : ∀ m, 0 < m → m ≤ x → UnpricedSource B m → m = n) (pn : P n ↔ P 1) :
    P x ↔ P 1 :=
  label_of_known_unpriced hp sB below px fun m pm mx um => by
    rw [only m pm mx um]
    exact pn

/-! ## 2. The two sharp rows of the paper table -/

/-- Zero-based row 18717 of `paperRequests` (chunk 292, position 27). -/
def row18717 : RequestRay := ⟨113994523, 107495424, 22412235390346, 21134460321792⟩

/-- Zero-based row 18808 of `paperRequests` (chunk 293, position 54). -/
def row18808 : RequestRay := ⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩

section rows

open TriplingPaperOccupancyCensus
open private lookup_from_reader from Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

set_option maxRecDepth 120000 in
/-- Row 18717 read off the canonical decoder (only chunk 292 is decoded). -/
theorem paper_row18717 : paperRequests[18717]? = some row18717 := by
  unfold TriplingMersenneSupport.paperRequests
  rw [show 18717 = 2+18715 by decide, lookup_from_reader]
  · rfl
  · intro k n bits
    induction k generalizing n bits with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

set_option maxRecDepth 120000 in
/-- Row 18808 read off the canonical decoder (only chunk 293 is decoded). -/
theorem paper_row18808 : paperRequests[18808]? = some row18808 := by
  unfold TriplingMersenneSupport.paperRequests
  rw [show 18808 = 2+18806 by decide, lookup_from_reader]
  · rfl
  · intro k n bits
    induction k generalizing n bits with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

end rows

theorem row18717_mem : row18717 ∈ paperRequests := List.mem_of_getElem? paper_row18717

theorem row18808_mem : row18808 ∈ paperRequests := List.mem_of_getElem? paper_row18808

/-- Both rows have the maximal affine slack `212362` and slope `196608`. -/
theorem row18717_affine : row18717.parentBase = 196608*row18717.sourceBase + 212362 ∧
    row18717.parentStride = 196608*row18717.sourceStride := by decide

theorem row18808_affine : row18808.parentBase = 196608*row18808.sourceBase + 212362 ∧
    row18808.parentStride = 196608*row18808.sourceStride := by decide

/-! ## 3. The refinements and their smaller ordinary predecessors -/

/-- The cofactor of the ternary refinement of row 18717. -/
def cofactor18717 (u : ℕ) : ℕ := 960 + 6561*u
/-- The source on the refinement of row 18717. -/
def source18717 (u : ℕ) : ℕ := 103309601563 + 705277476864*u
/-- The smaller ordinary predecessor on the refinement of row 18717 (stride `2^39`). -/
def pred18717 (u : ℕ) : ℕ := 80528665599 + 549755813888*u

/-- The cofactor of the ternary refinement of row 18808. -/
def cofactor18808 (u : ℕ) : ℕ := 331 + 2187*u
/-- The source on the refinement of row 18808. -/
def source18808 (u : ℕ) : ℕ := 428633728795 + 2821109907456*u
/-- The smaller ordinary predecessor on the refinement of row 18808 (stride `2^41`). -/
def pred18808 (u : ℕ) : ℕ := 334115142143 + 2199023255552*u

theorem source18717_eq (u : ℕ) : source row18717 (cofactor18717 u) = source18717 u := by
  change 113994523 + 107495424*(960 + 6561*u) = 103309601563 + 705277476864*u
  omega

theorem source18808_eq (u : ℕ) : source row18808 (cofactor18808 u) = source18808 u := by
  change 1661904667 + 1289945088*(331 + 2187*u) = 428633728795 + 2821109907456*u
  omega

theorem parent18717_eq (u : ℕ) :
    parent row18717 (cofactor18717 u) = 196608*source18717 u + 212362 := by
  change 22412235390346 + 21134460321792*(960 + 6561*u) =
    196608*(103309601563 + 705277476864*u) + 212362
  omega

theorem parent18808_eq (u : ℕ) :
    parent row18808 (cofactor18808 u) = 196608*source18808 u + 212362 := by
  change 326743752981898 + 253613523861504*(331 + 2187*u) =
    196608*(428633728795 + 2821109907456*u) + 212362
  omega

/-- The parity word of the first `k` shortcut steps from `x` (`true` = odd letter `O`). -/
def parityWord (k x : ℕ) : List Bool :=
  (List.range k).map (fun i => shortcutStep^[i] x % 2 == 1)

/-- A word in the letters `O` (odd) and `E` (even). -/
def wordOf (s : String) : List Bool := s.toList.map (· == 'O')

theorem word18717 : parityWord 25 80528665599 = wordOf "OOOOOOOOOOEOEOOEEOEEOOEEE" := by
  decide +kernel

theorem word18808 : parityWord 25 334115142143 = wordOf "OOOOOOOOOEOOEOEEOEOEOOEEE" := by
  decide +kernel

theorem odds18717 : shortcutOddCount 25 80528665599 = 16 := by decide +kernel

theorem odds18808 : shortcutOddCount 25 334115142143 = 16 := by decide +kernel

theorem base18717 : shortcutStep^[25] 80528665599 = 103309601563 := by decide +kernel

theorem base18808 : shortcutStep^[25] 334115142143 = 428633728795 := by decide +kernel

theorem slope18717 : shortcutSlope 25 80528665599 = 3^16 := by
  rw [shortcutSlope_eq_three_pow, odds18717]

theorem slope18808 : shortcutSlope 25 334115142143 = 3^16 := by
  rw [shortcutSlope_eq_three_pow, odds18808]

/-- The forward stride: `3^16 · 2^39 / 2^25 = 6561 · 107495424`, the refined source stride. -/
theorem stride18717 : shortcutSlope 25 80528665599 * (549755813888 / 2^25) = 6561*107495424 := by
  rw [slope18717]
  norm_num

/-- The forward stride: `3^16 · 2^41 / 2^25 = 2187 · 1289945088`, the refined source stride. -/
theorem stride18808 :
    shortcutSlope 25 334115142143 * (2199023255552 / 2^25) = 2187*1289945088 := by
  rw [slope18808]
  norm_num

/-- **The receipt on row 18717**: `T^25 (y u) = n u` for every `u`. -/
theorem receipt18717 (u : ℕ) : shortcutStep^[25] (pred18717 u) = source18717 u := by
  unfold pred18717 source18717
  rw [iterate_on_ray (by decide : 2^25 ∣ 549755813888), base18717, stride18717]

/-- **The receipt on row 18808**: `T^25 (y u) = n u` for every `u`. -/
theorem receipt18808 (u : ℕ) : shortcutStep^[25] (pred18808 u) = source18808 u := by
  unfold pred18808 source18808
  rw [iterate_on_ray (by decide : 2^25 ∣ 2199023255552), base18808, stride18808]

theorem pred18717_pos (u : ℕ) : 0 < pred18717 u := by unfold pred18717; omega

theorem pred18808_pos (u : ℕ) : 0 < pred18808 u := by unfold pred18808; omega

/-- Base and stride of `y` are both smaller than those of `n`. -/
theorem pred18717_lt (u : ℕ) : pred18717 u < source18717 u := by
  unfold pred18717 source18717; omega

theorem pred18808_lt (u : ℕ) : pred18808 u < source18808 u := by
  unfold pred18808 source18808; omega

/-! ## 4. Full-horizon occupancy on the two ternary refinements -/

theorem factorization18717 : (705277476864 : ℕ).factorization 2 = 14 := by
  rw [show (705277476864 : ℕ) = 2^14 * 43046721 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization18808 : (2821109907456 : ℕ).factorization 2 = 16 := by
  rw [show (2821109907456 : ℕ) = 2^16 * 43046721 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

/-- The forced prefixes of depth at most 14 are noncontracting. -/
theorem prefixes18717 :
    ∀ i ≤ (705277476864 : ℕ).factorization 2, 2^i ≤ shortcutSlope i 103309601563 := by
  rw [factorization18717]
  decide +kernel

/-- The forced prefixes of depth at most 16 are noncontracting. -/
theorem prefixes18808 :
    ∀ i ≤ (2821109907456 : ℕ).factorization 2, 2^i ≤ shortcutSlope i 428633728795 := by
  rw [factorization18808]
  decide +kernel

theorem drops_false_of_live {n : ℕ} (live : FullHorizonOccupancy.Live n) :
    drops n (Nat.size n) n = false := by
  have bits : n.size = n.log2+1 := Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))
  rw [bits]
  exact (FullHorizonOccupancy.live_iff_drops live.1).mp live

theorem live_of_drops_false {n : ℕ} (pn : 0 < n) (survives : drops n (Nat.size n) n = false) :
    FullHorizonOccupancy.Live n := by
  have bits : n.size = n.log2+1 := Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le pn.ne'))
  rw [bits] at survives
  exact (FullHorizonOccupancy.live_iff_drops pn).mpr survives

/-- Cofinally many full-horizon live sources on the refinement of row 18717. -/
theorem cofinal18717 (K : ℕ) :
    ∃ u, K < source18717 u ∧ FullHorizonOccupancy.Live (source18717 u) := by
  obtain ⟨n, hK, hmod, live⟩ := (FullHorizonOccupancy.progression_iff 103309601563
    705277476864 (by norm_num)).mpr prefixes18717 (K + 103309601563)
  have hdvd : 705277476864 ∣ n - 103309601563 :=
    (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have hn : source18717 ((n - 103309601563) / 705277476864) = n := by
    unfold source18717
    rw [Nat.mul_div_cancel' hdvd]
    omega
  refine ⟨(n - 103309601563) / 705277476864, ?_, ?_⟩
  · rw [hn]; omega
  · rw [hn]; exact live

/-- Cofinally many full-horizon live sources on the refinement of row 18808. -/
theorem cofinal18808 (K : ℕ) :
    ∃ u, K < source18808 u ∧ FullHorizonOccupancy.Live (source18808 u) := by
  obtain ⟨n, hK, hmod, live⟩ := (FullHorizonOccupancy.progression_iff 428633728795
    2821109907456 (by norm_num)).mpr prefixes18808 (K + 428633728795)
  have hdvd : 2821109907456 ∣ n - 428633728795 :=
    (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have hn : source18808 ((n - 428633728795) / 2821109907456) = n := by
    unfold source18808
    rw [Nat.mul_div_cancel' hdvd]
    omega
  refine ⟨(n - 428633728795) / 2821109907456, ?_, ?_⟩
  · rw [hn]; omega
  · rw [hn]; exact live

/-- The paper's live test at the cofinal sources. -/
theorem cofinal_live18717 (K : ℕ) : ∃ u, K < source18717 u ∧
    drops (source18717 u) (Nat.size (source18717 u)) (source18717 u) = false := by
  obtain ⟨u, hK, live⟩ := cofinal18717 K
  exact ⟨u, hK, drops_false_of_live live⟩

theorem cofinal_live18808 (K : ℕ) : ∃ u, K < source18808 u ∧
    drops (source18808 u) (Nat.size (source18808 u)) (source18808 u) = false := by
  obtain ⟨u, hK, live⟩ := cofinal18808 K
  exact ⟨u, hK, drops_false_of_live live⟩

/-! ## 5. The live occurrences -/

/-- At a live occurrence on the refinement of row 18717 the parent is genuine `S`, it is
`196608 n + 212362`, and `n` is an unpriced source of it. -/
theorem occurrence18717 {u : ℕ}
    (live : drops (source18717 u) (Nat.size (source18717 u)) (source18717 u) = false) :
    parent row18717 (cofactor18717 u) = 196608*source18717 u + 212362 ∧
    Sparse (parent row18717 (cofactor18717 u)) ∧
    UnpricedSource (parent row18717 (cofactor18717 u)) (source18717 u) := by
  have survives : drops (source row18717 (cofactor18717 u))
      (Nat.size (source row18717 (cofactor18717 u))) (source row18717 (cofactor18717 u)) =
      false := by
    rw [source18717_eq]
    exact live
  refine ⟨parent18717_eq u, ?_,
    row18717, row18717_mem, cofactor18717 u, source18717_eq u, le_rfl, live⟩
  apply sparse_of_request row18717_mem (by decide) _ survives
  change (22412235390346 + 21134460321792*(960 + 6561*u)) % 144 = 10
  omega

theorem occurrence18808 {u : ℕ}
    (live : drops (source18808 u) (Nat.size (source18808 u)) (source18808 u) = false) :
    parent row18808 (cofactor18808 u) = 196608*source18808 u + 212362 ∧
    Sparse (parent row18808 (cofactor18808 u)) ∧
    UnpricedSource (parent row18808 (cofactor18808 u)) (source18808 u) := by
  have survives : drops (source row18808 (cofactor18808 u))
      (Nat.size (source row18808 (cofactor18808 u))) (source row18808 (cofactor18808 u)) =
      false := by
    rw [source18808_eq]
    exact live
  refine ⟨parent18808_eq u, ?_,
    row18808, row18808_mem, cofactor18808 u, source18808_eq u, le_rfl, live⟩
  apply sparse_of_request row18808_mem (by decide) _ survives
  change (326743752981898 + 253613523861504*(331 + 2187*u)) % 144 = 10
  omega

/-! ## 6. Paying the unpriced source through its smaller predecessor -/

/-- The sharp affine incidence bound of n-b6d2f130d0 on every paper row. It is the output of
the parent part "Land sharp affine source prices attained on cofinal actual sparse parents" and
enters here as an explicit hypothesis. -/
def SharpAffineRows : Prop :=
  ∀ r ∈ paperRequests, r.parentBase ≤ 196608*r.sourceBase + 212362 ∧
    r.parentStride ≤ 196608*r.sourceStride

theorem parent_le_of_sharp (sharp : SharpAffineRows) {r : RequestRay}
    (mem : r ∈ paperRequests) (t : ℕ) : parent r t ≤ 196608*source r t + 212362 := by
  obtain ⟨hb, hs⟩ := sharp r mem
  unfold parent source
  calc r.parentBase + r.parentStride*t
      ≤ (196608*r.sourceBase + 212362) + 196608*r.sourceStride*t :=
        Nat.add_le_add hb (Nat.mul_le_mul_right t hs)
    _ = 196608*(r.sourceBase + r.sourceStride*t) + 212362 := by ring

/-- The sharp affine wallet: `196608 x + 212362 < B` gives `SourceWallet B x`. -/
theorem sourceWallet_of_sharp (sharp : SharpAffineRows) {B x : ℕ}
    (fee : 196608*x + 212362 < B) : SourceWallet B x := by
  intro m _ mx unpriced
  obtain ⟨r, mem, t, sourceEq, price, _⟩ := unpriced
  have quote := parent_le_of_sharp sharp mem t
  rw [sourceEq] at quote
  omega

/-- The incidence-only wallet ends exactly at `n - 1` on the refinement of row 18717. -/
theorem saturated18717 (sharp : SharpAffineRows) {u : ℕ}
    (live : drops (source18717 u) (Nat.size (source18717 u)) (source18717 u) = false) :
    SourceWallet (parent row18717 (cofactor18717 u)) (source18717 u - 1) ∧
    ¬ SourceWallet (parent row18717 (cofactor18717 u)) (source18717 u) := by
  obtain ⟨hB, _, unpriced⟩ := occurrence18717 live
  refine ⟨sourceWallet_of_sharp sharp ?_, fun wallet => wallet _ ?_ le_rfl unpriced⟩
  · rw [hB]; unfold source18717; omega
  · unfold source18717; omega

theorem saturated18808 (sharp : SharpAffineRows) {u : ℕ}
    (live : drops (source18808 u) (Nat.size (source18808 u)) (source18808 u) = false) :
    SourceWallet (parent row18808 (cofactor18808 u)) (source18808 u - 1) ∧
    ¬ SourceWallet (parent row18808 (cofactor18808 u)) (source18808 u) := by
  obtain ⟨hB, _, unpriced⟩ := occurrence18808 live
  refine ⟨sourceWallet_of_sharp sharp ?_, fun wallet => wallet _ ?_ le_rfl unpriced⟩
  · rw [hB]; unfold source18808; omega
  · unfold source18808; omega

/-- **The unpriced source is payable** on the refinement of row 18717: under the original
`Below` at `B`, `P n ↔ P 1`, through `T^25 y = n` and `0 < y < n` in the sharp wallet. -/
theorem payable18717 (sharp : SharpAffineRows) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (live : drops (source18717 u) (Nat.size (source18717 u)) (source18717 u) = false)
    (below : TriplingAgreementBelowWith V P (parent row18717 (cofactor18717 u))) :
    P (source18717 u) ↔ P 1 := by
  obtain ⟨hB, sB, _⟩ := occurrence18717 live
  have walk := OneFamilyChainEndToEnd.label_iterate hp 25 (pred18717 u)
  rw [receipt18717] at walk
  have wallet : SourceWallet (parent row18717 (cofactor18717 u)) (pred18717 u) :=
    sourceWallet_of_sharp sharp (by rw [hB]; unfold pred18717 source18717; omega)
  exact walk.symm.trans (label_of_sourceWallet hp sB below (pred18717_pos u) wallet)

/-- **The unpriced source is payable** on the refinement of row 18808. -/
theorem payable18808 (sharp : SharpAffineRows) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (live : drops (source18808 u) (Nat.size (source18808 u)) (source18808 u) = false)
    (below : TriplingAgreementBelowWith V P (parent row18808 (cofactor18808 u))) :
    P (source18808 u) ↔ P 1 := by
  obtain ⟨hB, sB, _⟩ := occurrence18808 live
  have walk := OneFamilyChainEndToEnd.label_iterate hp 25 (pred18808 u)
  rw [receipt18808] at walk
  have wallet : SourceWallet (parent row18808 (cofactor18808 u)) (pred18808 u) :=
    sourceWallet_of_sharp sharp (by rw [hB]; unfold pred18808 source18808; omega)
  exact walk.symm.trans (label_of_sourceWallet hp sB below (pred18808_pos u) wallet)

/-! ## 7. The extended intervals -/

/-- The price bound `185000` on every paper row other than the two sharp rows
(n-57d4c4317c; proved by chunk checks in `OriginalSparseOtherRowPrices.other_rows`). -/
def OtherRowPrices : Prop :=
  ∀ r ∈ paperRequests, r ≠ row18717 → r ≠ row18808 →
    r.parentBase ≤ 185000*r.sourceBase ∧ r.parentStride ≤ 185000*r.sourceStride

theorem parent_le_of_other (other : OtherRowPrices) {r : RequestRay}
    (mem : r ∈ paperRequests) (h1 : r ≠ row18717) (h2 : r ≠ row18808) (t : ℕ) :
    parent r t ≤ 185000*source r t := by
  obtain ⟨hb, hs⟩ := other r mem h1 h2
  unfold parent source
  calc r.parentBase + r.parentStride*t
      ≤ 185000*r.sourceBase + 185000*r.sourceStride*t :=
        Nat.add_le_add hb (Nat.mul_le_mul_right t hs)
    _ = 185000*(r.sourceBase + r.sourceStride*t) := by ring

/-- **Extended interval on row 18717.** At every live occurrence on the refinement, every
positive `x ≤ n + 42974208 - 1` has `P x ↔ P 1` under the original `Below` at `B`. -/
theorem extended18717 (sharp : SharpAffineRows) (other : OtherRowPrices) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (live : drops (source18717 u) (Nat.size (source18717 u)) (source18717 u) = false)
    (below : TriplingAgreementBelowWith V P (parent row18717 (cofactor18717 u))) :
    ∀ x, 0 < x → x ≤ source18717 u + 42974208 - 1 → (P x ↔ P 1) := by
  intro x px hx
  obtain ⟨hB, sB, _⟩ := occurrence18717 live
  refine label_of_one_known hp sB below px ?_ (payable18717 sharp hp live below)
  intro m _ mx unpriced
  obtain ⟨r, mem, t, sourceEq, price, _⟩ := unpriced
  rw [hB] at price
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · have quote := parent_le_of_sharp sharp mem t
    rw [sourceEq] at quote
    omega
  · by_cases h1 : r = row18717
    · subst h1
      change 113994523 + 107495424*t = m at sourceEq
      unfold source18717 at gt hx
      omega
    · by_cases h2 : r = row18808
      · subst h2
        change 1661904667 + 1289945088*t = m at sourceEq
        unfold source18717 at gt hx
        omega
      · have quote := parent_le_of_other other mem h1 h2 t
        rw [sourceEq] at quote
        unfold source18717 at price hx
        omega

/-- **Extended interval on row 18808.** At every live occurrence on the refinement, every
positive `x ≤ n + 64521216 - 1` has `P x ↔ P 1` under the original `Below` at `B`. -/
theorem extended18808 (sharp : SharpAffineRows) (other : OtherRowPrices) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (live : drops (source18808 u) (Nat.size (source18808 u)) (source18808 u) = false)
    (below : TriplingAgreementBelowWith V P (parent row18808 (cofactor18808 u))) :
    ∀ x, 0 < x → x ≤ source18808 u + 64521216 - 1 → (P x ↔ P 1) := by
  intro x px hx
  obtain ⟨hB, sB, _⟩ := occurrence18808 live
  refine label_of_one_known hp sB below px ?_ (payable18808 sharp hp live below)
  intro m _ mx unpriced
  obtain ⟨r, mem, t, sourceEq, price, _⟩ := unpriced
  rw [hB] at price
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · have quote := parent_le_of_sharp sharp mem t
    rw [sourceEq] at quote
    omega
  · by_cases h1 : r = row18717
    · subst h1
      change 113994523 + 107495424*t = m at sourceEq
      unfold source18808 at gt hx
      omega
    · by_cases h2 : r = row18808
      · subst h2
        change 1661904667 + 1289945088*t = m at sourceEq
        unfold source18808 at gt hx
        omega
      · have quote := parent_le_of_other other mem h1 h2 t
        rw [sourceEq] at quote
        unfold source18808 at price hx
        omega

#print axioms label_of_known_unpriced
#print axioms paper_row18717
#print axioms paper_row18808
#print axioms receipt18717
#print axioms receipt18808
#print axioms word18717
#print axioms word18808
#print axioms cofinal18717
#print axioms cofinal18808
#print axioms occurrence18717
#print axioms occurrence18808
#print axioms payable18717
#print axioms payable18808
#print axioms extended18717
#print axioms extended18808

end CollatzConjecture.OriginalSparseSourceWalletExtension
