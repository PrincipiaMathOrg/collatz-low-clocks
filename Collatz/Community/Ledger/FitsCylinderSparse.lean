import Collatz.Community.Ledger.SparseCylinderFitsCount
import Collatz.Community.Ledger.SparseBlockOorWitness
import Collatz.Community.Ledger.SymmetricShareRow
import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-!
# C(1,11) Fits points are sparse `oorWitness` buyers, and they are unbounded

`B(k) = 10+144k`, `Fits N k` as in `SparseCylinderFitsCount` (`2^(4N+100) ∣ 17+243k`,
`2^(4N+100) ≤ 17+243k < 2^(4N+100)·3^(N+5)`), `C(1,11) = {k ≡ 1 mod 3^11}`.

* `oorWitness_S`: every `oorWitness` buyer lies in `TriplingMersenneSupport.S` (a public form
  of the private argument `genuine` in `OriginalWalletCappedContact`).
* `fits_oorWitness`: every Fits point `k` is a member of a `SparseBlockKraftCount` block
  (`k₀ = k % 2^(4N+100)`, `j = k / 2^(4N+100) < 3^N`), so `B(k)` is an `oorWitness` buyer
  (`SparseBlockOorWitness.block_oorWitness`).
* `cylinder_fits_in_S`: for `N ≥ 11`, exactly `3^(N-11)` Fits points lie in `C(1,11)`
  (`fits_cylinder_card`), and each gives `B(k)` with `oorWitness` and `S`.
* `unbounded`: for every bound `b` some `N ≥ 11` and Fits point `k ∈ C(1,11)` has
  `S (B k)` and `b < B k`.
-/

namespace CollatzConjecture.FitsCylinderSparse

open Function
open SparseCylinderFitsCount (Fits tval fits_cylinder_card)
open TriplingMersenneSupport (S paperRequests initialRequests chunks)
open TriplingOneFamilySparseRequests (RequestRay parent source sparse_of_request)
open OneFamilyPaperRequestBounds (decodeChunk)
open TriplingSparseObstruction (oorWitness)

/-- The paper request row `(615, 576, 154, 144)`. -/
def row : RequestRay := ⟨615, 576, 154, 144⟩

/-- Every `oorWitness` buyer is in the sparse set `S`. -/
theorem oorWitness_S {B : ℕ} (witness : oorWitness B) : 154 ≤ B ∧ S B := by
  obtain ⟨a, eq, _, alive⟩ := witness
  have mem : row ∈ paperRequests := by
    change row ∈ initialRequests ++ chunks.flatMap decodeChunk
    exact List.mem_append_left _ (by decide +kernel)
  let n := source row a
  have pos : 0 < n := by dsimp [n, source, row]; omega
  have enough : n.log2 + 1 ≤ n.size := Nat.lt_size.mpr (Nat.log2_self_le pos.ne')
  have live : FullHorizonOccupancy.Live n :=
    ⟨pos, fun i hi => alive i (hi.trans enough)⟩
  have sparse : S (parent row a) :=
    sparse_of_request mem (by decide +kernel) (by dsimp [row, parent]; omega)
      (SymmetricShare.live_no_drops live)
  exact ⟨by omega, by rw [eq]; exact sparse⟩

/-- Every Fits point gives an `oorWitness` buyer `B(k) = 10+144k`. -/
theorem fits_oorWitness {N k : ℕ} (h : Fits N k) : oorWitness (10 + 144 * k) := by
  obtain ⟨hdiv, -, hlt⟩ := h
  set M := 2 ^ (4 * N + 100) with hM
  have hpos : 0 < M := by positivity
  have hk0 : k % M < M := Nat.mod_lt _ hpos
  have hsplit : k % M + M * (k / M) = k := Nat.mod_add_div k M
  have hdiv0 : M ∣ 17 + 243 * (k % M) := by
    have e : tval k = 17 + 243 * (k % M) + M * (243 * (k / M)) := by
      unfold tval; conv_lhs => rw [← hsplit]
      ring
    rw [e] at hdiv
    exact (Nat.dvd_add_left (dvd_mul_right M _)).mp hdiv
  have hj : k / M < 3 ^ N := by
    have e3 : M * 3 ^ (N + 5) = M * 3 ^ N * 243 := by rw [pow_add]; ring
    have hk : k < M * 3 ^ N := by
      unfold tval at hlt; rw [e3] at hlt
      generalize M * 3 ^ N = P at hlt ⊢; omega
    exact (Nat.div_lt_iff_lt_mul hpos).2 (by rw [mul_comm]; exact hk)
  have hw := SparseBlockOorWitness.block_oorWitness (N := N) hk0 hdiv0 hj
  rwa [SparseBlockKraftCount.blockB, ← hM, hsplit] at hw

/-- For `N ≥ 11`: exactly `3^(N-11)` Fits points lie in `C(1,11)`, and each gives an
`oorWitness` buyer `B(k)` in `S`. -/
theorem cylinder_fits_in_S (N : ℕ) (hN : 11 ≤ N) :
    ((Finset.range (2 ^ (4 * N + 100) * 3 ^ (N + 5))).filter
        (fun k => Fits N k ∧ k % 177147 = 1)).card = 3 ^ (N - 11) ∧
      ∀ k, Fits N k → oorWitness (10 + 144 * k) ∧ S (10 + 144 * k) :=
  ⟨fits_cylinder_card N hN, fun _ h => ⟨fits_oorWitness h, (oorWitness_S (fits_oorWitness h)).2⟩⟩

/-- The sparse buyers `B(k)` from Fits points of `C(1,11)` are unbounded. -/
theorem unbounded (b : ℕ) : ∃ N k, 11 ≤ N ∧ Fits N k ∧ k % 177147 = 1 ∧
    S (10 + 144 * k) ∧ b < 10 + 144 * k := by
  have hc := fits_cylinder_card (max 11 b) (le_max_left _ _)
  have hne : ((Finset.range (2 ^ (4 * max 11 b + 100) * 3 ^ (max 11 b + 5))).filter
      (fun k => Fits (max 11 b) k ∧ k % 177147 = 1)).Nonempty := by
    rw [← Finset.card_pos, hc]; positivity
  obtain ⟨k, hk⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨-, hf, hmod⟩ := hk
  refine ⟨max 11 b, k, le_max_left _ _, hf, hmod, (oorWitness_S (fits_oorWitness hf)).2, ?_⟩
  have h1 : b < 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 ^ (b + 8) ≤ 2 ^ (4 * max 11 b + 100) :=
    Nat.pow_le_pow_right (by norm_num) (by have := le_max_right 11 b; omega)
  have h3 := hf.2.1
  unfold tval at h3
  rw [pow_add] at h2; norm_num at h2
  omega

end CollatzConjecture.FitsCylinderSparse
