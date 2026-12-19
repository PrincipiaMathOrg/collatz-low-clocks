import Collatz.Community.Ledger.SymmetricShare
import Collatz.Community.Ledger.OneFamilyTernaryGateReturn
import Collatz.Community.Ledger.TriplingSparseRowZero

namespace CollatzConjecture.NativeTernaryPositiveShare

open Finset FullHorizonOccupancy FullHorizonShare TriplingOneFamilySparseRequests
open TriplingMersenneSupport TriplingPaperOccupancyCensus

/-- Actual sparse parents in the pure ternary class of the gate-free checker list cert49. -/
abbrev acceptedUpTo (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
    c % 583567942034732582448 = 242345964209248076842)

theorem class_iff (c : ℕ) :
    c % 583567942034732582448 = 242345964209248076842 ↔
    ∃ t, c = 10 + 144 * (1682958084786444978 + 4052555153018976267 * t) := by
  constructor
  · intro h
    exact ⟨c / 583567942034732582448, by omega⟩
  · rintro ⟨t, rfl⟩
    omega

private abbrev n₀ : ℕ := 969383856836992307367
private abbrev v : ℕ := 3^41
private abbrev srcWindow (m : ℕ) [DecidablePred Live] : Finset ℕ :=
  (Finset.Ico (n₀ + 2^6*(v*2^(m+114+1)))
    (n₀ + 2^6*(v*(2*2^(m+114+1))))).filter
      (fun n => Nat.ModEq (2^6*v) n n₀ ∧ Live n)

private theorem window_lower (m : ℕ) [DecidablePred Live] :
    tot dyadicBarrier m ≤ 4*(srcWindow m).card := by
  have hpre : ∀ i, i ≤ 6 → 2^i ≤ shortcutSlope i n₀ := by
    intro i hi
    interval_cases i <;> decide +kernel
  exact class_window_lower n₀ 6 v 67 114 m
    (Odd.pow ⟨1,rfl⟩) hpre (by decide +kernel) (by decide +kernel)

private theorem window_inject (m X : ℕ) [DecidablePred Live]
    (hX : 2^(m+186) ≤ X) : (srcWindow m).card ≤ (acceptedUpTo X).card := by
  have src_bounds {n : ℕ} (hn : n ∈ srcWindow m) :
      n % 2334271768138930329792 = n₀ ∧ n < 4*X ∧
      drops n (n.log2+1) n = false := by
    obtain ⟨hI, hmod, hlive⟩ := Finset.mem_filter.mp hn
    have hm : n % 2334271768138930329792 = n₀ := by
      change n % (2^6*v) = n₀ % (2^6*v) at hmod
      simpa only [show (2^6*v : ℕ) = 2334271768138930329792 by decide,
        show n₀ % 2334271768138930329792 = n₀ by decide] using hmod
    have hu := (Finset.mem_Ico.mp hI).2
    have upper : n₀+2^6*(v*(2*2^(m+114+1))) ≤ 2^(m+188) := by
      rw [show m+114+1 = m+115 by omega, Nat.pow_add, Nat.pow_add]
      unfold n₀ v
      norm_num
      have hpos : 0 < (2:ℕ)^m := by positivity
      omega
    have hs : (2:ℕ)^(m+188) = 4*2^(m+186) := by
      rw [show m+188 = (m+186)+2 by omega, Nat.pow_add]
      ring
    refine ⟨hm,?_, (live_iff_drops hlive.1).mp hlive⟩
    rw [hs] at upper
    omega
  let C : ℕ → ℕ := fun n => (n+1)/4
  apply Finset.card_le_card_of_injOn C
  · intro n hn
    obtain ⟨hm,hb,hl⟩ := src_bounds hn
    change n % 2334271768138930329792 = 969383856836992307367 at hm
    let t := n / 2334271768138930329792
    have en : n = 969383856836992307367 + 2334271768138930329792*t := by dsimp [t]; omega
    have eC : C n = 242345964209248076842 + 583567942034732582448*t := by dsimp [C]; omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by dsimp [C]; omega⟩,?_,by omega⟩
    let row : RequestRay := ⟨615,576,154,144⟩
    let u := 1682958084786444977 + 4052555153018976267*t
    have nsrc : source row u = n := by change 615 + 576*(1682958084786444977 + 4052555153018976267*t) = n; omega
    have cpar : parent row u = C n := by change 154 + 144*(1682958084786444977 + 4052555153018976267*t) = C n; omega
    rw [sparse_size_eq_log2, ← cpar]
    apply sparse_of_request SparseShare.row_zero_mem (by decide)
    · rw [cpar]; omega
    · rw [nsrc]; exact hl
  · intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨h1,-,-⟩ := src_bounds hn₁
    obtain ⟨h2,-,-⟩ := src_bounds hn₂
    change n₁ % 2334271768138930329792 = 969383856836992307367 at h1
    change n₂ % 2334271768138930329792 = 969383856836992307367 at h2
    change (n₁+1)/4 = (n₂+1)/4 at heq
    omega

/-- A lower bound at the same physical cutoff for the sparse parents covered by
the fixed, gate-free list cert49. No scalar seed convergence assumption occurs. -/
theorem cert49_sparse_share (X : ℕ) (hX : 2^186 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2^191 * (acceptedUpTo X).card := by
  classical
  have xbig : 51208120046 ≤ X := (by decide : 51208120046 ≤ 2^186).trans hX
  have hx0 : X ≠ 0 := by omega
  have hlog : 186 ≤ X.log2 := (Nat.le_log2 hx0).mpr hX
  let m := X.log2 - 186
  have e : m + 186 = X.log2 := by dsimp [m]; omega
  have e' : m + 191 = X.log2 + 5 := by omega
  have hw := window_lower m
  have hi := window_inject m X (by rw [e]; exact Nat.log2_self_le hx0)
  have hg := tot_add_le dyadicBarrier m 191
  rw [e'] at hg
  have hs := SymmetricShare.sparse_le_tot X xbig
  calc
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * (6 * tot dyadicBarrier (X.log2 + 5)) := hs
    _ ≤ 18822 * (6 * (2^191 * (4 * (acceptedUpTo X).card))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (hg.trans (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_left _ hi)))))
    _ = _ := by ring

#print axioms cert49_sparse_share
end CollatzConjecture.NativeTernaryPositiveShare
