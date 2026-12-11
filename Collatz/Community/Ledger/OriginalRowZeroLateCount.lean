import Collatz.Community.Ledger.WidePaidLateVisitors

/-! Late incoming shortcut paths to upper endpoints on an arbitrary translate of the
published wide stride. The threshold for the count is independent of both the initial
parent and the block length. The counted indices cover surviving last-affordable
suffixes on the original wallet and clock. -/
namespace CollatzConjecture.OriginalRowZeroLateCount

open Finset Function WidePaidProgression WidePaidResidues WidePaidDiophantine
open WidePaidLongCount WidePaidPathGeometry
open private grid_size from Collatz.Community.Ledger.WidePaidLongCount

/-- The upper endpoint is formed from this physical parent at index `t`. -/
def parent (m A t : ℕ) : ℕ := A + stride m * t

private noncomputable def initial (A j a : ℕ) : ℝ :=
  (2^j : ℝ) * ((9*A-1 : ℕ) : ℝ) / 3^a

private theorem floor_at {m A j a t y d J : ℕ} (ap : 0 < A)
    (offset : (2^j * (9*parent m A t-1))/3^a = y+d) :
    (⌊initial A j a + (t : ℝ)*increment m j a⌋ - (d : ℤ)) % (J : ℤ) =
      ((y % J : ℕ) : ℤ) := by
  have eqv : initial A j a + (t : ℝ)*increment m j a =
      ((2^j*(9*parent m A t-1) : ℕ) : ℝ)/(3^a : ℕ) := by
    have aff : 9*parent m A t-1 = (9*A-1)+9*(stride m*t) := by
      unfold parent
      rw [Nat.mul_add]
      omega
    rw [aff]
    unfold initial increment
    push_cast
    ring
  rw [eqv, Int.floor_div_natCast, Int.floor_natCast, ←Int.natCast_div, offset]
  simp

private noncomputable def visitors (m A N : ℕ) (i : ℕ × ℕ × ℕ) : Finset ℕ := by
  classical
  let k := prefixLength (1000*m)
  exact (range N).filter fun t =>
    WidePaidLateVisitors.admissible m i.1 i.2.1 ∧
    ∃ y : ℕ, y % 2^k ∈ eligible k ∧
      (2^i.1 * (9*parent m A t-1))/3^i.2.1 = y+i.2.2

/-- The late-clock envelope in a block of `N` consecutive physical indices. -/
noncomputable def bad (m A N : ℕ) : Finset ℕ :=
  (triples (1000*m)).biUnion (visitors m A N)

private theorem each (cz : CZRational23) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ A N, 0 < A → 2^(200*m) ≤ N →
      ∀ i, (visitors m A N i).card * (1000*m)^6 ≤ 6*N := by
  classical
  obtain ⟨start, grid⟩ := slope_approximant cz
  refine ⟨max start 33, ?_⟩
  intro m hm A N ap many i
  have mh : 33 ≤ m := (Nat.le_max_right ..).trans hm
  obtain ⟨j,a,d⟩ := i
  by_cases live : WidePaidLateVisitors.admissible m j a
  case neg =>
    have empty : visitors m A N (j,a,d) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht => live ((mem_filter.mp ht).2.1)
    simp [empty]
  obtain ⟨late,clock,lo,hi⟩ := live
  let H := 1000*m
  let k := prefixLength H
  let J : ℕ := 2^k
  let Q : ℕ := 2^(100*m)
  have cap : 10*k ≤ 1000*m := prefix_fits (by omega)
  obtain ⟨p,q,big,top,cop,err⟩ :=
    grid m ((Nat.le_max_left ..).trans hm) j a k late clock cap lo hi
  have range_a := (slope_window (by omega : 1 ≤ m) late clock cap lo hi).1
  have slope := reduced_slope (by omega : 1 ≤ m) (by omega : k ≤ 1000*m+109+j) range_a
  rw [←slope] at err
  have disc : ((visitors m A N (j,a,d)).card : ℝ) ≤ (N : ℝ) *
      (((eligible k).card : ℝ)/(J : ℝ) + 2*(J : ℝ)/(Q : ℝ) + 2*(J : ℝ)/(q : ℝ)) + q := by
    apply WidePaidRotation.count_floor_bins (x := initial A j a) (d := (d : ℤ))
      (by positivity) (by omega : 1 ≤ q) top cop err
    · exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    · intro t ht
      rcases mem_filter.mp ht with ⟨ti,_,y,residue,offset⟩
      exact ⟨mem_range.mp ti, y % 2^k, residue, floor_at ap offset⟩
  have population : Q^2 ≤ N := by
    dsimp [Q]
    rwa [←pow_mul, show 100*m*2 = 200*m by ring]
  exact one_grid (H := H) (J := J) (by change 1 ≤ 1000*m; omega) Nat.one_le_two_pow
    (card_bound_at_height H) ((grid_size (H := H) (by dsimp [H]; omega)).trans big.le)
    top population disc

/-- Uniform explicit rate once the upstream rational approximation threshold is reached. -/
theorem rate (cz : CZRational23) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ A N, 0 < A → 2^(200*m) ≤ N →
      (1000*m)^3 * (bad m A N).card ≤ 162*N := by
  obtain ⟨cut, per⟩ := each cz
  refine ⟨max cut 1, ?_⟩
  intro m hm A N ap many
  have mh : 1 ≤ m := (Nat.le_max_right ..).trans hm
  let H := 1000*m
  have hp : 0 < H := by dsimp [H]; omega
  have every := Finset.sum_le_sum (s := triples H)
    (fun i _ => per m ((Nat.le_max_left ..).trans hm) A N ap many i)
  rw [←sum_mul, sum_const, nsmul_eq_mul] at every
  have union := card_biUnion_le (s := triples H) (t := visitors m A N)
  have bound := (Nat.mul_le_mul_right (H^6) union).trans every
  have keys : (triples H).card ≤ (3*H)^3 := calc
    _ = (2*H+1)^3 := by simp [triples,pow_succ,Nat.mul_assoc]
    _ ≤ (3*H)^3 := Nat.pow_le_pow_left (by omega) 3
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < H^3)
  calc
    H^3 * (bad m A N).card * H^3 = (bad m A N).card * H^6 := by ring
    _ ≤ (triples H).card * (6*N) := bound
    _ ≤ (3*H)^3 * (6*N) := Nat.mul_le_mul_right _ keys
    _ = 162*N * H^3 := by ring

/-- For each fixed multiplier the late population eventually costs at most the block. -/
theorem late_count (cz : CZRational23) (K : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ A N, 0 < A → 2^(200*m) ≤ N →
      K*(bad m A N).card ≤ N := by
  obtain ⟨cut, bound⟩ := rate cz
  refine ⟨max cut (K+1), ?_⟩
  intro m hm A N ap many
  have hk := (Nat.le_max_right cut (K+1)).trans hm
  have hp : 0 < 1000*m := by omega
  have factor : 162*K ≤ (1000*m)^3 := calc
    162*K ≤ 1000*m := by omega
    _ = (1000*m)^1 := (pow_one _).symm
    _ ≤ (1000*m)^3 := Nat.pow_le_pow_right hp (by decide)
  have fee := (Nat.mul_le_mul_right (bad m A N).card factor).trans
    (bound m ((Nat.le_max_left ..).trans hm) A N ap many)
  rw [Nat.mul_assoc] at fee
  omega

/-- Specialization to the original enumerated block length, in the same eventual
form used by the short-path count. -/
theorem scaled (cz : CZRational23) (K : ℕ) :
    ∀ᶠ m in Filter.atTop, ∀ A, 0 < A →
      K*(bad m A (WidePaidEnumeration.count m)).card ≤ WidePaidEnumeration.count m := by
  obtain ⟨cut,bound⟩ := late_count cz K
  filter_upwards [Filter.eventually_ge_atTop cut, Filter.eventually_ge_atTop (4 : ℕ)]
    with m hm four
  intro A ap
  exact bound m hm A _ ap (WidePaidEnumeration.count_lower four)

private theorem size_of_band {m B y : ℕ} (hm : 33 ≤ m)
    (large : 2^(1000*m) ≤ B) (band : 2*(B/196609)+1 ≤ 3*y) :
    2^(200*m) ≤ y ∧ 2000*m ≤ y := by
  have spread := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 200*m+20 ≤ 1000*m by omega)).trans large
  rw [pow_add, show (2 : ℕ)^20 = 1048576 by decide] at spread
  have source : 2^(200*m) ≤ y := by omega
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+11 ≤ 200*m by omega)
  rw [pow_add, show (2 : ℕ)^11 = 2048 by decide] at exp
  have self : m < 2^m := Nat.lt_two_pow_self
  exact ⟨source, by omega⟩

/-- A long surviving last-affordable suffix belongs to the counted set. The bound on
`y` and its surviving-prefix residue follow from the physical parent's size. -/
theorem mem_of_envelope {m A N t y j : ℕ} (hm : 33 ≤ m) (ht : t < N)
    (yp : 0 < y) (late : 100*m < j) :
    let B := parent m A t
    2^(1000*m) ≤ B → j ≤ 2000*m → 196609*y ≤ B → 2*(B/196609)+1 ≤ 3*y →
    (∀ i ≤ j, y ≤ shortcutStep^[i] y) →
    (∃ a ≤ j, 3^a*y ≤ 2^j*(9*B-1) ∧ 2^j*(9*B-1) ≤ 3^a*(y+j)) →
    t ∈ bad m A N := by
  classical
  intro B large clock paid band safe form
  obtain ⟨a,aj,lo,hi⟩ := form
  let k := prefixLength (1000*m)
  have fits : 10*k ≤ 1000*m := prefix_fits (by omega)
  obtain ⟨size, clock2⟩ := size_of_band hm large band
  have ternary : 3^k ≤ 2^(2*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  have res := mem_of_survival
    (ternary.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*k ≤ 200*m by omega)).trans size)) (safe k (by omega))
  obtain ⟨slo,shi,d,dj,offset⟩ := strip_and_offset yp paid band (clock.trans clock2) lo hi
  apply mem_biUnion.mpr
  refine ⟨(j,a,d), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (show j < 2*(1000*m)+1 by omega),
      mem_product.mpr ⟨mem_range.mpr (show a < 2*(1000*m)+1 by omega),
        mem_range.mpr (show d < 2*(1000*m)+1 by omega)⟩⟩
  exact mem_filter.mpr ⟨mem_range.mpr ht, ⟨late,clock,slo,shi⟩, y, res, offset⟩

/-- Long last-affordable suffixes are counted through the entire `2000*m` window,
also when this is longer than the parent's own historical bit-length allowance. Its
final argument is the ledger's `LastAffordableCertificate.envelope` at this source. -/
theorem mem_of_last_time {m A N t y j : ℕ} (hm : 33 ≤ m) (ht : t < N)
    (yp : 0 < y) (late : 100*m < j) :
    let B := parent m A t
    2^(1000*m) ≤ B → j ≤ 2000*m → y ≤ B/196609 → shortcutStep^[j] y = 9*B-1 →
    2*(B/196609)+1 ≤ 3*y →
    (∀ i, 0 < i → i ≤ j → B/196609 < shortcutStep^[i] y) →
    (j ≤ y → (∀ i ≤ j, y ≤ shortcutStep^[i] y) →
      ∃ a ≤ j, 3^a*y ≤ 2^j*shortcutStep^[j] y ∧
        2^j*shortcutStep^[j] y ≤ 3^a*(y+j)) → t ∈ bad m A N := by
  intro B large clock cheap hit band high envelope
  have safe (i : ℕ) (hi : i ≤ j) : y ≤ shortcutStep^[i] y := by
    rcases i with _ | i
    · rfl
    · exact cheap.trans (high (i+1) (by omega) hi).le
  obtain ⟨_,clock2⟩ := size_of_band hm large band
  have form := envelope (clock.trans clock2) safe
  rw [hit] at form
  exact mem_of_envelope hm ht yp late large clock (by omega) band safe form

/-- Historical-clock specialization of `mem_of_last_time`. -/
theorem mem_of_last {m A N t y j : ℕ} (hm : 33 ≤ m) (ht : t < N)
    (yp : 0 < y) (late : 100*m < j) :
    let B := parent m A t
    2^(1000*m) ≤ B → B.log2+1 ≤ 2000*m →
    y ≤ B/196609 → j ≤ B.log2+1 → shortcutStep^[j] y = 9*B-1 →
    2*(B/196609)+1 ≤ 3*y →
    (∀ i, 0 < i → i ≤ j → B/196609 < shortcutStep^[i] y) →
    (j ≤ y → (∀ i ≤ j, y ≤ shortcutStep^[i] y) →
      ∃ a ≤ j, 3^a*y ≤ 2^j*shortcutStep^[j] y ∧
        2^j*shortcutStep^[j] y ≤ 3^a*(y+j)) → t ∈ bad m A N := by
  intro B large cap cheap clock hit
  exact mem_of_last_time hm ht yp late large (clock.trans cap) cheap hit

#print axioms rate
#print axioms late_count
#print axioms mem_of_last

end CollatzConjecture.OriginalRowZeroLateCount
