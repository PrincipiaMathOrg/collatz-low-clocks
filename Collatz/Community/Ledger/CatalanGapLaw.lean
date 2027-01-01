import Collatz.Community.Ledger.CatalanFreeKernel
import Collatz.Community.Ledger.CatalanSurvival

/-!
# The gap law of odd starts: the free kernel counts actual residues

`CatalanFreeKernel.K m z` is the free kernel of n-872042f921 and n-2238b73694: the probability
that the walk with moves `2 - ν` (`ν ≥ 1` geometric of parameter `1/2`) from height `z` stays
`≥ 0` and is at `0` after `m` moves. This file shows that it is an exact density of odd starts.

* `card_gapWalk`: for `N ≥ 2m + z + 1`, the number of odd `x < 2^N` with
  `s_j(x) ≤ z + 2 j` for all `j ≤ m` and `s_m(x) = 2 m + z` is `K m z · 2^(N-1)`.
  (`s_j = stime x j` is the shortcut time of the `j`-th odd step; the height of the gap walk
  after `j` odd steps is `z + 2 j - s_j`.)
* `card_gapWalk_ballot`: for `m > 0` this is `(z+2)/(m+z+1) · Pr(d_m = 2m+z) · 2^(N-1)`.

The proof runs the first-gap recursion of `K` on residues: `card_Sacc_fiber` shows that
`x ↦ S(x) mod 2^(N-ν)` is a bijection from the odd `x < 2^N` with `ν₂(3x+1) = ν` onto the odd
residues mod `2^(N-ν)`, and `walk_congr` that the walk condition only reads `x mod 2^(2m+z+1)`.
-/

namespace CatalanGapLaw

open Finset ItineraryBijection CatalanParityWords CatalanFirstPassage CatalanRTest
  CatalanSurvival CatalanFreeKernel

theorem three_mul_add_one_eq (x : ℕ) : 3 * x + 1 = 2 ^ ev x * Sacc x :=
  (Nat.mul_div_cancel' (pow_ev_dvd x)).symm

theorem ev_eq_of {y ν : ℕ} (h1 : 2 ^ ν ∣ 3 * y + 1) (h2 : ¬ 2 ^ (ν + 1) ∣ 3 * y + 1) :
    ev y = ν := by
  have a := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h1
  have b : ¬ ν + 1 ≤ (3 * y + 1).factorization 2 := fun h =>
    h2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
  show (3 * y + 1).factorization 2 = ν
  omega

/-- The first gap and the next odd value only read `x mod 2^M` while `ν₂(3x+1) < M`. -/
theorem ev_Sacc_modEq {x x' M : ℕ} (h : x ≡ x' [MOD 2 ^ M]) (hM : ev x < M) :
    ev x' = ev x ∧ Sacc x ≡ Sacc x' [MOD 2 ^ (M - ev x)] := by
  have h3 : 3 * x + 1 ≡ 3 * x' + 1 [MOD 2 ^ M] := (h.mul_left 3).add_right 1
  have hd1 : 2 ^ ev x ∣ 2 ^ M := pow_dvd_pow 2 hM.le
  have hd2 : 2 ^ (ev x + 1) ∣ 2 ^ M := pow_dvd_pow 2 hM
  have hnot : ¬ 2 ^ (ev x + 1) ∣ 3 * x + 1 :=
    Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two
  have he : ev x' = ev x :=
    ev_eq_of ((h3.dvd_iff hd1).mp (pow_ev_dvd x)) (fun hc => hnot ((h3.dvd_iff hd2).mpr hc))
  refine ⟨he, ?_⟩
  have e := three_mul_add_one_eq x
  have e' := three_mul_add_one_eq x'
  rw [he] at e'
  rw [Nat.modEq_iff_dvd] at h3 ⊢
  have hsplit : ((2 ^ M : ℕ) : ℤ) = 2 ^ ev x * 2 ^ (M - ev x) := by
    push_cast
    rw [← pow_add]
    congr 1
    omega
  have hdiff : ((3 * x' + 1 : ℕ) : ℤ) - ((3 * x + 1 : ℕ) : ℤ) =
      2 ^ ev x * ((Sacc x' : ℤ) - Sacc x) := by
    rw [e, e']
    push_cast
    ring
  rw [hsplit, hdiff] at h3
  push_cast
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).mp h3

/-- The gap walk of `x` from height `z`, by its first gap. -/
def walk : ℕ → ℕ → ℕ → Bool
  | 0, z, _ => decide (z = 0)
  | m + 1, z, x => decide (ev x ≤ z + 2) && walk m (z + 2 - ev x) (Sacc x)

theorem walk_zero (z x : ℕ) : walk 0 z x = decide (z = 0) := rfl

theorem walk_succ (m z x : ℕ) :
    walk (m + 1) z x = (decide (ev x ≤ z + 2) && walk m (z + 2 - ev x) (Sacc x)) := rfl

theorem walk_congr : ∀ (m z M x x' : ℕ), x ≡ x' [MOD 2 ^ M] → 2 * m + z + 1 ≤ M →
    walk m z x = walk m z x'
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, z, M, x, x', h, hM => by
      rw [walk_succ, walk_succ]
      by_cases hx : ev x ≤ z + 2
      · obtain ⟨he, hS⟩ := ev_Sacc_modEq h (by omega)
        rw [he]
        congr 1
        exact walk_congr m (z + 2 - ev x) (M - ev x) _ _ hS (by omega)
      · by_cases hx' : ev x' ≤ z + 2
        · obtain ⟨he, _⟩ := ev_Sacc_modEq h.symm (by omega)
          omega
        · simp [hx, hx']

/-- The walk in terms of the shortcut times. -/
theorem walk_iff : ∀ (m z x : ℕ), x % 2 = 1 →
    (walk m z x = true ↔ (∀ j ≤ m, stime x j ≤ z + 2 * j) ∧ stime x m = 2 * m + z)
  | 0, z, x, _ => by
      rw [walk_zero, decide_eq_true_iff]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [show j = 0 by omega, stime_zero]
          omega
        · rw [stime_zero]
          omega
      · rintro ⟨_, h⟩
        rw [stime_zero] at h
        omega
  | m + 1, z, x, hx => by
      have ih := walk_iff m (z + 2 - ev x) (Sacc x) (Sacc_odd x)
      have hadd : ∀ j, stime x (1 + j) = ev x + stime (Sacc x) j := by
        intro j
        rw [stime_add x 1 j, Function.iterate_one, stime_succ, stime_zero,
          Function.iterate_zero_apply, zero_add]
      have h1 := one_le_ev hx
      rw [walk_succ, Bool.and_eq_true, decide_eq_true_iff, ih]
      constructor
      · rintro ⟨hle, hrec, hend⟩
        refine ⟨fun j hj => ?_, ?_⟩
        · rcases j with _ | j
          · rw [stime_zero]
            omega
          · rw [show j + 1 = 1 + j by ring, hadd]
            have := hrec j (by omega)
            omega
        · rw [show m + 1 = 1 + m by ring, hadd]
          omega
      · rintro ⟨hrec, hend⟩
        have e1 := hrec 1 (by omega)
        have e1' : stime x 1 = ev x := by
          have := hadd 0
          rwa [stime_zero, add_zero, add_zero] at this
        rw [e1'] at e1
        refine ⟨by omega, fun j hj => ?_, ?_⟩
        · have := hrec (j + 1) (by omega)
          rw [show j + 1 = 1 + j by ring, hadd] at this
          omega
        · rw [show m + 1 = 1 + m by ring, hadd] at hend
          omega

/-! ## Counting residues -/

theorem card_odd (N : ℕ) (hN : 1 ≤ N) :
    ((range (2 ^ N)).filter (fun x => x % 2 = 1)).card = 2 ^ (N - 1) := by
  have h2 : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := by
    intro a b hab
    simp only at hab
    omega
  have hset : (range (2 ^ N)).filter (fun x => x % 2 = 1) =
      (range (2 ^ (N - 1))).image (fun i => 2 * i + 1) := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hx, ho⟩
      exact ⟨x / 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hset, card_image_of_injective _ hinj, card_range]

/-- **One gap on residues.** For `1 ≤ ν < N`, `x ↦ S(x) mod 2^(N-ν)` is a bijection from the
odd `x < 2^N` with `ν₂(3x+1) = ν` onto the odd residues mod `2^(N-ν)`. -/
theorem card_Sacc_fiber (N ν : ℕ) (hν : 1 ≤ ν) (hνN : ν < N) (Q : ℕ → Bool)
    (hQ : ∀ y y', y ≡ y' [MOD 2 ^ (N - ν)] → Q y = Q y') :
    ((range (2 ^ N)).filter (fun x => x % 2 = 1 ∧ ev x = ν ∧ Q (Sacc x) = true)).card =
      ((range (2 ^ (N - ν))).filter (fun y => y % 2 = 1 ∧ Q y = true)).card := by
  have hP2 : 2 ∣ 2 ^ (N - ν) := dvd_pow_self 2 (by omega)
  have hsplit : 2 ^ N = 2 ^ ν * 2 ^ (N - ν) := by
    rw [← pow_add]
    congr 1
    omega
  apply Finset.card_bij (fun x _ => Sacc x % 2 ^ (N - ν))
  · intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    obtain ⟨_, _, _, hq⟩ := hx
    refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ hP2]
      exact Sacc_odd x
    · rw [hQ _ _ (Nat.mod_modEq _ _)]
      exact hq
  · intro x hx x' hx' heq
    simp only [mem_filter, mem_range] at hx hx'
    obtain ⟨hxN, _, hev, _⟩ := hx
    obtain ⟨hxN', _, hev', _⟩ := hx'
    have hm : Sacc x ≡ Sacc x' [MOD 2 ^ (N - ν)] := heq
    have hm2 : 2 ^ ν * Sacc x ≡ 2 ^ ν * Sacc x' [MOD 2 ^ ν * 2 ^ (N - ν)] := hm.mul_left' _
    rw [← hsplit] at hm2
    have e := three_mul_add_one_eq x
    have e' := three_mul_add_one_eq x'
    rw [hev] at e
    rw [hev'] at e'
    rw [← e, ← e'] at hm2
    have hm3 : 3 * x ≡ 3 * x' [MOD 2 ^ N] := Nat.ModEq.add_right_cancel' 1 hm2
    have hcop : Nat.Coprime (2 ^ N) 3 := Nat.Coprime.pow_left N (by norm_num)
    have hm4 : x ≡ x' [MOD 2 ^ N] := Nat.ModEq.cancel_left_of_coprime hcop hm3
    unfold Nat.ModEq at hm4
    rwa [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hxN'] at hm4
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    obtain ⟨hyP, hyo, hqy⟩ := hy
    -- choose `C ∈ {0, 2^N, 2 * 2^N}` with `2^ν y + C ≡ 1 (mod 3)`
    have h3N : 2 ^ N % 3 = 1 ∨ 2 ^ N % 3 = 2 := by
      have : ¬ 3 ∣ 2 ^ N := fun hd => by
        have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
        omega
      omega
    obtain ⟨c, hc2, hcmod⟩ : ∃ c, c ≤ 2 ∧ (2 ^ ν * y + 2 ^ N * c) % 3 = 1 := by
      have hA : (2 ^ ν * y) % 3 = 0 ∨ (2 ^ ν * y) % 3 = 1 ∨ (2 ^ ν * y) % 3 = 2 := by omega
      rcases hA with hA | hA | hA <;> rcases h3N with hB | hB
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    have hAlt : 2 ^ ν * y < 2 ^ N := by
      rw [hsplit]
      exact Nat.mul_lt_mul_of_pos_left hyP (by positivity)
    have hcN : 2 ^ N * c ≤ 2 ^ N * 2 := Nat.mul_le_mul_left _ hc2
    have hApos : 1 ≤ 2 ^ ν * y := Nat.mul_pos (by positivity) (by omega)
    set x := (2 ^ ν * y + 2 ^ N * c - 1) / 3 with hxdef
    have hx3 : 3 * x + 1 = 2 ^ ν * y + 2 ^ N * c := by omega
    have hxN : x < 2 ^ N := by omega
    set Y := y + 2 ^ (N - ν) * c with hY
    have hxY : 3 * x + 1 = 2 ^ ν * Y := by
      rw [hx3, hY, hsplit]
      ring
    have hYo : Y % 2 = 1 := by
      obtain ⟨k, hk⟩ := hP2
      rw [hY, hk, mul_assoc, Nat.add_mul_mod_self_left]
      exact hyo
    have hevx : ev x = ν := by
      apply ev_eq_of
      · rw [hxY]
        exact Dvd.intro Y rfl
      · rw [hxY, pow_succ]
        intro hd
        have := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
        omega
    have hSx : Sacc x = Y := by
      have e := three_mul_add_one_eq x
      rw [hevx, hxY] at e
      exact (Nat.eq_of_mul_eq_mul_left (by positivity) e).symm
    have hxo : x % 2 = 1 := by
      have h2 : 2 ∣ 3 * x + 1 := by
        rw [hxY]
        exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      omega
    have hYmod : Y % 2 ^ (N - ν) = y := by
      rw [hY, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyP]
    refine ⟨x, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      refine ⟨hxN, hxo, hevx, ?_⟩
      rw [hSx, hQ Y y (by unfold Nat.ModEq; rw [hYmod, Nat.mod_eq_of_lt hyP])]
      exact hqy
    · show Sacc x % 2 ^ (N - ν) = y
      rw [hSx, hYmod]

/-- **The gap law, recursive form.** -/
theorem card_walk (m : ℕ) : ∀ z N, 2 * m + z + 1 ≤ N →
    (((range (2 ^ N)).filter (fun x => x % 2 = 1 ∧ walk m z x = true)).card : ℚ) =
      K m z * 2 ^ (N - 1) := by
  induction m with
  | zero =>
      intro z N hN
      by_cases hz : z = 0
      · subst hz
        have hset : (range (2 ^ N)).filter (fun x => x % 2 = 1 ∧ walk 0 0 x = true) =
            (range (2 ^ N)).filter (fun x => x % 2 = 1) := by
          apply filter_congr
          intro x _
          simp [walk_zero]
        rw [hset, card_odd N (by omega), K_zero]
        simp
      · have hset : (range (2 ^ N)).filter (fun x => x % 2 = 1 ∧ walk 0 z x = true) = ∅ := by
          rw [filter_eq_empty_iff]
          intro x _
          simp [walk_zero, hz]
        rw [hset, K_zero]
        simp [hz]
  | succ m ih =>
      intro z N hN
      set s := (range (2 ^ N)).filter (fun x => x % 2 = 1 ∧ walk (m + 1) z x = true) with hs
      have hmaps : ∀ x ∈ s, z + 2 - ev x ∈ range (z + 2) := by
        intro x hx
        simp only [hs, mem_filter, mem_range] at hx
        have h1 := one_le_ev hx.2.1
        rw [mem_range]
        omega
      rw [card_eq_sum_card_fiberwise hmaps]
      push_cast
      have hfiber : ∀ y ∈ range (z + 2), ((s.filter (fun x => z + 2 - ev x = y)).card : ℚ) =
          K m y * 2 ^ (N - (z + 2 - y) - 1) := by
        intro y hy
        have hy' := mem_range.mp hy
        have hset : s.filter (fun x => z + 2 - ev x = y) = (range (2 ^ N)).filter
            (fun x => x % 2 = 1 ∧ ev x = z + 2 - y ∧ walk m y (Sacc x) = true) := by
          rw [hs, filter_filter]
          apply filter_congr
          intro x _
          rw [walk_succ, Bool.and_eq_true, decide_eq_true_iff]
          constructor
          · rintro ⟨⟨ho, hle, hw⟩, he⟩
            refine ⟨ho, by omega, ?_⟩
            rw [show y = z + 2 - ev x by omega]
            exact hw
          · rintro ⟨ho, he, hw⟩
            have h1 := one_le_ev ho
            refine ⟨⟨ho, by omega, ?_⟩, by omega⟩
            rw [show z + 2 - ev x = y by omega]
            exact hw
        rw [hset, card_Sacc_fiber N (z + 2 - y) (by omega) (by omega) (walk m y)
          (fun a b h => walk_congr m y (N - (z + 2 - y)) a b h (by omega))]
        exact ih y (N - (z + 2 - y)) (by omega)
      rw [sum_congr rfl hfiber, K_succ, sum_mul]
      apply sum_congr rfl
      intro y hy
      have hy' := mem_range.mp hy
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add]
      congr 2
      omega

/-- **The gap law.** For `N ≥ 2m + z + 1`, exactly `K m z · 2^(N-1)` odd `x < 2^N` have their
gap walk from height `z` nonnegative through `m` odd steps and at `0` after the `m`-th. -/
theorem card_gapWalk (m z N : ℕ) (hN : 2 * m + z + 1 ≤ N) :
    (((range (2 ^ N)).filter (fun x => x % 2 = 1 ∧
        (∀ j ≤ m, stime x j ≤ z + 2 * j) ∧ stime x m = 2 * m + z)).card : ℚ) =
      K m z * 2 ^ (N - 1) := by
  rw [← card_walk m z N hN]
  congr 2
  apply filter_congr
  intro x _
  constructor
  · rintro ⟨ho, h⟩
    exact ⟨ho, (walk_iff m z x ho).mpr h⟩
  · rintro ⟨ho, h⟩
    exact ⟨ho, (walk_iff m z x ho).mp h⟩

/-- **The gap law, ballot form** (n-872042f921): for `m > 0` the share is
`(z+2)/(m+z+1) · Pr(d_m = 2m+z)`. -/
theorem card_gapWalk_ballot (m z N : ℕ) (hm : 0 < m) (hN : 2 * m + z + 1 ≤ N) :
    (((range (2 ^ N)).filter (fun x => x % 2 = 1 ∧
        (∀ j ≤ m, stime x j ≤ z + 2 * j) ∧ stime x m = 2 * m + z)).card : ℚ) =
      (z + 2 : ℚ) / (m + z + 1) * gapSum m (2 * m + z) * 2 ^ (N - 1) := by
  rw [card_gapWalk m z N hN, K_eq_ballot m z hm]

end CatalanGapLaw

#print axioms CatalanGapLaw.card_Sacc_fiber
#print axioms CatalanGapLaw.card_walk
#print axioms CatalanGapLaw.card_gapWalk
#print axioms CatalanGapLaw.card_gapWalk_ballot
