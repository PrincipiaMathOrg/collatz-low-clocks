import Mathlib
import Collatz.Community.Ledger.SparseMixedGate
import Collatz.Community.Ledger.SparseMixedPurchase

/-!
# Counting the disjoint H=3 purchase classes

For each depth `q ≥ 3` there is a base `l < 3 ^ (q + 5)` with a
`SparseMixedGate.Link l q w v` (explicit CRT: `3` has inverse
`43691` modulo `65536`, `2` has inverse `122` modulo `243`).
Shifting `l` by `3 ^ (q + 5) * m` preserves the link, so the whole
class `k = 81 * l` modulo `3 ^ (q + 9)` consists of genuine
purchases.  `SparseReverseBlocks.impose` places `3 ^ (N - q - 9)`
points of the class inside `Fits N`, and distinct depths give
disjoint classes because `3 ∤ w` forces the 3-adic valuation of
`55 + 65536 * l` to be exactly `q`.  Summing over `q = 3, …, N - 9`
gives at least `(3 ^ (N - 11) - 1) / 2` distinct such `k` for
`N ≥ 12`, each with `27 ∣ k` and `Fits N k`.
-/

namespace CollatzConjecture.SparseMixedClassCount

open Finset SparseReverseBlocks SparseMixedGate

/-- A successful mixed-block purchase at depth `q`: some link witnesses it. -/
def LinkSuccess (l q : ℕ) : Prop := ∃ w v, Link l q w v


/-- The geometric sum `∑ i < m, 3 ^ i` in natural-number form. -/
theorem two_mul_geom_add_one (m : ℕ) :
    2 * (∑ i ∈ range m, 3 ^ i) + 1 = 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, pow_succ]
      omega

/-- The exact summation over purchase depths `q = 3, …, N - 9`:
each depth contributes `3 ^ (N - q - 9)` points, and the total is
`(3 ^ (N - 11) - 1) / 2`. -/
theorem two_mul_sum_add_one {N : ℕ} (hN : 12 ≤ N) :
    2 * (∑ q ∈ Icc 3 (N - 9), 3 ^ (N - q - 9)) + 1 = 3 ^ (N - 11) := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ N hN ih =>
      have hsplit : (∑ q ∈ Icc 3 (N + 1 - 9), 3 ^ (N + 1 - q - 9))
          = 3 * (∑ q ∈ Icc 3 (N - 9), 3 ^ (N - q - 9)) + 1 := by
        have htop : N + 1 - 9 = (N - 9) + 1 := by omega
        rw [htop, sum_Icc_succ_top (by omega : 3 ≤ N - 9 + 1)]
        rw [Finset.mul_sum]
        congr 1
        · apply sum_congr rfl
          intro q hq
          simp only [mem_Icc] at hq
          have hexp : N + 1 - q - 9 = (N - q - 9) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        · have hexp : N + 1 - (N - 9 + 1) - 9 = 0 := by omega
          rw [hexp, pow_zero]
      have hpow : 3 ^ (N + 1 - 11) = 3 * 3 ^ (N - 11) := by
        have hexp : N + 1 - 11 = (N - 11) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hsplit, hpow]
      omega

/-- The summation identity in the divided form used by the count. -/
theorem sum_eq {N : ℕ} (hN : 12 ≤ N) :
    (∑ q ∈ Icc 3 (N - 9), 3 ^ (N - q - 9)) = (3 ^ (N - 11) - 1) / 2 := by
  have h := two_mul_sum_add_one hN
  omega

/-- Pairwise disjoint classes, the `q`-th of size at least
`3 ^ (N - q - 9)`, have union of size at least `(3 ^ (N - 11) - 1) / 2`. -/
theorem card_biUnion_ge {N : ℕ} (hN : 12 ≤ N) (A : ℕ → Finset ℕ)
    (hdisj : (↑(Icc 3 (N - 9)) : Set ℕ).PairwiseDisjoint A)
    (hcard : ∀ q ∈ Icc 3 (N - 9), 3 ^ (N - q - 9) ≤ (A q).card) :
    (3 ^ (N - 11) - 1) / 2 ≤ ((Icc 3 (N - 9)).biUnion A).card := by
  rw [card_biUnion hdisj, ← sum_eq hN]
  exact sum_le_sum hcard

/-- Packaged form: there are at least `(3 ^ (N - 11) - 1) / 2` distinct
naturals satisfying any predicate that holds throughout every class. -/
theorem exists_finset_card_ge {N : ℕ} (hN : 12 ≤ N) (A : ℕ → Finset ℕ)
    (P : ℕ → Prop)
    (hdisj : (↑(Icc 3 (N - 9)) : Set ℕ).PairwiseDisjoint A)
    (hcard : ∀ q ∈ Icc 3 (N - 9), 3 ^ (N - q - 9) ≤ (A q).card)
    (hP : ∀ q ∈ Icc 3 (N - 9), ∀ k ∈ A q, P k) :
    ∃ S : Finset ℕ, (3 ^ (N - 11) - 1) / 2 ≤ S.card ∧ ∀ k ∈ S, P k := by
  refine ⟨(Icc 3 (N - 9)).biUnion A, card_biUnion_ge hN A hdisj hcard, ?_⟩
  intro k hk
  simp only [mem_biUnion] at hk
  obtain ⟨q, hq, hkq⟩ := hk
  exact hP q hq k hkq


theorem exists_link_base (q : ℕ) :
    ∃ l w v : ℕ, l < 3 ^ (q + 5) ∧ 3 ^ q * w = 55 + 65536 * l ∧ 2 ^ q * w = 17 + 243 * v := by
  -- hq is unused (see header); silence the unused-variable linter if needed:
  -- have _ := hq
  set a := (55 * 43691 ^ q) % 65536 with ha_def
  set b := 17 * 122 ^ q with hb_def
  set t := (220 * b + 23 * a) % 243 with ht_def
  set w := a + 65536 * t with hw_def

  have ha_lt : a < 65536 := Nat.mod_lt _ (by norm_num)
  have ht_lt : t < 243 := Nat.mod_lt _ (by norm_num)
  have hw_lt : w < 65536 * 243 := by
    rw [hw_def]
    -- a ≤ 65535, t ≤ 242; omega handles the constant coefficient 65536.
    omega

  -- Residue congruences for a and t.  [VERIFY 1: Nat.mod_modEq]
  have ha_mod : a ≡ 55 * 43691 ^ q [MOD 65536] := by
    rw [ha_def]
    exact Nat.mod_modEq _ _
  have ht_mod : t ≡ 220 * b + 23 * a [MOD 243] := by
    rw [ht_def]
    exact Nat.mod_modEq _ _

  -- w ≡ a (mod 65536).  [VERIFY 2: Nat.modEq_zero_iff_dvd; 3: .add]
  have hw_a : w ≡ a [MOD 65536] := by
    rw [hw_def]
    have hzero : 65536 * t ≡ 0 [MOD 65536] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨t, rfl⟩
    simpa using (Nat.ModEq.refl a).add hzero

  -- w ≡ b (mod 243), the explicit CRT step.
  have hw_b : w ≡ b [MOD 243] := by
    have step1 : w ≡ a + 65536 * (220 * b + 23 * a) [MOD 243] := by
      rw [hw_def]
      exact (Nat.ModEq.refl a).add ((Nat.ModEq.refl 65536).mul ht_mod)
    have step2 : a + 65536 * (220 * b + 23 * a)
        ≡ a + 169 * (220 * b + 23 * a) [MOD 243] := by
      -- [VERIFY 4: literal congruence by rfl; fallback decide / norm_num [Nat.ModEq]]
      have h65536 : (65536 : ℕ) ≡ 169 [MOD 243] := by rfl
      exact (Nat.ModEq.refl a).add (h65536.mul (Nat.ModEq.refl _))
    have step3 : a + 169 * (220 * b + 23 * a) ≡ b [MOD 243] := by
      have hexp : a + 169 * (220 * b + 23 * a) = b + 243 * (16 * a + 153 * b) := by
        ring
      rw [hexp]
      have hzero : 243 * (16 * a + 153 * b) ≡ 0 [MOD 243] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨16 * a + 153 * b, rfl⟩
      simpa using (Nat.ModEq.refl b).add hzero
    exact step1.trans (step2.trans step3)

  -- Multiply through by 3^q resp. 2^q and use the explicit inverses.
  have hcong1 : 3 ^ q * w ≡ 55 [MOD 65536] := by
    have step : 3 ^ q * w ≡ 3 ^ q * (55 * 43691 ^ q) [MOD 65536] :=
      (hw_a.trans ha_mod).mul_left (3 ^ q)   -- [VERIFY 3: .mul_left]
    refine step.trans ?_
    have heq : 3 ^ q * (55 * 43691 ^ q) = 55 * 131073 ^ q := by
      calc 3 ^ q * (55 * 43691 ^ q) = 55 * (3 * 43691) ^ q := by
            rw [mul_pow]
            ring
        _ = 55 * 131073 ^ q := rfl   -- numeral defeq: 3 * 43691 = 131073
    rw [heq]
    have h131 : (131073 : ℕ) ≡ 1 [MOD 65536] := by rfl   -- [VERIFY 4]
    simpa using (h131.pow q).mul_left 55                 -- [VERIFY 3: .pow]

  have hcong2 : 2 ^ q * w ≡ 17 [MOD 243] := by
    have step : 2 ^ q * w ≡ 2 ^ q * b [MOD 243] :=
      hw_b.mul_left (2 ^ q)
    refine step.trans ?_
    rw [hb_def]
    have heq : 2 ^ q * (17 * 122 ^ q) = 17 * 244 ^ q := by
      calc 2 ^ q * (17 * 122 ^ q) = 17 * (2 * 122) ^ q := by
            rw [mul_pow]
            ring
        _ = 17 * 244 ^ q := rfl      -- numeral defeq: 2 * 122 = 244
    rw [heq]
    have h244 : (244 : ℕ) ≡ 1 [MOD 243] := by rfl        -- [VERIFY 4]
    simpa using (h244.pow q).mul_left 17

  -- Read off the residues; this also gives 55 ≤ 3^q*w and 17 ≤ 2^q*w
  -- (via Nat.mod_le) if the Link construction wants them explicitly.
  have hmod1 : (3 ^ q * w) % 65536 = 55 := hcong1        -- [VERIFY 5: defeq]
  have hmod2 : (2 ^ q * w) % 243 = 17 := hcong2          -- [VERIFY 5: defeq]
  -- have hge1 : 55 ≤ 3 ^ q * w := hmod1 ▸ Nat.mod_le _ _
  -- have hge2 : 17 ≤ 2 ^ q * w := hmod2 ▸ Nat.mod_le _ _

  -- Exact equations via division.  [VERIFY 6: Nat.mod_add_div; omega may
  -- close eq1/eq2 from hmod1/hmod2 alone.]
  have heq1 : 3 ^ q * w = 55 + 65536 * ((3 ^ q * w) / 65536) := by
    have hdiv := Nat.mod_add_div (3 ^ q * w) 65536
    omega
  have heq2 : 2 ^ q * w = 17 + 243 * ((2 ^ q * w) / 243) := by
    have hdiv := Nat.mod_add_div (2 ^ q * w) 243
    omega

  -- Bound on l.
  have hbound : (3 ^ q * w) / 65536 < 3 ^ (q + 5) := by
    have hpos : 0 < 3 ^ q := pow_pos (by norm_num) q
    have hlt : 3 ^ q * w < 3 ^ q * (65536 * 243) :=
      mul_lt_mul_of_pos_left hw_lt hpos                  -- [VERIFY 7]
    have hpow : (3 : ℕ) ^ (q + 5) = 243 * 3 ^ q := by
      have h5 : (3 : ℕ) ^ 5 = 243 := by norm_num
      rw [pow_add, h5]
      ring
    rw [hpow]
    omega   -- [VERIFY 8: atom treatment; fallback in header]

  exact ⟨(3 ^ q * w) / 65536, w, (2 ^ q * w) / 243, hbound, heq1, heq2⟩


private theorem tower_eq (k : ℕ) :
    SparseReverseBlocks.tower k = 17 + 243 * k := by
  unfold SparseReverseBlocks.tower
  ring

/-- Propagation: shifting `l` by a multiple of `3 ^ (q + 5)` can be
absorbed into `w` (ternary side, using `243 = 3 ^ 5`) and into `v`
(binary side, using the factor `243` in `tower`). -/
theorem Link.shift {l q w v : ℕ}
    (h : Link l q w v) (m : ℕ) :
    Link (l + 3 ^ (q + 5) * m) q
      (w + 65536 * 243 * m) (v + 2 ^ q * 65536 * m) := by
  refine ⟨h.depth, ?_, ?_⟩
  · -- Ternary equation.
    have h3 : 3 ^ (q + 5) = 243 * 3 ^ q := by
      rw [pow_add]
      ring
    calc 3 ^ q * (w + 65536 * 243 * m)
        = 3 ^ q * w + 65536 * (3 ^ (q + 5) * m) := by
          rw [h3]
          ring
      _ = (55 + 65536 * l) + 65536 * (3 ^ (q + 5) * m) := by
          rw [h.tern]
      _ = 55 + 65536 * (l + 3 ^ (q + 5) * m) := by
          ring
  · -- Binary equation.
    have hb : 2 ^ q * w = 17 + 243 * v := h.bin.trans (tower_eq v)
    calc 2 ^ q * (w + 65536 * 243 * m)
        = 2 ^ q * w + 243 * (2 ^ q * 65536 * m) := by
          ring
      _ = (17 + 243 * v) + 243 * (2 ^ q * 65536 * m) := by
          rw [hb]
      _ = 17 + 243 * (v + 2 ^ q * 65536 * m) := by
          ring
      _ = SparseReverseBlocks.tower (v + 2 ^ q * 65536 * m) :=
          (tower_eq _).symm

/-- In any link, `3 ∤ w`: otherwise `3 ∣ 2 ^ q * w = 17 + 243 * v`,
contradicting `17 + 243 * v ≡ 2 [MOD 3]`. -/
private theorem Link.not_three_dvd_w {l q w v : ℕ}
    (h : Link l q w v) : ¬ 3 ∣ w := by
  intro hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hb : 2 ^ q * w = 17 + 243 * v := h.bin.trans (tower_eq v)
  have h3 : 3 ∣ 17 + 243 * v := by
    rw [← hb, ht]
    exact ⟨2 ^ q * t, by ring⟩
  obtain ⟨s, hs⟩ := h3
  omega

/-- If two ternary equations share the same `l` and `q < q'`, then
`w = 3 ^ (q' - q) * w'`, in particular `3 ∣ w`. -/
private theorem three_dvd_w_of_tern_lt {l q q' w w' : ℕ}
    (htern : 3 ^ q * w = 55 + 65536 * l)
    (htern' : 3 ^ q' * w' = 55 + 65536 * l)
    (hlt : q < q') : 3 ∣ w := by
  obtain ⟨d, hd⟩ : ∃ d, q' = q + (d + 1) := ⟨q' - q - 1, by omega⟩
  have key : 3 ^ q * w = 3 ^ q * (3 * (3 ^ d * w')) := by
    have e : 3 ^ q * w = 3 ^ q' * w' := htern.trans htern'.symm
    rw [e, hd, pow_add, pow_succ]
    ring
  have hw : w = 3 * (3 ^ d * w') :=
    mul_left_cancel₀ (pow_ne_zero q (by norm_num)) key
  exact ⟨3 ^ d * w', hw⟩

/-- Depth uniqueness: the depth `q` of a link at a given `l` is unique.
(Note the `depth : 3 ≤ q` hypotheses are not needed.) -/
theorem Link.depth_unique {l q q' w w' v v' : ℕ}
    (h : Link l q w v)
    (h' : Link l q' w' v') : q = q' := by
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exact absurd
      (three_dvd_w_of_tern_lt h.tern h'.tern hlt)
      (Link.not_three_dvd_w h)
  · exact heq
  · exact absurd
      (three_dvd_w_of_tern_lt h'.tern h.tern hgt)
      (Link.not_three_dvd_w h')


/-- The quantified count: for `N ≥ 12` there are at least
`(3 ^ (N - 11) - 1) / 2` distinct `k` with `27 ∣ k`, `Fits N k`, and
`k = 81 * l` for some `l` admitting a link at a depth `q` with
`3 ≤ q` and `q + 9 ≤ N`. -/
theorem exists_count {N : ℕ} (hN : 12 ≤ N) :
    ∃ S : Finset ℕ, (3 ^ (N - 11) - 1) / 2 ≤ S.card ∧
      ∀ k ∈ S, 27 ∣ k ∧ Fits N k ∧
        ∃ l q, k = 81 * l ∧ 3 ≤ q ∧ q + 9 ≤ N ∧ SparseMixedPurchase.Success l q := by
  -- Base link at every depth.
  have hbase : ∀ q, ∃ l w v, 3 ≤ q → l < 3 ^ (q + 5) ∧ Link l q w v := by
    intro q
    by_cases hq : 3 ≤ q
    · obtain ⟨l, w, v, hl, h1, h2⟩ := exists_link_base q
      exact ⟨l, w, v, fun _ => ⟨hl, ⟨hq, h1, h2⟩⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hq⟩
  choose l0 w0 v0 hbase' using hbase
  -- Impose the binary width on each class.
  have himpose : ∀ q, ∃ r, (3 ≤ q ∧ q + 9 ≤ N) →
      ∀ j < 3 ^ (N - q - 9), Fits N (81 * l0 q + 3 ^ (q + 9) * (r + width N * j)) := by
    intro q
    by_cases hq : 3 ≤ q ∧ q + 9 ≤ N
    · have hl := (hbase' q hq.1).1
      have hA : 81 * l0 q < 3 ^ (q + 9) := by
        have hpow : (3 : ℕ) ^ (q + 9) = 81 * 3 ^ (q + 5) := by
          rw [show q + 9 = (q + 5) + 4 by omega, pow_add]; norm_num; ring
        rw [hpow]
        exact mul_lt_mul_of_pos_left hl (by norm_num)
      obtain ⟨r, hr⟩ := impose hA hq.2
      refine ⟨r, fun _ j hj => ?_⟩
      have hj' : j < 3 ^ (N - (q + 9)) := by
        have : N - (q + 9) = N - q - 9 := by omega
        rw [this]; exact hj
      exact hr j hj'
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using himpose
  -- The `q`-th class inside `Fits N`.
  let Aset : ℕ → Finset ℕ := fun q =>
    (range (3 ^ (N - q - 9))).image
      (fun j => 81 * l0 q + 3 ^ (q + 9) * (r q + width N * j))
  have hwidth : 0 < width N := by unfold width; positivity
  have hcard : ∀ q ∈ Icc 3 (N - 9), 3 ^ (N - q - 9) ≤ (Aset q).card := by
    intro q hq
    have hInj : Set.InjOn
        (fun j => 81 * l0 q + 3 ^ (q + 9) * (r q + width N * j))
        ↑(range (3 ^ (N - q - 9))) := by
      intro a _ b _ hab
      have hab' : 81 * l0 q + 3 ^ (q + 9) * (r q + width N * a)
          = 81 * l0 q + 3 ^ (q + 9) * (r q + width N * b) := hab
      have hC : 0 < 3 ^ (q + 9) := by positivity
      have step1 : 3 ^ (q + 9) * (r q + width N * a)
          = 3 ^ (q + 9) * (r q + width N * b) := by omega
      have step2 : r q + width N * a = r q + width N * b :=
        Nat.mul_left_cancel hC step1
      have step3 : width N * a = width N * b := by omega
      exact Nat.mul_left_cancel hwidth step3
    show 3 ^ (N - q - 9) ≤ ((range (3 ^ (N - q - 9))).image
      (fun j => 81 * l0 q + 3 ^ (q + 9) * (r q + width N * j))).card
    rw [card_image_of_injOn hInj, card_range]
  have hclass : ∀ q ∈ Icc 3 (N - 9), ∀ k ∈ Aset q,
      27 ∣ k ∧ Fits N k ∧ ∃ l, k = 81 * l ∧ SparseMixedPurchase.Success l q := by
    intro q hq k hk
    simp only [mem_Icc] at hq
    obtain ⟨j, hj, hkj⟩ := mem_image.mp hk
    simp only [mem_range] at hj
    have hkform : k = 81 * l0 q + 3 ^ (q + 9) * (r q + width N * j) := hkj.symm
    subst hkform
    set m := r q + width N * j with hm
    set l := l0 q + 3 ^ (q + 5) * m with hl
    have hk81 : 81 * l0 q + 3 ^ (q + 9) * m = 81 * l := by
      rw [hl]
      have hpow : (3 : ℕ) ^ (q + 9) = 81 * 3 ^ (q + 5) := by
        rw [show q + 9 = (q + 5) + 4 by omega, pow_add]; norm_num; ring
      rw [hpow]; ring
    refine ⟨?_, ?_, l, hk81, ?_⟩
    · rw [hk81]; exact ⟨3 * l, by ring⟩
    · exact hr q ⟨hq.1, by omega⟩ j hj
    · obtain ⟨hl0, hlink⟩ := hbase' q hq.1
      have hfits : Fits N (81 * l) := by
        rw [← hk81]
        exact hr q ⟨hq.1, by omega⟩ j hj
      exact SparseMixedPurchase.success
        (CollatzConjecture.SparseMixedClassCount.Link.shift hlink m) hfits
  have hP : ∀ q ∈ Icc 3 (N - 9), ∀ k ∈ Aset q,
      27 ∣ k ∧ Fits N k ∧
        ∃ l q', k = 81 * l ∧ 3 ≤ q' ∧ q' + 9 ≤ N ∧ SparseMixedPurchase.Success l q' := by
    intro q hq k hk
    obtain ⟨hdvd, hfits, l, hk81, hsucc⟩ := hclass q hq k hk
    simp only [mem_Icc] at hq
    exact ⟨hdvd, hfits, l, q, hk81, hq.1, by omega, hsucc⟩
  have hdisj : (↑(Icc 3 (N - 9)) : Set ℕ).PairwiseDisjoint Aset := by
    intro q1 hq1 q2 hq2 hne
    show Disjoint (Aset q1) (Aset q2)
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨-, -, l1, hk81, hsucc1⟩ := hclass q1 hq1 k hk1
    obtain ⟨w1, v1, hlink1, -⟩ := hsucc1
    obtain ⟨-, -, l2, hk82, hsucc2⟩ := hclass q2 hq2 k hk2
    obtain ⟨w2, v2, hlink2, -⟩ := hsucc2
    have hl : l1 = l2 := by
      have : 81 * l1 = 81 * l2 := by rw [← hk81, ← hk82]
      exact Nat.mul_left_cancel (by norm_num) this
    subst hl
    exact hne (CollatzConjecture.SparseMixedClassCount.Link.depth_unique hlink1 hlink2)
  exact exists_finset_card_ge hN Aset _ hdisj hcard hP

end CollatzConjecture.SparseMixedClassCount
