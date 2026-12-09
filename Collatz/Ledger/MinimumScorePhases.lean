import Collatz.Ledger.MinimumScorePhaseArithmetic

/-! # Least scores at a fixed odd-step offset in an escaping component -/

namespace CollatzConjecture

open Finset Function Erdos1135.Tao

/-- The offset of the odd-step count between two starts at a common state.
An odd step increases the offset and an even step preserves it. -/
def ShortcutOddOffset (a n : ℕ) (b : ℤ) : Prop :=
  ∃ i j : ℕ, shortcutStep^[i] a = shortcutStep^[j] n ∧
    b = (shortcutOddCount i a : ℤ) - shortcutOddCount j n

theorem shortcutOddOffset_unique {a n : ℕ} {b c : ℤ} (ha : HasUnboundedOrbit a)
    (hb : ShortcutOddOffset a n b) (hc : ShortcutOddOffset a n c) : b = c := by
  obtain ⟨i, j, he, rfl⟩ := hb
  obtain ⟨i', j', he', rfl⟩ := hc
  have h := (shortcutWitnessLags_eq ha he.symm he'.symm).2
  omega

theorem shortcutOddOffset_iff_of_iterate {a n : ℕ} {b : ℤ} (t : ℕ) :
    ShortcutOddOffset a (shortcutStep^[t] n) (b + shortcutOddCount t n) ↔
      ShortcutOddOffset a n b := by
  constructor
  · rintro ⟨i, j, hj, hb⟩
    refine ⟨i, t + j, ?_, ?_⟩
    · simpa only [Nat.add_comm t j, iterate_add_apply] using hj
    · rw [shortcutOddCount_add]
      omega
  · rintro ⟨i, j, hj, rfl⟩
    refine ⟨i + t, j, ?_, ?_⟩
    · rw [Nat.add_comm i t, iterate_add_apply, hj, ← iterate_add_apply]
      rw [Nat.add_comm t j, iterate_add_apply]
    · have hc := shortcutOddCount_add j t n
      rw [Nat.add_comm j t, shortcutOddCount_add t j n] at hc
      rw [shortcutOddCount_add i t a, hj]
      omega

theorem ShortcutOddOffset.hasUnboundedOrbit {a n : ℕ} {b : ℤ}
    (h : ShortcutOddOffset a n b) (ha : HasUnboundedOrbit a) : HasUnboundedOrbit n := by
  obtain ⟨i, j, hh, _⟩ := h
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2
  intro hn
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).1 ha
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hh).2 hn)

/-- At a fixed offset the scores differ from the base score by a fixed power
of three and an integer power of two. -/
theorem shortcutLimitScore_eq_zpow_of_oddOffset {a n : ℕ} {b : ℤ}
    (ha : 0 < a) (haU : HasUnboundedOrbit a) (hn : 0 < n)
    (hb : ShortcutOddOffset a n b) :
    ∃ c : ℤ, shortcutLimitScore n = shortcutLimitScore a * (3 : ℝ)^b * (2 : ℝ)^c := by
  have hnU := hb.hasUnboundedOrbit haU
  obtain ⟨i, j, hj, rfl⟩ := hb
  refine ⟨(j : ℤ) - i, ?_⟩
  rw [shortcutLimitScore_iterate hn hnU j, ← hj, shortcutLimitScore_iterate ha haU i]
  simp only [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  field_simp

/-- A minimum among positive units at a fixed offset cannot be even, because
halving preserves the offset and divides the score by two. -/
theorem shortcut_odd_of_minimizing_oddOffset {a n : ℕ} {b : ℤ}
    (ha : HasUnboundedOrbit a) (hn : 0 < n) (hunit : ¬ 3 ∣ n)
    (hphase : ShortcutOddOffset a n b)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → ShortcutOddOffset a v b →
      shortcutLimitScore n ≤ shortcutLimitScore v) : Odd n := by
  apply Nat.not_even_iff_odd.mp
  intro he
  let v := shortcutStep n
  have hv : 0 < v := by
    change 0 < shortcutStep n
    rw [shortcutStep, ite_eq_left he]
    rw [Nat.even_iff] at he
    omega
  have hvunit : ¬ 3 ∣ v := by
    change ¬ 3 ∣ shortcutStep n
    rw [shortcutStep, ite_eq_left he, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.dvd_iff_mod_eq_zero] at hunit
    rw [Nat.even_iff] at he
    omega
  have hvphase : ShortcutOddOffset a v b := by
    simpa [v, shortcutOddCount, he] using (shortcutOddOffset_iff_of_iterate (t := 1)).2 hphase
  have hstep : shortcutLimitScore n = 2 * shortcutLimitScore v := by
    simpa [v, shortcutOddCount, he] using
      shortcutLimitScore_iterate hn (hphase.hasUnboundedOrbit ha) 1
  have hvpos : 0 < shortcutLimitScore v :=
    lt_of_lt_of_le (by exact_mod_cast hv)
      (shortcutLimitScore_ge_start hv (hvphase.hasUnboundedOrbit ha))
  linarith only [hmin v hv hvunit hvphase, hstep, hvpos]

/-- Every offset containing a positive unit attains its least unit score. -/
theorem exists_odd_unit_minimizing_shortcutLimitScore_at_oddOffset
    {a n : ℕ} {b : ℤ} (ha : HasUnboundedOrbit a) (hn : 0 < n) (hunit : ¬ 3 ∣ n)
    (hphase : ShortcutOddOffset a n b) :
    ∃ y : ℕ, Odd y ∧ ¬ 3 ∣ y ∧ ShortcutOddOffset a y b ∧
      ∀ v, 0 < v → ¬ 3 ∣ v → ShortcutOddOffset a v b →
        shortcutLimitScore y ≤ shortcutLimitScore v := by
  obtain ⟨B, hB⟩ := exists_nat_gt (shortcutLimitScore n)
  classical
  let S := (range (B + 1)).filter (fun v => 0 < v ∧ ¬3 ∣ v ∧ ShortcutOddOffset a v b)
  have hnB : n ≤ B := by
    exact_mod_cast (shortcutLimitScore_ge_start hn (hphase.hasUnboundedOrbit ha)).trans hB.le
  have hnS : n ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hn, hunit, hphase⟩
  obtain ⟨y, hyS, hmin⟩ := Finset.exists_min_image S shortcutLimitScore ⟨n, hnS⟩
  obtain ⟨_, hy, hyunit, hyphase⟩ := mem_filter.mp hyS
  have hglobal (v : ℕ) (hv : 0 < v) (hvunit : ¬ 3 ∣ v) (hvphase : ShortcutOddOffset a v b) :
      shortcutLimitScore y ≤ shortcutLimitScore v := by
    by_cases hvB : v ≤ B
    · exact hmin v (mem_filter.mpr ⟨mem_range.mpr (by omega), hv, hvunit, hvphase⟩)
    · have hvR : (B : ℝ) ≤ v := by exact_mod_cast (lt_of_not_ge hvB).le
      exact (hmin n hnS).trans
        (hB.le.trans (hvR.trans (shortcutLimitScore_ge_start hv (hvphase.hasUnboundedOrbit ha))))
  exact ⟨y, shortcut_odd_of_minimizing_oddOffset ha hy hyunit hyphase hglobal,
    hyunit, hyphase, hglobal⟩

/-- A least-score unit at one offset cannot have a counted merger with an
even unit, regardless of the other offsets in its component. -/
theorem shortcut_no_even_unit_counted_merger_of_minimizing_oddOffset
    {a n u t : ℕ} {b : ℤ} (ha : HasUnboundedOrbit a) (hn : 0 < n) (hphase : ShortcutOddOffset a n b)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → ShortcutOddOffset a v b →
      shortcutLimitScore n ≤ shortcutLimitScore v)
    (hu : 0 < u) (huunit : ¬ 3 ∣ u) (hueven : Even u)
    (hmerge : shortcutStep^[t] u = shortcutStep^[t] n)
    (hcount : shortcutOddCount t u = shortcutOddCount t n) : False := by
  have hup : ShortcutOddOffset a u b := by
    apply (shortcutOddOffset_iff_of_iterate t).1
    rw [hmerge, hcount]
    exact (shortcutOddOffset_iff_of_iterate t).2 hphase
  have heq : shortcutLimitScore u = shortcutLimitScore n := by
    rw [shortcutLimitScore_iterate hu (hup.hasUnboundedOrbit ha) t,
      shortcutLimitScore_iterate hn (hphase.hasUnboundedOrbit ha) t, hmerge, hcount]
  have humin : ∀ v, 0 < v → ¬ 3 ∣ v → ShortcutOddOffset a v b →
      shortcutLimitScore u ≤ shortcutLimitScore v := by
    simpa only [heq] using hmin
  exact (Nat.not_even_iff_odd.mpr (shortcut_odd_of_minimizing_oddOffset ha hu huunit hup humin)) hueven

/-- Positive odd units occur at every integer offset from an odd unit anchor.
The reverse step uses an actual odd unit parent from the residue table. -/
theorem exists_odd_unit_at_shortcutOddOffset {a : ℕ} (ha : Odd a) (haunit : ¬ 3 ∣ a)
    (b : ℤ) : ∃ n, Odd n ∧ ¬ 3 ∣ n ∧ ShortcutOddOffset a n b := by
  let P := fun b : ℤ => ∃ n, Odd n ∧ ¬ 3 ∣ n ∧ ShortcutOddOffset a n b
  have hzero : P 0 := ⟨a, ha, haunit, 0, 0, rfl, by simp⟩
  have hsucc {k : ℤ} (hk : P k) : P (k + 1) := by
    obtain ⟨n, hn, hnu, hnb⟩ := hk
    obtain ⟨he, hc⟩ := shortcut_syracuse_return hn
    have hstep := (shortcutOddOffset_iff_of_iterate (syracuseExponent n)).2 hnb
    rw [he, hc] at hstep
    exact ⟨syracuse n, syracuse_odd n, syracuse_phase_unit n, hstep⟩
  have hpred {k : ℤ} (hk : P k) : P (k - 1) := by
    obtain ⟨n, hn, hnu, hnb⟩ := hk
    obtain ⟨u, hu, huu, he, _⟩ := exists_syracuse_odd_unit_parent_least_exponent hn hnu
    obtain ⟨he', hc⟩ := shortcut_syracuse_return hu
    refine ⟨u, hu, huu, (shortcutOddOffset_iff_of_iterate (syracuseExponent u)).1 ?_⟩
    rw [he', he, hc, Int.natCast_one, sub_add_cancel]
    exact hnb
  have hpos (k : ℕ) : P (k : ℤ) := by
    induction k with
    | zero => exact hzero
    | succ k ih => simpa only [Nat.cast_succ] using hsucc ih
  have hneg (k : ℕ) : P (-(k : ℤ)) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, neg_zero] using hzero
    | succ k ih =>
      have he : -(↑(k + 1) : ℤ) = -(k : ℤ) - 1 := by push_cast; omega
      rw [he]
      exact hpred ih
  by_cases hb : 0 ≤ b
  · simpa only [Int.toNat_of_nonneg hb] using hpos b.toNat
  · have hb' : 0 ≤ -b := by omega
    simpa only [Int.toNat_of_nonneg hb', neg_neg] using hneg (-b).toNat

/-- For any choice of a positive representative at each offset, only
finitely many offsets can have scores below a fixed bound. -/
theorem finite_shortcutOddOffsets_below_score {a : ℕ} (ha : HasUnboundedOrbit a)
    (n : ℤ → ℕ) (hn : ∀ b, 0 < n b ∧ ShortcutOddOffset a (n b) b) (C : ℝ) :
    {b : ℤ | shortcutLimitScore (n b) ≤ C}.Finite := by
  obtain ⟨B, hB⟩ := exists_nat_gt C
  have hfin : (n '' {b : ℤ | shortcutLimitScore (n b) ≤ C}).Finite := by
    apply (range (B + 1)).finite_toSet.subset
    rintro _ ⟨b, hb, rfl⟩
    have hle : n b ≤ B := by
      have hscore := shortcutLimitScore_ge_start (hn b).1 ((hn b).2.hasUnboundedOrbit ha)
      exact_mod_cast hscore.trans (hb.trans hB.le)
    exact mem_range.mpr (by omega)
  apply hfin.of_finite_image
  intro b _ c _ he
  exact shortcutOddOffset_unique ha (hn b).2 (he ▸ (hn c).2)

/-- Consecutive phase minima differ by exactly `3/2^d`. The genuine forward
step bounds `d` below and the smallest unit parent bounds it above. -/
theorem shortcut_minimumScore_adjacent_oddOffsets
    {a x y : ℕ} {b : ℤ} (ha : 0 < a) (haU : HasUnboundedOrbit a)
    (hx : Odd x) (hy : Odd y) (hyunit : ¬ 3 ∣ y)
    (hxp : ShortcutOddOffset a x b) (hyp : ShortcutOddOffset a y (b + 1))
    (hxmin : ∀ u, 0 < u → ¬ 3 ∣ u → ShortcutOddOffset a u b →
      shortcutLimitScore x ≤ shortcutLimitScore u)
    (hymin : ∀ u, 0 < u → ¬ 3 ∣ u → ShortcutOddOffset a u (b + 1) →
      shortcutLimitScore y ≤ shortcutLimitScore u) :
    ∃ d : ℕ, syracuseExponent x ≤ d ∧ d ≤ leastOddUnitParentExponent y ∧
      shortcutLimitScore y = (3 / (2 : ℝ)^d) * shortcutLimitScore x := by
  obtain ⟨cx, hcx⟩ := shortcutLimitScore_eq_zpow_of_oddOffset ha haU hx.pos hxp
  obtain ⟨cy, hcy⟩ := shortcutLimitScore_eq_zpow_of_oddOffset ha haU hy.pos hyp
  let c := cy - cx
  have hratio : shortcutLimitScore y = (3 * (2 : ℝ)^c) * shortcutLimitScore x := by
    rw [hcx, hcy]
    simp only [c, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    field_simp
  let e := syracuseExponent x
  let r := leastOddUnitParentExponent y
  have hex : ShortcutOddOffset a (syracuse x) (b + 1) := by
    have h := (shortcutOddOffset_iff_of_iterate e).2 hxp
    obtain ⟨hs, hc⟩ := shortcut_syracuse_return hx
    simpa only [e, hs, hc, Int.natCast_one] using h
  have hupperScore := hymin (syracuse x) (syracuse_odd x).pos (syracuse_phase_unit x) hex
  rw [shortcutLimitScore_syracuse_eq hx (hxp.hasUnboundedOrbit haU)] at hupperScore
  change shortcutLimitScore y ≤ (3 / (2 : ℝ)^e) * shortcutLimitScore x at hupperScore
  obtain ⟨u, huo, huunit, huend, hue⟩ := exists_syracuse_odd_unit_parent_least_exponent hy hyunit
  have hup : ShortcutOddOffset a u b := by
    apply (shortcutOddOffset_iff_of_iterate (syracuseExponent u)).1
    obtain ⟨hs, hc⟩ := shortcut_syracuse_return huo
    simpa only [hs, huend, hc, Int.natCast_one] using hyp
  have hlowerX := hxmin u huo.pos huunit hup
  have hstep := shortcutLimitScore_syracuse_eq huo (hup.hasUnboundedOrbit haU)
  rw [huend, hue] at hstep
  have hlowerScore : (3 / (2 : ℝ)^r) * shortcutLimitScore x ≤ shortcutLimitScore y := by
    rw [hstep]
    exact mul_le_mul_of_nonneg_left hlowerX (by positivity)
  have hxpos : 0 < shortcutLimitScore x :=
    (show (0 : ℝ) < x by exact_mod_cast hx.pos).trans_le
      (shortcutLimitScore_ge_start hx.pos (hxp.hasUnboundedOrbit haU))
  rw [hratio] at hupperScore hlowerScore
  have huR := le_of_mul_le_mul_right hupperScore hxpos
  have hlR := le_of_mul_le_mul_right hlowerScore hxpos
  have hcupper : c ≤ -(e : ℤ) := by
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3)
    simpa only [zpow_neg, zpow_natCast, ← div_eq_mul_inv] using huR
  have hclower : -(r : ℤ) ≤ c := by
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3)
    simpa only [zpow_neg, zpow_natCast, ← div_eq_mul_inv] using hlR
  let d := (-c).toNat
  have hd : (d : ℤ) = -c := Int.toNat_of_nonneg (by omega)
  refine ⟨d, by omega, by omega, ?_⟩
  have hd' : c = -(d : ℤ) := by omega
  rw [hratio, hd', zpow_neg, zpow_natCast, ← div_eq_mul_inv]

/-- An escaping unit supplies a two-sided sequence of actual minimizing
starts. Its successive scores have exponents in `1,...,4`, and its scores
have only finitely many offsets below any fixed bound. -/
theorem exists_shortcut_minimumScore_oddOffset_family_of_unbounded {a : ℕ}
    (ha : Odd a) (haunit : ¬ 3 ∣ a) (haU : HasUnboundedOrbit a) :
    ∃ (n : ℤ → ℕ) (d : ℤ → ℕ),
      (∀ b, Odd (n b) ∧ ¬ 3 ∣ n b ∧ ShortcutOddOffset a (n b) b ∧
        ∀ u, 0 < u → ¬ 3 ∣ u → ShortcutOddOffset a u b →
          shortcutLimitScore (n b) ≤ shortcutLimitScore u) ∧
      (∀ b, syracuseExponent (n b) ≤ d b ∧ d b ≤ leastOddUnitParentExponent (n (b + 1)) ∧
        1 ≤ d b ∧ d b ≤ 4 ∧
        shortcutLimitScore (n (b + 1)) = (3 / (2 : ℝ)^(d b)) * shortcutLimitScore (n b)) ∧
      ∀ C : ℝ, {b : ℤ | shortcutLimitScore (n b) ≤ C}.Finite := by
  have hmins (b : ℤ) :
      ∃ y, Odd y ∧ ¬ 3 ∣ y ∧ ShortcutOddOffset a y b ∧
        ∀ u, 0 < u → ¬ 3 ∣ u → ShortcutOddOffset a u b →
          shortcutLimitScore y ≤ shortcutLimitScore u := by
    obtain ⟨n, hn, hnu, hnp⟩ := exists_odd_unit_at_shortcutOddOffset ha haunit b
    exact exists_odd_unit_minimizing_shortcutLimitScore_at_oddOffset haU hn.pos hnu hnp
  choose n hodd hunit hphase hmin using hmins
  have hsteps (b : ℤ) :
      ∃ d : ℕ, syracuseExponent (n b) ≤ d ∧ d ≤ leastOddUnitParentExponent (n (b + 1)) ∧
        shortcutLimitScore (n (b + 1)) = (3 / (2 : ℝ)^d) * shortcutLimitScore (n b) :=
    shortcut_minimumScore_adjacent_oddOffsets ha.pos haU (hodd b) (hodd (b + 1))
      (hunit (b + 1)) (hphase b) (hphase (b + 1)) (hmin b) (hmin (b + 1))
  choose d hlow hhigh hr using hsteps
  refine ⟨n, d, fun b => ⟨hodd b, hunit b, hphase b, hmin b⟩, ?_, ?_⟩
  · intro b
    exact ⟨hlow b, hhigh b,
      (syracuseExponent_pos_of_odd (hodd b)).trans_le (hlow b),
      (hhigh b).trans (leastOddUnitParentExponent_bounds (hunit (b + 1))).2, hr b⟩
  · exact finite_shortcutOddOffsets_below_score haU n (fun b => ⟨(hodd b).pos, hphase b⟩)

#print axioms shortcutOddOffset_unique
#print axioms shortcutOddOffset_iff_of_iterate
#print axioms ShortcutOddOffset.hasUnboundedOrbit
#print axioms shortcutLimitScore_eq_zpow_of_oddOffset
#print axioms shortcut_odd_of_minimizing_oddOffset
#print axioms exists_odd_unit_minimizing_shortcutLimitScore_at_oddOffset
#print axioms shortcut_no_even_unit_counted_merger_of_minimizing_oddOffset
#print axioms exists_odd_unit_at_shortcutOddOffset
#print axioms finite_shortcutOddOffsets_below_score
#print axioms shortcut_minimumScore_adjacent_oddOffsets
#print axioms exists_shortcut_minimumScore_oddOffset_family_of_unbounded

end CollatzConjecture
