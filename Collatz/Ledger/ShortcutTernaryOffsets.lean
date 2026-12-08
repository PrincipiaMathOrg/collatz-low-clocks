import Collatz.Ledger.ShortcutFirstHitProfile
import Erdos1135.Tao.Fourier.Section7SourceLaw
import Erdos1135.Tao.Section5.AffineSourceLaw

/-!
# Ternary offset words of actual first-hit paths

An odd start has no initial halving block. Each odd shortcut input starts
one positive gap, whose size is the odd step together with the immediately
following halvings. On a fixed clock and odd-count cell, an exact numerator
determines the starting integer. Its normalized ternary residue is the
common endpoint residue of the cell.
-/

namespace CollatzConjecture

open Function Erdos1135.Tao

private theorem exists_shortcut_offset_with_even_prefix (j x : ℕ) :
    ∃ (e m : ℕ) (as : List ℕ+), x = 2 ^ e * m ∧ e + taoTupleWeight as = j ∧
      as.length = shortcutOddCount j x ∧
      2 ^ taoTupleWeight as * shortcutStep^[j] x = 3 ^ as.length * m + taoOffsetNum as := by
  induction j generalizing x with
  | zero =>
    exact ⟨0, x, [], by simp, by simp [taoTupleWeight], rfl, by simp [taoTupleWeight, taoOffsetNum]⟩
  | succ j ih =>
    obtain ⟨e, m, as, hstart, hweight, hcount, hcleared⟩ := ih (shortcutStep x)
    by_cases hx : Even x
    · have hstep : 2 * shortcutStep x = x := by
        have hmod := Nat.even_iff.mp hx
        simp only [shortcutStep, ite_eq_left hx]
        omega
      have hstart' : x = 2 ^ (e + 1) * m := by
        rw [← hstep, hstart, pow_succ]
        ring
      refine ⟨e + 1, m, as, hstart', by omega, ?_, ?_⟩
      · simpa only [shortcutOddCount, ite_eq_left hx, add_zero] using hcount
      · simpa only [iterate_succ_apply] using hcleared
    · have hstep : 2 * shortcutStep x = 3 * x + 1 := by
        have hmod : x % 2 ≠ 0 := fun h => hx (Nat.even_iff.mpr h)
        simp only [shortcutStep, ite_eq_right hx]
        omega
      have hgap : 2 ^ (e + 1) * m = 3 * x + 1 := by
        rw [← hstep, hstart, pow_succ]
        ring
      let a : ℕ+ := ⟨e + 1, by omega⟩
      have ha : (a : ℕ) = e + 1 := rfl
      have hweight' : taoTupleWeight (a :: as) = e + 1 + taoTupleWeight as := rfl
      refine ⟨0, x, a :: as, by simp, by rw [hweight']; omega, ?_, ?_⟩
      · simp only [List.length_cons, hcount, shortcutOddCount, ite_eq_right hx]
      · rw [hweight', pow_add, iterate_succ_apply, List.length_cons, taoOffsetNum, ha]
        calc
          2 ^ (e + 1) * 2 ^ taoTupleWeight as * shortcutStep^[j] (shortcutStep x) =
              2 ^ (e + 1) * (3 ^ as.length * m + taoOffsetNum as) := by
            rw [← hcleared]
            ring
          _ = 3 ^ as.length * (2 ^ (e + 1) * m) + 2 ^ (e + 1) * taoOffsetNum as := by ring
          _ = _ := by rw [hgap, pow_succ]; ring

/-- The actual shortcut clock and odd count are the weight and length of an
offset word satisfying the exact affine identity. -/
theorem exists_shortcut_ternary_offset_word {x j : ℕ} (hx : Odd x) :
    ∃ as : List ℕ+, as.length = shortcutOddCount j x ∧ taoTupleWeight as = j ∧
      2 ^ j * shortcutStep^[j] x = 3 ^ shortcutOddCount j x * x + taoOffsetNum as := by
  obtain ⟨e, m, as, hstart, hweight, hcount, hcleared⟩ :=
    exists_shortcut_offset_with_even_prefix j x
  have he : e = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
    apply Nat.not_even_iff_odd.mpr hx
    refine ⟨2 ^ r * m, ?_⟩
    rw [hstart, hr, pow_succ]
    ring
  have hm : m = x := by simpa only [he, pow_zero, one_mul] using hstart.symm
  have hweight' : taoTupleWeight as = j := by omega
  exact ⟨as, hcount, hweight', by simpa only [hweight', hcount, hm] using hcleared⟩

/-- Distinct members of a finite first-hit cell have distinct exact
numerators. The corresponding normalized ternary residues all equal the
terminal residue. The affine identity also gives the physical numerator
range for a bounded positive start. -/
theorem exists_injective_ternary_offsets_of_shortcut_firstHit {R z j k : ℕ} (S : Finset ℕ)
    (hS : ∀ x ∈ S, Odd x ∧ x ≤ R ∧ ShortcutFirstHitAt z x j ∧ shortcutOddCount j x = k) :
    ∃ word : S → List ℕ+, Injective (fun x => taoOffsetNum (word x)) ∧
      ∀ x : S, (word x).length = k ∧ taoTupleWeight (word x) = j ∧
        2 ^ j * z = 3 ^ k * (x : ℕ) + taoOffsetNum (word x) ∧
        (z : ZMod (3 ^ k)) = taoAffineOffsetZMod k (word x) ∧
        taoOffsetNum (word x) < 2 ^ j * z ∧ 2 ^ j * z ≤ 3 ^ k * R + taoOffsetNum (word x) := by
  classical
  have hword (x : S) : ∃ as : List ℕ+, as.length = k ∧ taoTupleWeight as = j ∧
      2 ^ j * z = 3 ^ k * (x : ℕ) + taoOffsetNum as := by
    obtain ⟨hx, _, hhit, hcount⟩ := hS x x.property
    obtain ⟨as, hl, hw, hformula⟩ := exists_shortcut_ternary_offset_word (j := j) hx
    exact ⟨as, hl.trans hcount, hw, by simpa only [hcount, hhit.1] using hformula⟩
  let word (x : S) := (hword x).choose
  have hs (x : S) : (word x).length = k ∧ taoTupleWeight (word x) = j ∧
      2 ^ j * z = 3 ^ k * (x : ℕ) + taoOffsetNum (word x) := (hword x).choose_spec
  refine ⟨word, ?_, ?_⟩
  · intro x y heq
    apply Subtype.ext
    change taoOffsetNum (word x) = taoOffsetNum (word y) at heq
    have hx := (hs x).2.2
    have hy := (hs y).2.2
    have hmul : 3 ^ k * (x : ℕ) = 3 ^ k * (y : ℕ) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  · intro x
    obtain ⟨hlen, hw, hformula⟩ := hs x
    obtain ⟨hx, hxR, _, _⟩ := hS x x.property
    have haff : taoAffList (word x) (x.val : ℚ) = (z : ℚ) :=
      (taoAffList_eq_nat_iff_cleared (word x) x.val z).2 (by
        simpa only [hlen, hw] using hformula.symm)
    have hmod := taoAffineOffsetZMod_eq_of_taoAffList_eq (N := ⟨x.val, hx⟩) hlen haff
    have hpos : 0 < 3 ^ k * (x : ℕ) := Nat.mul_pos (by positivity) hx.pos
    have hupper := Nat.add_le_add_right (Nat.mul_le_mul_left (3 ^ k) hxR) (taoOffsetNum (word x))
    exact ⟨hlen, hw, hformula, hmod, by omega, hformula.le.trans hupper⟩

/-- Every start in a fixed first-hit clock and odd-count cell contributes
one distinct word, of mass `2⁻ʲ`, to the corresponding Syracuse atom. -/
theorem shortcut_firstHit_card_mul_geom_le_syrac_atom {R z j k : ℕ} (S : Finset ℕ)
    (hS : ∀ x ∈ S, Odd x ∧ x ≤ R ∧ ShortcutFirstHitAt z x j ∧ shortcutOddCount j x = k) :
    (S.card : ℝ) * (1 / 2 : ℝ) ^ j ≤ (syracPMF k (z : ZMod (3 ^ k))).toReal := by
  classical
  obtain ⟨word, hinj, hword⟩ := exists_injective_ternary_offsets_of_shortcut_firstHit S hS
  have hrevInj : Injective (fun x : S => (word x).reverse) := by
    intro x y heq
    apply hinj
    have hsame : word x = word y := by
      simpa only [List.reverse_reverse] using congrArg List.reverse heq
    exact congrArg taoOffsetNum hsame
  let W : Finset (List ℕ+) := S.attach.map ⟨fun x => (word x).reverse, hrevInj⟩
  let f (as : List ℕ+) : ℝ :=
    if (z : ZMod (3 ^ k)) = taoSection7OffsetZMod k as then (geom2PNatListPMF k as).toReal else 0
  have hnonneg (as : List ℕ+) : 0 ≤ f as := by
    dsimp only [f]
    split <;> positivity
  have hsum : Summable f := by
    refine Summable.of_nonneg_of_le hnonneg ?_ (pmf_summable_toReal (geom2PNatListPMF k))
    intro as
    dsimp only [f]
    split
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hvalue (as : List ℕ+) (has : as ∈ W) : f as = (1 / 2 : ℝ) ^ j := by
    obtain ⟨x, _, heq⟩ := Finset.mem_map.mp has
    change (word x).reverse = as at heq
    subst as
    obtain ⟨hlen, hw, _, hmod, _, _⟩ := hword x
    have hrevlen : (word x).reverse.length = k := by simpa only [List.length_reverse] using hlen
    have hres : (z : ZMod (3 ^ k)) = taoSection7OffsetZMod k (word x).reverse := by
      rw [← taoAffineOffsetZMod_reverse_eq_taoSection7OffsetZMod hrevlen, List.reverse_reverse]
      exact hmod
    dsimp only [f]
    rw [ite_eq_left hres]
    simpa only [hrevlen, taoTupleWeight_reverse, hw] using
      geom2PNatListPMF_apply_length_toReal_eq_weight (word x).reverse
  calc
    (S.card : ℝ) * (1 / 2 : ℝ) ^ j = ∑ as ∈ W, f as := by
      rw [Finset.sum_congr rfl hvalue, Finset.sum_const, nsmul_eq_mul]
      simp [W]
    _ ≤ ∑' as, f as := hsum.sum_le_tsum _ (fun as _ => hnonneg as)
    _ = (syracPMF k (z : ZMod (3 ^ k))).toReal := by
      rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod]
      exact (pmf_map_apply_toReal_tsum (geom2PNatListPMF k) (taoSection7OffsetZMod k) _).symm

/-- An explicit upper bound on the Syracuse atom gives the raw cardinality
bound for actual starts in the fixed cell. -/
theorem shortcut_firstHit_card_le_of_syrac_atom {R z j k : ℕ} (S : Finset ℕ)
    (hS : ∀ x ∈ S, Odd x ∧ x ≤ R ∧ ShortcutFirstHitAt z x j ∧ shortcutOddCount j x = k)
    (hkj : k ≤ j) {C : ℝ}
    (hatom : (syracPMF k (z : ZMod (3 ^ k))).toReal ≤ C * (1 / 2 : ℝ) ^ k) :
    (S.card : ℝ) ≤ C * (2 : ℝ) ^ (j - k) := by
  have hpow : (2 : ℝ) ^ (j - k) * (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) ^ k := by
    calc
      _ = (2 : ℝ) ^ (j - k) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (j - k)) := by
        rw [← pow_add, Nat.add_sub_of_le hkj]
      _ = (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (j - k) * (1 / 2 : ℝ) ^ (j - k)) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  apply le_of_mul_le_mul_right _ (show 0 < (1 / 2 : ℝ) ^ j by positivity)
  rw [mul_assoc, hpow]
  exact (shortcut_firstHit_card_mul_geom_le_syrac_atom S hS).trans hatom

end CollatzConjecture
