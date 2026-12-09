import Collatz.Ledger.RawExitAncestorCount
import Collatz.Ledger.ShortcutCriticalFork
import Collatz.Ledger.ShortcutBlockTransport
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.ShortcutOrbitCompression

/-! # Initial contraction for all-clock raw exit ancestry

A uniformly small exceptional set accounts for early hits and for starts whose
initial shortcut block fails to contract. The remaining ancestor count is a
weighted count of actual smaller endpoints with unrestricted future clocks.
-/

namespace CollatzConjecture

open Finset Function Filter
open scoped Classical Topology

/-- The remaining source fraction, expressed through a contracted intermediate
label and an unrestricted later hit. -/
noncomputable def rawOddWindowTailFraction (m z : ℕ) : ℝ := by
  classical
  exact (((range (2^(10*m))).filter (fun n => Odd n ∧
    shortcutStep^[5*m] n < 2 * 864^m ∧ reachesTarget z (shortcutStep^[5*m] n))).card : ℝ) /
      2^(10*m)

private theorem shortcut_hit_fibre_card_le (X z j : ℕ) :
    ((range X).filter fun n => shortcutStep^[j] n = z).card ≤ 2^j := by
  rw [← card_range (2^j)]
  apply card_le_card_of_injOn (fun n => n % 2^j)
  · intro n _
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro u hu v hv hre
    change u % 2^j = v % 2^j at hre
    have huHit := (mem_filter.mp hu).2
    have hvHit := (mem_filter.mp hv).2
    have huLift := shortcutIterate_add_pow j (u % 2^j) (u / 2^j)
    have hvLift := shortcutIterate_add_pow j (v % 2^j) (v / 2^j)
    rw [Nat.mod_add_div, huHit] at huLift
    rw [Nat.mod_add_div, hvHit, ← hre] at hvLift
    have hm : shortcutSlope j (u % 2^j) * (u / 2^j) =
        shortcutSlope j (u % 2^j) * (v / 2^j) := by omega
    have hd := Nat.eq_of_mul_eq_mul_left (shortcutSlope_pos j _) hm
    calc
      u = u % 2^j + 2^j * (u / 2^j) := (Nat.mod_add_div _ _).symm
      _ = v % 2^j + 2^j * (v / 2^j) := by rw [hre, hd]
      _ = v := Nat.mod_add_div _ _

/-- The total number of starts reaching a fixed target by a given clock has a
bound independent of the physical source and target heights. -/
theorem shortcut_hit_by_clock_card_le (X z h : ℕ) :
    ((range X).filter fun n => ∃ j ≤ h, shortcutStep^[j] n = z).card ≤ 2^(h+1) := by
  classical
  induction h with
  | zero =>
    have hh := shortcut_hit_fibre_card_le X z 0
    simp only [Nat.le_zero, exists_eq_left]
    exact hh.trans (by decide)
  | succ h ih =>
    let E := (range X).filter fun n => ∃ j ≤ h, shortcutStep^[j] n = z
    let F := (range X).filter fun n => shortcutStep^[h+1] n = z
    have hsub : ((range X).filter fun n => ∃ j ≤ h+1, shortcutStep^[j] n = z) ⊆ E ∪ F := by
      intro n hn
      obtain ⟨hn, j, hj, hz⟩ := mem_filter.mp hn
      by_cases hj' : j ≤ h
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, j, hj', hz⟩)
      · have he : j = h+1 := by omega
        exact mem_union_right _ (mem_filter.mpr ⟨hn, he ▸ hz⟩)
    calc
      _ ≤ (E ∪ F).card := card_le_card hsub
      _ ≤ E.card + F.card := card_union_le _ _
      _ ≤ 2^(h+1) + 2^(h+1) := add_le_add ih (shortcut_hit_fibre_card_le X z (h+1))
      _ = 2^(h+1+1) := by rw [pow_succ]; omega

/-- The low odd-count part of a dyadic source block contracts at an explicit
scale, obtained without an asymptotic passage law. -/
theorem shortcut_firstWindow_endpoint_lt {m n : ℕ} (hn : n < 2^(10*m))
    (hc : shortcutOddCount (5*m) n ≤ 3*m) :
    shortcutStep^[5*m] n < 2 * 864^m := by
  have hs : (shortcutSlope (5*m) n : ℝ) ≤ (3 : ℝ)^(3*m) := by
    rw [shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hc
  have hnR : (n : ℝ) ≤ (2 : ℝ)^(10*m) := by exact_mod_cast hn.le
  have hb :=
    calc
      (shortcutStep^[5*m] n : ℝ) + 1
          ≤ (shortcutSlope (5*m) n : ℝ) / 2^(5*m) * n + (3/2 : ℝ)^(5*m) :=
        shortcutIterate_add_one_le_affine _ _
      _ ≤ (3 : ℝ)^(3*m) / 2^(5*m) * 2^(10*m) + (3/2 : ℝ)^(5*m) := by gcongr
      _ = (864 : ℝ)^m + (243/32 : ℝ)^m := by
        rw [pow_mul (3 : ℝ) 3 m, pow_mul (2 : ℝ) 5 m, pow_mul (2 : ℝ) 10 m,
          ← div_pow, ← mul_pow, pow_mul (3/2 : ℝ) 5 m]
        norm_num
      _ ≤ 2 * (864 : ℝ)^m := by
        have hp : (243/32 : ℝ)^m ≤ (864 : ℝ)^m :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        linarith
  have hh : shortcutStep^[5*m] n + 1 ≤ 2 * 864^m := by exact_mod_cast hb
  omega

private theorem odd_raw_card_eq_range {X z : ℕ} (he : Even X) :
    ((range X).filter (fun i => Odd (i+1) ∧ reachesTarget z (i+1))).card =
      ((range X).filter (fun n => Odd n ∧ reachesTarget z n)).card := by
  classical
  refine card_bij (fun i _ => i+1) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hodd, hz⟩ := mem_filter.mp hi
    have hlt := mem_range.mp hi
    have hn : i+1 ≠ X := by
      intro heq
      rw [heq] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) he
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hodd, hz⟩
  · intro i _ j _ h
    omega
  · intro n hn
    obtain ⟨hn, ho, hz⟩ := mem_filter.mp hn
    refine ⟨n-1, mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hn; omega), ?_⟩, ?_⟩
    · rw [Nat.sub_add_cancel ho.pos]
      exact ⟨ho,hz⟩
    · exact Nat.sub_add_cancel ho.pos

/-- All-clock ancestry at a dyadic source cutoff splits into early hits, rare
initial parity words, and the actual low endpoint population that later hits
the target. The errors are uniform in the target and require no paper input. -/
theorem rawOddExitAncestorFraction_le_firstWindow {m z : ℕ} (hm : 0 < m) (hz : Odd z) :
    oddPredecessorFraction z (2^(10*m)) ≤
      (2 : ℝ)^(5*m+1) / 2^(10*m) + (3125/3456 : ℝ)^m +
      rawOddWindowTailFraction m z := by
  classical
  let X := (2 : ℕ)^(10*m)
  let h := 5*m
  let A := (range X).filter (fun n => Odd n ∧ reachesTarget z n)
  let E := (range X).filter (fun n => ∃ j ≤ h, shortcutStep^[j] n = z)
  let B := (range X).filter (fun n => 3*m < shortcutOddCount h n)
  let L := (range X).filter (fun n => Odd n ∧
    shortcutStep^[h] n < 2*864^m ∧ reachesTarget z (shortcutStep^[h] n))
  have hcover : A ⊆ E ∪ B ∪ L := by
    intro n hn
    obtain ⟨hn, hOdd, hhit⟩ := mem_filter.mp hn
    obtain ⟨j, hj⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hz).2 hhit
    by_cases hclock : j ≤ h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,j,hclock,hj⟩))
    by_cases hcount : 3*m < shortcutOddCount h n
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,hcount⟩))
    have hl := shortcut_firstWindow_endpoint_lt (mem_range.mp hn) (le_of_not_gt hcount)
    have htail : shortcutStep^[j-h] (shortcutStep^[h] n) = z := by
      rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega : h ≤ j)]
    exact mem_union_right _ (mem_filter.mpr
      ⟨hn,hOdd,hl,(shortcutReachesTarget_iff_reachesTarget_of_odd hz).1 ⟨_,htail⟩⟩)
  have hcard : A.card ≤ E.card + B.card + L.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le E B) L.card))
  have hcardR : (A.card : ℝ) ≤ E.card + B.card + L.card := by exact_mod_cast hcard
  have hE : (E.card : ℝ) ≤ (2 : ℝ)^(h+1) := by
    exact_mod_cast shortcut_hit_by_clock_card_le X z h
  have hB : (B.card : ℝ) ≤ (X : ℝ) * (3125 / 3456 : ℝ)^m := by
    simpa only [B,X,h,Nat.cast_pow,Nat.cast_ofNat] using shortcutOddCount_high_card_le m
  have hX : 0 < (X : ℝ) := by positivity
  have he : Even X := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 10*m ≠ 0)
    change Even (2^(10*m))
    rw [hk,pow_succ']
    exact even_two_mul _
  have hraw : oddPredecessorFraction z X = (A.card : ℝ) / X := by
    unfold oddPredecessorFraction positiveStartsFraction
    apply congrArg (fun k : ℕ => (k : ℝ) / (X : ℝ))
    calc
      _ = ((range X).filter fun j => Odd (j+1) ∧ reachesTarget z (j+1)).card := by
        apply congrArg Finset.card
        ext j
        simp only [mem_filter]
      _ = A.card := odd_raw_card_eq_range (z := z) he
  rw [hraw]
  calc
    _ ≤ ((2 : ℝ)^(h+1) + X * (3125 / 3456 : ℝ)^m + L.card) / X :=
      div_le_div_of_nonneg_right (hcardR.trans (add_le_add (add_le_add hE hB) le_rfl)) hX.le
    _ = (2 : ℝ)^(h+1) / X + (3125/3456 : ℝ)^m + L.card / X := by
      field_simp
    _ = _ := by simp only [X,h,L,Nat.cast_pow,Nat.cast_ofNat,rawOddWindowTailFraction]

/-- An upper bound on the actual contracted endpoint contribution would
settle divergence. The two initial errors already tend to zero. -/
theorem noDivergentOrbit_of_small_rawOddWindowTailFraction (H : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ m₀ : ℕ, ∃ m ≥ m₀, ∀ z,
      ExitCandidate (2^(10*m)) (H (2^(10*m))) z →
        rawOddWindowTailFraction m z < ε) :
    NoDivergentOrbit := by
  have hratio (m : ℕ) :
      (2 : ℝ)^(5*m+1) / 2^(10*m) = 2 * (1/32 : ℝ)^m := by
    rw [pow_succ, pow_mul (2 : ℝ) 5 m, pow_mul (2 : ℝ) 10 m]
    rw [mul_comm (_ ^ m) 2, mul_div_assoc, ← div_pow]
    norm_num
  have hlim : Tendsto
      (fun m : ℕ => (2 : ℝ)^(5*m+1) / 2^(10*m) + (3125/3456 : ℝ)^m)
      atTop (nhds 0) := by
    simp_rw [hratio]
    have hA := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/32)
      (by norm_num : (1/32 : ℝ) < 1)
    have hB := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3125/3456)
      (by norm_num : (3125/3456 : ℝ) < 1)
    simpa only [mul_zero, add_zero] using (hA.const_mul (2 : ℝ)).add hB
  apply noDivergentOrbit_of_small_rawOddExitAncestorCounts H
  intro ε hε R
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
  obtain ⟨m,hm,hgood⟩ := hsmall (ε/2) (by positivity) (max M (R+1))
  have hRm : R < m := lt_of_lt_of_le (Nat.lt_succ_self R) ((le_max_right _ _).trans hm)
  have hR : R ≤ 2^(10*m) :=
    hRm.le.trans ((Nat.lt_two_pow_self (n := m)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨2^(10*m),hR,?_⟩
  intro z hz
  have hodd : Odd z := by
    have h := hz.2.1
    rw [Nat.odd_iff]
    omega
  have hWin := rawOddExitAncestorFraction_le_firstWindow (m := m) (by omega) hodd
  have hTail := hgood z hz
  have hErr := hM m ((le_max_left _ _).trans hm)
  linarith only [hWin,hTail,hErr]

#print axioms shortcut_hit_by_clock_card_le
#print axioms shortcut_firstWindow_endpoint_lt
#print axioms rawOddExitAncestorFraction_le_firstWindow
#print axioms noDivergentOrbit_of_small_rawOddWindowTailFraction

end CollatzConjecture
