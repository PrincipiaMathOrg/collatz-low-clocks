import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314CarryElevenMergedPortal

open Row314CriticalOriginal (old L lp)
open Row314TwoFamilyIndependentFootprints (Shield)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

abbrev upper (d : ℕ) := 9*d-1
abbrev buyer (k : ℕ) := 2321251631506+11132555231232*k
abbrev merged (k : ℕ) := 9067384594+43486543872*k
abbrev sibling (k : ℕ) := 193437635986+927712935936*k
abbrev donor (k : ℕ) := 244819508050+1174136684544*k
noncomputable abbrev grade (b : ℕ) := max (old b) (L*b)
abbrev prior (b : ℕ) := ∀ d, d%576 = 82 → grade d < grade b →
    ReachesOne d ∧ ReachesOne (upper d)

private theorem segment (h a s d b e k : ℕ)
    (hs : s = 2^h*d) (ha : shortcutStep^[h] a = b) (he : shortcutSlope h a*d = e) :
    shortcutStep^[h] (a+s*k) = b+e*k := by
  rw [hs, Nat.mul_assoc, shortcutIterate_add_pow, ha, ← Nat.mul_assoc, he]

private theorem followed {a b c i j : ℕ}
    (f : shortcutStep^[i] a = b) (g : shortcutStep^[j] b = c) :
    shortcutStep^[j+i] a = c := by
  rw [Function.iterate_add_apply, f, g]


private theorem buyerLower (k : ℕ) :
    shortcutStep^[37] (2321251631506+11132555231232*k) = 997298+4782969*k := by
  refine followed (i := 8) (j := 29) (segment 8 2321251631506 11132555231232 43486543872 734458524032 3522410053632 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 21) (segment 8 734458524032 3522410053632 13759414272 8606935829 41278242816 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 13) (segment 8 8606935829 41278242816 161243136 302587588 1451188224 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 5) (segment 8 302587588 1451188224 5668704 10637845 51018336 k rfl (by decide +kernel) (by decide +kernel)) ?_
  exact segment 5 10637845 51018336 1594323 997298 4782969 k rfl (by decide +kernel) (by decide +kernel)

private theorem mergedLower (k : ℕ) :
    shortcutStep^[29] (9067384594+43486543872*k) = 997298+4782969*k := by
  refine followed (i := 8) (j := 21) (segment 8 9067384594 43486543872 169869312 8606931473 41278242816 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 13) (segment 8 8606931473 41278242816 161243136 907762304 4353564672 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 5) (segment 8 907762304 4353564672 17006112 10637840 51018336 k rfl (by decide +kernel) (by decide +kernel)) ?_
  exact segment 5 10637840 51018336 1594323 997298 4782969 k rfl (by decide +kernel) (by decide +kernel)

private theorem mergedUpper (k : ℕ) :
    shortcutStep^[29] (81606461345+391378894848*k) = 997298+4782969*k := by
  refine followed (i := 8) (j := 21) (segment 8 81606461345 391378894848 1528823808 77462383232 371504185344 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 13) (segment 8 77462383232 371504185344 1451188224 907762304 4353564672 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 5) (segment 8 907762304 4353564672 17006112 10637840 51018336 k rfl (by decide +kernel) (by decide +kernel)) ?_
  exact segment 5 10637840 51018336 1594323 997298 4782969 k rfl (by decide +kernel) (by decide +kernel)

private theorem siblingLower (k : ℕ) :
    shortcutStep^[35] (193437635986+927712935936*k) = 997298+4782969*k := by
  refine followed (i := 8) (j := 27) (segment 8 193437635986 927712935936 3623878656 61204877012 293534171136 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 19) (segment 8 61204877012 293534171136 1146617856 2151733958 10319560704 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 11) (segment 8 2151733958 10319560704 40310784 75646897 362797056 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 3) (segment 8 75646897 362797056 1417176 7978384 38263752 k rfl (by decide +kernel) (by decide +kernel)) ?_
  exact segment 3 7978384 38263752 4782969 997298 4782969 k rfl (by decide +kernel) (by decide +kernel)

private theorem siblingUpper (k : ℕ) :
    shortcutStep^[35] (1740938723873+8349416423424*k) = 2181090635+10460353203*k := by
  refine followed (i := 8) (j := 27) (segment 8 1740938723873 8349416423424 32614907904 550843893101 2641807540224 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 19) (segment 8 550843893101 2641807540224 10319560704 522871351658 2507653251072 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 11) (segment 8 522871351658 2507653251072 9795520512 18382195957 88159684608 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 3) (segment 8 18382195957 88159684608 344373768 5816241692 27894275208 k rfl (by decide +kernel) (by decide +kernel)) ?_
  exact segment 3 5816241692 27894275208 3486784401 2181090635 10460353203 k rfl (by decide +kernel) (by decide +kernel)

private theorem donorUpper (k : ℕ) :
    shortcutStep^[29] (2203375572449+10567230160896*k) = 2181090635+10460353203*k := by
  refine followed (i := 8) (j := 21) (segment 8 2203375572449 10567230160896 41278242816 6274456219988 30091839012864 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 13) (segment 8 6274456219988 30091839012864 117546246144 73528783828 352638738432 k rfl (by decide +kernel) (by decide +kernel)) ?_
  refine followed (i := 8) (j := 5) (segment 8 73528783828 352638738432 1377495072 2584996307 12397455648 k rfl (by decide +kernel) (by decide +kernel)) ?_
  exact segment 5 2584996307 12397455648 387420489 2181090635 10460353203 k rfl (by decide +kernel) (by decide +kernel)

private theorem at_endpoint {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {a b h : ℕ} (eq : shortcutStep^[h] a = b) : P a ↔ P b := by
  subst b
  induction h with
  | zero => rfl
  | succ h ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact inv _)

theorem clock_witness (k : ℕ) :
    shortcutStep^[29] (merged k) = shortcutStep^[37] (buyer k) ∧
    shortcutStep^[29] (upper (merged k)) = shortcutStep^[37] (buyer k) ∧
    256*merged k + 1175442 = buyer k := by
  have hi : upper (merged k) = 81606461345+391378894848*k := by unfold upper merged; omega
  rw [hi]
  exact ⟨(mergedLower k).trans (buyerLower k).symm,
    (mergedUpper k).trans (buyerLower k).symm, by unfold merged buyer; omega⟩

theorem lower_from_smaller_merged (k : ℕ)
    (earlier : ∀ d, d%576 = 82 → d < buyer k →
      (∃ h, shortcutStep^[h] d = shortcutStep^[h] (upper d)) → ReachesOne d) :
    ReachesOne (buyer k) := by
  obtain ⟨left, right, _⟩ := clock_witness k
  have reaches := earlier (merged k) (by unfold merged; omega)
    (by unfold merged buyer; omega) ⟨29, left.trans right.symm⟩
  exact (at_endpoint invariant (buyerLower k)).mpr
    ((at_endpoint invariant (mergedLower k)).mp reaches)

theorem donor_shield (k : ℕ) : Shield (donor k) := by
  let j := 7685+36864*k
  let six := 567730+373248*j
  have legacy : Row314RebookCompSix.LegacyH1 (donor k) := by
    refine ⟨by unfold donor; omega, Row314FootRank.b81_42, .of81_42, ?_,
      Row314FootRank.b81_42[23]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    · decide +kernel
    · change donor k % 31850496 = 48446290 % 31850496
      unfold donor; omega
  have source : Row314TwoFamilyIndependentOne.SixDonor six := by
    refine ⟨by dsimp only [six,j]; omega, Row314IndependentOwnOne.replace243_126, .breplace243_126,
      Row314IndependentOwnOne.replace243_126[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), 21+108*k, ?_⟩
    change six = 193536946+127401984*(21+108*k)
    dsimp only [six,j]; omega
  have edge : Row314CarrySix.Edge six (donor k) := by
    refine ⟨_, _, .b81_42, Row314FootRank.b81_42[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), j, rfl, ?_⟩
    change donor k = 48446290+31850496*j
    dsimp only [donor,j]; omega
  exact .seed (.seed (.inl legacy)) (.inr ⟨six, Or.inl source, edge⟩)

theorem earlier_donor (k : ℕ) : grade (donor k) < grade (buyer k) := by
  have row : donor k % 576 = 82 := by unfold donor; omega
  have price := Row314CriticalOriginal.cap_shield row (donor_shield k)
  have lt : donor k < buyer k := by unfold donor buyer; omega
  exact lt_of_le_of_lt (max_le price le_rfl)
    ((Nat.mul_lt_mul_of_pos_left lt lp).trans_le (le_max_right _ _))

theorem sibling_at_failure (k : ℕ) (ih : prior (buyer k)) (bad : ¬ ReachesOne (buyer k)) :
    ¬ ReachesOne (sibling k) ∧ ReachesOne (upper (sibling k)) := by
  have dh : upper (donor k) = 2203375572449+10567230160896*k := by unfold upper donor; omega
  have sh : upper (sibling k) = 1740938723873+8349416423424*k := by unfold upper sibling; omega
  obtain ⟨_,r⟩ := ih (donor k) (by unfold donor; omega) (earlier_donor k)
  rw [dh] at r
  rw [sh]
  exact ⟨fun q => bad ((at_endpoint invariant (buyerLower k)).mpr ((at_endpoint invariant (siblingLower k)).mp q)),
    (at_endpoint invariant (siblingUpper k)).mpr ((at_endpoint invariant (donorUpper k)).mp r)⟩

#print axioms clock_witness
#print axioms lower_from_smaller_merged
#print axioms donor_shield
#print axioms earlier_donor
#print axioms sibling_at_failure

end CollatzConjecture.Row314CarryElevenMergedPortal
