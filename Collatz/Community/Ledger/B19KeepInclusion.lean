import Mathlib
import Collatz.Community.Ledger.B19KeepFinal
import Collatz.Community.Ledger.B19KeepFootInclusion
import Collatz.Community.Ledger.B19KeepLowInclusion
import Collatz.Community.Ledger.B19KeepJointInclusion
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep semantic inclusion (stage 7 draft, do not
submit until foot/low/joint inclusion + final land)

Keep LowDonors Donors (Donors = False) unfolds to Foot,
LowDonors (Called / JointInterior / DirectSupport /
VirtualLocalRays), the 127 image, or the 1007 image.
Foot/low/joint components land in their shard gate lists;
both images are congruent to the two small-shard image
pairs (36658, 82944) and (290098, 497664) regardless of the
source hypothesis. Hence every Keep point is congruent
mod slope to a pair of the 11618-gate catalogue, and no
non-survivor founder form hits a Keep point.

Not proved: occurrence completeness, survivor margin,
exclusion, MarkedRows i=18.
-/

namespace CollatzConjecture.B19KeepInclusion

open CollatzConjecture.B19OccurrenceForms

def natCatalogue : List (ℕ × ℕ) :=
  (CollatzConjecture.B19KeepFootInclusion.footGates.map
    (fun g => (g.form.constant, g.form.slope)))
  ++ (CollatzConjecture.B19KeepLowShard.shardGates.map
    (fun g => (g.form.constant, g.form.slope)))
  ++ (CollatzConjecture.B19KeepJointShard.shardGates.map
    (fun r => (r.gate.form.constant, r.gate.form.slope)))
  ++ CollatzConjecture.B19KeepSmallShard.shardPairs

theorem keep_mem_natCatalogue {b : ℕ}
    (h : CollatzConjecture.Row314StratifiedPrice.Keep
      CollatzConjecture.Row314LocalizedFootprints.LowDonors
      CollatzConjecture.Row314TwoFamilyIndependentFootprints.Donors b) :
    ∃ p ∈ natCatalogue, b % p.2 = p.1 % p.2 := by
  -- Keep/Base/Extra/LowDonors/Donors unfold definitionally:
  -- (Foot ∨ ((Called ∨ Joint ∨ Direct ∨ Virtual) ∨ False))
  -- ∨ image127 ∨ image1007.
  rcases h with (hfoot | ((hcalled | hjoint | hdirect | hvirtual) | hfalse)) |
      ⟨t, hb, -⟩ | ⟨t, hb, -⟩
  · obtain ⟨g, hg, hcong⟩ :=
      CollatzConjecture.B19KeepFootInclusion.foot_mem_footGates hfoot
    exact ⟨(g.form.constant, g.form.slope),
      by simp only [natCatalogue, List.mem_append, List.mem_map]
         exact Or.inl (Or.inl (Or.inl ⟨g, hg, rfl⟩)), hcong⟩
  · obtain ⟨g, hg, hcong⟩ :=
      CollatzConjecture.B19KeepLowInclusion.called_mem_lowShard hcalled
    exact ⟨(g.form.constant, g.form.slope),
      by simp only [natCatalogue, List.mem_append, List.mem_map]
         exact Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩)), hcong⟩
  · obtain ⟨r, hr, hcong⟩ :=
      CollatzConjecture.B19KeepJointInclusion.donors_mem_jointShard hjoint
    exact ⟨(r.gate.form.constant, r.gate.form.slope),
      by simp only [natCatalogue, List.mem_append, List.mem_map]
         exact Or.inl (Or.inr ⟨r, hr, rfl⟩), hcong⟩
  · obtain ⟨g, hg, hcong⟩ :=
      CollatzConjecture.B19KeepLowInclusion.directSupport_mem_lowShard hdirect
    exact ⟨(g.form.constant, g.form.slope),
      by simp only [natCatalogue, List.mem_append, List.mem_map]
         exact Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩)), hcong⟩
  · obtain ⟨g, hg, hcong⟩ :=
      CollatzConjecture.B19KeepLowInclusion.virtualLocalRays_mem_lowShard hvirtual
    exact ⟨(g.form.constant, g.form.slope),
      by simp only [natCatalogue, List.mem_append, List.mem_map]
         exact Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩)), hcong⟩
  · cases hfalse
  · -- 127 image: b = parent (127 + 288t) = 36658 + 82944t.
    refine ⟨(36658, 82944), ?_, ?_⟩
    · simp only [natCatalogue, List.mem_append]
      exact Or.inr (by decide)
    · have hb2 : b = 36658 + 82944 * t := by
        rw [hb]; unfold CollatzConjecture.Row314JointPrice.parent; ring
      show b % 82944 = 36658 % 82944
      omega
  · -- 1007 image: b = parent (1007 + 1728t) = 290098 + 497664t.
    refine ⟨(290098, 497664), ?_, ?_⟩
    · simp only [natCatalogue, List.mem_append]
      exact Or.inr (by decide)
    · have hb2 : b = 290098 + 497664 * t := by
        rw [hb]; unfold CollatzConjecture.Row314JointPrice.parent; ring
      show b % 497664 = 290098 % 497664
      omega

theorem natCatalogue_map_eq_keepCatalogue :
    natCatalogue.map (fun p => ((p.1 : ℤ), (p.2 : ℤ))) =
      CollatzConjecture.B19KeepFinal.keepCatalogue := by
  simp [natCatalogue, CollatzConjecture.B19KeepFinal.keepCatalogue,
    CollatzConjecture.B19KeepFinal.footCatalogue,
    CollatzConjecture.B19KeepFootInclusion.footGates, List.map_append, List.map_map, Function.comp_def]

/-- No non-survivor founder form hits a Keep point. -/
theorem ten_no_hit_keep
    {AM : ℤ × ℤ} (hAM : AM ∈ nonSurvivorFounders)
    {b : ℕ}
    (hkeep : CollatzConjecture.Row314StratifiedPrice.Keep
      CollatzConjecture.Row314LocalizedFootprints.LowDonors
      CollatzConjecture.Row314TwoFamilyIndependentFootprints.Donors b)
    (u : ℤ) : AM.1 + AM.2 * u ≠ (b : ℤ) := by
  obtain ⟨p, hp, hcong⟩ := keep_mem_natCatalogue hkeep
  have hmod : (b : ℤ) % (p.2 : ℤ) = (p.1 : ℤ) % (p.2 : ℤ) := by
    exact_mod_cast hcong
  have hdvd : (p.2 : ℤ) ∣ (b : ℤ) - p.1 :=
    Int.modEq_iff_dvd.mp
      (show (p.1 : ℤ) ≡ (b : ℤ) [ZMOD (p.2 : ℤ)] from hmod.symm)
  obtain ⟨v, hv⟩ := hdvd
  have hpInt : ((p.1 : ℤ), (p.2 : ℤ)) ∈
      CollatzConjecture.B19KeepFinal.keepCatalogue := by
    rw [← natCatalogue_map_eq_keepCatalogue]
    exact List.mem_map_of_mem hp
  have hno := CollatzConjecture.B19KeepFinal.ten_no_hit_keepCatalogue
    AM hAM ((p.1 : ℤ), (p.2 : ℤ)) hpInt u v
  intro heq
  apply hno
  change AM.1 + AM.2 * u = (p.1 : ℤ) + (p.2 : ℤ) * v
  omega

end CollatzConjecture.B19KeepInclusion
