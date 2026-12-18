import Collatz.Community.Ledger.CollatzFootprintTowerUnified
import Collatz.Community.Ledger.FootprintOddPeriod
import Collatz.Community.Ledger.SingleHeightGateFreeCells

/-!
At every depth the iterated footprint contains callers both removed and retained by
the gate-free filter outside the positive-anchor towers. It also meets the towers
themselves. This supports deusalter's unified reduction (`lean-b848723210ef`).
-/

namespace CollatzConjecture.FootprintGateFreeStrict

open CollatzFootprintTowerUnified (InAnchorTowerD globalMultiplierD exists_anchor_towerD_threshold)
open CollatzArbitraryDepthFootprint (InFootH3)
open FootprintOddPeriod (odd_progression exists_progression_modEq arbitrarily_large_a1_congruent)
open SingleHeightGateFreeCells (gateFree)
open SingleHeightTowerElimination (baseMultiplier shortcut_26)

/-- The anchor `1` already gives unbounded intersections with the footprint at every depth. -/
theorem arbitrarily_large_inFoot_anchor_tower (D L T : ℕ) :
    ∃ t, T ≤ t ∧ InFootH3 D (244 + 576 * t) ∧ InAnchorTowerD D L t := by
  have h₁ : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩
  have h₂ : ReachesOne (81 * 1 - 55) := (reachesOne_iff_shortcut 26).mpr ⟨8, shortcut_26⟩
  obtain ⟨G, hG⟩ := exists_anchor_towerD_threshold D L 1 (by decide) h₁ h₂
  obtain ⟨t, w, ht, hw, hfoot, heq⟩ := arbitrarily_large_a1_congruent D G T
  exact ⟨t, ht, hfoot, hG G le_rfl w t (by omega) heq⟩

/-- The tower's pricing inequality forces its modulus above `globalMultiplierD`. -/
theorem not_inAnchorTowerD_of_small {D L t : ℕ}
    (small : 35 + 81 * t ≤ globalMultiplierD D L) : ¬ InAnchorTowerD D L t := by
  rintro ⟨a, A1, A2, g, w, _, hw, _, _, _, paid, heq⟩
  have hp : 2 ^ g ≤ 35 + 81 * t := by
    rw [heq]
    have h := Nat.le_mul_of_pos_right (2 ^ g) hw
    omega
  have h₁ := Nat.mul_le_mul_left 7 (hp.trans small)
  have h₂ : globalMultiplierD D L * 9 ≤
      globalMultiplierD D L * (9 * 3 ^ (g / 2 + max A1 (A2 + 4) + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  omega

/-- Bounded representatives for dyadic cells through depth 17 fit below the tower bound. -/
theorem not_inAnchorTowerD_of_small_cofactor {D L t : ℕ} (big : 2 ≤ L)
    (ht : t ≤ (2 ^ 17 + 2) * 3 ^ (9 * D + 2)) : ¬ InAnchorTowerD D L t := by
  apply not_inAnchorTowerD_of_small
  let s := 3 ^ (9 * D + 2)
  have hs : 0 < s := Nat.pow_pos (by decide)
  have hi : 35 + 81 * t ≤ 2 ^ 24 * s := by
    change t ≤ 131074 * s at ht
    change 35 + 81 * t ≤ 16777216 * s
    omega
  have hpow : s ≤ 2 ^ (18 * D + 4) := by
    calc s ≤ (4 : ℕ) ^ (9 * D + 2) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      exact congrArg (fun e : ℕ => (2 : ℕ) ^ e) (by omega)
  have hbase : 0 < baseMultiplier := by decide +kernel
  calc 35 + 81 * t
    _ ≤ 2 ^ 24 * s := hi
    _ ≤ 2 ^ 24 * 2 ^ (18 * D + 4) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ (24 + (18 * D + 4)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (37 * D + 40) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ L ^ (37 * D + 40) := Nat.pow_le_pow_left big _
    _ ≤ globalMultiplierD D L := Nat.le_mul_of_pos_right _ hbase

/-- Every dyadic cell through depth 17 has a footprint member outside the towers. -/
theorem inFoot_off_towers_residue (D L e z : ℕ) (big : 2 ≤ L) (he : e ≤ 17) (hz : z < 2 ^ e) :
    ∃ t, InFootH3 D (244 + 576 * t) ∧ ¬ InAnchorTowerD D L t ∧ t % 2 ^ e = z := by
  obtain ⟨r, p, hr, hpBound, hp, hco, hfoot⟩ := odd_progression D
  obtain ⟨k, hk, hres⟩ := exists_progression_modEq r p e z hp hco hz
  have hk' : k ≤ 2 ^ 17 := hk.le.trans (Nat.pow_le_pow_right (by decide) he)
  change k ≤ 131072 at hk'
  have hprod : p * k ≤ 131072 * p := by
    simpa only [Nat.mul_comm p 131072] using Nat.mul_le_mul_left p hk'
  have ht : r + p * k ≤ 131074 * p := by omega
  refine ⟨r + p * k, hfoot k,
    not_inAnchorTowerD_of_small_cofactor big (ht.trans (Nat.mul_le_mul_left _ hpBound)), hres⟩

theorem gateFree_off_towers_witness (D L : ℕ) (big : 2 ≤ L) :
    ∃ t, InFootH3 D (244 + 576 * t) ∧ ¬ InAnchorTowerD D L t ∧ gateFree t = true := by
  obtain ⟨t, hfoot, htower, hres⟩ := inFoot_off_towers_residue D L 10 164 big (by decide) (by decide)
  refine ⟨t, hfoot, htower, List.any_eq_true.mpr ?_⟩
  refine ⟨10, List.mem_range.mpr (by decide), ?_⟩
  rw [hres]
  decide +kernel

theorem survives_gateFree_off_towers (D L : ℕ) (big : 2 ≤ L) :
    ∃ t, InFootH3 D (244 + 576 * t) ∧ ¬ InAnchorTowerD D L t ∧ gateFree t = false := by
  obtain ⟨t, hfoot, htower, hres⟩ := inFoot_off_towers_residue D L 17 0 big le_rfl (by decide)
  refine ⟨t, hfoot, htower, List.any_eq_false.mpr ?_⟩
  intro d hd
  have hd' : d ≤ 17 := by have := List.mem_range.mp hd; omega
  have hdiv : (2 : ℕ) ^ d ∣ 2 ^ 17 := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr hd'
  have hmod : t % 2 ^ d = 0 := by rw [← Nat.mod_mod_of_dvd t hdiv, hres, Nat.zero_mod]
  have hzero : gateFree 0 = false := by decide +kernel
  have hz := List.any_eq_false.mp hzero d hd
  simpa only [hmod, Nat.zero_mod] using hz

#print axioms not_inAnchorTowerD_of_small_cofactor
#print axioms inFoot_off_towers_residue
#print axioms gateFree_off_towers_witness
#print axioms survives_gateFree_off_towers
#print axioms arbitrarily_large_inFoot_anchor_tower

end CollatzConjecture.FootprintGateFreeStrict
