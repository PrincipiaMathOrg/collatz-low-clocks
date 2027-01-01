import Collatz.Community.Ledger.Helper33CoprimeCore

/- 33-clock helper failure, family disjointness
   slice (lean-6f6bd21e0c65). Distinct from the
   Clock/Relation/Gcd/Tariff/Coprime slices:
   the helper and buyer parameter families are
   disjoint, helper residues mod 65536 have
   period 8, and the ratio band is exact.
   Shield/Mark exclusion, CarrySix sweep, Safe
   replay, and cost identification remain
   explicit unproved inputs; remainder
   released. -/

namespace Helper33DisjointCore

open CollatzConjecture.Helper33CoprimeCore

/-- The two families never meet: no helper
    parameter equals any buyer parameter, since
    they differ mod 8 (`6` versus `1`). -/
theorem families_disjoint (w v : Nat) :
    helperParam w ≠ buyerParam v := by
  intro h
  have h1 := helper_mod_eight w
  have h2 := buyer_mod_eight v
  rw [h] at h1
  omega

/-- Helper residues mod `65536` have period 8:
    shifting `w` by 8 adds `65536`. -/
theorem helper_period_eight (w : Nat) :
    helperParam (w + 8) = helperParam w + 65536 ∧
    helperParam (w + 8) % 65536
      = helperParam w % 65536 := by
  constructor
  · unfold helperParam; ring
  · have h : helperParam (w + 8)
        = helperParam w + 65536 := by
      unfold helperParam; ring
    rw [h, Nat.add_mod_right]

/-- The eight helper residues mod `65536` in one
    period, exact. -/
theorem helper_residues_period :
    helperParam 0 % 65536 = 2278 ∧
    helperParam 1 % 65536 = 10470 ∧
    helperParam 2 % 65536 = 18662 ∧
    helperParam 3 % 65536 = 26854 ∧
    helperParam 4 % 65536 = 35046 ∧
    helperParam 5 % 65536 = 43238 ∧
    helperParam 6 % 65536 = 51430 ∧
    helperParam 7 % 65536 = 59622 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [helperParam]

/-- Buyer residues mod `65536` are constant. -/
theorem buyer_residue (w : Nat) :
    buyerParam w % 65536 = 18225 := by
  unfold buyerParam
  rw [Nat.add_mul_mod_self_left]

/-- No helper residue mod `65536` equals the
    buyer residue `18225`: the period list
    above skips it, and in general
    `helperParam w % 8192 = 2278` while
    `18225 % 8192 = 1841`. -/
theorem residue_ne_buyer (w : Nat) :
    helperParam w % 65536 ≠ 18225 := by
  intro h
  have h8 : helperParam w % 8192 = 2278 := by
    unfold helperParam
    rw [Nat.add_mul_mod_self_left]
  have hmod : (helperParam w % 65536) % 8192
      = helperParam w % 8192 := by
    rw [Nat.mod_mod_of_dvd]
    norm_num
  rw [h] at hmod
  omega

/-- Exact ratio band: `7 * helper < buyer`
    and `buyer < 9 * helper` for every `w`,
    since `buyer = 8 * helper + 1` and
    `helper ≥ 2278`. -/
theorem ratio_band (w : Nat) :
    7 * helperParam w < buyerParam w ∧
    buyerParam w < 9 * helperParam w := by
  have h : buyerParam w = 8 * helperParam w + 1 := by
    unfold buyerParam helperParam; ring
  have hpos : 2278 ≤ helperParam w := by
    unfold helperParam; omega
  constructor <;> omega

/-- Recovery: `w` is determined by the helper
    parameter, `w = (helperParam w - 2278)/8192`,
    and by the buyer parameter,
    `w = (buyerParam w - 18225)/65536`. -/
theorem recover (w : Nat) :
    (helperParam w - 2278) / 8192 = w ∧
    (buyerParam w - 18225) / 65536 = w := by
  constructor
  · unfold helperParam
    rw [Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by norm_num)]
  · unfold buyerParam
    rw [Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by norm_num)]

/-- Assembly with Shield/Mark/sweep/replay and
    cost identification explicit. -/
theorem package
    (shieldExclusion markExclusion sweep replay
      costId : Prop)
    (hs : shieldExclusion) (hm : markExclusion)
    (hw : sweep) (hr : replay) (hc : costId)
    (w v : Nat) :
    shieldExclusion ∧ markExclusion ∧ sweep ∧
      replay ∧ costId ∧
      helperParam w ≠ buyerParam v :=
  ⟨hs, hm, hw, hr, hc, families_disjoint w v⟩

end Helper33DisjointCore
