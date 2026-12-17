import Collatz.Community.Ledger.TwoAdicNowhereDensity

/-! # Universal Arbitrary-Length `k`-Helper Chains & Full `{b ≡ 1 mod 9}` 2-Adic Open-Density

Unifies the `TriplingRankWall.Uniform` multi-helper chain paradigm (generalizing 1-helper,
2-helper, and 3-helper Floor chains such as `Row314MiddleThreeFloor.three_helpers` to arbitrary
length `k` and arbitrary arm orientation) with `UniversalAffineMerger` and `TwoAdicNowhereDensity`:

1. **`all_mod9_merged_open_dense_every_rank`**: Extends 2-adic open-density of equal-clock
   zero-gate `Merged` from Row 314 and Row 224 to the **ENTIRE Collatz target space
   `{b > 0 | b % 9 = 1}`** (`b = 1 + 9 * m`): EVERY 2-adic ball `m ≡ m0 (mod 2^D)` contains an
   explicit full sub-ball `m ≡ r (mod 2^(D + K))` and cutoff `M0` on which
   `shortcutStep^[k] (1 + 9*m) = shortcutStep^[k] (9*(1 + 9*m) - 1)`, `Merged (1 + 9*m)`,
   `LinkReachWall.Meets (1 + 9*m) (9*(1 + 9*m) - 1)`, and `TriplingRankWall.Uniform W (1 + 9*m)`
   hold on **EVERY rank `W : ℕ → ℕ` simultaneously**.
2. **`HelperChainValid` & `helperChain_uniform`**: Arbitrary-length `k`-helper chain theorem
   over `chain : List (ℕ × Bool)` (each helper `c` with `0 < c`, `c % 9 = 1`, `W c < W b`,
   traversed either `c → 9*c - 1` or `9*c - 1 → c`), yielding `TriplingRankWall.Uniform W b`
   for every shortcut-invariant `P` and every rank `W`.
3. **`helperChain_open_end_closes_open_dense`**: Any affine family of open-ended `k`-helper
   chains (`B(s) = B0 + 2^vB * 3^pB * d * s`, exposed end arm `E(s) = E0 + 2^vE * 3^pE * d * s`,
   `d` odd) **automatically closes** its final `9 * B(s) - 1` link via `UniversalAffineMerger`
   on a 2-adically **open-dense** set of `s`, discharging `TriplingRankWall.Uniform W (B s)`.
-/

namespace CollatzConjecture.MultiHelperChainUniversal

open Function
open OriginalPaidRayResidual (Merged)
open LinkReachWall (Meets)
open TriplingRankWall (Uniform meets_label uniform_of_meets)
open UniversalAffineMerger (universal_dyadic_triadic_open_dense)
open TwoAdicNowhereDensity (universal_equal_v_merges)

/-! ## Section 1: Full `{b ≡ 1 mod 9}` Rank-Independent 2-Adic Open-Density -/

/-- **Full `{b ≡ 1 mod 9}` 2-Adic Open-Density on Every Rank `W`**:
For EVERY 2-adic ball `m ≡ m0 (mod 2^D)` in the entire Collatz tripling target space `b = 1 + 9 * m`,
there is an explicit full sub-ball `m ≡ r (mod 2^(D + K))` and cutoff `M0` on which `1 + 9 * m`
and `9 * (1 + 9 * m) - 1` merge at an **equal clock `k`**, discharging `Merged (1 + 9 * m)`,
`Meets (1 + 9 * m) (9 * (1 + 9 * m) - 1)`, and **`TriplingRankWall.Uniform W (1 + 9 * m)`** on
**EVERY rank `W : ℕ → ℕ` simultaneously**! -/
theorem all_mod9_merged_open_dense_every_rank (m0 D : ℕ) :
    ∃ K r M0 k : ℕ, r < 2 ^ (D + K) ∧ r % 2 ^ D = m0 % 2 ^ D ∧
      ∀ m, M0 ≤ m → m % 2 ^ (D + K) = r →
        shortcutStep^[k] (1 + 9 * m) = shortcutStep^[k] (9 * (1 + 9 * m) - 1) ∧
        Merged (1 + 9 * m) ∧
        Meets (1 + 9 * m) (9 * (1 + 9 * m) - 1) ∧
        (∀ W : ℕ → ℕ, Uniform W (1 + 9 * m)) := by
  set r0 := m0 % 2 ^ D
  have hr0_lt : r0 < 2 ^ D := Nat.mod_lt _ (by positivity)
  obtain ⟨K, rs, S0, k, hrs_lt, hmerge⟩ :=
    universal_equal_v_merges (1 + 9 * r0) (8 + 81 * r0) 1 D 2 4 (by decide)
  set r := r0 + 2 ^ D * rs
  set M0 := r0 + 2 ^ D * S0
  have hr_lt : r < 2 ^ (D + K) := by
    dsimp only [r]; rw [pow_add]
    have h1 : r0 + 2 ^ D * rs < 2 ^ D * (rs + 1) := by rw [Nat.mul_succ]; omega
    have h2 : 2 ^ D * (rs + 1) ≤ 2 ^ D * 2 ^ K := Nat.mul_le_mul_left _ (by omega)
    omega
  have hr_modD : r % 2 ^ D = m0 % 2 ^ D := by
    dsimp only [r]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  refine ⟨K, r, M0, k, hr_lt, hr_modD, fun m hmM0 hmMod => ?_⟩
  set qm := m / 2 ^ (D + K)
  set s := 2 ^ K * qm + rs
  have hm_eq : m = r0 + 2 ^ D * s := by
    have hd : m = 2 ^ (D + K) * qm + m % 2 ^ (D + K) := (Nat.div_add_mod m (2 ^ (D + K))).symm
    rw [hmMod, pow_add] at hd
    dsimp only [r] at hd
    calc m = 2 ^ D * 2 ^ K * qm + (r0 + 2 ^ D * rs) := hd
      _ = r0 + 2 ^ D * (2 ^ K * qm + rs) := by ring
  have hs_S0 : S0 ≤ s := by
    have h1 : r0 + 2 ^ D * S0 ≤ r0 + 2 ^ D * s := by rw [← hm_eq]; exact hmM0
    exact Nat.le_of_mul_le_mul_left (by omega : 2 ^ D * S0 ≤ 2 ^ D * s) (by positivity : 0 < 2 ^ D)
  have hs_mod : s % 2 ^ K = rs := by
    dsimp only [s]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrs_lt]
  have hstep := hmerge s hs_S0 hs_mod
  have hL : 1 + 9 * r0 + 2 ^ D * 3 ^ 2 * 1 * s = 1 + 9 * m := by
    rw [hm_eq]; ring
  have hR : 8 + 81 * r0 + 2 ^ D * 3 ^ 4 * 1 * s = 9 * (1 + 9 * m) - 1 := by
    rw [hm_eq]
    have : 2 ^ D * 3 ^ 4 * 1 * s = 81 * (2 ^ D * s) := by ring
    rw [this]; omega
  rw [hL, hR] at hstep
  have hm : Merged (1 + 9 * m) := ⟨k, hstep⟩
  have hmt : Meets (1 + 9 * m) (9 * (1 + 9 * m) - 1) := ⟨k, k, hstep⟩
  exact ⟨hstep, hm, hmt, fun _ => uniform_of_meets hmt⟩

/-! ## Section 2: Arbitrary-Length `k`-Helper Chains (`TriplingRankWall.Uniform`) -/

/-- Entry arm of a helper `(c, rev)`: `c` when `rev = false`, `9 * c - 1` when `rev = true`. -/
def helperIn (step : ℕ × Bool) : ℕ :=
  if step.2 then 9 * step.1 - 1 else step.1

/-- Exit arm of a helper `(c, rev)`: `9 * c - 1` when `rev = false`, `c` when `rev = true`. -/
def helperOut (step : ℕ × Bool) : ℕ :=
  if step.2 then step.1 else 9 * step.1 - 1

/-- Inductive validity of an arbitrary-length `k`-helper chain connecting `start` to `endArm`
using `W`-cheaper helpers (`0 < c`, `c % 9 = 1`, `W c < W b`) and `shortcutStep` orbit meetings. -/
def HelperChainValid (W : ℕ → ℕ) (b : ℕ) : ℕ → List (ℕ × Bool) → ℕ → Prop
  | start, [], endArm => Meets start endArm
  | start, step :: rest, endArm =>
      0 < step.1 ∧ step.1 % 9 = 1 ∧ W step.1 < W b ∧
      Meets start (helperIn step) ∧
      HelperChainValid W b (helperOut step) rest endArm

/-- **Arbitrary-Length `k`-Helper Chain Transport**: any valid `k`-helper chain transports
every shortcut-invariant predicate `P` from `start` to `endArm` under `TriplingAgreementBelowWith W P b`. -/
theorem helperChain_iff {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (below : TriplingAgreementBelowWith W P b) :
    ∀ {start endArm : ℕ} {chain : List (ℕ × Bool)},
      HelperChainValid W b start chain endArm → (P start ↔ P endArm)
  | start, endArm, [], h => meets_label inv h
  | start, endArm, (c, rev) :: rest, ⟨hcpos, hcmod, hWlt, hlink, hrest⟩ => by
      have h1 : P start ↔ P (helperIn (c, rev)) := meets_label inv hlink
      have hcall : P c ↔ P (9 * c - 1) := below c hcpos hcmod hWlt
      have h2 : P (helperIn (c, rev)) ↔ P (helperOut (c, rev)) := by
        cases rev
        · exact hcall
        · exact hcall.symm
      exact h1.trans (h2.trans (helperChain_iff inv below hrest))

/-- **Closed `k`-Helper Chain Theorem**: any valid `k`-helper chain from `b` to `endArm` whose
exposed end meets `9 * b - 1` discharges `TriplingRankWall.Uniform W b`! -/
theorem helperChain_uniform {W : ℕ → ℕ} {b endArm : ℕ} {chain : List (ℕ × Bool)}
    (hchain : HelperChainValid W b b chain endArm)
    (hclose : Meets endArm (9 * b - 1)) :
    Uniform W b :=
  fun _ inv below => (helperChain_iff inv below hchain).trans (meets_label inv hclose)

/-! ## Section 3: Open-Ended `k`-Helper Affine Chains Close Automatically (Open-Dense!) -/

/-- **Universal Open-Ended `k`-Helper Chain Closing Theorem**:
If an affine family of callers `B(s) = B0 + 2^vB * 3^pB * d * s` (`1 ≤ B0`, `d` odd) has an
open-ended `k`-helper chain `chain(s)` ending at an affine exposed arm
`E(s) = E0 + 2^vE * 3^pE * d * s`, then the final closing link `E(s) ↔ 9 * B(s) - 1` closes
**automatically** on a 2-adically open-dense set of `s`, discharging `TriplingRankWall.Uniform W (B s)`
inside EVERY 2-adic ball `s ≡ s0 (mod 2^D0)`! -/
theorem helperChain_open_end_closes_open_dense
    {W : ℕ → ℕ} {B0 E0 d vB vE pB pE : ℕ}
    (hB0 : 1 ≤ B0) (hd : d % 2 = 1)
    (chain : ℕ → List (ℕ × Bool))
    (hopen : ∀ s, HelperChainValid W
      (B0 + 2 ^ vB * 3 ^ pB * d * s)
      (B0 + 2 ^ vB * 3 ^ pB * d * s)
      (chain s)
      (E0 + 2 ^ vE * 3 ^ pE * d * s))
    (D0 s0 : ℕ) :
    ∃ K r S0 : ℕ, r < 2 ^ (D0 + K) ∧ r % 2 ^ D0 = s0 % 2 ^ D0 ∧
      ∀ s, S0 ≤ s → s % 2 ^ (D0 + K) = r →
        Uniform W (B0 + 2 ^ vB * 3 ^ pB * d * s) := by
  obtain ⟨K, r, S0, k1, k2, hr_lt, hr_mod, hclose⟩ :=
    universal_dyadic_triadic_open_dense E0 (9 * B0 - 1) d vE vB pE (pB + 2) D0 s0 hd
  refine ⟨K, r, S0, hr_lt, hr_mod, fun s hsS0 hsMod => ?_⟩
  have hstep := hclose s hsS0 hsMod
  have hR : 9 * B0 - 1 + 2 ^ vB * 3 ^ (pB + 2) * d * s =
      9 * (B0 + 2 ^ vB * 3 ^ pB * d * s) - 1 := by
    have : 2 ^ vB * 3 ^ (pB + 2) * d * s = 9 * (2 ^ vB * 3 ^ pB * d * s) := by
      rw [pow_add]; ring
    rw [this]; omega
  rw [hR] at hstep
  exact helperChain_uniform (hopen s) ⟨k1, k2, hstep⟩

#print axioms all_mod9_merged_open_dense_every_rank
#print axioms helperChain_iff
#print axioms helperChain_uniform
#print axioms helperChain_open_end_closes_open_dense

end CollatzConjecture.MultiHelperChainUniversal
