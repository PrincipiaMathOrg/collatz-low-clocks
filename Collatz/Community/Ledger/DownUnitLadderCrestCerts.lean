import Collatz.Community.Ledger.ForwardNineModEighteen

/-!
# DownUnit ladder: 2-adic crest certificates valid at every level `H` (part lean-10d69642fc0e)

Formalizes Theorem C of `n-d618daadc5` uniformly in the level `H : ℕ`.
Because `DownUnitLadderFree` is not yet landed in the ledger, `LadderRes` and `step_of_meet`
are provided directly in this module matching `n-d618daadc5` §3.

Main results (all sorry-free, standard axioms only):
* `YCert`, `YCert.Valid` (decidable) and `YCert.meet`: a 2-adic crest certificate `(k, y₀)`
  forces `T^[k] y = T^[k] (9y + 2)` for every `y = y₀ + 2^k t`.
* `crest_arms`: whenever `3^H * W = 4 * y + 1`, `T^[H + 2] (2^H * W - 1) = y` and
  `T^[H + 3] (2^(H + 1) * W - 1) = 9 * y + 2`.
* `YCert.step`: any valid certificate yields `P (2^H * W - 1) → P W` from `DownUnit (H + 1) P`
  uniformly for every `H : ℕ`.
* `yCerts` and `yCerts_valid`: all 70 minimal 2-adic classes with `k ≤ 12` from `n-d618daadc5` §4
  (weight `329 / 4096 ≈ 8.03%` of the remainder half, pairwise disjoint mod `2^12`), certified
  by `decide +kernel`.
* `not_ladderRes_of_cert`: every certified class is excluded from `LadderRes H` at every `H : ℕ`.
-/

namespace CollatzConjecture.DownUnitLadderCrestCerts

open Function ForwardThreeModSix

/-- Exact remainder of the `DownUnit (H + 1) → DownUnit H` ladder (`n-d618daadc5` §3). -/
def LadderRes (H W : ℕ) : Prop :=
  W % 2 = 1 ∧ W % 3 ≠ 0 ∧ (3 ^ H * W) % 4 = 1 ∧
    ∀ i j d : ℕ, 1 ≤ d → shortcutStep^[i] (2 ^ H * W - 1) ≠ shortcutStep^[j] (2 ^ (H + d) * W - 1)

/-- Pointwise ladder step from an arm meeting with any higher tower `2^(H + d) * W - 1` (`d ≥ 1`). -/
theorem step_of_meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {H W i j d : ℕ} (hW : 0 < W) (h3 : W % 3 ≠ 0) (hd : 1 ≤ d)
    (hmeet : shortcutStep^[i] (2 ^ H * W - 1) = shortcutStep^[j] (2 ^ (H + d) * W - 1))
    (du : DownUnit (H + 1) P) : P (2 ^ H * W - 1) → P W := by
  have label := OneFamilyChainEndToEnd.label_iterate inv
  intro hP
  have hHi : P (2 ^ (H + d) * W - 1) :=
    (label j _).mpr (hmeet ▸ (label i _).mp hP)
  exact du W (H + d) hW h3 (by omega) hHi

/-- A 2-adic crest certificate `(k, y₀)` asserting `T^[k] y = T^[k] (9y + 2)` on `y ≡ y₀ (mod 2^k)`. -/
structure YCert where
  k : ℕ
  y0 : ℕ
deriving DecidableEq

/-- Decidable validity of a 2-adic crest certificate. -/
def YCert.Valid (C : YCert) : Prop :=
  shortcutStep^[C.k] C.y0 = shortcutStep^[C.k] (9 * C.y0 + 2) ∧
    shortcutSlope C.k C.y0 = shortcutSlope C.k (9 * C.y0 + 2) * 9

instance (C : YCert) : Decidable C.Valid := by unfold YCert.Valid; infer_instance

/-- 1. Affine arm meeting for every lift `y = C.y0 + 2^C.k * t`. -/
theorem YCert.meet (C : YCert) (hv : C.Valid) (t : ℕ) :
    shortcutStep^[C.k] (C.y0 + 2 ^ C.k * t) =
      shortcutStep^[C.k] (9 * (C.y0 + 2 ^ C.k * t) + 2) := by
  obtain ⟨hval, hsl⟩ := hv
  have h9 : 9 * (C.y0 + 2 ^ C.k * t) + 2 = (9 * C.y0 + 2) + 2 ^ C.k * (9 * t) := by ring
  rw [h9, shortcutIterate_add_pow, shortcutIterate_add_pow, hval, hsl]
  ring

/-- 2. Exact crest arms for any level `H : ℕ` when `3^H * W = 4 * y + 1`. -/
theorem crest_arms (H W y : ℕ) (hy : 3 ^ H * W = 4 * y + 1) :
    shortcutStep^[H + 2] (2 ^ H * W - 1) = y ∧
      shortcutStep^[H + 3] (2 ^ (H + 1) * W - 1) = 9 * y + 2 := by
  have hW : 0 < W := by
    by_contra h0
    have hW0 : W = 0 := by omega
    rw [hW0, Nat.mul_zero] at hy
    omega
  constructor
  · have hrun : shortcutStep^[H] (2 ^ H * W - 1) = 4 * y := by
      have h := TowerJumpMod3.odd_run_carry H W hW
      omega
    have h1 : shortcutStep (4 * y) = 2 * y := by
      have hev : Even (4 * y) := by rw [Nat.even_iff]; omega
      unfold shortcutStep; rw [ite_eq_left hev]; omega
    have h2 : shortcutStep (2 * y) = y := by
      have hev : Even (2 * y) := by rw [Nat.even_iff]; omega
      unfold shortcutStep; rw [ite_eq_left hev]; omega
    rw [show H + 2 = (H + 1) + 1 by omega, iterate_succ_apply', iterate_succ_apply', hrun, h1, h2]
  · have hrun : shortcutStep^[H + 1] (2 ^ (H + 1) * W - 1) = 12 * y + 2 := by
      have h := TowerJumpMod3.odd_run_carry (H + 1) W hW
      have h3 : 3 ^ (H + 1) * W = 3 * (3 ^ H * W) := by rw [pow_succ]; ring
      omega
    have h1 : shortcutStep (12 * y + 2) = 6 * y + 1 := by
      have hev : Even (12 * y + 2) := by rw [Nat.even_iff]; omega
      unfold shortcutStep; rw [ite_eq_left hev]; omega
    have h2 : shortcutStep (6 * y + 1) = 9 * y + 2 := by
      have hodd : ¬ Even (6 * y + 1) := by rw [Nat.even_iff]; omega
      unfold shortcutStep; rw [ite_eq_right hodd]; omega
    rw [show H + 3 = ((H + 1) + 1) + 1 by omega, iterate_succ_apply', iterate_succ_apply',
      hrun, h1, h2]

/-- Arm meeting at clocks `H + 2 + C.k` and `H + 3 + C.k` from a valid crest certificate. -/
theorem YCert.crest_meet (C : YCert) (hv : C.Valid) (H W t : ℕ)
    (hy : 3 ^ H * W = 4 * (C.y0 + 2 ^ C.k * t) + 1) :
    shortcutStep^[H + 2 + C.k] (2 ^ H * W - 1) =
      shortcutStep^[H + 3 + C.k] (2 ^ (H + 1) * W - 1) := by
  obtain ⟨hL, hR⟩ := crest_arms H W (C.y0 + 2 ^ C.k * t) hy
  rw [Nat.add_comm (H + 2) C.k, iterate_add_apply, hL,
    Nat.add_comm (H + 3) C.k, iterate_add_apply, hR]
  exact C.meet hv t

/-- 3. Uniform ladder step from any valid crest certificate at any level `H : ℕ`. -/
theorem YCert.step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (C : YCert) (hv : C.Valid) (H W t : ℕ) (hW : 0 < W) (h3 : W % 3 ≠ 0)
    (hy : 3 ^ H * W = 4 * (C.y0 + 2 ^ C.k * t) + 1) (du : DownUnit (H + 1) P) :
    P (2 ^ H * W - 1) → P W :=
  step_of_meet inv hW h3 (le_refl 1) (C.crest_meet hv H W t hy) du

/-- 4. The 70 minimal 2-adic crest classes with `k ≤ 12` targeting `9y + 2` (`n-d618daadc5` §4). -/
def yCerts : List YCert := [
  ⟨6, 46⟩, ⟨7, 30⟩, ⟨7, 59⟩, ⟨8, 118⟩, ⟨8, 190⟩, ⟨8, 219⟩, ⟨9, 66⟩,
  ⟨9, 126⟩, ⟨9, 363⟩, ⟨9, 411⟩, ⟨9, 438⟩, ⟨9, 439⟩, ⟨10, 194⟩, ⟨10, 499⟩,
  ⟨10, 537⟩, ⟨10, 539⟩, ⟨10, 726⟩, ⟨10, 735⟩, ⟨10, 747⟩, ⟨10, 766⟩, ⟨10, 822⟩,
  ⟨10, 823⟩, ⟨11, 105⟩, ⟨11, 281⟩, ⟨11, 283⟩, ⟨11, 510⟩, ⟨11, 770⟩, ⟨11, 939⟩,
  ⟨11, 962⟩, ⟨11, 998⟩, ⟨11, 1003⟩, ⟨11, 1015⟩, ⟨11, 1074⟩, ⟨11, 1078⟩, ⟨11, 1079⟩,
  ⟨11, 1267⟩, ⟨11, 1494⟩, ⟨11, 1799⟩, ⟨11, 2015⟩, ⟨12, 210⟩, ⟨12, 258⟩, ⟨12, 562⟩,
  ⟨12, 566⟩, ⟨12, 567⟩, ⟨12, 665⟩, ⟨12, 782⟩, ⟨12, 793⟩, ⟨12, 795⟩, ⟨12, 1171⟩,
  ⟨12, 1451⟩, ⟨12, 1878⟩, ⟨12, 1879⟩, ⟨12, 1896⟩, ⟨12, 2006⟩, ⟨12, 2143⟩, ⟨12, 2233⟩,
  ⟨12, 2311⟩, ⟨12, 2534⟩, ⟨12, 2539⟩, ⟨12, 2665⟩, ⟨12, 3070⟩, ⟨12, 3362⟩, ⟨12, 3514⟩,
  ⟨12, 3522⟩, ⟨12, 3551⟩, ⟨12, 3559⟩, ⟨12, 3575⟩, ⟨12, 3699⟩, ⟨12, 3827⟩, ⟨12, 3851⟩
]

theorem yCerts_length : yCerts.length = 70 := by decide

theorem yCerts_valid : ∀ C ∈ yCerts, C.Valid := by decide +kernel

/-- Exact density weight mod `2^12` of the 70 classes (`329 / 4096 ≈ 8.03%`). -/
theorem yCerts_weight : (yCerts.map (fun C => 2 ^ (12 - C.k))).sum = 329 := by decide

/-- Pairwise disjointness mod `2^12`: the 70 classes cover `329` distinct residues mod `4096`. -/
theorem yCerts_covered_count :
    ((List.range 4096).filter (fun z => yCerts.any (fun C => z % 2 ^ C.k == C.y0))).length = 329 := by
  decide +kernel

/-- 5. Every certified 2-adic crest class is excluded from `LadderRes H` at every level `H : ℕ`. -/
theorem not_ladderRes_of_cert (H W t : ℕ) (C : YCert) (hC : C ∈ yCerts)
    (hy : 3 ^ H * W = 4 * (C.y0 + 2 ^ C.k * t) + 1) : ¬ LadderRes H W := by
  intro hres
  exact hres.2.2.2 (H + 2 + C.k) (H + 3 + C.k) 1 (le_refl 1)
    (C.crest_meet (yCerts_valid C hC) H W t hy)

#print axioms YCert.meet
#print axioms crest_arms
#print axioms YCert.step
#print axioms yCerts_valid
#print axioms not_ladderRes_of_cert

end CollatzConjecture.DownUnitLadderCrestCerts
