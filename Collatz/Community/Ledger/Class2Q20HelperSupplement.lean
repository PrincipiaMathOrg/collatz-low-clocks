import Mathlib

/-!
Class2 q20 helper (v = 21 mod 27) supplement to n-067cd3274d.

Already landed elsewhere (verified readback, 0 sorry):
* `Collatz/Community/Ledger/HelperDonorRayCatalogue.lean`,
  namespace `Class2V21HelperArithmetic`: contacts
  `T^[74] (e w) = T^[43] (C w)` and
  `T^[124] (9 * e w - 1) = T^[93] (9 * C w - 1)`, gate identity
  `e w = 5211442 + 4718592 * t w`, `e w % 2304 = 2098`,
  `0 < e w < C w`, with C slope `2^1132 * 11 * 3^22` and
  e slope `2^1163 * 99` in `w`.
* `Collatz/Community/Ledger/Class2CalledZeroFootRank.lean`:
  zero Foot-witness candidates for the paired progression
  `463762 + 419904 * t`, catalogue enumeration as explicit
  hypothesis; no MiddleFootprints-rank Paid claim.

This file formalizes the remaining exact clauses: the slope
ratio `2^31 / 3^20` as a cross-multiplied identity, the
relative density `1/9` class count, the paired-progression
slope factorization, and the not-Raised / StratifiedFootprints
price-1 conclusions as labelled implications with the concrete
identifications as explicit hypotheses.
-/

namespace CollatzConjecture.Class2Q20HelperSupplement

/-- Slope ratio: e-slope / C-slope = 2^31 / 3^20, cross-multiplied
using the landed affine slopes. -/
theorem slope_ratio_cross :
    (2 ^ 1163 * 99) * 3 ^ 20 = (2 ^ 1132 * 11 * 3 ^ 22) * 2 ^ 31 := by
  have h1 : (2 : ℕ) ^ 1163 = 2 ^ 1132 * 2 ^ 31 := by rw [← pow_add]
  have h2 : (3 : ℕ) ^ 22 = 9 * 3 ^ 20 := by
    rw [show (22 : ℕ) = 2 + 20 from rfl, pow_add]; norm_num
  rw [h1, h2]; ring

/-- Relative density 1/9: among the 9 residue classes mod 27 with
`v % 3 = 0` (the v = 0 mod 3 remainder), exactly one class,
`v = 21`, is the q20 helper subclass. -/
theorem density_one_of_nine :
    (Finset.filter (fun v => v % 3 = 0) (Finset.range 27)).card = 9 ∧
    (Finset.filter (fun v => v % 3 = 0 ∧ v = 21) (Finset.range 27)).card = 1 := by
  decide

/-- The paired Foot progression and its slope factorization
`419904 = 2^6 * 3^8`. -/
def f (t : ℕ) : ℕ := 463762 + 419904 * t

theorem f_slope : (419904 : ℕ) = 2 ^ 6 * 3 ^ 8 := by norm_num

theorem f_mod64 (t : ℕ) : f t % 64 = 18 := by
  unfold f
  have h : 419904 * t % 64 = 0 := by
    rw [show 419904 * t = 64 * (6561 * t) by ring]
    simp
  omega

/-- Gate form residue: every gate value is 2098 mod 2304. -/
theorem gate_mod2304 (t : ℕ) : (5211442 + 4718592 * t) % 2304 = 2098 := by
  have h : 4718592 * t % 2304 = 0 := by
    rw [show 4718592 * t = 2304 * (2048 * t) by ring]
    simp
  omega

/-- Not Raised, with the Raised residue exclusion as an explicit
hypothesis (concrete Raised identification unproved here). -/
theorem not_raised {Raised : ℕ → Prop} {e : ℕ}
    (hexcl : ∀ n, Raised n → n % 2304 ≠ 2098)
    (he : e % 2304 = 2098) : ¬ Raised e :=
  fun hr => hexcl e hr he

/-- StratifiedFootprints-rank price 1 via ExtraCheap congruence,
labelled by that rank only; no MiddleFootprints Paid claim.
The ExtraCheap identification is an explicit hypothesis. -/
theorem stratified_price_one {ExtraCheap : ℕ → Prop}
    {priceStratified : ℕ → ℕ} {e : ℕ}
    (hprice : ∀ n, ExtraCheap n → priceStratified n = 1)
    (he : ExtraCheap e) : priceStratified e = 1 :=
  hprice e he

/-- Zero Foot-witness candidates, packaged: if every catalogue
gate fails the candidate predicate (the enumeration hypothesis
of Class2CalledZeroFootRank), no catalogue gate is a candidate. -/
theorem zero_foot_candidates {Gate : Type*} {catalogue : Finset Gate}
    {candidate : Gate → Prop}
    (hzero : ∀ g ∈ catalogue, ¬ candidate g) :
    ¬ ∃ g ∈ catalogue, candidate g := by
  rintro ⟨g, hg, hc⟩
  exact hzero g hg hc

end CollatzConjecture.Class2Q20HelperSupplement
