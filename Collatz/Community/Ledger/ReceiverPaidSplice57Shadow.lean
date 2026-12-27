import Collatz.Community.Ledger.SparseLinearLiftAudit

/-! Receiver Paid splice extension o57-59, with o60-70 shadow interfaces.

Formalizes lean-dcda99a8e573 (source notes n-0169365437, n-ad36b453ef,
n-dab7b0b36c) as explicit-hypothesis theorems over the landed
`SparseLinearLiftAudit.paid_exact` (Link + oorWitness + phase
`2^77 ∣ tower k` gives `Paid (buyer k)` with both `Small` conclusions,
both `S` conclusions and the price inequality).

What is proved here, unconditionally: the decimal c* inputs at
o57-59 exceed -2 (hence -10/3); the shadow step
`(3*c/2+1)/4 > -1` is equivalent to `c > -10/3`; the rational input
`c ≥ -2.6198` at o60-70 therefore also gives `c > -10/3`; the finite
bounds `(3/2)^62 < 82729054614` and `(3/2)^73 < 7155861248803`, so an
integer `pL < (3/2)^(o+3)` satisfies `pL ≤ 82729054613` for `o ≤ 59`
and `pL ≤ 7155861248803` for `o ≤ 70`; and the guard arithmetic
`gOor ∈ {158,161,163}`, `H ≤ 601` gives `G ≤ 841`, while the
conditional attainable bound `H ≤ 480` gives `G ≤ 720`.

What remains explicit hypotheses, because no landed definitions for
the receiver template `(a,n,w)` and its odd count `o`, the cylinder
`C(1,11)`, the shadow integer `pL`, the extremal `c*`, the margin
predicate, or the shell/gross counts exist in the ledger, and the
cited worker scratch `rec5759/REPORT_REC5759.md` section 4 is not in
the research notes: the template `Link` at the actual buyer, the
forcing of `oorWitness (buyer k)` at `gOor ≤ G` (158/161/163 at
o57-59; a value in [166,194] at o60-70), the phase, the price, the
identification of the class parameter `k0` with the `Link` template,
the margin equivalence at `k0`, membership of `k0` in the class
predicate, the gross value inside `C`, the recagg bound
`pL < (3/2)^(o+3)`, and the per-template `c*` lower bounds. No exact
union inside `C(1,11)` is claimed, and no uniform worst-`G` bound at
o60-70 is claimed. -/
namespace CollatzConjecture.ReceiverPaidSplice57Shadow

open SparseReverseBlocks SparseLinearGate SparseLinearPath
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
set_option maxRecDepth 30000

/-- The three decimal c* inputs at o57, o58, o59 are all above -2
(the o59 gap is `0.000124898845`). These decimals are the exact
rational inputs named in the goal; the extremal-c* computation that
produces them is not formalized here. -/
theorem cstar_o57_59_gt_neg_two :
    (-2 : ℚ) < -1911815881341 / 1000000000000 ∧
    (-2 : ℚ) < -1872192237782 / 1000000000000 ∧
    (-2 : ℚ) < -1999875102155 / 1000000000000 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- Hence all three inputs are also above -10/3. -/
theorem cstar_o57_59_gt_neg_ten_thirds :
    (-10 / 3 : ℚ) < -1911815881341 / 1000000000000 ∧
    (-10 / 3 : ℚ) < -1872192237782 / 1000000000000 ∧
    (-10 / 3 : ℚ) < -1999875102155 / 1000000000000 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- Shadow step: `(3*c/2+1)/4 > -1` holds iff `c > -10/3`. This is
the exact equivalence behind the o60-70 tail treatment in
n-0169365437 (forced parities E,O,E; the third shadow value clears
-1 exactly past -10/3). -/
theorem shadow_step_gt_neg_one_iff {c : ℚ} :
    (3 * c / 2 + 1) / 4 > -1 ↔ -10 / 3 < c := by
  constructor <;> intro h <;> linarith

/-- o60-70 interface arithmetic: a template value `c ≥ -2.6198`
(the exact extremal lower bound named in n-0169365437) satisfies
`c > -10/3`, so its shadow reaches the third step. The per-template
extremal bound itself remains a hypothesis of the main theorem. -/
theorem neg_ten_thirds_lt_of_ge_o60_70 {c : ℚ}
    (hc : -26198 / 10000 ≤ c) : (-10 / 3 : ℚ) < c := by
  linarith

theorem one_le_three_half_pow (d : ℕ) : (1 : ℚ) ≤ (3 / 2) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    linarith

theorem three_half_pow_mono {m n : ℕ} (h : m ≤ n) :
    (3 / 2 : ℚ) ^ m ≤ (3 / 2) ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have h1 := one_le_three_half_pow d
  have hpos : (0 : ℚ) ≤ (3 / 2) ^ m := by positivity
  calc (3 / 2 : ℚ) ^ m = (3 / 2) ^ m * 1 := by ring
    _ ≤ (3 / 2) ^ m * (3 / 2) ^ d := mul_le_mul_of_nonneg_left h1 hpos

/-- Finite verification bound at o57-59: `(3/2)^62` is just above
82729054613, so an integer strictly below it is at most
82729054613. -/
theorem pow_three_half_62_lt : (3 / 2 : ℚ) ^ 62 < 82729054614 := by
  norm_num

/-- Finite verification bound at o60-70: `(3/2)^73` is just below
7155861248803. -/
theorem pow_three_half_73_lt : (3 / 2 : ℚ) ^ 73 < 7155861248803 := by
  norm_num

/-- From the recagg shadow bound `pL < (3/2)^(o+3)` (an explicit
hypothesis at every use site; the shadow construction itself is not
landed) and `o ≤ 59`, get `pL ≤ 82729054613`. -/
theorem pL_le_of_o_le_59 {pL o : ℕ} (ho : o ≤ 59)
    (h : (pL : ℚ) < (3 / 2) ^ (o + 3)) : pL ≤ 82729054613 := by
  have h1 : (pL : ℚ) < (3 / 2 : ℚ) ^ 62 :=
    lt_of_lt_of_le h (three_half_pow_mono (by omega))
  have h3 : (pL : ℚ) < 82729054614 := lt_trans h1 pow_three_half_62_lt
  have h4 : pL < 82729054614 := by exact_mod_cast h3
  omega

/-- From `pL < (3/2)^(o+3)` and `o ≤ 70`, get
`pL ≤ 7155861248803`. -/
theorem pL_le_of_o_le_70 {pL o : ℕ} (ho : o ≤ 70)
    (h : (pL : ℚ) < (3 / 2) ^ (o + 3)) : pL ≤ 7155861248803 := by
  have h1 : (pL : ℚ) < (3 / 2 : ℚ) ^ 73 :=
    lt_of_lt_of_le h (three_half_pow_mono (by omega))
  have h3 : (pL : ℚ) < 7155861248803 := lt_trans h1 pow_three_half_73_lt
  have h4 : pL < 7155861248803 := by exact_mod_cast h3
  omega

/-- Guard arithmetic, unconditional form: with
`gOor ∈ {158,161,163}` (o57-59), the joint bound `H ≤ 601` in
`G ≤ gOor + (H+77)` gives worst `G ≤ 841`. -/
theorem guard_le_841 {G gOor H : ℕ}
    (hg : gOor = 158 ∨ gOor = 161 ∨ gOor = 163) (hH : H ≤ 601)
    (hG : G ≤ gOor + (H + 77)) : G ≤ 841 := by
  rcases hg with rfl | rfl | rfl <;> omega

/-- Guard arithmetic, conditional form: under the attainable bound
`H ≤ 480` (an explicit hypothesis; extending attainable `H < 480`
to o57-59 is recorded as not done in n-0169365437), the same shape
gives `G ≤ 720` (o57: 715, o58: 718, o59: 720). -/
theorem guard_le_720 {G gOor H : ℕ}
    (hg : gOor = 158 ∨ gOor = 161 ∨ gOor = 163) (hH : H ≤ 480)
    (hG : G ≤ gOor + (H + 77)) : G ≤ 720 := by
  rcases hg with rfl | rfl | rfl <;> omega

/-- Paid splice extension at o57-59. Every receiver-side input that
has no landed definition is an explicit hypothesis: `hLink` is the
template bridge at the actual buyer, `hOorForced` is oorWitness
forced once `gOor ≤ G` with `gOor ∈ {158,161,163}`, `hPhase` is the
phase, `hPrice` is the price rechecked at the actual buyer,
`hcstar` is the per-template bound `c* > -2`, `hpL` is the recagg
shadow bound, `hMargin`/`hInC` are the margin equivalence and class
membership at the class parameter `k0` (whose identification with
the `Link` template at `buyer k` is a remaining unproved link, not
asserted here), and `hGross` records the inside-`C` gross value at
o57-59. The conclusion is the landed `paid_exact` assembly plus the
proved arithmetic consequences `G ≤ gOor + (H+77)`, `G ≤ 841` under
`H ≤ 601`, `pL ≤ 82729054613`, and `cstar > -10/3`; no exact union
inside `C(1,11)` is claimed. -/
theorem paid_splice_o57_59 {o G gOor H k k0 d q z w v pL : ℕ}
    {cstar grossC : ℚ} {Margin InC : ℕ → Prop}
    (ho : o = 57 ∨ o = 58 ∨ o = 59)
    (hgOor : gOor = 158 ∨ gOor = 161 ∨ gOor = 163)
    (hGge : gOor ≤ G) (hH : H ≤ 601) (hGub : G ≤ gOor + (H + 77))
    (hLink : Link k d q z w v)
    (hOorForced : gOor ≤ G → oorWitness (buyer k))
    (hPhase : 2 ^ 77 ∣ tower k) (hPrice : V (buyer v) < V (buyer k))
    (hcstar : (-2 : ℚ) < cstar) (hpL : (pL : ℚ) < (3 / 2) ^ (o + 3))
    (hMargin : Margin k0 ↔ k0 % 3 ^ 11 = 1) (hMarginAt : Margin k0)
    (hInC : InC k0)
    (hGross : grossC = 54870048679 / 10 ^ 18) :
    Paid (buyer k) ∧ Small (buyer k) ∧ Small (buyer v) ∧
      S (buyer k) ∧ S (buyer v) ∧ V (buyer v) < V (buyer k) ∧
      G ≤ gOor + (H + 77) ∧ G ≤ 841 ∧ pL ≤ 82729054613 ∧
      (-10 / 3 : ℚ) < cstar ∧ k0 % 3 ^ 11 = 1 ∧ Margin k0 ∧ InC k0 ∧
      grossC = 54870048679 / 10 ^ 18 := by
  have ho59 : o ≤ 59 := by rcases ho with rfl | rfl | rfl <;> omega
  have hOor : oorWitness (buyer k) := hOorForced hGge
  obtain ⟨paid, _, sk, sv, _, _, _, _, _, ss1, ss2, _⟩ :=
    SparseLinearLiftAudit.paid_exact hLink hOor hPhase
  exact ⟨paid, sk, sv, ss1, ss2, hPrice, hGub,
    guard_le_841 hgOor hH hGub, pL_le_of_o_le_59 ho59 hpL,
    by linarith, hMargin.mp hMarginAt, hMarginAt, hInC, hGross⟩

/-- Conditional form at o57-59: under the attainable bound
`H ≤ 480`, the guard improves to `G ≤ 720`; all other hypotheses
and conclusions are as in `paid_splice_o57_59`. The attainability
hypothesis is explicit and is not discharged here. -/
theorem paid_splice_o57_59_cond720 {o G gOor H k k0 d q z w v pL : ℕ}
    {cstar grossC : ℚ} {Margin InC : ℕ → Prop}
    (ho : o = 57 ∨ o = 58 ∨ o = 59)
    (hgOor : gOor = 158 ∨ gOor = 161 ∨ gOor = 163)
    (hGge : gOor ≤ G) (hH : H ≤ 480) (hGub : G ≤ gOor + (H + 77))
    (hLink : Link k d q z w v)
    (hOorForced : gOor ≤ G → oorWitness (buyer k))
    (hPhase : 2 ^ 77 ∣ tower k) (hPrice : V (buyer v) < V (buyer k))
    (hcstar : (-2 : ℚ) < cstar) (hpL : (pL : ℚ) < (3 / 2) ^ (o + 3))
    (hMargin : Margin k0 ↔ k0 % 3 ^ 11 = 1) (hMarginAt : Margin k0)
    (hInC : InC k0)
    (hGross : grossC = 54870048679 / 10 ^ 18) :
    Paid (buyer k) ∧ Small (buyer k) ∧ Small (buyer v) ∧
      S (buyer k) ∧ S (buyer v) ∧ V (buyer v) < V (buyer k) ∧
      G ≤ 720 ∧ pL ≤ 82729054613 ∧ (-10 / 3 : ℚ) < cstar ∧
      k0 % 3 ^ 11 = 1 ∧ Margin k0 ∧ InC k0 ∧
      grossC = 54870048679 / 10 ^ 18 := by
  obtain ⟨paid, sk, sv, ss1, ss2, hPrice', hGub', _,
    hpL', hc', hMod', hMargin', hInC', hGross'⟩ :=
    paid_splice_o57_59 ho hgOor hGge (by omega) hGub hLink hOorForced
      hPhase hPrice hcstar hpL hMargin hMarginAt hInC hGross
  exact ⟨paid, sk, sv, ss1, ss2, hPrice',
    guard_le_720 hgOor hH hGub', hpL', hc', hMod', hMargin', hInC', hGross'⟩

/-- Shadow interface at o60-70: per-template existence only. The
hypotheses are the o60-70 analogues: `gOor` in [166,194] forced at
`gOor ≤ G`, `cstar ≥ -2.6198` (hence `cstar > -10/3` and the shadow
step clears -1 by `shadow_step_gt_neg_one_iff`), and the recagg
bound `pL < (3/2)^(o+3)` giving `pL ≤ 7155861248803`. No uniform
worst-`G` bound at o60-70 is claimed (n-0169365437 records this as
open, needing an `H` cap beyond the decade records). -/
theorem paid_splice_o60_70_shadow {o G gOor k k0 d q z w v pL : ℕ}
    {cstar : ℚ} {Margin InC : ℕ → Prop}
    (ho : 60 ≤ o ∧ o ≤ 70)
    (hgOor : 166 ≤ gOor ∧ gOor ≤ 194) (hGge : gOor ≤ G)
    (hLink : Link k d q z w v)
    (hOorForced : gOor ≤ G → oorWitness (buyer k))
    (hPhase : 2 ^ 77 ∣ tower k) (hPrice : V (buyer v) < V (buyer k))
    (hcstar : -26198 / 10000 ≤ cstar)
    (hpL : (pL : ℚ) < (3 / 2) ^ (o + 3))
    (hMargin : Margin k0 ↔ k0 % 3 ^ 11 = 1) (hMarginAt : Margin k0)
    (hInC : InC k0) :
    Paid (buyer k) ∧ Small (buyer k) ∧ Small (buyer v) ∧
      S (buyer k) ∧ S (buyer v) ∧ V (buyer v) < V (buyer k) ∧
      gOor ≤ 194 ∧ 166 ≤ G ∧ pL ≤ 7155861248803 ∧
      (-10 / 3 : ℚ) < cstar ∧ (3 * cstar / 2 + 1) / 4 > -1 ∧
      k0 % 3 ^ 11 = 1 ∧ Margin k0 ∧ InC k0 := by
  have hOor : oorWitness (buyer k) := hOorForced hGge
  obtain ⟨paid, _, sk, sv, _, _, _, _, _, ss1, ss2, _⟩ :=
    SparseLinearLiftAudit.paid_exact hLink hOor hPhase
  have hc3 : (-10 / 3 : ℚ) < cstar := neg_ten_thirds_lt_of_ge_o60_70 hcstar
  exact ⟨paid, sk, sv, ss1, ss2, hPrice, hgOor.2,
    by omega, pL_le_of_o_le_70 ho.2 hpL, hc3,
    shadow_step_gt_neg_one_iff.mpr hc3, hMargin.mp hMarginAt, hMarginAt, hInC⟩

#print axioms cstar_o57_59_gt_neg_two
#print axioms shadow_step_gt_neg_one_iff
#print axioms pL_le_of_o_le_59
#print axioms pL_le_of_o_le_70
#print axioms guard_le_841
#print axioms guard_le_720
#print axioms paid_splice_o57_59
#print axioms paid_splice_o57_59_cond720
#print axioms paid_splice_o60_70_shadow

end CollatzConjecture.ReceiverPaidSplice57Shadow
