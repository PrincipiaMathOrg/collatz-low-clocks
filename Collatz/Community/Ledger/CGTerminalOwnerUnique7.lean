import Collatz.Community.Ledger.CGSevenRowTerminal

/-! Correction and repair of the terminal-owner uniqueness hypothesis
of `CGSevenRowTerminal` (notes n-2d3dd0019b, n-43c0fecfba).
`terminal h c` depends on `h` only through `pick (h / 8)` and the
bound `c ≤ fee * parent h`, so it is monotone within a block
`h / 8 = const`, and on row C the fee slack is so large that
`terminal (hC t - 1) (cC t)` also holds: the unrestricted
`TerminalOwnerUnique (cC t)` is therefore false, and the conditional
necessity of `CGSevenRowTerminal` cannot be discharged as stated.
The Discounted witness, however, always has `h % 8 = 7`, so the
repaired hypothesis `TerminalOwnerUnique7` restricts to such owners;
under it the same necessity and both restricted iff statements hold
on `SevenRow`. Whether `TerminalOwnerUnique7` itself holds, the
necessity projection over all 71 forms, and the full two iff
statements remain open; no claim that an unpaid-row witness is
satisfiable. -/
namespace CollatzConjecture.CGTerminalOwnerUnique7
open Row314BatchPointed (Discounted weight)

/-- `terminal` is monotone in the owner within one `h / 8` block:
the pick and `Used` data are unchanged and `parent` grows. -/
theorem terminal_block_mono {h h' c : ℕ} (hle : h ≤ h')
    (hdiv : h' / 8 = h / 8)
    (term : Row314CostedPointed.terminal h c) :
    Row314CostedPointed.terminal h' c := by
  obtain ⟨z, hpick, hused, hbound⟩ := term
  refine ⟨z, ?_, hused, ?_⟩
  · rw [hdiv]; exact hpick
  · refine le_trans hbound (Nat.mul_le_mul_left _ ?_)
    show 82 + 288 * h ≤ 82 + 288 * h'
    omega

/-- Row C terminal also holds at the predecessor owner `hC t - 1`:
same `h / 8` block, and the fee slack absorbs the loss. -/
theorem terminal_pred_C (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hC t - 1)
      (CGRowArithmetic.cC t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := CGTerminal.pick_C t
  have hclaim : z.claim = ⟨⟨18696754, 26873856⟩,
      795399738544314765787516573461991012808018622103819163152⟩ := by
    obtain ⟨z2, hp2, hh, -, -⟩ :=
      Row314CompFiveLocate.pick_spec (CGWholeClassMergers.hC t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, CGTerminal.header4687_C] at hh
    exact Option.some.inj hh.symm
  have hmod : CGWholeClassMergers.hC t % 8 = 7 :=
    (CGRowArithmetic.row_C t).2.2.2.1
  refine ⟨z, ?_, ?_, ?_⟩
  · have hdiv : (CGWholeClassMergers.hC t - 1) / 8 =
        CGWholeClassMergers.hC t / 8 := by omega
    rw [hdiv]; exact hpick
  · rw [hindex, hparam]
    exact CGTerminal.used_C t
  · rw [hclaim]
    have hh : CGWholeClassMergers.hC t =
        7 + 8 * (603430688469994037762 + 840479776858391445504 * t) := by
      simp only [CGWholeClassMergers.hC]
      ring
    have e : 795399738544314765787516573461991012808018622103819163152 *
        Row314CommonRank.parent (CGWholeClassMergers.hC t - 1) =
        CGRowArithmetic.cC t +
          (1105847681676247554881187333839780572091540508814886577591158183877870492020895630 +
            1540264077538441509300808112237120964183456983644674035798898264513959290271170560 * t) := by
      have hh1 : CGWholeClassMergers.hC t - 1 =
          6 + 8 * (603430688469994037762 + 840479776858391445504 * t) := by
        rw [hh]; omega
      rw [hh1]
      simp only [Row314CommonRank.parent, CGRowArithmetic.cC,
        CGRowArithmetic.wC]
      ring
    rw [e]
    exact Nat.le_add_right _ _

/-- The unrestricted uniqueness hypothesis is false on row C. -/
theorem not_terminalOwnerUnique_cC (t : ℕ) :
    ¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cC t) := by
  intro uniq
  have heq := uniq.2.2.1 (CGWholeClassMergers.hC t - 1) t
    (terminal_pred_C t) rfl
  have hmod : CGWholeClassMergers.hC t % 8 = 7 :=
    (CGRowArithmetic.row_C t).2.2.2.1
  omega

/-- Repaired uniqueness: only owners with `h % 8 = 7` (as every
Discounted witness has) must equal the matching row owner. -/
def TerminalOwnerUnique7 (c : ℕ) : Prop :=
  (∀ h t, h % 8 = 7 → Row314CostedPointed.terminal h c →
    c = CGSixRowPriceIff.cA t → h = ABWholeClassMergers.hA t) ∧
  (∀ h t, h % 8 = 7 → Row314CostedPointed.terminal h c →
    c = CGSixRowPriceIff.cB t → h = ABWholeClassMergers.hB t) ∧
  (∀ h t, h % 8 = 7 → Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cC t → h = CGWholeClassMergers.hC t) ∧
  (∀ h t, h % 8 = 7 → Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cD t → h = CGWholeClassMergers.hD t) ∧
  (∀ h t, h % 8 = 7 → Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cE t → h = CGWholeClassMergers.hE t) ∧
  (∀ h t, h % 8 = 7 → Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cF t → h = CGWholeClassMergers.hF t) ∧
  (∀ h t, h % 8 = 7 → Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cG t → h = CGWholeClassMergers.hG t)

/-- The old hypothesis implies the repaired one (but is false on
row C, so this direction is not the useful one). -/
theorem terminalOwnerUnique7_of_unique {c : ℕ}
    (uniq : CGSevenRowTerminal.TerminalOwnerUnique c) :
    TerminalOwnerUnique7 c :=
  ⟨fun h t _ => uniq.1 h t, fun h t _ => uniq.2.1 h t,
    fun h t _ => uniq.2.2.1 h t, fun h t _ => uniq.2.2.2.1 h t,
    fun h t _ => uniq.2.2.2.2.1 h t, fun h t _ => uniq.2.2.2.2.2.1 h t,
    fun h t _ => uniq.2.2.2.2.2.2 h t⟩

/-- Conditional necessity on the seven rows under the repaired
hypothesis: Discounted plus `TerminalOwnerUnique7` gives an unpaid
C-G witness. Rows A/B are excluded since their owners are Paid. -/
theorem unpaidRow_of_discounted_sevenRow_of_unique7 {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (disc : Discounted c)
    (uniq : TerminalOwnerUnique7 c) :
    CGWitnessSufficiency.UnpaidRow c w := by
  obtain ⟨-, h, -, residual, hmod, term, -⟩ :=
    CGSevenRowWitness.discounted_witness disc
  have unpaid_h : ¬ Row314CommonRank.Paid
      CGWitnessSufficiency.stock h :=
    CGSevenRowWitness.not_paid_of_residual residual
  rcases hit with ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ |
    ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩
  · have heq := uniq.1 h t hmod term hc; subst heq
    exact absurd (CGSixRowPriceIff.paid_A_stock t) unpaid_h
  · have heq := uniq.2.1 h t hmod term hc; subst heq
    exact absurd (CGSixRowPriceIff.paid_B_stock t) unpaid_h
  · have heq := uniq.2.2.1 h t hmod term hc; subst heq
    exact Or.inl ⟨t, hc, hw, unpaid_h⟩
  · have heq := uniq.2.2.2.1 h t hmod term hc; subst heq
    exact Or.inr (Or.inl ⟨t, hc, hw, unpaid_h⟩)
  · have heq := uniq.2.2.2.2.1 h t hmod term hc; subst heq
    exact Or.inr (Or.inr (Or.inl ⟨t, hc, hw, unpaid_h⟩))
  · have heq := uniq.2.2.2.2.2.1 h t hmod term hc; subst heq
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hc, hw, unpaid_h⟩)))
  · have heq := uniq.2.2.2.2.2.2 h t hmod term hc; subst heq
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hc, hw, unpaid_h⟩)))

/-- Both restricted iff statements under the repaired hypothesis. -/
theorem price_discounted_unpaid_of_sevenRow_of_unique7 {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (uniq : TerminalOwnerUnique7 c) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c) ∧
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
    (weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w) :=
  ⟨CGSevenRowPriceIff.price_iff_of_sevenRow hit,
    ⟨fun disc => unpaidRow_of_discounted_sevenRow_of_unique7 hit disc uniq,
      CGWitnessSufficiency.discounted_of_unpaidRow⟩,
    (CGSevenRowPriceIff.price_iff_of_sevenRow hit).trans
      ⟨fun disc => unpaidRow_of_discounted_sevenRow_of_unique7 hit disc uniq,
        CGWitnessSufficiency.discounted_of_unpaidRow⟩⟩

#print axioms terminal_block_mono
#print axioms terminal_pred_C
#print axioms not_terminalOwnerUnique_cC
#print axioms unpaidRow_of_discounted_sevenRow_of_unique7
#print axioms price_discounted_unpaid_of_sevenRow_of_unique7

end CollatzConjecture.CGTerminalOwnerUnique7
