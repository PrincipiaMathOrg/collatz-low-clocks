import Collatz.Community.Ledger.CGTerminalOwnerUnique7

/-! Predecessor-owner terminal witnesses on every row A-G of the
71 binary-slope H1 forms (notes n-2d3dd0019b, n-43c0fecfba),
completing `CGTerminalOwnerUnique7.terminal_pred_C`: every row
owner has `h % 8 = 7`, so `h - 1` lies in the same `h / 8` block
(same pick and `Used` data), and on each row the fee slack absorbs
the loss `288 * fee` in `parent (h - 1) = parent h - 288`, with
affine slack in `t` verified coefficientwise. Hence the
unrestricted `TerminalOwnerUnique` hypothesis is false on all
seven rows, not only row C. The repaired `TerminalOwnerUnique7`
(`h % 8 = 7` owners only) is not touched by these witnesses,
since `h - 1` has residue 6; whether it holds, the necessity
projection over all 71 forms, and the full two iff statements
remain open; no claim that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGTerminalPredAll
open Row314CompFiveLocate (pick pick_spec)

/-- Generic predecessor step: same-block pick/`Used` data plus a
fee bound at `h - 1` gives `terminal (h - 1) c`. -/
theorem terminal_pred_of {h c : ℕ} (fee : ℕ) (hmod : h % 8 = 7)
    {z : Row314EnvelopeLocate.Contact} (hpick : pick (h / 8) = some z)
    (hused : Row314CompFiveGraph.Used z.index z.parameter c)
    (hfee : z.claim.fee = fee)
    (hbound : c ≤ fee * Row314CommonRank.parent (h - 1)) :
    Row314CostedPointed.terminal (h - 1) c := by
  refine ⟨z, ?_, hused, ?_⟩
  · have hdiv : (h - 1) / 8 = h / 8 := by omega
    rw [hdiv]; exact hpick
  · rw [hfee]; exact hbound


theorem hA_mod_eight (t : ℕ) : ABWholeClassMergers.hA t % 8 = 7 := by
  have e : ABWholeClassMergers.hA t = 7 + 8 * (598235477428034412 + 7011906707722862592 * t) := by
    simp only [ABWholeClassMergers.hA]
    ring
  rw [e, Nat.add_mul_mod_self_left]

/-- Row A terminal also holds at the predecessor owner. -/
theorem terminal_pred_A (t : ℕ) :
    Row314CostedPointed.terminal (ABWholeClassMergers.hA t - 1) (CGSixRowPriceIff.cA t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := CGABTerminal.pick_A t
  obtain ⟨fee, hfee, hheader⟩ := CGABTerminal.header1951_A
  have hclaim : z.claim = ⟨⟨57394, 248832⟩, fee⟩ := by
    obtain ⟨z2, hp2, hh, -, -⟩ := pick_spec (ABWholeClassMergers.hA t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, hheader] at hh
    exact Option.some.inj hh.symm
  refine terminal_pred_of fee (hA_mod_eight t) hpick ?_ ?_ ?_
  · rw [hindex, hparam]
    exact CGABTerminal.used_A t
  · rw [hclaim]
  · have e : 2049 * Row314CommonRank.parent (ABWholeClassMergers.hA t - 1) =
        CGSixRowPriceIff.cA t + (1378334539994190696320 + 16155433054593475411968 * t) := by
      have hh1 : ABWholeClassMergers.hA t - 1 = 4785883819424275302 + 56095253661782900736 * t := by
        simp only [ABWholeClassMergers.hA]
        omega
      rw [hh1]
      simp only [Row314CommonRank.parent, CGSixRowPriceIff.cA, CGSixRowPriceIff.wA]
      ring
    refine le_trans ?_ (Nat.mul_le_mul_right _ hfee)
    rw [e]
    exact Nat.le_add_right _ _


theorem hB_mod_eight (t : ℕ) : ABWholeClassMergers.hB t % 8 = 7 := by
  have e : ABWholeClassMergers.hB t = 7 + 8 * (35550401748506547633 + 118192468620711297024 * t) := by
    simp only [ABWholeClassMergers.hB]
    ring
  rw [e, Nat.add_mul_mod_self_left]

/-- Row B terminal also holds at the predecessor owner. -/
theorem terminal_pred_B (t : ℕ) :
    Row314CostedPointed.terminal (ABWholeClassMergers.hB t - 1) (CGSixRowPriceIff.cB t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := CGABTerminal.pick_B t
  obtain ⟨fee, hfee, hheader⟩ := CGABTerminal.header4229_B
  have hclaim : z.claim = ⟨⟨1349938, 1492992⟩, fee⟩ := by
    obtain ⟨z2, hp2, hh, -, -⟩ := pick_spec (ABWholeClassMergers.hB t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, hheader] at hh
    exact Option.some.inj hh.symm
  refine terminal_pred_of fee (hB_mod_eight t) hpick ?_ ?_ ?_
  · rw [hindex, hparam]
    exact CGABTerminal.used_B t
  · rw [hclaim]
  · have e : 9 * Row314CommonRank.parent (ABWholeClassMergers.hB t - 1) =
        CGSixRowPriceIff.cB t + (81908125628559085745936 + 272315447702118828343296 * t) := by
      have hh1 : ABWholeClassMergers.hB t - 1 = 284403213988052381070 + 945539748965690376192 * t := by
        simp only [ABWholeClassMergers.hB]
        omega
      rw [hh1]
      simp only [Row314CommonRank.parent, CGSixRowPriceIff.cB, CGSixRowPriceIff.wB]
      ring
    refine le_trans ?_ (Nat.mul_le_mul_right _ hfee)
    rw [e]
    exact Nat.le_add_right _ _


/-- Row D terminal also holds at the predecessor owner. -/
theorem terminal_pred_D (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hD t - 1) (CGRowArithmetic.cD t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := CGTerminal.pick_D t
  have hclaim : z.claim = ⟨⟨174898, 186624⟩, 22283256476504596343729088608⟩ := by
    obtain ⟨z2, hp2, hh, -, -⟩ := pick_spec (CGWholeClassMergers.hD t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, CGTerminal.header3247_D] at hh
    exact Option.some.inj hh.symm
  refine terminal_pred_of 22283256476504596343729088608 (CGRowArithmetic.row_D t).2.2.2.1 hpick ?_ ?_ ?_
  · rw [hindex, hparam]
    exact CGTerminal.used_D t
  · rw [hclaim]
  · have e : 22283256476504596343729088608 * Row314CommonRank.parent (CGWholeClassMergers.hD t - 1) =
        CGRowArithmetic.cD t + (4756836777419319978755912092874762149389757985827863406 + 5898168864677994413617817647716071940730584140724830208 * t) := by
      have hh1 : CGWholeClassMergers.hD t - 1 = 741219955146796767611070 + 919064635994651045658624 * t := by
        simp only [CGWholeClassMergers.hD]
        omega
      rw [hh1]
      simp only [Row314CommonRank.parent, CGRowArithmetic.cD, CGRowArithmetic.wD]
      ring
    rw [e]
    exact Nat.le_add_right _ _


/-- Row E terminal also holds at the predecessor owner. -/
theorem terminal_pred_E (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hE t - 1) (CGRowArithmetic.cE t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := CGTerminal.pick_E t
  have hclaim : z.claim = ⟨⟨1227826, 1492992⟩, 7017675220724984185245724938506180⟩ := by
    obtain ⟨z2, hp2, hh, -, -⟩ := pick_spec (CGWholeClassMergers.hE t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, CGTerminal.header2083_E] at hh
    exact Option.some.inj hh.symm
  refine terminal_pred_of 7017675220724984185245724938506180 (CGRowArithmetic.row_E t).2.2.2.1 hpick ?_ ?_ ?_
  · rw [hindex, hparam]
    exact CGTerminal.used_E t
  · rw [hclaim]
  · have e : 7017675220724984185245724938506180 * Row314CommonRank.parent (CGWholeClassMergers.hE t - 1) =
        CGRowArithmetic.cE t + (6623857666078755459399646379224364542655397976009102091830 + 6794742647323696484061608641797771367578047800518509592576 * t) := by
      have hh1 : CGWholeClassMergers.hE t - 1 = 3277368225459091357862 + 3361919107433565782016 * t := by
        simp only [CGWholeClassMergers.hE]
        omega
      rw [hh1]
      simp only [Row314CommonRank.parent, CGRowArithmetic.cE, CGRowArithmetic.wE]
      ring
    rw [e]
    exact Nat.le_add_right _ _


/-- Row F terminal also holds at the predecessor owner. -/
theorem terminal_pred_F (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hF t - 1) (CGRowArithmetic.cF t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := CGTerminal.pick_F t
  have hclaim : z.claim = ⟨⟨1227826, 1492992⟩, 7017675220724984185245724938506180⟩ := by
    obtain ⟨z2, hp2, hh, -, -⟩ := pick_spec (CGWholeClassMergers.hF t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, CGTerminal.header2083_F] at hh
    exact Option.some.inj hh.symm
  refine terminal_pred_of 7017675220724984185245724938506180 (CGRowArithmetic.row_F t).2.2.2.1 hpick ?_ ?_ ?_
  · rw [hindex, hparam]
    exact CGTerminal.used_F t
  · rw [hclaim]
  · have e : 7017675220724984185245724938506180 * Row314CommonRank.parent (CGWholeClassMergers.hF t - 1) =
        CGRowArithmetic.cF t + (2094029234529624470025240618025850297603366108996762363446 + 6794742647323696484061608641797771367578047800518509592576 * t) := by
      have hh1 : CGWholeClassMergers.hF t - 1 = 1036088820503380836518 + 3361919107433565782016 * t := by
        simp only [CGWholeClassMergers.hF]
        omega
      rw [hh1]
      simp only [Row314CommonRank.parent, CGRowArithmetic.cF, CGRowArithmetic.wF]
      ring
    rw [e]
    exact Nat.le_add_right _ _


/-- Row G terminal also holds at the predecessor owner. -/
theorem terminal_pred_G (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hG t - 1) (CGRowArithmetic.cG t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := CGTerminal.pick_G t
  have hclaim : z.claim = ⟨⟨2193202, 5971968⟩, 166020759092698546176⟩ := by
    obtain ⟨z2, hp2, hh, -, -⟩ := pick_spec (CGWholeClassMergers.hG t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, CGTerminal.header2449_G] at hh
    exact Option.some.inj hh.symm
  refine terminal_pred_of 166020759092698546176 (CGRowArithmetic.row_G t).2.2.2.1 hpick ?_ ?_ ?_
  · rw [hindex, hparam]
    exact CGTerminal.used_G t
  · rw [hclaim]
  · have e : 166020759092698546176 * Row314CommonRank.parent (CGWholeClassMergers.hG t - 1) =
        CGRowArithmetic.cG t + (389795230972135757467708478063775475974663103661678 + 512564412272625387020732341454912538012931036545024 * t) := by
      have hh1 : CGWholeClassMergers.hG t - 1 = 8152327880527185518461033662 + 10719969914241609796562190336 * t := by
        simp only [CGWholeClassMergers.hG]
        omega
      rw [hh1]
      simp only [Row314CommonRank.parent, CGRowArithmetic.cG, CGRowArithmetic.wG]
      ring
    rw [e]
    exact Nat.le_add_right _ _


/-- The unrestricted uniqueness hypothesis is false on row A. -/
theorem not_terminalOwnerUnique_cA (t : ℕ) :
    ¬ CGSevenRowTerminal.TerminalOwnerUnique (CGSixRowPriceIff.cA t) := by
  intro uniq
  have heq := uniq.1 (ABWholeClassMergers.hA t - 1) t (terminal_pred_A t) rfl
  have hmod : ABWholeClassMergers.hA t % 8 = 7 := hA_mod_eight t
  omega


/-- The unrestricted uniqueness hypothesis is false on row B. -/
theorem not_terminalOwnerUnique_cB (t : ℕ) :
    ¬ CGSevenRowTerminal.TerminalOwnerUnique (CGSixRowPriceIff.cB t) := by
  intro uniq
  have heq := uniq.2.1 (ABWholeClassMergers.hB t - 1) t (terminal_pred_B t) rfl
  have hmod : ABWholeClassMergers.hB t % 8 = 7 := hB_mod_eight t
  omega


/-- The unrestricted uniqueness hypothesis is false on row D. -/
theorem not_terminalOwnerUnique_cD (t : ℕ) :
    ¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cD t) := by
  intro uniq
  have heq := uniq.2.2.2.1 (CGWholeClassMergers.hD t - 1) t (terminal_pred_D t) rfl
  have hmod : CGWholeClassMergers.hD t % 8 = 7 := (CGRowArithmetic.row_D t).2.2.2.1
  omega


/-- The unrestricted uniqueness hypothesis is false on row E. -/
theorem not_terminalOwnerUnique_cE (t : ℕ) :
    ¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cE t) := by
  intro uniq
  have heq := uniq.2.2.2.2.1 (CGWholeClassMergers.hE t - 1) t (terminal_pred_E t) rfl
  have hmod : CGWholeClassMergers.hE t % 8 = 7 := (CGRowArithmetic.row_E t).2.2.2.1
  omega


/-- The unrestricted uniqueness hypothesis is false on row F. -/
theorem not_terminalOwnerUnique_cF (t : ℕ) :
    ¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cF t) := by
  intro uniq
  have heq := uniq.2.2.2.2.2.1 (CGWholeClassMergers.hF t - 1) t (terminal_pred_F t) rfl
  have hmod : CGWholeClassMergers.hF t % 8 = 7 := (CGRowArithmetic.row_F t).2.2.2.1
  omega


/-- The unrestricted uniqueness hypothesis is false on row G. -/
theorem not_terminalOwnerUnique_cG (t : ℕ) :
    ¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cG t) := by
  intro uniq
  have heq := uniq.2.2.2.2.2.2 (CGWholeClassMergers.hG t - 1) t (terminal_pred_G t) rfl
  have hmod : CGWholeClassMergers.hG t % 8 = 7 := (CGRowArithmetic.row_G t).2.2.2.1
  omega


/-- Unrestricted terminal-owner uniqueness fails on every row A-G. -/
theorem not_terminalOwnerUnique_all_rows (t : ℕ) :
    (¬ CGSevenRowTerminal.TerminalOwnerUnique (CGSixRowPriceIff.cA t)) ∧
    (¬ CGSevenRowTerminal.TerminalOwnerUnique (CGSixRowPriceIff.cB t)) ∧
    (¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cC t)) ∧
    (¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cD t)) ∧
    (¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cE t)) ∧
    (¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cF t)) ∧
    (¬ CGSevenRowTerminal.TerminalOwnerUnique (CGRowArithmetic.cG t)) :=
  ⟨not_terminalOwnerUnique_cA t, not_terminalOwnerUnique_cB t,
    CGTerminalOwnerUnique7.not_terminalOwnerUnique_cC t,
    not_terminalOwnerUnique_cD t, not_terminalOwnerUnique_cE t,
    not_terminalOwnerUnique_cF t, not_terminalOwnerUnique_cG t⟩

#print axioms terminal_pred_of
#print axioms terminal_pred_A
#print axioms terminal_pred_B
#print axioms terminal_pred_D
#print axioms terminal_pred_E
#print axioms terminal_pred_F
#print axioms terminal_pred_G
#print axioms not_terminalOwnerUnique_all_rows

end CollatzConjecture.CGTerminalPredAll
