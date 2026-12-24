import Collatz.Community.Ledger.EPeakDcThresholdsExt322

-- Good Kept 2-adic Paid, open share zero (abstract core).
-- Good/Kept/Merged/Paid/Open are caller predicates; the 2-adic/CRT
-- identification and ShieldFloor measure are NOT claimed here.
-- Both open steps remain open. Collatz not proved.

namespace CollatzConjecture.GoodKeptPaid

/-- Interface: every Good Kept Merged parameter is Paid at every
weight, and no Good Kept parameter is Open (open share zero). -/
structure GoodKeptRule (Good Kept Merged Open : ℕ → Prop)
    (Paid : ℕ → ℕ → Prop) : Prop where
  paid_all_weights : ∀ h w : ℕ, Good h → Kept h → Merged h → Paid h w
  open_share_zero : ∀ h : ℕ, Good h → Kept h → ¬ Open h

theorem paid_of_good_kept {Good Kept Merged Open : ℕ → Prop}
    {Paid : ℕ → ℕ → Prop} (h : GoodKeptRule Good Kept Merged Open Paid)
    {x w : ℕ} (hg : Good x) (hk : Kept x) (hm : Merged x) : Paid x w :=
  h.paid_all_weights x w hg hk hm

theorem not_open_of_good_kept {Good Kept Merged Open : ℕ → Prop}
    {Paid : ℕ → ℕ → Prop} (h : GoodKeptRule Good Kept Merged Open Paid)
    {x : ℕ} (hg : Good x) (hk : Kept x) : ¬ Open x :=
  h.open_share_zero x hg hk

/-- Contrapositive: an Open parameter is not both Good and Kept. -/
theorem not_good_and_kept_of_open {Good Kept Merged Open : ℕ → Prop}
    {Paid : ℕ → ℕ → Prop} (h : GoodKeptRule Good Kept Merged Open Paid)
    {x : ℕ} (ho : Open x) : ¬ (Good x ∧ Kept x) :=
  fun hgk => h.open_share_zero x hgk.1 hgk.2 ho

/-- No CRT shortcut needed at the interface level: Paid at weight `w`
and at weight `w + d` both follow from the same Good Kept Merged
hypotheses, with no congruence condition on `x`. -/
theorem paid_two_weights {Good Kept Merged Open : ℕ → Prop}
    {Paid : ℕ → ℕ → Prop} (h : GoodKeptRule Good Kept Merged Open Paid)
    {x w d : ℕ} (hg : Good x) (hk : Kept x) (hm : Merged x) :
    Paid x w ∧ Paid x (w + d) :=
  ⟨h.paid_all_weights x w hg hk hm,
   h.paid_all_weights x (w + d) hg hk hm⟩

end CollatzConjecture.GoodKeptPaid
