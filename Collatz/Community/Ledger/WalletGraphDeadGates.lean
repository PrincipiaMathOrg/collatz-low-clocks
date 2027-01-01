import Collatz.Community.Ledger.OriginalWalletGraph

/-! # Wallet graph: dead gates add nothing (per-parent form of n-266366593e, Lemma 1)

In `OriginalWalletGraph`, write `x ~ y` for `Meet x y ∨ (Funded B x ∧ Funded B y)` (`Paid B x y`).
This is an equivalence relation on `ℕ`. Every edge of the original-wallet graph joins `~`-related
endpoints as soon as each earlier sparse gate `c` (`E B c`) is itself a `~`-pair `c ~ 9c-1`: meeting
edges are `~` by definition, the gate edges by hypothesis, and an edge `1 — x` with `Funded B x`
forces `196609 ≤ B`, hence `Funded B 1` (with witness `1`).

So `dead_gates`: if every earlier gate is paid by a direct meeting or by the size lever on both
sides, then reachability `B ⇝ 9B-1` in the wallet graph gives `B ~ 9B-1`, i.e. a direct meeting of
`B` and `9B-1` or the size lever on both. The gates add nothing unless some earlier gate is a
non-`~` pair. This is a reading of the open link `StepOn Residual4`; it proves no link. -/

namespace CollatzConjecture.WalletGraphDeadGates

open CollatzConjecture.OriginalWalletGraph

/-- `x ~ y`: a direct meeting, or the size lever on both sides. -/
def Paid (B x y : ℕ) : Prop := Meet x y ∨ (Funded B x ∧ Funded B y)

theorem paid_refl (B x : ℕ) : Paid B x x := Or.inl (meet_refl x)

theorem paid_symm {B x y : ℕ} (h : Paid B x y) : Paid B y x := by
  rcases h with h | ⟨hx, hy⟩
  · exact Or.inl (meet_symm h)
  · exact Or.inr ⟨hy, hx⟩

theorem paid_trans {B x y z : ℕ} (h1 : Paid B x y) (h2 : Paid B y z) : Paid B x z := by
  rcases h1 with m1 | ⟨fx, fy⟩ <;> rcases h2 with m2 | ⟨fy', fz⟩
  · exact Or.inl (meet_trans m1 m2)
  · exact Or.inr ⟨funded_of_meet m1 fy', fz⟩
  · exact Or.inr ⟨fx, funded_of_meet (meet_symm m2) fy⟩
  · exact Or.inr ⟨fx, fz⟩

/-- If anything is funded, `1` is funded (the size lever gives `196609 ≤ B`). -/
theorem funded_one {B x : ℕ} (h : Funded B x) : Funded B 1 := by
  obtain ⟨y, py, cy, _⟩ := h
  exact ⟨1, Nat.one_pos, by nlinarith, meet_refl 1⟩

theorem edge_paid {B : ℕ}
    (hE : ∀ c, E B c → Paid B c (9*c-1))
    {a b : Vtx B} (h : Edge B a b) : Paid B a.1 b.1 := by
  rcases h with h | ⟨c, ec, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨e1, f⟩ | ⟨e1, f⟩
  · exact Or.inl h
  · rw [e1, e2]; exact hE c ec
  · rw [e1, e2]; exact paid_symm (hE c ec)
  · rw [e1]; exact Or.inr ⟨funded_one f, f⟩
  · rw [e1]; exact Or.inr ⟨f, funded_one f⟩

/-- Reachability in the wallet graph preserves `~` when every earlier gate is a `~`-pair. -/
theorem paid_of_reach {B : ℕ}
    (hE : ∀ c, E B c → Paid B c (9*c-1))
    {a b : Vtx B} (r : Reach B a b) : Paid B a.1 b.1 := by
  induction r with
  | refl => exact paid_refl B _
  | tail _ e ih => exact paid_trans ih (edge_paid hE e)

/-- **Dead gates add nothing** (lean-cdf0dbcdfd18; n-266366593e, Lemma 1 per parent). -/
theorem dead_gates {B : ℕ} (_hB : TriplingMersenneSupport.S B)
    (hE : ∀ c, E B c → (Meet c (9*c-1) ∨ (Funded B c ∧ Funded B (9*c-1)))) :
    Reach B (vB B) (vU B) → (Meet B (9*B-1) ∨ (Funded B B ∧ Funded B (9*B-1))) :=
  fun r => paid_of_reach hE r

#print axioms dead_gates
#print axioms paid_trans

end CollatzConjecture.WalletGraphDeadGates
