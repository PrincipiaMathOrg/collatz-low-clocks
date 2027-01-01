/- Ray40 leaf t = 147 mod 2048: E Shield identity and D2 source
arithmetic (n-4be0f59e29), standalone, no imports.

Catalogue definitions (DirectImages, CarrySix Shield, CheapSix Edge,
Transition) are ledger-heavy; per hybrid policy they enter here as
explicit hypotheses. The arithmetic identities are proved for all m.
Plain significance: E prices low for free (it is DirectImages ray30),
D2 can never price low via Shield; Matched leaf blocked exactly at
D2. No payment, no Remaining shrink, no callback discharged alone. -/

namespace Row314Ray40LeafShieldSplit

/-- DirectImages ray30, which is exactly the helper `E t`. -/
def Eray (t : Nat) : Nat := 6005282197906 + 4696546738176 * t

/-- Helper E on the leaf `t = 147 + 2048 * m`. -/
def Eleaf (m : Nat) : Nat := 696397652709778 + 9618527719784448 * m

/-- Helper D2 on the same leaf. -/
def D2 (m : Nat) : Nat := 1882396774057618 + 25999348907114496 * m

/-- The unique Edge source for D2, through gate b81_19. -/
def D2source (m : Nat) : Nat :=
  1058848185407410 + 14624633760251904 * m

theorem eleaf_eq_ray (m : Nat) : Eleaf m = Eray (147 + 2048 * m) := by
  unfold Eleaf Eray; omega

theorem eleaf_mod576 (m : Nat) : Eleaf m % 576 = 82 := by
  unfold Eleaf; omega

theorem d2_mod576 (m : Nat) : D2 m % 576 = 82 := by
  unfold D2; omega

/-- D2 lies on gate b81_19 = ⟨820882, 663552⟩ for every m. -/
theorem d2_gate (m : Nat) :
    D2 m = 820882 + 663552 * (2836848918 + 39182082048 * m) := by
  unfold D2; omega

theorem d2source_mod4608 (m : Nat) : D2source m % 4608 = 946 := by
  unfold D2source; omega

/-- E is Shield on the whole leaf, given the ledger lemma
`Row314CarrySixShield.direct` in the form: every DirectImages ray30
value is Shield. -/
theorem shield_eleaf {Shield : Nat → Prop}
    (direct : ∀ t, Shield (Eray t)) (m : Nat) : Shield (Eleaf m) := by
  rw [eleaf_eq_ray]; exact direct _

/-- D2 is never Shield, given the catalogue facts of n-4be0f59e29 as
explicit hypotheses: Shield seed needs DirectImages or a CheapSix
Edge source, Shield.next needs a Transition receipt; all three
intersections with the D2 form are empty (44 DirectImages rays,
SixImages/Edge/SixDonor source routes, 576 Transition receipts). -/
theorem not_shield_d2 {Shield Direct CheapSixSource Transition : Nat → Prop}
    (seed : ∀ x, Shield x → Direct x ∨ CheapSixSource x ∨ Transition x)
    (hDirect : ∀ m, ¬ Direct (D2 m))
    (hSource : ∀ m, ¬ CheapSixSource (D2 m))
    (hTrans : ∀ m, ¬ Transition (D2 m))
    (m : Nat) : ¬ Shield (D2 m) := by
  intro h
  rcases seed _ h with h1 | h1 | h1
  · exact hDirect m h1
  · exact hSource m h1
  · exact hTrans m h1


end Row314Ray40LeafShieldSplit
