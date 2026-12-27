import Mathlib

/-!
# Row314CriticalTransfer: abstract core

Part `lean-6067e659f2b4`.  Abstract form of
`below_of_inverted` and `below_of_no_inversion`:
the secondary prefix `Below V P b` follows from the
traded prefix `Below T P d` plus payment of inverted
links, by strong induction on `V e`, given the explicit
interface inputs (existence of a flipped link from a
failing `Q`, and link agreement).  No Collatz-specific
input is used.

Explicit remaining, not proved here: identification of
`Below`/`Q`/`Link`/`Inv`/`Distinct` with the landed
`Row314CommonRank` / `ThreeLowPairRank` definitions,
`exists_link`, `Link.flip`, `Link.agreement`, and the
S46 Gap A link toward `noDivergentOrbit` and
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace CriticalTransferCore

/-- Valid addresses: positive and `1 mod 9`. -/
def Valid (e : ℕ) : Prop := 0 < e ∧ e % 9 = 1

/-- Abstract prefix predicate: `Q` holds at every valid
address strictly below `b` in rank `R`. -/
def Below {Q : (ℕ → Prop) → ℕ → Prop}
    (R : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ e : ℕ, Valid e → R e < R b → Q P e

/-- Prefix transitivity: `Below T P d` restricts to any
`g` with `T g < T d`. -/
theorem below_trans {Q : (ℕ → Prop) → ℕ → Prop}
    {T : ℕ → ℕ} {P : ℕ → Prop} {d g : ℕ}
    (low : Below (Q := Q) T P d) (hg : T g < T d) :
    Below (Q := Q) T P g :=
  fun e he hlt => low e he (lt_trans hlt hg)

/-- Abstract `below_of_inverted`: traded prefix plus
inverted-link payment gives the secondary prefix,
given the link-existence and agreement interfaces. -/
theorem below_of_inverted
    {Q : (ℕ → Prop) → ℕ → Prop}
    {Link : (ℕ → ℕ) → ℕ → (ℕ → ℕ) → ℕ → Prop}
    {T V : ℕ → ℕ} {d b : ℕ} {P : ℕ → Prop}
    (low : Below (Q := Q) T P d)
    (h : ∀ g c : ℕ, Link T g V c → V c < V b →
      T d ≤ T g → Q P c)
    (hLink : ∀ e : ℕ, Valid e → V e < V b → ¬ Q P e →
      ∃ g : ℕ, Link T g V e ∧ Valid g)
    (hAgree : ∀ g e : ℕ, Link T g V e →
      Below (Q := Q) T P g → Below (Q := Q) V P e →
      (Q P g ↔ Q P e)) :
    Below (Q := Q) V P b := by
  have key : ∀ n e : ℕ, V e = n → Valid e → V e < V b →
      Q P e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro e hen he hlt
        by_contra hnot
        obtain ⟨g, hlink, hgvalid⟩ := hLink e he hlt hnot
        by_cases hcase : T d ≤ T g
        · exact hnot (h g e hlink hlt hcase)
        · have hglt : T g < T d := Nat.lt_of_not_le hcase
          have hbelowT : Below (Q := Q) T P g :=
            below_trans low hglt
          have hQg : Q P g := low g hgvalid hglt
          have hbelowV : Below (Q := Q) V P e := by
            intro f hf hflt
            exact ih (V f) (by omega) f rfl hf
              (lt_trans hflt hlt)
          exact hnot ((hAgree g e hlink hbelowT hbelowV).mp hQg)
  intro e he hlt
  exact key (V e) e rfl he hlt

/-- Abstract `below_of_no_inversion`: with no inverted
links, the traded prefix alone gives the secondary
prefix. -/
theorem below_of_no_inversion
    {Q : (ℕ → Prop) → ℕ → Prop}
    {Link : (ℕ → ℕ) → ℕ → (ℕ → ℕ) → ℕ → Prop}
    {T V : ℕ → ℕ} {d b : ℕ} {P : ℕ → Prop}
    (low : Below (Q := Q) T P d)
    (none : ∀ g c : ℕ, Link T g V c → V c < V b →
      T g < T d)
    (hLink : ∀ e : ℕ, Valid e → V e < V b → ¬ Q P e →
      ∃ g : ℕ, Link T g V e ∧ Valid g)
    (hAgree : ∀ g e : ℕ, Link T g V e →
      Below (Q := Q) T P g → Below (Q := Q) V P e →
      (Q P g ↔ Q P e)) :
    Below (Q := Q) V P b :=
  below_of_inverted low
    (fun g c hlink hlt hge =>
      absurd (none g c hlink hlt) (Nat.not_lt.mpr hge))
    hLink hAgree

end CriticalTransferCore
