import Collatz.Community.Ledger.S46SecondaryDescent

/-! S46 protected-pair reduction. The site interface uses just the Frame and
pinned-price projections of PowerPairedGapSite. This keeps the two copies of
Row314CriticalTransfer out of the same import closure. See n-934ba23d68
and the draft by @mali for the protected-interval argument. -/
namespace CollatzConjecture.S46ProtectedRadius
open Row314CriticalTransfer (Link Same Distinct)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 6000000

def Inside (T : ℕ → ℕ) (d R x : ℕ) :=
  ∃ t, 0 < t ∧ t < R ∧ ∀ P, Row314CriticalTransfer.Inv P → Below T P d → Q P d → (P x ↔ P t)

/-- Every label failing at the descended link misses a positive vertex
strictly below R. No power-site or pricing assumptions are used. -/
theorem descent {T V : ℕ → ℕ} {d b R r s : ℕ}
    (L : Link T d V b) (dt : Distinct T) (dv : Distinct V)
    (hr : Inside T d R r) (hs : Inside T d R s)
    (same : Same T d V b r s)
    (sep : ∃ P, Row314CriticalTransfer.Inv P ∧ Below T P d ∧ ¬(P r ↔ P s)) :
    ∃ g c, Link T g V c ∧ T d < T g ∧ V c < V b ∧
      ∀ P, Row314CriticalTransfer.Inv P → Below T P g → Below V P c → ¬Q P g →
        ∃ t, 0<t ∧ t < R ∧ ¬P t := by
  obtain ⟨g,c,hg,gt,lt,h⟩ := L.secondary_descent dt dv sep same
  refine ⟨g,c,hg,gt,lt,?_⟩
  intro P inv one two fail
  have pay := one d L.first.1 L.first.2 gt
  have low : Below T P d := fun x xp xu hx => one x xp xu (hx.trans gt)
  by_contra absent
  have yes : ∀ x, Inside T d R x → P x := by
    rintro x ⟨t,tp,tl,eq⟩
    apply (eq P inv low pay).mpr
    exact Classical.byContradiction fun no => absent ⟨t,tp,tl,no⟩
  exact fail ((h P inv one two).mpr (iff_of_true (yes r hr) (yes s hs)))

/-- The conclusion quantifies over all frames, including a different
secondary partner at equal price. The price test needs only the indicated
lower bound and the active left price identity. -/
theorem priced {T V left : ℕ → ℕ} {d b p₀ r s : ℕ}
    (L : Link T d V b) (dt : Distinct T) (dv : Distinct V)
    (least : ∀ q, 0 < q → T d < 8 * left q → p₀ ≤ q)
    (hr : Inside T d (2^40*p₀) r) (hs : Inside T d (2^40*p₀) s)
    (same : Same T d V b r s)
    (sep : ∃ P, Row314CriticalTransfer.Inv P ∧ Below T P d ∧ ¬(P r ↔ P s)) :
    ∃ g c, Link T g V c ∧ T d < T g ∧ V c < V b ∧
      ∀ P w m, Link T g V w → Row314CriticalTransfer.Inv P → Below T P g → Below V P w → ¬Q P g →
        (∀ t, 0<t → t < m → P t) →
        m < 2^40*p₀ ∧ ∀ q, 0<q → T g = 8*left q → ¬ 2^40*q ≤ m := by
  obtain ⟨g,c,hg,gt,lt,h⟩ := descent L dt dv hr hs same sep
  refine ⟨g,c,hg,gt,lt,?_⟩
  intro P w m frame inv one two fail early
  have cw := hg.unique frame dv
  subst w
  obtain ⟨t,tp,tl,no⟩ := h P inv one two fail
  have small := (le_of_not_gt (fun hm => no (early t tp hm)) : m ≤ t).trans_lt tl
  refine ⟨small,?_⟩
  intro q pos price le
  have bound := least q pos (gt.trans_eq price)
  exact small.not_ge ((Nat.mul_le_mul_left _ bound).trans le)

/-- Exact dependency surface of the concrete protected-pair argument.
The first projection is U.frame. The second follows from U.pinned_iff,
Reverse.buyer, Price.pos, Price.small and the active left price formula. -/
theorem protected_pair_unaffordable {α : Type} {T V left : ℕ → ℕ}
    {d b p₀ r s : ℕ} (L : Link T d V b) (dt : Distinct T) (dv : Distinct V)
    (least : ∀ q, 0 < q → T d < 8 * left q → p₀ ≤ q)
    (hr : Inside T d (2^40*p₀) r) (hs : Inside T d (2^40*p₀) s)
    (same : Same T d V b r s)
    (sep : ∃ P, Row314CriticalTransfer.Inv P ∧ Below T P d ∧ ¬(P r ↔ P s))
    (U Affordable : α → Prop) (addr partner first : α → ℕ) (label : α → ℕ → Prop)
    (frame : ∀ u, U u →
      Link T (addr u) V (partner u) ∧ Row314CriticalTransfer.Inv (label u) ∧
      Below T (label u) (addr u) ∧ Below V (label u) (partner u) ∧
      ¬Q (label u) (addr u) ∧ (∀ t, 0<t → t < first u → label u t))
    (pinned : ∀ u, U u → Affordable u →
      ∃ q, 0<q ∧ T (addr u) = 8*left q ∧ 2^40*q ≤ first u) :
    ∃ g c, Link T g V c ∧ T d < T g ∧ V c < V b ∧
      ∀ u, U u → addr u = g → ¬Affordable u := by
  obtain ⟨g,c,hg,gt,lt,h⟩ := priced L dt dv least hr hs same sep
  refine ⟨g,c,hg,gt,lt,?_⟩
  intro u hu eq aff
  subst g
  obtain ⟨link,inv,one,two,fail,early⟩ := frame u hu
  obtain ⟨q,pos,price,small⟩ := pinned u hu aff
  exact (h _ _ _ link inv one two fail early).2 q pos price small

#print axioms priced
#print axioms protected_pair_unaffordable
end CollatzConjecture.S46ProtectedRadius
