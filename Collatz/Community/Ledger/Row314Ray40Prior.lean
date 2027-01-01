import Collatz.Community.Ledger.Row314Ray40Contacts
import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

namespace CollatzConjecture.Row314Ray40Prior
open Row314Ray40Contacts (X W)
open Row314Ray40Price (buyer)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314SparseIntersection (Block Member)
open Row314CommonRank (Below)
open OneFamilyChainEndToEnd (label_iterate)
open ThreeLowPairRank (Q)
open private affine_run from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxHeartbeats 16000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

abbrev A (t : ℕ) := 14090772807+11019960576*t
abbrev D (t : ℕ) := 309262503+241864704*t
abbrev R (t : ℕ) := 17833634335+13947137604*t
abbrev J (t : ℕ) := 463893755+362797056*t

theorem hitA (t : ℕ) : shortcutStep^[8] (A t)=X t := by
  unfold A X
  rw [affine_run 8 14090772807 11019960576 t (by decide),
      show shortcutStep^[8] 14090772807=40125677255 by decide +kernel,
      show shortcutSlope 8 14090772807*(11019960576/2^8)=31381059609 by decide +kernel]

theorem hitD (t : ℕ) : shortcutStep^[12] (D t)=W t := by
  unfold D W
  rw [affine_run 12 309262503 241864704 t (by decide),
      show shortcutStep^[12] 309262503=1486136200 by decide +kernel,
      show shortcutSlope 12 309262503*(241864704/2^12)=1162261467 by decide +kernel]

theorem hitR (t : ℕ) : shortcutStep^[2] (R t)=X t := by
  unfold R X
  rw [affine_run 2 17833634335 13947137604 t (by decide),
      show shortcutStep^[2] 17833634335=40125677255 by decide +kernel,
      show shortcutSlope 2 17833634335*(13947137604/2^2)=31381059609 by decide +kernel]

theorem hitJ (t : ℕ) : shortcutStep^[11] (J t)=W t := by
  unfold J W
  rw [affine_run 11 463893755 362797056 t (by decide),
      show shortcutStep^[11] 463893755=1486136200 by decide +kernel,
      show shortcutSlope 11 463893755*(362797056/2^11)=1162261467 by decide +kernel]

variable {t c m y : ℕ} {T : ℕ → ℕ} {P : ℕ → Prop}

theorem contacts (inv : Inv P) (t : ℕ) :
    (P (A t) ↔ P (X t)) ∧ (P (D t) ↔ P (W t)) ∧
    (P (R t) ↔ P (X t)) ∧ (P (J t) ↔ P (W t)) := by
  have a := label_iterate inv 8 (A t)
  have b := label_iterate inv 12 (D t)
  have e := label_iterate inv 2 (R t)
  have f := label_iterate inv 11 (J t)
  rw [hitA] at a
  rw [hitD] at b
  rw [hitR] at e
  rw [hitJ] at f
  exact ⟨a,b,e,f⟩

theorem equivalent (inv : Inv P) (low : Below old P (buyer t)) :
    Q P (buyer t) ↔ (P (A t) ↔ P (D t)) := by
  obtain ⟨a,d,_⟩ := contacts inv t
  rw [a,d,Row314Ray40Contacts.equivalent inv low,
    show 27*W t-145=X t by unfold X W; omega]

theorem gaps (t : ℕ) :
    0<D t ∧ D t<A t ∧ 1917*A t<buyer t ∧ 87381*D t<buyer t ∧
    1515*R t<buyer t ∧ 58254*J t<buyer t ∧ R t%3≠0 ∧ J t%3≠0 := by
  unfold A D R J buyer
  omega

theorem limit (z : Block old (buyer t) T y c m) :
    1917*m<buyer t ∧ c<103*buyer t ∧
    (¬Member old (buyer t) T y c m (X t) → 87381*m<buyer t ∧ c<3*buyer t) := by
  obtain ⟨inv,low,_,_,bad,_⟩ := z.budgets
  obtain ⟨a,d,_⟩ := contacts inv t
  obtain ⟨pos,lt,ac,dc,_⟩ := gaps t
  have q := z.bounds.2.2.2.1
  rcases Row314Ray40Contacts.cases_of_block z with ⟨x,_,_⟩|⟨w,_,_⟩
  · have le := z.cut.least _ (pos.trans lt) (a.mpr x)
    exact ⟨by omega,by omega,fun f => (f x).elim⟩
  have le := z.cut.least _ pos (d.mpr w)
  exact ⟨by omega,by omega,fun _ => ⟨by omega,by omega⟩⟩

/-- A fixed rank may charge an alternative sparse menu differently.
The caller only needs an interval theorem at its own attempted threshold. -/
theorem pay (inv : Inv P) (low : Below old P (buyer t))
    (cash : ∀ z, 0<z → 1917*z<buyer t → (P z ↔ P 1)) : Q P (buyer t) := by
  obtain ⟨p,q,u,_⟩ := gaps t
  exact (equivalent inv low).mpr ((cash (A t) (p.trans q) u).trans
    (cash (D t) p (by omega)).symm)

#print axioms contacts
#print axioms equivalent
#print axioms gaps
#print axioms limit
#print axioms pay
end CollatzConjecture.Row314Ray40Prior
