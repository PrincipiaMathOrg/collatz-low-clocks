import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314B02HeightSeam
open ThreeHeightSixGateCertificates (Gate)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Active Inv)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def b02 (k : ℕ) := 658+2304*k
def seam (j : ℕ) := 68078103705866386+69331597085638656*j
def owner (j : ℕ) := 41504711907250+42268920643584*j
def y (j : ℕ) := 1326428745228472502+1350851717672992089*j

theorem original_row (j : ℕ) : seam j = b02 (29547788066782+30091839012864*j) := by
  unfold seam b02
  omega

private def ticket : Row314FootOne.Ticket := Row314IndependentOwnOne.replace729_335[1]'(by decide +kernel)
private def g : Gate := Row314FootRank.b2187_674[6]'(by decide +kernel)
private theorem ticket_mem : ticket ∈ Row314IndependentOwnOne.replace729_335 := by
  unfold ticket
  exact List.getElem_mem (by decide +kernel)
private theorem gate_mem : g ∈ Row314FootRank.b2187_674 := by
  unfold g
  exact List.getElem_mem (by decide +kernel)

theorem used (j : ℕ) : CheapSix (owner j) := by
  apply Or.inl
  refine ⟨?_,Row314IndependentOwnOne.replace729_335,
    Row314TwoFamilyIndependentOne.Used.breplace729_335,ticket,ticket_mem,2146+2187*j,?_⟩
  · unfold owner
    omega
  · change 41504711907250+42268920643584*j = 28212729778+19327352832*(2146+2187*j)
    omega

theorem carry (j : ℕ) : Row314CarrySix.Edge (owner j) (seam j) := by
  refine ⟨⟨13184434,10077696⟩,Row314FootRank.b2187_674,Row314CarrySix.Book.b2187_674,
    g,gate_mem,4118471+4194304*j,?_,?_⟩
  · change 41504711907250+42268920643584*j = 13184434+10077696*(4118471+4194304*j)
    omega
  · change 68078103705866386+69331597085638656*j = 21625767442+16529940864*(4118471+4194304*j)
    omega

theorem legacy (j : ℕ) : Row314RebookCompSix.LegacyH1 (seam j) := by
  refine ⟨?_,Row314FootRank.b2187_674,Row314FootRank.CompanionBook.of2187_674,
    (by decide +kernel),g,gate_mem,?_⟩
  · unfold seam
    omega
  · change (68078103705866386+69331597085638656*j)%16529940864 = 21625767442%16529940864
    omega

theorem shield (j : ℕ) : Shield (seam j) :=
  Row314CarrySixShield.Shield.seed (.seed (.inl (legacy j))) (.inr ⟨_,used j,carry j⟩)

theorem retained (j : ℕ) (nd : ¬ Discounted (seam j)) : old (seam j)=Row314CriticalOriginal.L*seam j :=
  Row314CriticalOriginal.at_shield (by unfold seam; omega) (shield j) nd

private theorem label {P : ℕ → Prop} (inv : Inv P) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (ih (shortcutStep x))

theorem arms (j : ℕ) : shortcutStep^[29] (seam j)=3*y j-1 ∧
    shortcutStep^[29] (9*seam j-1)=y j := by
  constructor
  · have w := Row314AffineWordReplay.sound 29 68078103705866386 69331597085638656
      3979286235685417505 4052555153018976267 (by decide +kernel) j
    change shortcutStep^[29] (68078103705866386+69331597085638656*j) = _
    rw [w]
    unfold y
    omega
  · have w := Row314AffineWordReplay.sound 29 612702933352797473 623984373770747904
      1326428745228472502 1350851717672992089 (by decide +kernel) j
    rw [show 9*seam j-1 = 612702933352797473+623984373770747904*j by unfold seam; omega]
    exact w

theorem original_iff (j : ℕ) {P : ℕ → Prop} (inv : Inv P) :
    Q P (seam j) ↔ (P (3*y j-1) ↔ P (y j)) := by
  have l := label inv 29 (seam j)
  have r := label inv 29 (9*seam j-1)
  rw [(arms j).1] at l
  rw [(arms j).2] at r
  exact ⟨fun q => l.symm.trans (q.trans r), fun q => l.trans (q.trans r.symm)⟩

def eligible (h : ℕ) : Prop := h≤14 ∨ h=17
def shell (k h n : ℕ) : Prop := 0<n ∧ n%2=1 ∧ 210+729*k=2^h*n

/-- The remaining certificate obligation is that every actual active buyer has an eligible shell. -/
theorem coverage
    (support : ∀ k, Active old (b02 k) → ∃ h n, eligible h ∧ shell k h n)
    (pay : ∀ k h n, eligible h → shell k h n → ∀ P : ℕ → Prop,
      Inv P → Below old P (b02 k) → Q P (b02 k))
    (k : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (b02 k)) :
    Q P (b02 k) := by
  by_contra bad
  have a : Active old (b02 k) := ⟨⟨by unfold b02; omega, by unfold b02; omega⟩,P,inv,below,bad⟩
  obtain ⟨h,n,hg,sk⟩ := support k a
  exact bad (pay k h n hg sk P inv below)

#print axioms original_row
#print axioms used
#print axioms carry
#print axioms legacy
#print axioms shield
#print axioms retained
#print axioms arms
#print axioms original_iff
#print axioms coverage
end CollatzConjecture.Row314B02HeightSeam
