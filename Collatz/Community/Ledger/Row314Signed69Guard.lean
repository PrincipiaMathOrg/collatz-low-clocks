import Collatz.Community.Ledger.Row314SignedTwoParentSection

namespace CollatzConjecture.Row314Signed69Guard
open Row314SignedTwoParentSection (atLine active bands seven pending)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false

def row : Ray := (3961234,37748736)
def buyer (t : ℕ) : ℕ := atLine row t

theorem unmarked (t : ℕ) : ¬Discounted (buyer t) := by
  have eq : buyer t=atLine (3961234,18874368) (2*t) := by unfold buyer row atLine;omega
  rw [eq]
  exact Row314SignedThreeUnmarked.no_discount Extra (3961234,18874368) (by decide +kernel) _

private theorem separated : (bands (3961234,18874368)).all
    (fun s => decide (s ∈ seven) || disjoint s.1 s.2 row)=true := by decide +kernel

theorem support (t : ℕ) (ac : Active old (buyer t)) :
    ∃ s∈seven, ∃ j, buyer t=atLine s j := by
  have eq : buyer t=atLine (3961234,18874368) (2*t) := by unfold buyer row atLine;omega
  rw [eq] at ac
  obtain ⟨s,hs,j,same⟩ := active (r:=(3961234,18874368)) (by decide +kernel) (2*t) ac
  have who := eq.trans same
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp separated s hs) with chosen | away
  · exact ⟨s,of_decide_eq_true chosen,j,who⟩
  · have on : In row (atLine s j) := by rw [←who];unfold buyer In atLine;simp
    exact (disjoint_sound away j on).elim

theorem of_seven (t : ℕ) {P : ℕ → Prop} (iv : Inv P) (below : Below old P (buyer t))
    (carry0 : ∀ j, Below old P (149084295688594+1283918464548864*j) → Q P (149084295688594+1283918464548864*j))
    (carry1 : ∀ j, Below old P (1005029938721170+3851755393646592*j) → Q P (1005029938721170+3851755393646592*j))
    (carry2 : ∀ j, Below old P (1710708054090871186+9983749980331966464*j) → Q P (1710708054090871186+9983749980331966464*j))
    (carry3 : ∀ j, Below old P (292838417441505440146+319479999370622926848*j) → Q P (292838417441505440146+319479999370622926848*j))
    (carry4 : ∀ j, Below old P (147425683963320758674+159739999685311463424*j) → Q P (147425683963320758674+159739999685311463424*j))
    (carry5 : ∀ j, Below old P (8910902742054891922+159739999685311463424*j) → Q P (8910902742054891922+159739999685311463424*j))
    (carry6 : ∀ j, Below old P (9763044123945496978+19967499960663932928*j) → Q P (9763044123945496978+19967499960663932928*j))
    : Q P (buyer t) := by
  classical
  by_contra bad
  have ac : Active old (buyer t) :=
    ⟨⟨by unfold buyer row atLine;omega,by unfold buyer row atLine;omega⟩,P,iv,below,bad⟩
  obtain ⟨s,hs,j,same⟩ := support t ac
  rw [same] at below bad
  change s ∈ [(149084295688594,1283918464548864),(1005029938721170,3851755393646592),(1710708054090871186,9983749980331966464),(292838417441505440146,319479999370622926848),(147425683963320758674,159739999685311463424),(8910902742054891922,159739999685311463424),(9763044123945496978,19967499960663932928)] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad (carry0 j below)
  · exact bad (carry1 j below)
  · exact bad (carry2 j below)
  · exact bad (carry3 j below)
  · exact bad (carry4 j below)
  · exact bad (carry5 j below)
  · exact bad (carry6 j below)

#print axioms unmarked
#print axioms support
#print axioms of_seven
end CollatzConjecture.Row314Signed69Guard
