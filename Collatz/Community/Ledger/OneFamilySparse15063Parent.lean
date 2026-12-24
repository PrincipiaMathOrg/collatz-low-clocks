import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilySparse15063ParentCensus
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.OneFamilySparse15063Direct

namespace CollatzConjecture.OneFamilySparse15063Parent
open TriplingMersenneSupport TriplingOneFamilySparseRequests
open TriplingPaperOccupancyCensus OneFamilyChainEndToEnd
open private row top move cost_le from Collatz.Community.Ledger.OneFamilySparse15063Direct

def buyer (j : ℕ) := 85011850+150994944*j
def issuer (t : ℕ) := 1438623+995328*t
private def p := numericGroup14[11]'(by decide)
private theorem member : survivor ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨p, List.mem_flatten.mpr ⟨numericGroup14, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=14) (show verifiedPackedGroups[14]?=some numericGroup14 from rfl)
  · exact List.getElem_mem (n:=11) (by decide : 11<numericGroup14.length)
  · exact List.mem_of_getElem? (i:=19)
      (show (certifiedReader p.count p.start p.bits)[19]?=some survivor by decide +kernel)

/-- All actual Sparse sources on the whole 20-bit raw population come
from one of the original 18,822 request records, at the indicated cofactor. -/
theorem exact_source (j : ℕ) : S (buyer j) ↔ ∃ t, j=11+8*t ∧
    drops (issuer t) (Nat.size (issuer t)) (issuer t)=false := by
  constructor
  · intro sp
    obtain ⟨r,mem,t,_,eqn,_,live⟩ := sparse_iff.mp sp
    have ok := List.all_eq_true.mp catalogue r mem
    simp only [checkRow,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with rfl | dd
    · refine ⟨t,?_,live⟩
      dsimp [parent,survivor,buyer] at eqn
      omega
    · have dead := OneFamilySparseDeadCylinder.sound dd eqn
      simp_all
  · rintro ⟨t,rfl,alive⟩
    have eqn : buyer (11+8*t)=parent survivor t := by dsimp [buyer,parent,survivor]; omega
    rw [eqn]
    apply sparse_of_request member (by decide : 0<survivor.parentStride)
    · dsimp [parent,survivor]; omega
    · exact alive

theorem early_three : ¬S 537996682 := by
  change ¬S (buyer 3)
  intro hs
  obtain ⟨t,eqn,_⟩ := (exact_source 3).mp hs
  omega

private def lo (j : ℕ) := 1120762+1990656*j
private def hi (j : ℕ) := 11347714+20155392*j

theorem paths (j : ℕ) :
    shortcutStep^[24] (buyer j) = shortcutStep^[13] (lo j) ∧
    shortcutStep^[13] (9*lo j-1) = shortcutStep^[10] (hi j) ∧
    shortcutStep^[10] (9*hi j-1) = shortcutStep^[24] (9*buyer j-1) := by
  unfold buyer lo hi
  rw [top _ _ (by decide : 0<85011850) j,top _ _ (by decide : 0<1120762) j,
      top _ _ (by decide : 0<11347714) j]
  have e₀ := row 85011850 150994944 24 299209 531441 j (by decide +kernel) (by decide +kernel)
  have e₁ := row 1120762 1990656 13 299209 531441 j (by decide +kernel) (by decide +kernel)
  have e₂ := row (9*1120762-1) (9*1990656) 13 2692867 4782969 j (by decide +kernel) (by decide +kernel)
  have e₃ := row 11347714 20155392 10 2692867 4782969 j (by decide +kernel) (by decide +kernel)
  have e₄ := row (9*11347714-1) (9*20155392) 10 24235793 43046721 j (by decide +kernel) (by decide +kernel)
  have e₅ := row (9*85011850-1) (9*150994944) 24 24235793 43046721 j (by decide +kernel) (by decide +kernel)
  exact ⟨e₀.trans e₁.symm,e₂.trans e₃.symm,e₄.trans e₅.symm⟩

/-- The two guarded comparisons suffice on the entire physical chart;
when the original sparse source fails, each is strictly affordable. -/
theorem paid_of_outside {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (outside : ¬S (buyer j)) (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  change ¬sparse Nat.size paperRequests (buyer j)=true at outside
  have price : V (buyer j) = 9*196609*(buyer j) := by simp [V,rank,Bool.eq_false_iff.mpr outside]
  have buy (c : ℕ) (pos : 0<c) (mod9 : c%9=1) (less : c<buyer j) : Q P c := by
    apply below c pos mod9
    rw [price]
    exact (cost_le c).trans_lt (by omega)
  have h₁ := buy (lo j) (by unfold lo; omega) (by unfold lo; omega) (by unfold lo buyer; omega)
  have h₂ := buy (hi j) (by unfold hi; omega) (by unfold hi; omega) (by unfold hi buyer; omega)
  obtain ⟨p₁,p₂,p₃⟩ := paths j
  exact (move inv p₁).trans (h₁.trans ((move inv p₂).trans (h₂.trans (move inv p₃))))

theorem paid_seven {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (address : j%8≠3 ∨ j<11) (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  apply paid_of_outside inv j _ below
  intro sp
  obtain ⟨t,eqn,_⟩ := (exact_source j).mp sp
  omega

theorem classify_original (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer j)) :
    Q P (buyer j) ∨ ∃ t, j=11+8*t ∧ drops (issuer t) (Nat.size (issuer t)) (issuer t)=false := by
  by_cases sp : S (buyer j)
  · exact Or.inr ((exact_source j).mp sp)
  · exact Or.inl (paid_of_outside inv j sp below)

/-- The single true issued alternative suffices for the original residual on this parent. -/
theorem residual_on_parent :
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧
        ∃ t, b = buyer (11+8*t) ∧ drops (issuer t) (Nat.size (issuer t)) (issuer t)=false) ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ∃ j, b=buyer j) := by
  constructor
  · intro rest P inv b pos sp hb below
    obtain ⟨hr,j,rfl⟩ := hb
    obtain ⟨t,rfl,live⟩ := (exact_source j).mp sp
    exact rest P inv _ pos sp ⟨hr,t,rfl,live⟩ below
  · intro all P inv b pos sp hb below
    obtain ⟨hr,t,eqn,_⟩ := hb
    exact all P inv b pos sp ⟨hr,11+8*t,eqn⟩ below

#print axioms residual_on_parent
#print axioms exact_source
#print axioms early_three
#print axioms paid_seven
#print axioms classify_original
end CollatzConjecture.OneFamilySparse15063Parent
