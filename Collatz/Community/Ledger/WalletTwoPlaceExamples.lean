import Collatz.Community.Ledger.WalletPhysicalReverseWindow
import Collatz.Community.Ledger.WalletTwoPlaceDonor
namespace CollatzConjecture.WalletTwoPlaceExamples
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (D F L M Z)
open WalletPhysicalReverseWindow (window window_sound)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (Paid parent)
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def walk : ℕ → ℕ → ℕ
  | 0,n => n
  | j+1,n => walk j (if n%2=0 then n/2 else (3*n+1)/2)

theorem walk_eq (j n : ℕ) : walk j n=T^[j] n :=by
  induction j generalizing n with
  | zero =>rfl
  | succ j ih =>
    rw [walk,Function.iterate_succ_apply,ih]
    simp only [shortcutStep,Nat.even_iff]

def Witness (v : ℕ) : Prop :=
 (∀ i≤32,∀ n≤2*B v,∀ j≤32,T^[j] n≠T^[i] (Y v)) ∧
 Row314FootRank.Foot (F v) ∧ Meets (L v) (M v) ∧ Meets (Y v) (Z v)

theorem buys {v : ℕ} (q : Witness v) {tariff : ℕ→ℕ}
    (cheap : tariff (D v)<tariff (O v)) : Paid tariff (O v/288) :=
 WalletCalledSisterCore.buy (v:=v) (by unfold parent O;omega) cheap q.2.2.1 q.2.2.2

def v68 : ℕ := 3302933556874594508984079
private theorem w68 : window 32 (2*B v68) 32 (Y v68)=true :=by decide +kernel
theorem example68 : Witness v68 :=by
  refine ⟨window_sound w68, WalletTwoPlaceDonor.genuine (v:=v68) ?_, ⟨540,624,?_⟩, ⟨490,647,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
#print axioms example68
def v112 : ℕ := 3745534492694816635051971
private theorem w112 : window 32 (2*B v112) 32 (Y v112)=true :=by decide +kernel
theorem example112 : Witness v112 :=by
  refine ⟨window_sound w112, WalletTwoPlaceDonor.genuine (v:=v112) ?_, ⟨117,117,?_⟩, ⟨72,72,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
#print axioms example112
def v182 : ℕ := 6620216284212370258630509
private theorem w182 : window 32 (2*B v182) 32 (Y v182)=true :=by decide +kernel
theorem example182 : Witness v182 :=by
  refine ⟨window_sound w182, WalletTwoPlaceDonor.genuine (v:=v182) ?_, ⟨144,144,?_⟩, ⟨560,530,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
#print axioms example182
def v196 : ℕ := 2419955976548040452711055
private theorem w196 : window 32 (2*B v196) 32 (Y v196)=true :=by decide +kernel
theorem example196 : Witness v196 :=by
  refine ⟨window_sound w196, WalletTwoPlaceDonor.genuine (v:=v196) ?_, ⟨462,565,?_⟩, ⟨102,102,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
#print axioms example196
def v272 : ℕ := 4631477794773224285808675
private theorem w272 : window 32 (2*B v272) 32 (Y v272)=true :=by decide +kernel
theorem example272 : Witness v272 :=by
  refine ⟨window_sound w272, WalletTwoPlaceDonor.genuine (v:=v272) ?_, ⟨455,688,?_⟩, ⟨101,101,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
#print axioms example272
def v368 : ℕ := 1979579332041708522505923
private theorem w368 : window 32 (2*B v368) 32 (Y v368)=true :=by decide +kernel
theorem example368 : Witness v368 :=by
  refine ⟨window_sound w368, WalletTwoPlaceDonor.genuine (v:=v368) ?_, ⟨506,663,?_⟩, ⟨659,453,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
#print axioms example368
def v496 : ℕ := 1096601751715154466232899
private theorem w496 : window 32 (2*B v496) 32 (Y v496)=true :=by decide +kernel
theorem example496 : Witness v496 :=by
  refine ⟨window_sound w496, WalletTwoPlaceDonor.genuine (v:=v496) ?_, ⟨385,637,?_⟩, ⟨637,572,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
  · rw [←walk_eq,←walk_eq]
    decide +kernel
#print axioms example496
end CollatzConjecture.WalletTwoPlaceExamples
