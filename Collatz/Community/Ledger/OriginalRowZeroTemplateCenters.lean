import Collatz.Community.Ledger.OriginalRowZeroDistinctDefects

/-! # Transient positive upper centers for the different row-zero source words

The frozen ternary digits of each parent admit an integer center. Some
upper centers exceed the numerical tariff. For all seven words, however,
a reference ancestor satisfying the necessary fee inequality is at most
17. Those sources stay below 81 forever, so none reaches the upper center.
-/
namespace CollatzConjecture.OriginalRowZeroTemplateCenters
open Function
open OriginalRowZeroDistinctDefects (Branch chart)
local notation "T" => shortcutStep
set_option Elab.async false

def parentCenter : Branch → ℕ
  | .twelve => 8776
  | .fifteenA => 152767
  | .fifteenB => 45856
  | .twentyTwo => 3045466
  | .thirtyOne => 1936090
  | .thirtySeven => 1631674
  | .ninetyFour => 2037178

theorem canonical (b : Branch) : (chart b).b%3^((chart b).odds+1)=parentCenter b := by
  cases b <;> decide +kernel

theorem line (b : Branch) : (chart b).b ≡ parentCenter b [MOD 3^((chart b).odds+1)] := by
  rw [←canonical b];exact (Nat.mod_modEq _ _).symm

theorem positive (b : Branch) : 0<parentCenter b := by cases b <;> decide

theorem price (b : Branch) : 2*(9*parentCenter b-1)≤64*(8*196609) := by cases b <;> decide

private def clock : Branch → ℕ
  | .twelve => 67 | .fifteenA => 149 | .fifteenB => 114 | .twentyTwo => 109
  | .thirtyOne => 121 | .thirtySeven => 143 | .ninetyFour => 129

theorem reaches_one (b : Branch) : T^[clock b] (9*parentCenter b-1)=1 := by cases b <;> decide +kernel

private theorem stays_small {x : ℕ} (tiny : x≤2) (j : ℕ) : T^[j] x≤2 := by
  induction j with
  | zero => exact tiny
  | succ j ih =>
    have next : ∀ z : Fin 3, T z.val≤2 := by decide
    rw [iterate_succ_apply'];exact next ⟨_,by omega⟩

theorem transient (b : Branch) : ∀ {j : ℕ}, 0<j → T^[j] (9*parentCenter b-1)≠9*parentCenter b-1 := by
  let c:=9*parentCenter b-1
  have high : 2<c := by cases b <;> decide
  intro j pos hit
  have first : T^[clock b] c=1 := reaches_one b
  have rep (a : ℕ) : T^[j*a] c=c := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ,iterate_add_apply,hit,ih]
  have room : clock b≤j*clock b := Nat.le_mul_of_pos_left _ pos
  have again : T^[j*clock b-clock b] 1=c := by
    rw [←first,←iterate_add_apply,Nat.sub_add_cancel room,rep]
  exact high.not_ge (again ▸ stays_small (by decide : 1≤2) (j*clock b-clock b))

private theorem small_sources {z : ℕ} (bound : z≤17) (j : ℕ) : T^[j] z≤80 := by
  have early : ∀ a : Fin 18, ∀ i : Fin 24, T^[i.val] a.val≤80 := by decide +kernel
  have last : ∀ a : Fin 18, T^[24] a.val≤2 := by decide +kernel
  by_cases first : j<24
  · exact early ⟨z,by omega⟩ ⟨j,first⟩
  have done:=(stays_small (last ⟨z,by omega⟩) (j-24)).trans (by decide : 2≤80)
  rwa [←iterate_add_apply,Nat.sub_add_cancel (by omega : 24≤j)] at done

/-- The exact obstruction needed to force a full-depth transferred
suffix, including the centers larger than eight times the tariff. -/
theorem seed_free (b : Branch) : ∀ {z j : ℕ}, 0<z → 8*196609*z≤9*parentCenter b-1 →
    T^[j] z≠9*parentCenter b-1 := by
  intro z j _ fee hit
  have smallCenter : 9*parentCenter b-1<8*196609*18 := by cases b <;> decide
  have above : 80<9*parentCenter b-1 := by cases b <;> decide
  have bound:=small_sources (show z≤17 by omega) j
  omega

#print axioms line
#print axioms transient
#print axioms seed_free
end CollatzConjecture.OriginalRowZeroTemplateCenters
