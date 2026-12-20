import Collatz.Community.Ledger.SparseRelativeOdds
namespace CollatzConjecture.SparseTowerSeeds
open Function
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

def terminal : List ℕ := [0, 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 26, 28, 29, 35, 37, 38, 40, 44, 46, 47, 53, 56, 61, 71, 76, 80, 91, 92, 103, 107, 121, 122, 137, 152, 155, 161, 167, 175, 182, 206, 233, 242, 244, 251, 263, 283, 319, 325, 334, 350, 364, 377, 395, 425, 433, 445, 479, 488, 566, 577, 593, 638, 650, 668, 719, 866, 890, 911, 1079, 1154, 1367, 1619, 1822, 2051, 2308, 2429, 3077, 3644, 4616]
def clear (x : ℕ) : Bool := decide (x≤4616 ∧ (x<304 ∨ 305<x) ∧
  (x<914 ∨ 917<x) ∧ (x<2746 ∨ 2753<x))

def hits (Y s : ℕ) : Prop := (Y=39 ∧ s=5) ∨ (Y=59 ∧ s=4) ∨ (Y=67 ∧ s=1) ∨
    (Y=78 ∧ s=6) ∨ (Y=79 ∧ s=6) ∨ (Y=89 ∧ s=3)
instance (Y s : ℕ) : Decidable (hits Y s) := by unfold hits;infer_instance

def early (Y s : ℕ) : Bool :=
  let x:=shortcutStep^[s] Y
  clear x && decide (x=101 → hits Y s)

theorem closure : terminal.all (fun x => clear x &&
    decide (x≠101 ∧ shortcutStep x ∈ terminal))=true := by decide +kernel

theorem table : (List.range 90).all (fun Y =>
    (List.range 7).all (early Y) && decide (shortcutStep^[7] Y∈terminal))=true := by decide +kernel

theorem census {Y : ℕ} (sm : Y≤89) (s : ℕ) :
    clear (shortcutStep^[s] Y)=true ∧ (shortcutStep^[s] Y=101 → hits Y s) := by
  have chk:=List.all_eq_true.mp table Y (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true,decide_eq_true_eq] at chk
  by_cases l : s<7
  · have earlyHit:=List.all_eq_true.mp chk.1 s (List.mem_range.mpr l)
    simpa only [early,Bool.and_eq_true,decide_eq_true_eq] using earlyHit
  have inv (i : ℕ) : shortcutStep^[i+7] Y∈terminal := by
    induction i with
    | zero => simpa using chk.2
    | succ i ih =>
      have r:=List.all_eq_true.mp closure _ ih
      simp only [Bool.and_eq_true,decide_eq_true_eq] at r
      rw [Nat.succ_add,iterate_succ_apply'];exact r.2.2
  have r:=List.all_eq_true.mp closure _ (inv (s-7))
  simp only [Nat.sub_add_cancel (by omega : 7 ≤ s),Bool.and_eq_true,decide_eq_true_eq] at r
  exact ⟨r.1,fun h => (r.2.1 h).elim⟩

theorem only {Y s e : ℕ} (sm : Y≤89)
    (lo : 102*3^e ≤ shortcutStep^[s] Y+2^e) (hi : shortcutStep^[s] Y+1≤102*3^e) :
    e=0 ∧ hits Y s := by
  obtain ⟨ok,h⟩:=census sm s
  unfold clear at ok
  have a:=of_decide_eq_true ok
  have small : e<4 := by
    by_contra! big
    have t : 2^e ≤ 3^e := Nat.pow_le_pow_left (by decide) e
    have z : 3^4 ≤ 3^e := Nat.pow_le_pow_right (by decide) big
    omega
  have zero : e=0 := by interval_cases e <;> norm_num at lo hi ⊢ <;> omega
  rw [zero] at hi lo
  exact ⟨zero,h (by omega)⟩
#print axioms census
#print axioms only
end CollatzConjecture.SparseTowerSeeds
