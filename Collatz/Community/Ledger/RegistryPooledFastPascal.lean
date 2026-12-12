import Collatz.Community.Ledger.RegistrySpliceFamilies

/-! A kernel-friendly form of the same ballot row. The scan reads its
previous entries only once, and the gate uses one integer cross-product. -/
namespace CollatzConjecture.RegistryPooledFastPascal

open FullHorizonOccupancy RegistryBallotWords RegistryTransferNumerics
open RegistryEndpointCounts RegistrySpliceFamilies
open private row_as_map from Collatz.Community.Ledger.TriplingFullHorizonBallotCensus
open private all_card from Collatz.Community.Ledger.RegistrySpliceFamilies

def step (gate : ℕ → Bool) (k left : ℕ) : List ℕ → List ℕ
  | [] => [if gate k then left else 0]
  | x::xs => (if gate k then left+x else 0) :: step gate (k+1) x xs

def row (gate : Gate) : ℕ → List ℕ
  | 0 => [1]
  | i+1 => step (gate (i+1)) 0 0 (row gate i)

private def before (xs : List ℕ) (left : ℕ) : ℕ → ℕ
  | 0 => left
  | j+1 => xs[j]?.getD 0

private theorem step_eq (gate : ℕ → Bool) (start left : ℕ) (xs : List ℕ) :
    step gate start left xs = (List.range (xs.length+1)).map (fun j =>
      if gate (start+j) then before xs left j+xs[j]?.getD 0 else 0) := by
  induction xs generalizing start left with
  | nil => simp [step,before]
  | cons x xs ih =>
    rw [step,ih,List.length_cons]
    have range_eq : List.range (xs.length+1+1)=0::(List.range (xs.length+1)).map Nat.succ :=
      List.range_succ_eq_map
    rw [range_eq,List.map_cons,List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    cases j <;> simp [before,Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem row_length (g : Gate) (i : ℕ) : (ballotRow g i).length=i+1 := by
  cases i <;> simp [ballotRow]

theorem row_eq (g : Gate) (i : ℕ) : row g i=ballotRow g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [row,ih,step_eq,row_length,ballotRow]
    apply List.map_congr_left
    intro j _
    cases j <;> simp [before,Nat.add_comm]

def natGate (strict : Bool) (s : ℚ) (i k : ℕ) : Bool :=
  let right : ℤ := s.num*3^k
  let left : ℤ := (s.den:ℤ)*2^i
  if strict then decide (left < right) else decide (left ≤ right)

private theorem cross (s : ℚ) (i k : ℕ) :
    s*height i k=(((s.num * 3^k : ℤ) : ℚ))/((((s.den:ℤ)*2^i : ℤ) : ℚ)) := by
  calc
    _ = ((s.num:ℚ)/(s.den:ℚ))*((3:ℚ)^k/(2:ℚ)^i) := by rw [Rat.num_div_den]; rfl
    _ = _ := by push_cast; rw [div_mul_div_comm]

private theorem positive_den (s : ℚ) (i : ℕ) : (0:ℚ) < (((s.den:ℤ)*2^i : ℤ) : ℚ) := by
  push_cast
  have hd : 0 < s.den := Nat.pos_of_ne_zero s.den_nz
  positivity

theorem weak_eq (s : ℚ) : natGate false s=weakGate s := by
  funext i k
  apply Bool.eq_iff_iff.mpr
  simp only [natGate,Bool.false_eq_true,if_false,weakGate,decide_eq_true_eq,cross,
    le_div_iff₀ (positive_den s i),one_mul]
  exact_mod_cast (Iff.rfl : (s.den:ℤ)*2^i ≤ s.num*3^k ↔ (s.den:ℤ)*2^i ≤ s.num*3^k)

theorem strict_eq (s : ℚ) : natGate true s=strictGate s := by
  funext i k
  apply Bool.eq_iff_iff.mpr
  simp only [natGate,if_true,strictGate,decide_eq_true_eq,cross,
    lt_div_iff₀ (positive_den s i),one_mul]
  exact_mod_cast (Iff.rfl : (s.den:ℤ)*2^i < s.num*3^k ↔ (s.den:ℤ)*2^i < s.num*3^k)

private theorem all_of_start {s : ℚ} {R : ℕ} (large : (2:ℚ)^R ≤ s) :
    selected (weakGate s) R (fun _=>true) = all R := by
  classical
  ext w
  rw [mem_selected,mem_all]
  constructor
  · exact fun h => h.1
  · intro len
    refine ⟨len,?_,rfl⟩
    intro i _ hi
    rw [len] at hi
    have one : (1:ℚ) ≤ 3^((w.take i).count true) := one_le_pow₀ (by norm_num)
    have h : (2:ℚ)^i ≤ s := (pow_le_pow_right₀ (by norm_num) hi).trans large
    apply decide_eq_true
    unfold height
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact h.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ (2:ℚ)^i).trans h) one)

def inputCount (s : ℚ) (R : ℕ) : ℕ :=
  if (2:ℚ)^R ≤ s then 2^R else (row (natGate false s) R).sum

theorem input_eq (s : ℚ) (R : ℕ) : inputCount s R=count (weakGate s) R (fun _=>true) := by
  unfold inputCount
  split
  · rename_i large
    rw [←card_selected,all_of_start large,all_card]
  · rw [row_eq,weak_eq]
    cases R with
    | zero => rfl
    | succ R =>
      have same : terminalGate (weakGate s) (R+1) (fun _ => true)=weakGate s := by
        funext i k
        simp only [terminalGate,ite_self,Bool.and_true]
      simp only [count,Nat.succ_ne_zero,if_false,same]

theorem row_cell (g : Gate) {i k : ℕ} (hk : k < i+1) :
    (row g i)[k]?.getD 0=ballotCount g i k := by
  rw [row_eq,row_as_map,List.getElem?_map,List.getElem?_range hk]
  rfl

#print axioms input_eq
#print axioms row_cell
end CollatzConjecture.RegistryPooledFastPascal
