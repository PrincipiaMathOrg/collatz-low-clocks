import Collatz.Community.Ledger.B09FixedHop

/-! The list of tripling arguments is computed without knowing
the label. Its length counts only nonzero comparisons. The exact
comparison is the parity of failures, allowing cancellation. -/
namespace CollatzConjecture.B09FixedChain
open AdjacentSmoothTransport B09BottomDescent B09FixedHop
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def chain (H n : ℕ) : List ℕ :=
  if _h : 1<n ∧ H≤2048*n then
    let r := chain H (hop n).1
    if (hop n).2=0 then r else (hop n).2 :: r
  else []
termination_by n
decreasing_by exact (bounds _h.1).2.1

def Triple (P : ℕ → Prop) (v : ℕ) := P (3*v) ↔ P v

def Balance (P : ℕ → Prop) : List ℕ → Prop
  | [] => True
  | v::l => Triple P v ↔ Balance P l

theorem append (P : ℕ → Prop) (a b : List ℕ) :
    Balance P (a++b) ↔ (Balance P a ↔ Balance P b) := by
  induction a with
  | nil => simp [Balance]
  | cons v l ih =>
    rw [List.cons_append,Balance,Balance,ih]
    generalize Triple P v = A
    generalize Balance P l = B
    generalize Balance P b = C
    tauto

theorem all (P : ℕ → Prop) (a : List ℕ) (good : ∀ v ∈ a, Triple P v) :
    Balance P a := by
  induction a with
  | nil => trivial
  | cons v l ih =>
    rw [Balance]
    exact iff_of_true (good v (by simp)) (ih (fun z h => good z (by simp [h])))

theorem length (H n d : ℕ) (fee : 2048*n < 6^d*H) : (chain H n).length≤d := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    rw [chain]
    split_ifs with hi zero
    · exact ih _ (bounds hi.1).2.1 d (by have := (bounds hi.1).2.1;omega)
    · have step := ((bounds hi.1).2.2 zero).2.2
      cases d with
      | zero => rw [pow_zero,one_mul] at fee;omega
      | succ d =>
        rw [pow_succ',mul_assoc] at fee
        rw [List.length_cons]
        exact Nat.succ_le_succ (ih _ (bounds hi.1).2.1 d (by omega))
    · simp

theorem range {H n v : ℕ} (mem : v ∈ chain H n) : v%8=5 ∧ 4*v≤3*n+3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [chain] at mem
    split_ifs at mem with hi zero
    · have lt := (bounds hi.1).2.1
      have a := ih _ lt mem
      omega
    · rw [List.mem_cons] at mem
      rcases mem with rfl|mem
      · have a := (bounds hi.1).2.2 zero
        exact ⟨a.1,a.2.1⟩
      have lt := (bounds hi.1).2.1
      have a := ih _ lt mem
      omega
    · simp at mem

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem step {n : ℕ} (h : 1<n) (x : (hop n).2≠0) :
    Triple P (hop n).2 ↔ (P n ↔ P (hop n).1) := by
  have a := align inv h
  unfold Align at a
  rw [ite_eq_right x] at a
  unfold Triple
  rw [a.1,a.2]

theorem sound {H : ℕ} (paid : Paid P H) (n : ℕ) (p : 0<n) :
    Balance P (chain H n) ↔ (P n ↔ P 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [chain]
    split_ifs with hi zero
    · have a := align inv hi.1
      unfold Align at a
      rw [ite_eq_left zero] at a
      rw [ih _ (bounds hi.1).2.1 (bounds hi.1).1,a]
    · rw [Balance,step inv hi.1 zero,ih _ (bounds hi.1).2.1 (bounds hi.1).1]
      generalize P n=A
      generalize P (hop n).1=B
      generalize P 1=C
      tauto
    · rw [Balance,true_iff]
      by_cases u : n=1
      · rw [u]
      exact interval inv paid p (by omega)

theorem pair {H a b : ℕ} (paid : Paid P H) (ha : 0<a) (hb : 0<b) :
    Balance P (chain H a++chain H b) ↔ (P a ↔ P b) := by
  rw [append,sound inv paid a ha,sound inv paid b hb]
  generalize P a=A
  generalize P b=B
  generalize P 1=C
  tauto

#print axioms append
#print axioms all
#print axioms length
#print axioms range
#print axioms step
#print axioms sound
#print axioms pair
end CollatzConjecture.B09FixedChain
