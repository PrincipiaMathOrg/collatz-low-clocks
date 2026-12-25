import Collatz.Community.Ledger.B09QuarterBill

/-! Adapted from Chat 9's B09QuarterBill. The new stopping rule uses the
price 384 interval. Base is supplied by B09Price384.interval. -/
namespace CollatzConjecture.B09ShortBill
open AdjacentSmoothTransport B09BottomDescent B09QuarterStep B09QuarterBill
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

def short (H n : ℕ) : List ℕ :=
  if _h : 1 < n ∧ H≤384*n then
    let r := short H (choose n).1
    if (choose n).2=0 ∨ (Bottom (choose n).2 ∧ (choose n).2 < H)
    then r else (choose n).2 :: r
  else []
termination_by n
decreasing_by exact (fits _h.1).2.1

def Small (H v : ℕ) : Prop :=
  0 < v ∧ v%3≠0 ∧ (v%2=0 ∨ v%8=7) ∧ B09FixedHop.flag (4*v)=true ∧
  H≤384*(4*v-1) ∧ (v < H → ¬ Bottom v)

theorem size (H n d : ℕ) (fee : 384*pot n < 8^d*(3*(H-384))) :
    (short H n).length ≤ d := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    rw [short]
    split_ifs with hi zero
    · exact ih _ (fits hi.1).2.1 d (by have := (fits hi.1).2.2.1;omega)
    · have step := ((fits hi.1).2.2.2 (fun e => zero (Or.inl e))).2.2.2.2
      cases d with
      | zero =>
        rw [pow_zero,one_mul] at fee
        have := (limits n).1
        omega
      | succ d =>
        rw [pow_succ',mul_assoc] at fee
        rw [List.length_cons]
        exact Nat.succ_le_succ (ih _ (fits hi.1).2.1 d (by omega))
    · simp

theorem member {H n v : ℕ} (mem : v ∈ short H n) : Small H v ∧ 4*v ≤ n+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [short] at mem
    split_ifs at mem with hi zero
    · have lt := (fits hi.1).2.1
      obtain ⟨a,b⟩ := ih _ lt mem
      exact ⟨a,by omega⟩
    · rw [List.mem_cons] at mem
      rcases mem with rfl|mem
      · have q : (choose n).2≠0 := fun e => zero (Or.inl e)
        obtain ⟨eq,r,s,l,_⟩ := (fits hi.1).2.2.2 q
        exact ⟨⟨by omega,r,s,l,by omega,fun a b => zero (Or.inr ⟨b,a⟩)⟩,by omega⟩
      have lt := (fits hi.1).2.1
      obtain ⟨a,b⟩ := ih _ lt mem
      exact ⟨a,by omega⟩
    · simp at mem

def Base (P : ℕ → Prop) (H : ℕ) := ∀ n, 0 < n → 384*n < H → (P n ↔ P 1)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem sound {H : ℕ} (base : Base P H) (paid : Paid P H) (n : ℕ) (p : 0 < n) :
    EvenQ P (short H n) ↔ (P n ↔ P 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [short]
    split_ifs with hi zero
    · have a := alignQ inv hi.1
      unfold MatchQ at a
      rw [ih _ (fits hi.1).2.1 (fits hi.1).1]
      by_cases e : (choose n).2=0
      · rw [ite_eq_left e] at a
        rw [a]
      rw [ite_eq_right e] at a
      obtain ⟨b,l⟩ := zero.resolve_left e
      rw [a.mp (paid _ (by omega) b l)]
    · have a := alignQ inv hi.1
      unfold MatchQ at a
      rw [ite_eq_right (fun e => zero (Or.inl e))] at a
      rw [EvenQ,a,ih _ (fits hi.1).2.1 (fits hi.1).1,B09RowSwitch.join]
    · rw [EvenQ,true_iff]
      by_cases u : n=1
      · rw [u]
      exact base _ p (by omega)

theorem pair {H a b : ℕ} (base : Base P H) (paid : Paid P H) (ha : 0 < a) (hb : 0 < b) :
    EvenQ P (short H a++short H b) ↔ (P a ↔ P b) := by
  rw [B09QuarterBill.append,sound inv base paid a ha,sound inv base paid b hb,B09RowSwitch.flip]


#print axioms size
#print axioms member
#print axioms pair
end CollatzConjecture.B09ShortBill
