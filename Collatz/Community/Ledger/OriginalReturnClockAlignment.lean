import Collatz.Community.Ledger.OriginalSinglePairReduction

/-! # A common clock for consecutive original-pair reductions

If the lower arms meet at clocks i and i+d, and the child's upper arm
reaches the parent's upper arm after d steps, then any sequence of such
reductions shares a lower contact. Its required outer clock is bounded by
the largest individual lower clock, independently of the sequence length.
-/
namespace CollatzConjecture.OriginalReturnClockAlignment

open Function
open OriginalSinglePairReduction (upper Coupled)
open OriginalParentReturnWords (Meet)
local notation "T" => shortcutStep

/-- Each entry records the parent's specified lower clock and the
additional time on the child's lower trajectory. -/
inductive Run : List (ℕ×ℕ) → ℕ → ℕ → Prop
  | nil (B : ℕ) : Run [] B B
  | cons {ws B C Z i d} (low : T^[i] B=T^[i+d] C) (high : T^[d] (upper C)=upper B)
      (rest : Run ws C Z) : Run ((i,d)::ws) B Z

def delay : List (ℕ×ℕ) → ℕ
  | [] => 0
  | (_,d)::ws => d+delay ws

/-- Least outer clock at which all the specified lower contacts can be
advanced along their shared tails. -/
def firstClock : List (ℕ×ℕ) → ℕ
  | [] => 0
  | (i,d)::ws => max i (firstClock ws-d)

def Ready : List (ℕ×ℕ) → ℕ → Prop
  | [],_ => True
  | (i,d)::ws,s => i ≤ s ∧ Ready ws (s+d)

theorem ready_iff (ws : List (ℕ×ℕ)) (s : ℕ) : Ready ws s ↔ firstClock ws ≤ s := by
  induction ws generalizing s with
  | nil => simp [Ready,firstClock]
  | cons h ws ih =>
    obtain ⟨i,d⟩:=h
    simp only [Ready,firstClock,ih,max_le_iff]
    omega

theorem clock_bound (ws : List (ℕ×ℕ)) {M : ℕ} (bounded : ∀ x∈ws, Prod.fst x ≤ M) : firstClock ws ≤ M := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons h ws ih =>
    obtain ⟨i,d⟩:=h
    have head:=bounded (i,d) List.mem_cons_self
    have tail:=ih (fun x hx=>bounded x (List.mem_cons_of_mem _ hx))
    exact max_le head ((Nat.sub_le ..).trans tail)

private theorem advance {B C i d s : ℕ} (contact : T^[i] B=T^[i+d] C) (time : i ≤ s) :
    T^[s] B=T^[s+d] C := calc
  _ = T^[s-i] (T^[i] B) := by rw [←iterate_add_apply,Nat.sub_add_cancel time]
  _ = T^[s-i] (T^[i+d] C) := by rw [contact]
  _ = T^[s+d] C := by rw [←iterate_add_apply,show s-i+(i+d)=s+d by omega]

/-- The lower and upper contacts are ordinary equalities with explicit
clocks at the two ends of the chain. -/
theorem Run.aligned {ws B Z} (h : Run ws B Z) {s : ℕ} (clock : firstClock ws ≤ s) :
    T^[s] B=T^[s+delay ws] Z ∧ T^[delay ws] (upper Z)=upper B := by
  induction h generalizing s with
  | nil => exact ⟨by simp [delay],rfl⟩
  | @cons ws B C Z i d low high rest ih =>
    obtain ⟨start,restReady⟩:=(ready_iff ((i,d)::ws) s).mpr clock
    obtain ⟨lo,hi⟩:=ih ((ready_iff ws (s+d)).mp restReady)
    refine ⟨(advance low start).trans (by simpa only [delay,Nat.add_assoc] using lo),?_⟩
    rw [delay,iterate_add_apply,hi,high]

/-- The upper clock starts at zero on the outer label. A single
terminal comparison suffices for the original meeting question. -/
theorem Run.coupled {ws B Z} (h : Run ws B Z) : Coupled B Z := by
  obtain ⟨low,high⟩:=h.aligned (le_refl (firstClock ws))
  exact .inl ⟨⟨_,_,low⟩,0,_,high.symm⟩

theorem Run.meeting {ws B Z} (h : Run ws B Z) : Meet B (upper B) ↔ Meet Z (upper Z) :=
  h.coupled.meeting

/-- The two primitive contacts at 45 and 56 have a common outer clock
of 45 and a terminal clock of 67. -/
theorem two {B C D : ℕ} (left : T^[45] B=T^[56] C) (first : T^[11] (upper C)=upper B)
    (right : T^[56] C=T^[67] D) (second : T^[11] (upper D)=upper C) :
    T^[45] B=T^[67] D ∧ T^[22] (upper D)=upper B := by
  have h : Run [(45,11),(56,11)] B D := .cons left first (.cons right second (.nil D))
  exact h.aligned (s:=45) (by decide)

#print axioms ready_iff
#print axioms Run.aligned
#print axioms Run.meeting
end CollatzConjecture.OriginalReturnClockAlignment
