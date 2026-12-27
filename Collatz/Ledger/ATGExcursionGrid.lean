import Collatz.Ledger.ATGExcursionBellman

/-! # Closing the three finite obligations by a checked grid of states -/

namespace CollatzConjecture.ATGExcursionGrid

open ATGExcursionBellman ATGExcursionState ATGExcursionSolo ATGExcursionDigits
open ATGExcursionEdges ATGExcursionSum ATGExcursionRows

def every (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => f i && r) n

theorem every_ok {n : ℕ} {f : ℕ → Bool} (h : every n f = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && every n f) = true at h
    rw [Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (show i ≤ n by omega) with he|rfl
    · exact ih h.2 he
    · exact h.1

def cutCheck (k : ℕ → ℕ) :=
  every 513 fun t => decide (k t ≤ 400 ∧ 3^(k t) ≤ 23*2^t ∧ 23*2^t < 3^(k t+1))

theorem cuts_ok {k : ℕ → ℕ} (h : cutCheck k = true) : Cuts k := by
  intro t ht
  exact of_decide_eq_true (every_ok h t (by omega))

def shape (code rep : ℕ → ℕ) (i : ℕ) : Shape := ⟨code i % 64, rep i%256, rep i/256⟩

def gridCheck (code rep : ℕ → ℕ) :=
  every 134 fun x => every 138 fun y =>
    let i := 138*x+y
    decide (Checked 18492 (shape code rep) i (code i))

theorem grid_ok {code rep : ℕ → ℕ} (h : gridCheck code rep = true) :
    ∀ i < 18492, Checked 18492 (shape code rep) i (code i) := by
  intro i hi
  have hx := every_ok h (i/138) (by omega)
  have hy := every_ok hx (i%138) (by omega)
  dsimp only at hy
  rw [show 138*(i/138)+i%138 = i by omega] at hy
  exact of_decide_eq_true hy

def start : Kind → Shape
  | .free => ⟨0,0,1⟩
  | .even => ⟨1,0,2⟩
  | .four => ⟨1,0,1⟩

def originCheck (code rep : ℕ → ℕ) :=
  decide (shape code rep 0 = start .free ∧ shape code rep 1 = start .even ∧
    shape code rep 2 = start .four)

theorem origin_ok {code rep : ℕ → ℕ} (h : originCheck code rep = true) (i : Kind) :
    shape code rep i.bits = start i := by
  unfold originCheck at h
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  cases i
  · exact a
  · exact b
  · exact c

theorem start_ok (i : Kind) : Fit (start i) i.bits 0 (start i).q := by
  refine ⟨0,1, .inl ⟨rfl,rfl⟩,?_⟩
  cases i <;> decide +kernel

theorem start_le (i : Kind) (k : ℕ → ℕ) : (start i).q ≤ k i.bits+1 := by
  cases i <;> simp [start]

def answer (k code : ℕ → ℕ) (i : Kind) :=
  digit (run k code 72 (72-i.bits) i.bits) (start i).q

def together (k code : ℕ → ℕ) :=
  answer k code .free + (answer k code .even <<< 32) + (answer k code .four <<< 64)

def goal : Kind → ℕ
  | .free => 488812
  | .even => 350738
  | .four => 276366

def joint := goal .free + (goal .even <<< 32) + (goal .four <<< 64)

theorem answer_lt (k code : ℕ → ℕ) (i : Kind) : answer k code i < base :=
  Nat.mod_lt _ (by decide)

theorem unzip {a b x y : ℕ} (h : a + b*base = x + y*base) (ha : a < base)
    (hx : x < base) : a = x ∧ b = y := by
  have hm := congrArg (fun n => n%base) h
  have hd := congrArg (fun n => n/base) h

  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hx] at hm
  rw [Nat.add_mul_div_right _ _ (by decide), Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hx, zero_add, zero_add] at hd
  exact ⟨hm,hd⟩

theorem together_eq (a b c : ℕ) :
    a + (b <<< 32) + (c <<< 64) = a + (b+c*base)*base := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,add_mul,mul_assoc,add_assoc]
  rfl

theorem unique (v : Kind → ℕ) (h : v .free + (v .even <<< 32) + (v .four <<< 64) = joint)
    (hv : ∀ i, v i < base) (i : Kind) : v i = goal i := by
  rw [joint, together_eq, together_eq] at h
  obtain ⟨ha,h⟩ := unzip h (hv .free) (by decide)
  obtain ⟨hb,hc⟩ := unzip h (hv .even) (by decide)
  cases i
  · exact ha
  · exact hb
  · exact hc

theorem separate {k code : ℕ → ℕ} (h : together k code = joint) (i : Kind) :
    answer k code i = goal i :=
  unique (answer k code) h (answer_lt k code) i

theorem fit_input (i : Kind) : 2^512 * goal i ≤ unit * upper i := by
  cases i <;> decide +kernel

theorem actual_sum {k code rep : ℕ → ℕ} (hc : cutCheck k = true)
    (hg : gridCheck code rep = true) (hr : originCheck code rep = true) (i : Kind) :
    unit * numerator i 512 ≤ 2^512*answer k code i := by
  have ha : i.bits ≤ 2 := by cases i <;> decide
  have ht : i.bits + (512-i.bits) = 512 := by omega
  have h := run_pays (cuts_ok hc) (T := 72) (by decide) (grid_ok hg)
    (d := 72-i.bits) (by omega) i.bits (by omega)
  rw [show 72-(72-i.bits) = i.bits by omega, origin_ok hr] at h
  have hb : unit * cost (512-i.bits) i.bits 0 ≤ 2^(512-i.bits) * answer k code i :=
    h.2 0 _ (start_le i k) (start_ok i)
  have he := cost_root i (512-i.bits)
  rw [ht] at he
  rw [he, Nat.mul_left_comm]
  refine (Nat.mul_le_mul_left (2^i.bits) hb).trans_eq ?_
  rw [← mul_assoc, ← pow_add, ht]

theorem certify {k code rep : ℕ → ℕ} (hc : cutCheck k = true)
    (hg : gridCheck code rep = true) (hr : originCheck code rep = true)
    (h : together k code = joint) (i : Kind) : FiniteBound i := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < unit)
  have ha := actual_sum hc hg hr i
  rw [separate h] at ha
  exact ha.trans (fit_input i)

end CollatzConjecture.ATGExcursionGrid

#print axioms CollatzConjecture.ATGExcursionGrid.every_ok
#print axioms CollatzConjecture.ATGExcursionGrid.cuts_ok
#print axioms CollatzConjecture.ATGExcursionGrid.grid_ok
#print axioms CollatzConjecture.ATGExcursionGrid.origin_ok
#print axioms CollatzConjecture.ATGExcursionGrid.start_ok
#print axioms CollatzConjecture.ATGExcursionGrid.start_le
#print axioms CollatzConjecture.ATGExcursionGrid.answer_lt
#print axioms CollatzConjecture.ATGExcursionGrid.unzip
#print axioms CollatzConjecture.ATGExcursionGrid.together_eq
#print axioms CollatzConjecture.ATGExcursionGrid.unique
#print axioms CollatzConjecture.ATGExcursionGrid.separate
#print axioms CollatzConjecture.ATGExcursionGrid.fit_input
#print axioms CollatzConjecture.ATGExcursionGrid.actual_sum
#print axioms CollatzConjecture.ATGExcursionGrid.certify
