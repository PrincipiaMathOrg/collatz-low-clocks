/-! 118 transfer orbit-reach measure obstruction (lean-0420199e95d7),
after think-dc42e5a480b1 / n-488543ce58.

Plain significance: verification/formalization, not a new mechanism.
The two apparent 118 transfers D (residue 145, ratio 16/9) and E
(residue 253, ratio 4/3) orbit-reach the 118 form C itself in 4 and
2 shortcut steps for every k.  Hence any weight W nonincreasing
along shortcut edges, whatever features it uses, has W(C) <= W(D)
and W(C) <= W(E): no strict W(D) < W(C) or W(E) < W(C), so these
transfers cannot pay 118.  A non-size measure needs a
non-orbit-monotone successor rank with full replay, or a
non-terminal row303/224 mechanism.  No class closed, no callback
discharged by this file alone. -/

namespace HeightTwo118OrbitObstruction

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C (k : Nat) : Nat := 288118 + 288000 * k
def D (k : Nat) : Nat := 512209 + 512000 * k
def E (k : Nat) : Nat := 384157 + 384000 * k

theorem T_D (k : Nat) : T (D k) = 768314 + 768000 * k := by
  unfold T D
  have h : (512209 + 512000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem T_E (k : Nat) : T (E k) = 576236 + 576000 * k := by
  unfold T E
  have h : (384157 + 384000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem iter2_E (k : Nat) : iter 2 (E k) = C k := by
  show T (T (E k)) = C k
  rw [T_E]
  unfold T C
  have h : (576236 + 576000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem iter2_D (k : Nat) : iter 2 (D k) = E k := by
  show T (T (D k)) = E k
  rw [T_D]
  unfold T E
  have h : (768314 + 768000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem iter4_D (k : Nat) : iter 4 (D k) = C k := by
  have h : iter 4 (D k) = iter 2 (iter 2 (D k)) := rfl
  rw [h, iter2_D, iter2_E]

/-- Weight nonincreasing along shortcut edges cannot strictly
decrease from D or E to C, since C is on their forward orbits. -/
theorem W_C_le_D (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    W (C k) ≤ W (D k) := by
  have h1 : W (T (D k)) ≤ W (D k) := hW _
  have h2 : W (E k) ≤ W (T (D k)) := by
    have := hW (T (D k)); rwa [show T (T (D k)) = E k from iter2_D k] at this
  have h3 : W (T (E k)) ≤ W (E k) := hW _
  have h4 : W (C k) ≤ W (T (E k)) := by
    have := hW (T (E k)); rwa [show T (T (E k)) = C k from iter2_E k] at this
  omega

theorem W_C_le_E (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    W (C k) ≤ W (E k) := by
  have h3 : W (T (E k)) ≤ W (E k) := hW _
  have h4 : W (C k) ≤ W (T (E k)) := by
    have := hW (T (E k)); rwa [show T (T (E k)) = C k from iter2_E k] at this
  omega

theorem no_strict_D (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    ¬ W (D k) < W (C k) := by
  have := W_C_le_D W hW k; omega

theorem no_strict_E (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    ¬ W (E k) < W (C k) := by
  have := W_C_le_E W hW k; omega

#print axioms iter4_D
#print axioms iter2_E
#print axioms no_strict_D
#print axioms no_strict_E

end HeightTwo118OrbitObstruction
