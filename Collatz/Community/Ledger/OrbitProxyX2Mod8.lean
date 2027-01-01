/- Exact orbit proxy identity (lean-9fbd77a9c093), from n-541848270d.
   Standalone, no imports. For x = 8k+2 and c = (3x+2)/8 = 3k+1,
   three shortcut steps send x to c and 9x+2 to 9c-1. Hence the
   J-equivalence at x is exactly the Q-equivalence at c for any
   T-invariant predicate P. The subfamily k = 3m has c % 9 = 1.
   This is an exact proxy identity only; it does not prove Q(c),
   Remaining, or Collatz. -/
namespace OrbitProxyX2Mod8

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def J (P : Nat → Prop) (x : Nat) : Prop := P x ↔ P (9 * x + 2)

def Q (P : Nat → Prop) (c : Nat) : Prop := P c ↔ P (9 * c - 1)

theorem T_even2 (a b r : Nat) : T (2 * a + (2 * b) * r) = a + b * r := by
  have h : 2 * a + (2 * b) * r = 2 * (a + b * r) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [h]
  unfold T
  simp

theorem T_odd2 (a b r : Nat) :
    T ((2 * a + 1) + (2 * b) * r) = (3 * a + 2) + (3 * b) * r := by
  have h : (2 * a + 1) + (2 * b) * r = 2 * (a + b * r) + 1 := by
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [h]
  unfold T
  simp [Nat.mul_assoc]
  omega

theorem proxy_eq (k : Nat) : (3 * (8 * k + 2) + 2) / 8 = 3 * k + 1 := by omega

theorem iter3_x (k : Nat) : iter 3 (8 * k + 2) = 3 * k + 1 := by
  show iter 2 (T (8 * k + 2)) = 3 * k + 1
  have h0 : T (8 * k + 2) = 4 * k + 1 := by
    have e : 8 * k + 2 = 2 * 1 + (2 * 4) * k := by omega
    rw [e, T_even2 1 4 k]
    omega
  rw [h0]
  show iter 1 (T (4 * k + 1)) = 3 * k + 1
  have h1 : T (4 * k + 1) = 6 * k + 2 := by
    have e : (4 * k + 1) = (2 * 0 + 1) + (2 * 2) * k := by omega
    rw [e, T_odd2 0 2 k]
    omega
  rw [h1]
  show iter 0 (T (6 * k + 2)) = 3 * k + 1
  have h2 : T (6 * k + 2) = 3 * k + 1 := by
    have e : 6 * k + 2 = 2 * 1 + (2 * 3) * k := by omega
    rw [e, T_even2 1 3 k]
    omega
  rw [h2]
  rfl

theorem iter3_upper (k : Nat) :
    iter 3 (9 * (8 * k + 2) + 2) = 9 * (3 * k + 1) - 1 := by
  have earg : 9 * (8 * k + 2) + 2 = 72 * k + 20 := by omega
  have erhs : 9 * (3 * k + 1) - 1 = 27 * k + 8 := by omega
  rw [earg, erhs]
  show iter 2 (T (72 * k + 20)) = 27 * k + 8
  have h0 : T (72 * k + 20) = 36 * k + 10 := by
    have e : 72 * k + 20 = 2 * 10 + (2 * 36) * k := by omega
    rw [e, T_even2 10 36 k]
    omega
  rw [h0]
  show iter 1 (T (36 * k + 10)) = 27 * k + 8
  have h1 : T (36 * k + 10) = 18 * k + 5 := by
    have e : 36 * k + 10 = 2 * 5 + (2 * 18) * k := by omega
    rw [e, T_even2 5 18 k]
    omega
  rw [h1]
  show iter 0 (T (18 * k + 5)) = 27 * k + 8
  have h2 : T (18 * k + 5) = 27 * k + 8 := by
    have e : (18 * k + 5) = (2 * 2 + 1) + (2 * 9) * k := by omega
    rw [e, T_odd2 2 9 k]
    omega
  rw [h2]
  rfl

theorem c_mod9 (m : Nat) : (3 * (3 * m) + 1) % 9 = 1 := by
  have e : 3 * (3 * m) + 1 = 9 * m + 1 := by omega
  rw [e, Nat.add_comm, Nat.add_mul_mod_self_left]

theorem invariant_iter3 (P : Nat → Prop)
    (inv : ∀ n, P (T n) ↔ P n) (x : Nat) :
    P (iter 3 x) ↔ P x := by
  show P (iter 2 (T x)) ↔ P x
  show P (iter 1 (T (T x))) ↔ P x
  show P (iter 0 (T (T (T x)))) ↔ P x
  exact (inv (T (T x))).trans ((inv (T x)).trans (inv x))

theorem J_iff_Q (P : Nat → Prop)
    (inv : ∀ n, P (T n) ↔ P n) (k : Nat) :
    J P (8 * k + 2) ↔ Q P (3 * k + 1) := by
  unfold J Q
  have hx : P (3 * k + 1) ↔ P (8 * k + 2) := by
    have h := invariant_iter3 P inv (8 * k + 2)
    rw [iter3_x] at h
    exact h
  have hu : P (9 * (3 * k + 1) - 1) ↔ P (9 * (8 * k + 2) + 2) := by
    have h := invariant_iter3 P inv (9 * (8 * k + 2) + 2)
    rw [iter3_upper] at h
    exact h
  constructor
  · intro hJ
    exact hx.trans (hJ.trans hu.symm)
  · intro hQ
    exact hx.symm.trans (hQ.trans hu)

theorem J_iff_Q_mod9 (P : Nat → Prop)
    (inv : ∀ n, P (T n) ↔ P n) (m : Nat) :
    (J P (24 * m + 2) ↔ Q P (9 * m + 1)) ∧ (9 * m + 1) % 9 = 1 := by
  constructor
  · have h := J_iff_Q P inv (3 * m)
    have e1 : 8 * (3 * m) + 2 = 24 * m + 2 := by omega
    have e2 : 3 * (3 * m) + 1 = 9 * m + 1 := by omega
    rw [e1, e2] at h
    exact h
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left]

#print axioms proxy_eq
#print axioms iter3_x
#print axioms iter3_upper
#print axioms J_iff_Q
#print axioms J_iff_Q_mod9

end OrbitProxyX2Mod8
