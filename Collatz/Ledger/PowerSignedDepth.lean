import Collatz.Ledger.Row314RationalOrbitSquare

/-!
# A finite calculation with two independent expanding returns

Let t = 2^j (2^k w - 1), k positive and w odd. A return of length p
on the first arm and r on the second permits three children whose depths
are k-p, k-r, and k-p-r. The induction uses k, even when every child is
larger in ordinary size. Only the leaves are comparisons to be purchased.
-/
namespace CollatzConjecture.PowerSignedDepth
open Row314BatchRationalReturns (Returns)
open Row314RationalOrbitSquare (Contacts)
open ThreeLowPairRank (Q)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

def center (j : ℕ) : ℤ := 7570-294912*2^j
def addr (j k w : ℕ) := 7570+294912*(2^j*(2^k*w-1))
def mass (j k w : ℕ) := 294912*(2^j*(2^k*w))
def potential (j k w : ℕ) := mass j k w * 2^k

structure Rule where
  h : ℕ
  p : ℕ
  i : ℕ
  r : ℕ
  s : ℕ

def Rule.limit (R : Rule) := R.h+R.p+R.r

def Rule.Good (R : Rule) (j : ℕ) : Prop :=
  0<R.h ∧ 0<R.p ∧ 0<R.r ∧ R.i≤R.p ∧ R.s≤R.r ∧
  Returns 1 (center j) (15+j+R.h) R.p R.i ∧
  Returns 1 (9*center j-1) (15+j+R.h) R.r R.s

instance (R : Rule) (j : ℕ) : Decidable (R.Good j) := by
  unfold Rule.Good
  infer_instance

variable {j k w d l z : ℕ} {R : Rule} {P : ℕ → Prop}

theorem pos (j k w : ℕ) : 0 < addr j k w := by unfold addr; omega

theorem residue (j k w : ℕ) : addr j k w % 294912 = 7570 := by unfold addr; omega

theorem odd_mul (i : ℕ) (o : w % 2 = 1) : 3^i*w % 2 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod, show 3%2=1 by decide, one_pow, o]
  decide

theorem displacement (p : 0<k) (o : w%2=1) : (2^k*w-1)%2=1 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  rw [pow_succ, Nat.mul_right_comm]
  have f := Nat.mul_pos (Nat.two_pow_pos k) (show 0<w by omega)
  omega

private theorem no_higher {m n a b : ℕ} (ha : a%2=1) (le : m<n)
    (e : 2^m*a=2^n*b) : False := by
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le (show m+1≤n from le)
  rw [hz, pow_add, pow_succ, mul_assoc, mul_assoc] at e
  have h := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) e
  omega

theorem unique_power {m n a b : ℕ} (ha : a%2=1) (hb : b%2=1)
    (e : 2^m*a=2^n*b) : m=n ∧ a=b := by
  have eq := le_antisymm (le_of_not_gt (fun h => no_higher hb h e.symm))
    (le_of_not_gt (fun h => no_higher ha h e))
  subst n
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) e⟩

theorem unique {j' : ℕ} (p : 0<k) (o : w%2=1) (p' : 0<l) (o' : z%2=1)
    (e : addr j k w = addr j' l z) : j=j' ∧ k=l ∧ w=z := by
  unfold addr at e
  obtain ⟨eq,t⟩:=unique_power (displacement p o) (displacement p' o')
    (show 2^j*(2^k*w-1)=2^j'*(2^l*z-1) by omega)
  have x := Nat.mul_pos (Nat.two_pow_pos k) (show 0<w by omega)
  have y := Nat.mul_pos (Nat.two_pow_pos l) (show 0<z by omega)
  exact ⟨eq, unique_power o o' (by omega)⟩

private theorem raw (j k : ℕ) (o : w%2=1) :
    (addr j k w : ℤ) = center j + 2^(15+j+k)*(9*(w:ℤ)) := by
  have hw := Nat.mul_pos (Nat.two_pow_pos k) (show 0<w by omega)
  unfold addr center
  push_cast [Nat.cast_sub (show 1≤2^k*w from hw)]
  rw [pow_add,pow_add]
  ring

theorem square (g : R.Good j) (h : R.h≤k) (o : w%2=1) :
    Contacts (addr j (k+R.p+R.r) w) (addr j (k+R.r) (3^R.i*w))
      (addr j (k+R.p) (3^R.s*w)) (addr j k (3^(R.i+R.s)*w)) := by
  obtain ⟨_,_,_,_,_,a,b⟩:=g
  refine Row314RationalOrbitSquare.contacts (H:=15+j+k) (w:=9*(w:ℤ)) (by decide)
    a b (by omega) (by omega) (pos ..) (pos ..) (pos ..) (pos ..) ?_ ?_ ?_ ?_
  · rw [one_mul,raw _ _ o]
    simp only [Nat.add_assoc]
  · rw [one_mul,raw _ _ (odd_mul _ o),←Nat.add_assoc]
    push_cast
    ring
  · rw [one_mul,raw _ _ (odd_mul _ o),←Nat.add_assoc]
    push_cast
    ring
  rw [one_mul,raw _ _ (odd_mul _ o)]
  push_cast
  ring

/-- Actual terminal calls of the three-child recursion. -/
inductive Leaf (R : Rule) (j : ℕ) : ℕ → ℕ → ℕ → Prop
  | stop {k w : ℕ} : k<R.limit → Leaf R j k w (addr j k w)
  | left {k w d : ℕ} : R.h≤k → Leaf R j (k+R.r) (3^R.i*w) d → Leaf R j (k+R.p+R.r) w d
  | right {k w d : ℕ} : R.h≤k → Leaf R j (k+R.p) (3^R.s*w) d → Leaf R j (k+R.p+R.r) w d
  | both {k w d : ℕ} : R.h≤k → Leaf R j k (3^(R.i+R.s)*w) d → Leaf R j (k+R.p+R.r) w d

theorem solve (g : R.Good j) (inv : ∀ x, P x ↔ P (shortcutStep x))
    (o : w%2=1) (leaves : ∀ d, Leaf R j k w d → Q P d) : Q P (addr j k w) := by
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases stop : k<R.limit
    · exact leaves _ (.stop stop)
    have p := g.2.1
    have r := g.2.2.1
    unfold Rule.limit at stop
    obtain ⟨l,e,h⟩ : ∃ l, k=l+R.p+R.r ∧ R.h≤l := ⟨k-(R.p+R.r),by omega,by omega⟩
    subst k
    apply (square g h o).pay inv
    · exact ih (l+R.r) (by omega) (odd_mul _ o) (fun d t => leaves d (.left h t))
    · exact ih (l+R.p) (by omega) (odd_mul _ o) (fun d t => leaves d (.right h t))
    exact ih l (by omega) (odd_mul _ o) (fun d t => leaves d (.both h t))

private theorem drop (j k w : ℕ) {i p : ℕ} (h : i≤p) :
    potential j k (3^i*w) ≤ potential j (k+p) w := by
  have t : 3^i ≤ 2^p * 2^p := by
    rw [←mul_pow]
    exact (Nat.pow_le_pow_right (by decide : 0<3) h).trans (Nat.pow_le_pow_left (by decide) p)
  calc
    _ = potential j k w * 3^i := by unfold potential mass; ring
    _ ≤ potential j k w * (2^p*2^p) := Nat.mul_le_mul_left _ t
    _ = _ := by unfold potential mass; rw [pow_add]; ring

/-- Each step preserves or decreases the product of the displacement and
the power of two still available. There is no constant cap on depth. -/
theorem terminal (g : R.Good j) (t : Leaf R j k w d) (h : R.h≤k) (o : w%2=1) :
    ∃ l z, R.h≤l ∧ l<R.limit ∧ z%2=1 ∧ d=addr j l z ∧
      potential j l z ≤ potential j k w := by
  have i := g.2.2.2.1
  have s := g.2.2.2.2.1
  induction t with
  | stop l => exact ⟨_,_,h,l,o,rfl,le_rfl⟩
  | @left k w d base _ ih =>
    obtain ⟨l,z,a,b,c,e,u⟩:=ih (by omega) (odd_mul _ o)
    refine ⟨l,z,a,b,c,e,u.trans ?_⟩
    rw [show k+R.p+R.r=k+R.r+R.p by omega]
    exact drop j _ _ i
  | @right k w d base _ ih =>
    obtain ⟨l,z,a,b,c,e,u⟩:=ih (by omega) (odd_mul _ o)
    exact ⟨l,z,a,b,c,e,u.trans (drop j _ _ s)⟩
  | @both k w d base _ ih =>
    obtain ⟨l,z,a,b,c,e,u⟩:=ih base (odd_mul _ o)
    refine ⟨l,z,a,b,c,e,u.trans ?_⟩
    rw [Nat.add_assoc]
    exact drop j _ _ (Nat.add_le_add i s)

private theorem budget (j k : ℕ) (p : 0<k) (o : w%2=1) :
    addr j k w ≤ potential j k w ∧ potential j k w ≤ (2*addr j k w)^2 := by
  have pp := Nat.two_pow_pos j
  have zz := Nat.mul_pos (Nat.two_pow_pos k) (show 0<w by omega)
  have dim : 2 ≤ 2^k*w :=
    (Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤k from p)).trans
      (Nat.le_mul_of_pos_right _ (show 0<w by omega))
  have a : addr j k w + 294912*2^j = 7570 + mass j k w := by
    unfold addr mass
    rw [show 2^j*(2^k*w-1)=2^j*(2^k*w)-2^j by rw [Nat.mul_sub,mul_one]]
    have l := Nat.le_mul_of_pos_right (2^j) zz
    omega
  have b : 2^j*2 ≤ 2^j*(2^k*w) := Nat.mul_le_mul_left _ dim
  have c : 2^k ≤ 2^j*(2^k*w) := (Nat.le_mul_of_pos_right _ (show 0<w by omega)).trans
    (Nat.le_mul_of_pos_left _ pp)
  unfold mass at a
  unfold potential mass
  constructor
  · exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k))
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem size (g : R.Good j) (t : Leaf R j k w d) (h : R.h≤k) (o : w%2=1) :
    d ≤ (2*addr j k w)^2 := by
  obtain ⟨l,z,a,_,c,rfl,u⟩:=terminal g t h o
  exact (budget j l (g.1.trans_le a) c).1.trans (u.trans (budget j k (g.1.trans_le h) o).2)

#print axioms square
#print axioms solve
#print axioms terminal
#print axioms size

end CollatzConjecture.PowerSignedDepth
