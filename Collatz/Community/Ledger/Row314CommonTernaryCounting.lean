import Collatz.Community.Ledger.Row314Common13Phases

namespace CollatzConjecture.Row314CommonTernaryCounting

inductive Tree where
  | gap | full | fork (zero one two : Tree)

/-- The represented subset of the low d trits, numbered least significant first. -/
def read : Nat → Tree → Nat → Bool
  | _, .gap, _ => false
  | _, .full, _ => true
  | 0, .fork _ _ _, _ => false
  | d + 1, .fork a b c, n =>
    if n % 3 = 0 then read d a (n / 3) else if n % 3 = 1 then read d b (n / 3) else read d c (n / 3)

def volume : Nat → Tree → Nat
  | _, .gap => 0
  | d, .full => 3 ^ d
  | 0, .fork _ _ _ => 0
  | d + 1, .fork a b c => volume d a + volume d b + volume d c

/-- Convert between the leaf enumeration and an ordinary ternary address. -/
def address : Nat → Tree → Nat → Nat
  | 0, _, i => i
  | _ + 1, .full, i => i
  | _ + 1, .gap, _ => 0
  | d + 1, .fork a b c, i =>
    if i < volume d a then 3 * address d a i
    else if i < volume d a + volume d b then 3 * address d b (i - volume d a) + 1
    else 3 * address d c (i - (volume d a + volume d b)) + 2

def rank : Nat → Tree → Nat → Nat
  | 0, _, n => n
  | _ + 1, .full, n => n
  | _ + 1, .gap, _ => 0
  | d + 1, .fork a b c, n =>
    if n % 3 = 0 then rank d a (n / 3)
    else if n % 3 = 1 then volume d a + rank d b (n / 3)
    else volume d a + volume d b + rank d c (n / 3)

private theorem digit (x : Nat) (v : Nat) (h : v < 3) :
    (3 * x + v) % 3 = v ∧ (3 * x + v) / 3 = x := by omega

theorem address_spec (d : Nat) (t : Tree) (i : Nat) (h : i < volume d t) :
    address d t i < 3 ^ d ∧ read d t (address d t i) = true ∧ rank d t (address d t i) = i := by
  induction d generalizing t i with
  | zero =>
    cases t <;> simp_all [volume, address, read, rank]
  | succ d ih =>
    cases t with
    | gap => simp [volume] at h
    | full => exact ⟨h, rfl, rfl⟩
    | fork a b c =>
      change i < volume d a + volume d b + volume d c at h
      rw [pow_succ]
      by_cases ha : i < volume d a
      · obtain ⟨u, v, w⟩ := ih a i ha
        have dig := digit (address d a i) 0 (by decide)
        simp only [Nat.add_zero] at dig
        simp only [address, ha, ite_true, read, dig.1, dig.2, rank]
        exact ⟨by omega, v, w⟩
      · by_cases hb : i < volume d a + volume d b
        · obtain ⟨u, v, w⟩ := ih b (i - volume d a) (by omega)
          have dig := digit (address d b (i - volume d a)) 1 (by decide)
          simp only [address, ha, hb, ite_false, ite_true, read, dig.1, dig.2, rank, Nat.one_ne_zero]
          exact ⟨by omega, v, by omega⟩
        · obtain ⟨u, v, w⟩ := ih c (i - (volume d a + volume d b)) (by omega)
          have dig := digit (address d c (i - (volume d a + volume d b))) 2 (by decide)
          simp [address, ha, hb, read, dig.1, dig.2, rank, v, w]
          omega

theorem rank_spec (d : Nat) (t : Tree) (n : Nat) (bound : n < 3 ^ d) (hit : read d t n = true) :
    rank d t n < volume d t ∧ address d t (rank d t n) = n := by
  induction d generalizing t n with
  | zero =>
    cases t <;> simp_all [read, volume, address, rank]
  | succ d ih =>
    cases t with
    | gap => simp [read] at hit
    | full => exact ⟨bound, rfl⟩
    | fork a b c =>
      rw [pow_succ] at bound
      have half : n / 3 < 3 ^ d := by omega
      by_cases ha : n % 3 = 0
      · have h := ih a (n / 3) half (by simpa [read, ha] using hit)
        simp only [rank, ha, ite_true, address, h.1, volume]
        omega
      · by_cases hb : n % 3 = 1
        · have h := ih b (n / 3) half (by simpa [read, ha, hb] using hit)
          have bounds : ¬ volume d a + rank d b (n / 3) < volume d a := by omega
          have more : volume d a + rank d b (n / 3) < volume d a + volume d b := by omega
          simp only [rank, hb, Nat.one_ne_zero, ite_false, ite_true, address, bounds, more, Nat.add_sub_cancel_left, volume]
          omega
        · have h := ih c (n / 3) half (by simpa [read, ha, hb] using hit)
          have first : ¬ volume d a + volume d b + rank d c (n / 3) < volume d a := by omega
          have second : ¬ volume d a + volume d b + rank d c (n / 3) < volume d a + volume d b := by omega
          simp only [rank, ha, hb, ite_false, ite_true, address, first, second, Nat.add_sub_cancel_left, volume]
          omega

/-- A bijection certifies the exact size of the accepted set of ternary residues. -/
def enumeration (d : Nat) (t : Tree) : Fin (volume d t) ≃ {x : Fin (3^d) // read d t x.val = true} where
  toFun i := ⟨⟨_, (address_spec d t i i.isLt).1⟩, (address_spec d t i i.isLt).2.1⟩
  invFun x := ⟨_, (rank_spec d t x.val x.val.isLt x.property).1⟩
  left_inv i := Fin.ext (address_spec d t i i.isLt).2.2
  right_inv x := Subtype.ext (Fin.ext (rank_spec d t x.val x.val.isLt x.property).2)

/-- Every full leaf carries its original grant on every natural lift of that progression. -/
inductive Cover (F : Nat → Prop) : Nat → Nat → Type where
  | gap {r m} : Cover F r m
  | full {r m} (funded : ∀ k, F (r + m * k)) : Cover F r m
  | fork {r m} (zero : Cover F r (3*m)) (one : Cover F (r+m) (3*m))
      (two : Cover F (r+2*m) (3*m)) : Cover F r m

def shape {F : Nat → Prop} {r m : Nat} : Cover F r m → Tree
  | .gap => .gap
  | .full _ => .full
  | .fork a b c => .fork (shape a) (shape b) (shape c)

theorem funded {F : Nat → Prop} {r m : Nat} (book : Cover F r m) (d k : Nat)
    (hit : read d (shape book) k = true) : F (r + m * k) := by
  induction book generalizing d k with
  | gap => simp [shape, read] at hit
  | full paid => exact paid k
  | @fork r m a b c ia ib ic =>
    cases d with
    | zero => simp [shape, read] at hit
    | succ d =>
      by_cases h : k % 3 = 0
      · have eqn : k = 3 * (k / 3) := by omega
        have h' := ia d (k / 3) (by simpa only [shape, read, h, ite_true] using hit)
        have e : r + m * k = r + (3*m)*(k/3) := by
          conv_lhs => rw [eqn]
          ring
        rw [e]
        exact h'
      · by_cases j : k % 3 = 1
        · have eqn : k = 3 * (k / 3) + 1 := by omega
          have h' := ib d (k / 3) (by simpa only [shape, read, h, j, Nat.one_ne_zero, ite_false, ite_true] using hit)
          have e : r + m * k = (r + m) + (3*m)*(k/3) := by
            conv_lhs => rw [eqn]
            ring
          rw [e]
          exact h'
        · have eqn : k = 3 * (k / 3) + 2 := by omega
          have h' := ic d (k / 3) (by simpa only [shape, read, h, j, Nat.one_ne_zero, ite_false, ite_true] using hit)
          have e : r + m * k = (r + 2*m) + (3*m)*(k/3) := by
            conv_lhs => rw [eqn]
            ring
          rw [e]
          exact h'

#print axioms enumeration
#print axioms funded
end CollatzConjecture.Row314CommonTernaryCounting
