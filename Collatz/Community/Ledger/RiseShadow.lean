import Mathlib

/-!
# Compression of inverse prefixes along an odd rise

The letters false and true denote D and I, respectively, in inverse
chronological order from the target. The projected path at -1 has
coordinate -1-d. We keep d in the natural numbers and prove that the
parity of d recovers the final letter. A first D rules out extra I
letters looping at -1.
-/

namespace CollatzConjecture.RiseShadow

/-- The projected distance from -1. Exactness of the division in an
I step is part of Valid. -/
def dist (w : List Bool) : ℕ :=
  w.foldl (fun d b => if b then 2 * d / 3 else 2 * d + 1) 0

@[simp] theorem dist_nil : dist [] = 0 := rfl

@[simp] theorem dist_D (w : List Bool) : dist (w ++ [false]) = 2 * dist w + 1 := by
  simp [dist]

@[simp] theorem dist_I (w : List Bool) : dist (w ++ [true]) = 2 * dist w / 3 := by
  simp [dist]

/-- A legal projected path with no initial loop at -1. -/
inductive Valid : List Bool → Prop
  | nil : Valid []
  | double {w} : Valid w → Valid (w ++ [false])
  | inverseOdd {w} : Valid w → 0 < dist w → 3 ∣ dist w → Valid (w ++ [true])

theorem Valid.positive {w : List Bool} (hw : Valid w) (hne : w ≠ []) : 0 < dist w := by
  cases hw with
  | nil => contradiction
  | double => simp
  | inverseOdd _ hp hd =>
    rw [dist_I]
    omega

theorem Valid.bound {w : List Bool} (hw : Valid w) : dist w < 2 ^ w.count false := by
  induction hw with
  | nil => simp
  | double _ ih =>
    rw [dist_D, List.count_append]
    simp only [List.count_singleton, BEq.rfl, ite_true, pow_succ]
    omega
  | inverseOdd _ _ _ ih =>
    rw [dist_I, List.count_append]
    simp
    omega

/-- No start, target, or letter counts are fixed. In particular this
recovers the number of inverse odd steps as well as the word. -/
theorem dist_injective {u v : List Bool} (hu : Valid u) (hv : Valid v)
    (he : dist u = dist v) : u = v := by
  induction hu generalizing v with
  | nil =>
    by_cases h : v = []
    · exact h.symm
    · have pos := hv.positive h
      simp at he
      omega
  | @double w _ ih =>
    rw [dist_D] at he
    cases hv with
    | nil => simp at he
    | double hv =>
      rw [dist_D] at he
      rw [ih hv (by omega)]
    | inverseOdd _ _ hd =>
      rw [dist_I] at he
      omega
  | @inverseOdd w _ hp hd ih =>
    rw [dist_I] at he
    cases hv with
    | nil =>
      rw [dist_nil] at he
      omega
    | double =>
      rw [dist_D] at he
      omega
    | inverseOdd hv _ hd' =>
      rw [dist_I] at he
      rw [ih hv (by omega)]

/-- An ending I gives an even code. Its half lies in a smaller interval. -/
theorem Valid.ending {w : List Bool} (hw : Valid w) (last : w.getLast? = some true) :
    0 < dist w / 2 ∧ dist w = 2 * (dist w / 2) ∧
    dist w / 2 ≤ (2 ^ w.count false - 1) / 3 := by
  cases hw with
  | nil => simp at last
  | double => simp at last
  | inverseOdd h hp hd =>
    have hb := h.bound
    rw [dist_I, List.count_append]
    simp
    omega

/-- All projected prefixes with a fixed number of doubles ending with I.
There is no cutoff on the number of I letters. -/
def pool (a : ℕ) : Set (List Bool) :=
  {w | Valid w ∧ w.getLast? = some true ∧ w.count false = a}

/-- Count the union over all odd counts simultaneously. -/
theorem pool_count (a : ℕ) :
    (pool a).Finite ∧ (pool a).ncard ≤ (2 ^ a - 1) / 3 := by
  let f : List Bool → ℕ := fun w => dist w / 2
  let T := Set.Ioc 0 ((2 ^ a - 1) / 3)
  have maps : Set.MapsTo f (pool a) T := by
    rintro w ⟨hw, last, rfl⟩
    obtain ⟨hp, _, hb⟩ := hw.ending last
    exact ⟨hp, hb⟩
  have inj : Set.InjOn f (pool a) := by
    rintro u ⟨hu, lu, _⟩ v ⟨hv, lv, _⟩ he
    apply dist_injective hu hv
    exact (hu.ending lu).2.1.trans ((congrArg (2 * ·) he).trans (hv.ending lv).2.1.symm)
  have ft : T.Finite := Set.finite_Ioc _ _
  refine ⟨Set.Finite.of_injOn maps inj ft, ?_⟩
  simpa [T] using Set.ncard_le_ncard_of_injOn f maps inj ft

/-! ## Transfer to genuine inverse paths -/

/-- D doubles a natural number. I is an exact inverse odd step. -/
inductive Run (start : ℕ) : List Bool → ℕ → Prop
  | nil : Run start [] start
  | double {w x} : Run start w x → Run start (w ++ [false]) (2*x)
  | inverseOdd {w x y} : Run start w x → 2*x+2 = 3*(y+1) → Run start (w ++ [true]) y

private theorem head_of_append {w : List Bool} {b : Bool}
    (head : (w ++ [b]).head? ≠ some true) : w.head? ≠ some true := by
  cases w <;> simp_all

/-- For a genuine path starting one below a multiple of 3^q, where q
is the entire odd count of the path, the projection is legal and the
displacement formula is exact. -/
theorem Run.project {start x v : ℕ} {w : List Bool}
    (path : Run start w x) (head : w.head? ≠ some true)
    (hs : start+1 = 3 ^ w.count true * v) :
    Valid w ∧ x + 1 + dist w = 2 ^ w.length * v := by
  induction path generalizing v with
  | nil =>
    refine ⟨.nil, ?_⟩
    simpa using hs
  | @double w x _ ih =>
    simp at hs
    obtain ⟨hw, he⟩ := ih (head_of_append head) hs
    refine ⟨.double hw, ?_⟩
    rw [dist_D, List.length_append, List.length_singleton, pow_succ', mul_assoc, ← he]
    omega
  | @inverseOdd w x y _ edge ih =>
    have hs' : start+1 = 3 ^ w.count true * (3*v) := by
      simpa [pow_succ, mul_assoc] using hs
    obtain ⟨hw, he⟩ := ih (head_of_append head) hs'
    have hp := hw.positive (by rintro rfl; simp at head)
    rw [mul_left_comm] at he
    have hd : 3 ∣ dist w := by omega
    refine ⟨.inverseOdd hw hp hd, ?_⟩
    rw [dist_I, List.length_append, List.length_singleton, pow_succ', mul_assoc]
    omega

/-- Conversely every valid projected word lifts to a legal inverse path
on every target in its prescribed progression. -/
theorem Valid.lift {start v : ℕ} {w : List Bool}
    (hw : Valid w) (hs : start+1 = 3 ^ w.count true * v) :
    ∃ x, Run start w x ∧ x + 1 + dist w = 2 ^ w.length * v := by
  induction hw generalizing v with
  | nil =>
    refine ⟨start, .nil, ?_⟩
    simpa using hs
  | @double w _ ih =>
    simp at hs
    obtain ⟨x, path, he⟩ := ih hs
    refine ⟨2*x, .double path, ?_⟩
    rw [dist_D, List.length_append, List.length_singleton, pow_succ', mul_assoc, ← he]
    omega
  | @inverseOdd w _ _ hd ih =>
    have hs' : start+1 = 3 ^ w.count true * (3*v) := by
      simpa [pow_succ, mul_assoc] using hs
    obtain ⟨x, path, he⟩ := ih hs'
    rw [mul_left_comm] at he
    obtain ⟨y, hy⟩ : ∃ y : ℕ, 2*x+2 = 3*(y+1) := by
      refine ⟨(2*x+2)/3 - 1, ?_⟩
      omega
    refine ⟨y, .inverseOdd path hy, ?_⟩
    rw [dist_I, List.length_append, List.length_singleton, pow_succ', mul_assoc]
    omega

/-- Exact transfer between the rise endpoint m_q and the base m. Both
the legality test and the loss d are independent of v. We use an
additive identity to avoid truncated subtraction. -/
theorem transfer {m mq v x : ℕ} {w : List Bool}
    (head : w.head? ≠ some true)
    (rise : mq+1 = 3 ^ w.count true * v) (base : m+1 = 2 ^ w.count true * v) :
    Run mq w x ↔ Valid w ∧ x + 1 + dist w = 2 ^ w.count false * (m+1) := by
  have eq : 2 ^ w.count false * (m+1) = 2 ^ w.length * v := by
    rw [base, ← mul_assoc, ← pow_add, List.count_false_add_count_true]
  rw [eq]
  refine ⟨fun path => path.project head rise, ?_⟩
  rintro ⟨hw, hx⟩
  obtain ⟨y, path, hy⟩ := hw.lift rise
  rwa [show x = y by omega]

/-- Equivalent formulation when the rise is given by its cleared
rational identity rather than a specified common quotient. -/
theorem transfer_cleared {m mq x : ℕ} {w : List Bool}
    (head : w.head? ≠ some true)
    (rise : 2 ^ w.count true * (mq+1) = 3 ^ w.count true * (m+1)) :
    Run mq w x ↔ Valid w ∧ x + 1 + dist w = 2 ^ w.count false * (m+1) := by
  have cop := (show Nat.Coprime 2 3 by decide).pow_left (w.count true)
  have dv := (cop.pow_right (w.count true)).dvd_of_dvd_mul_left
    (show 2 ^ w.count true ∣ 3 ^ w.count true * (m+1) from ⟨mq+1, rise.symm⟩)
  obtain ⟨v, hv⟩ := dv
  apply transfer head _ hv
  apply Nat.mul_left_cancel (by positivity : 0 < 2 ^ w.count true)
  rw [rise, hv, mul_left_comm]

theorem Valid.initial {w : List Bool} (hw : Valid w) :
    w = [] ∨ w.head? = some false := by
  induction hw with
  | nil => exact Or.inl rfl
  | double _ ih =>
    rcases ih with rfl | h
    · simp
    · simp [List.head?_append, h]
  | inverseOdd _ hp _ ih =>
    rcases ih with rfl | h
    · simp at hp
    · simp [List.head?_append, h]

theorem Run.positive {start x : ℕ} {w : List Bool} (path : Run start w x)
    (hp : 0 < start) : 0 < x := by
  induction path with
  | nil => exact hp
  | double _ ih => omega
  | inverseOdd _ _ ih => omega

/-- The union over all positive bases m, all integral rise points mq,
and every odd count q. The words start with D and stop at their last I. -/
def actual (a : ℕ) : Set (List Bool) :=
  {w | w.head? = some false ∧ w.getLast? = some true ∧ w.count false = a ∧
    ∃ m mq x : ℕ, 0 < m ∧ 0 < mq ∧ 0 < x ∧
      2 ^ w.count true * (mq+1) = 3 ^ w.count true * (m+1) ∧ Run mq w x}

/-- The all-bases union gives exactly the projected pool. -/
theorem actual_eq_pool (a : ℕ) : actual a = pool a := by
  ext w
  constructor
  · rintro ⟨head, last, cnt, m, mq, x, _, _, _, rise, path⟩
    have hh : w.head? ≠ some true := by simp [head]
    exact ⟨((transfer_cleared hh rise).mp path).1, last, cnt⟩
  · rintro ⟨hw, last, cnt⟩
    have head := hw.initial.resolve_left (by rintro rfl; simp at last)
    let m := 2 ^ w.count true * 2 - 1
    let mq := 3 ^ w.count true * 2 - 1
    have h2 : 0 < 2 ^ w.count true := by positivity
    have h3 : 0 < 3 ^ w.count true := by positivity
    have hm : m+1 = 2 ^ w.count true * 2 := by unfold m; omega
    have hq : mq+1 = 3 ^ w.count true * 2 := by unfold mq; omega
    obtain ⟨x, path, _⟩ := hw.lift hq
    have pm : 0 < m := by omega
    have pq : 0 < mq := by omega
    refine ⟨head, last, cnt, m, mq, x, pm, pq, path.positive pq, ?_, path⟩
    rw [hm, hq, mul_left_comm]

theorem actual_count (a : ℕ) :
    (actual a).Finite ∧ (actual a).ncard ≤ (2 ^ a - 1) / 3 := by
  rw [actual_eq_pool]
  exact pool_count a

#print axioms pool_count
#print axioms actual_count
#print axioms transfer
#print axioms transfer_cleared

end CollatzConjecture.RiseShadow
