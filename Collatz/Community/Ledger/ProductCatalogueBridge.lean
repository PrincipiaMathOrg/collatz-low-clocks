set_option maxRecDepth 10000
/- Product (two-coordinate) catalogue bridge for
shortcut-invariant predicates.

CatalogueCoverBridge (n-e189173b29) assembles one-coordinate
residue catalogues, CrtBridge lifts coprime one-coordinate
catalogues to a common modulus, OverlapBridge
(n-236d4436cc) and UnionBoundBridge (n-92eb0ed617) count
unions in one coordinate, and CatalogueDensityBridge
(n-f17225a239) treats one-coordinate density.  This file is
the two-coordinate interface: a catalogue `p a b` on pairs
of residues `a < M`, `b < N` (for example a dyadic
coordinate times a ternary coordinate), its pair count,
rectangle catalogues `pa a && pb b`, transposition, and
pair-class payment assembly.  Standalone, no imports.

* `count2 p M N` sums the row counts.  It is at most
  `M * N` (`count2_le`), equals `M * N` iff every pair is
  covered (`count2_eq_mul_iff`), and a shortfall exhibits a
  concrete uncovered pair
  (`exists_uncovered_pair_of_count2_lt`).
* Rectangle counts multiply exactly:
  `count2_rectangle` says the pair count of
  `fun a b => pa a && pb b` is `count pa M * count pb N`,
  so a rectangle's density is the product of the two
  one-coordinate densities, and (for positive `M, N`) a
  rectangle is full iff both factors are full
  (`rectangle_full_iff`).  A short factor leaves a whole
  uncovered row or column of the rectangle
  (`exists_uncovered_row_of_rectangle`, column form).
* Transposition preserves the pair count
  (`count2_transpose`): counting by rows or by columns
  manufactures no coverage.
* Row averaging: if every row covers at most `k` pairs the
  total is at most `M * k` (`count2_le_of_row_le`), and a
  total below `M * k` exhibits a row covering fewer than
  `k` pairs (`exists_row_lt_of_count2_lt`); column forms
  follow by transposition.
* Payment assembly: `PairClassPaid f a b M N` pays every
  parameter with `u % M = a` and `u % N = b`.  Paying every
  pair class pays every parameter (`paid_of_pair_classes`,
  `q_of_pair_classes`), with Guarded (`82 + 576 * u`,
  including a `5 x 8` split of the 40 classes) and affine
  Unified-style row forms.  One-coordinate payment is the
  special case where the second coordinate is ignored:
  `ClassPaid f a M` iff every `PairClassPaid f a b M N`
  (`classPaid_iff_pairClassPaid_all`, for `0 < N`).
  Exhibiting a concrete two-coordinate catalogue and
  paying its pair classes remains the work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no two-coordinate catalogue for a concrete Guarded/Unified
family, pays no residue class, does not prove Guarded
40/40 or Unified 40/40, discharges neither callback, and
does not prove Collatz. -/

namespace ProductCatalogueBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- The three catalogue payment modes for one buyer `B`
(as in MixedCatalogueBridge). -/
def Paid (B : Nat) : Prop :=
  ((∃ a : Nat, iter a B = 1) ∧ (∃ b : Nat, iter b (9 * B - 1) = 1)) ∨
  (∃ k : Nat, iter k B = iter k (9 * B - 1)) ∨
  (∃ H a c b d : Nat,
    iter a B = iter c H ∧ iter b (9 * B - 1) = iter d H)

/-- Every parameter of family `f` in residue class `r` mod `M`
is paid. -/
def ClassPaid (f : Nat → Nat) (r M : Nat) : Prop :=
  ∀ u : Nat, u % M = r → Paid (f u)

/-- Every parameter of family `f` in the pair class
`u % M = a`, `u % N = b` is paid. -/
def PairClassPaid (f : Nat → Nat) (a b M N : Nat) : Prop :=
  ∀ u : Nat, u % M = a → u % N = b → Paid (f u)

theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P n ↔ P (iter k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    show P n ↔ P (T (iter k n))
    exact ih.trans (hinv (iter k n))

theorem q_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat} (h : Paid B) :
    Q P B := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ | ⟨H, a, c, b, d, ha, hb⟩
  · have hb' := p_iter hinv b (9 * B - 1)
    rw [hb] at hb'
    exact (p_iter hinv a B).trans (by rw [ha]; exact hb'.symm)
  · exact (p_iter hinv k B).trans
      (by rw [hk]; exact (p_iter hinv k (9 * B - 1)).symm)
  · have hb' := p_iter hinv b (9 * B - 1)
    rw [hb] at hb'
    exact (p_iter hinv a B).trans
      (by rw [ha]
          exact ((p_iter hinv c H).symm.trans
            ((p_iter hinv d H).trans hb'.symm)))

/-- `count p M` is the number of residues `r < M` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => count p M + (if p M then 1 else 0)

theorem count_le (p : Nat → Bool) (M : Nat) : count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ M ih =>
    show count p M + (if p M then 1 else 0) ≤ M + 1
    split <;> omega

theorem count_eq_of_all {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = true) :
    count p M = M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show count p M + (if p M then 1 else 0) = M + 1
    rw [ih (fun r hr => h r (by omega)), h M (by omega)]
    simp

theorem all_of_count_eq {p : Nat → Bool} {M : Nat}
    (h : count p M = M) :
    ∀ r : Nat, r < M → p r = true := by
  induction M with
  | zero => intro r hr; omega
  | succ M ih =>
    intro r hr
    have hstep : count p M + (if p M then 1 else 0) = M + 1 := h
    have hle := count_le p M
    have hM : p M = true := by
      cases hp : p M with
      | false => rw [hp] at hstep; simp at hstep; omega
      | true => rfl
    rw [hM] at hstep
    simp at hstep
    by_cases hrM : r = M
    · rw [hrM]; exact hM
    · exact ih hstep r (by omega)

theorem exists_uncovered_of_count_lt {p : Nat → Bool} {M : Nat}
    (h : count p M < M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  apply Classical.byContradiction
  intro hcon
  have hall : ∀ r : Nat, r < M → p r = true := by
    intro r hr
    cases hp : p r with
    | false => exact absurd ⟨r, hr, hp⟩ hcon
    | true => rfl
  rw [count_eq_of_all hall] at h
  omega

/-- `count2 p M N` is the number of covered pairs
`a < M`, `b < N`, summed by rows. -/
def count2 (p : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | M + 1, N => count2 p M N + count (p M) N

theorem count2_le (p : Nat → Nat → Bool) (M N : Nat) :
    count2 p M N ≤ M * N := by
  induction M with
  | zero => simp [count2]
  | succ M ih =>
    show count2 p M N + count (p M) N ≤ (M + 1) * N
    have hrow := count_le (p M) N
    have : (M + 1) * N = M * N + N := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem count2_eq_mul_of_all {p : Nat → Nat → Bool} {M N : Nat}
    (h : ∀ a b : Nat, a < M → b < N → p a b = true) :
    count2 p M N = M * N := by
  induction M with
  | zero => simp [count2]
  | succ M ih =>
    show count2 p M N + count (p M) N = (M + 1) * N
    rw [ih (fun a b ha hb => h a b (by omega) hb),
      count_eq_of_all (fun b hb => h M b (by omega) hb),
      Nat.add_mul, Nat.one_mul]

theorem all_of_count2_eq_mul {p : Nat → Nat → Bool} {M N : Nat}
    (h : count2 p M N = M * N) :
    ∀ a b : Nat, a < M → b < N → p a b = true := by
  induction M with
  | zero => intro a b ha _; omega
  | succ M ih =>
    intro a b ha hb
    have hstep : count2 p M N + count (p M) N = (M + 1) * N := h
    have hle2 := count2_le p M N
    have hlerow := count_le (p M) N
    have hmul : (M + 1) * N = M * N + N := by rw [Nat.add_mul, Nat.one_mul]
    have hfull : count2 p M N = M * N := by omega
    have hrowfull : count (p M) N = N := by omega
    by_cases haM : a = M
    · rw [haM]
      exact all_of_count_eq hrowfull b hb
    · exact ih hfull a b (by omega) hb

/-- The pair count is full iff every pair is covered. -/
theorem count2_eq_mul_iff {p : Nat → Nat → Bool} {M N : Nat} :
    count2 p M N = M * N ↔
      ∀ a b : Nat, a < M → b < N → p a b = true :=
  ⟨all_of_count2_eq_mul, count2_eq_mul_of_all⟩

/-- A pair-count shortfall exhibits a concrete uncovered pair. -/
theorem exists_uncovered_pair_of_count2_lt
    {p : Nat → Nat → Bool} {M N : Nat}
    (h : count2 p M N < M * N) :
    ∃ a b : Nat, a < M ∧ b < N ∧ p a b = false := by
  apply Classical.byContradiction
  intro hcon
  have hall : ∀ a b : Nat, a < M → b < N → p a b = true := by
    intro a b ha hb
    cases hp : p a b with
    | false => exact absurd ⟨a, b, ha, hb, hp⟩ hcon
    | true => rfl
  rw [count2_eq_mul_of_all hall] at h
  omega

theorem count_and_const_left (c : Bool) (q : Nat → Bool) (N : Nat) :
    count (fun b => c && q b) N = if c then count q N else 0 := by
  cases c with
  | false =>
    simp only [Bool.false_and]
    induction N with
    | zero => rfl
    | succ N ih => show count (fun _ => false) N + _ = 0; simp [ih]
  | true =>
    simp only [Bool.true_and, ite_true]

/-- Rectangle counts multiply exactly: the pair count of
`fun a b => pa a && pb b` is the product of the two
one-coordinate counts. -/
theorem count2_rectangle (pa pb : Nat → Bool) (M N : Nat) :
    count2 (fun a b => pa a && pb b) M N =
      count pa M * count pb N := by
  induction M with
  | zero => simp [count2, count]
  | succ M ih =>
    show count2 (fun a b => pa a && pb b) M N +
        count (fun b => pa M && pb b) N =
      count pa (M + 1) * count pb N
    rw [ih, count_and_const_left]
    show count pa M * count pb N +
        (if pa M then count pb N else 0) =
      (count pa M + (if pa M then 1 else 0)) * count pb N
    cases hpa : pa M with
    | false => simp
    | true => simp [Nat.add_mul, Nat.one_mul]

/-- For positive side lengths, a rectangle is full iff both
factors are full: one short factor already leaves the
rectangle short. -/
theorem rectangle_full_iff {pa pb : Nat → Bool} {M N : Nat}
    (hM : 0 < M) (hN : 0 < N) :
    count2 (fun a b => pa a && pb b) M N = M * N ↔
      count pa M = M ∧ count pb N = N := by
  constructor
  · intro h
    have hall := all_of_count2_eq_mul h
    constructor
    · apply count_eq_of_all
      intro a ha
      have := hall a 0 ha hN
      simp at this
      exact this.1
    · apply count_eq_of_all
      intro b hb
      have := hall 0 b hM hb
      simp at this
      exact this.2
  · rintro ⟨ha, hb⟩
    rw [count2_rectangle, ha, hb]

/-- A short first factor leaves a whole uncovered row of the
rectangle. -/
theorem exists_uncovered_row_of_rectangle
    {pa pb : Nat → Bool} {M _N : Nat}
    (h : count pa M < M) :
    ∃ a : Nat, a < M ∧
      ∀ b : Nat, (fun x y => pa x && pb y) a b = false := by
  obtain ⟨a, ha, hpa⟩ := exists_uncovered_of_count_lt h
  exact ⟨a, ha, fun b => by simp [hpa]⟩

/-- A short second factor leaves a whole uncovered column of
the rectangle. -/
theorem exists_uncovered_col_of_rectangle
    {pa pb : Nat → Bool} {_M N : Nat}
    (h : count pb N < N) :
    ∃ b : Nat, b < N ∧
      ∀ a : Nat, (fun x y => pa x && pb y) a b = false := by
  obtain ⟨b, hb, hpb⟩ := exists_uncovered_of_count_lt h
  exact ⟨b, hb, fun a => by simp [hpb]⟩

theorem count2_succ_right (p : Nat → Nat → Bool) (M N : Nat) :
    count2 p M (N + 1) =
      count2 p M N + count (fun a => p a N) M := by
  induction M with
  | zero => simp [count2, count]
  | succ M ih =>
    show count2 p M (N + 1) + count (p M) (N + 1) =
      (count2 p M N + count (p M) N) +
        (count (fun a => p a N) M + (if p M N then 1 else 0))
    rw [ih]
    show count2 p M N + count (fun a => p a N) M +
        (count (p M) N + (if p M N then 1 else 0)) = _
    omega

theorem count2_zero_right (p : Nat → Nat → Bool) (M : Nat) :
    count2 p M 0 = 0 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show count2 p M 0 + count (p M) 0 = 0
    simp [count, ih]

/-- Transposition preserves the pair count: counting by rows
or by columns manufactures no coverage. -/
theorem count2_transpose (p : Nat → Nat → Bool) (M N : Nat) :
    count2 p M N = count2 (fun b a => p a b) N M := by
  induction M with
  | zero =>
    induction N with
    | zero => rfl
    | succ N ih =>
      show 0 = count2 (fun b a => p a b) N 0 +
        count (fun a => p a N) 0
      simp [count, count2_zero_right]
  | succ M ih =>
    show count2 p M N + count (p M) N =
      count2 (fun b a => p a b) N (M + 1)
    rw [count2_succ_right, ← ih]

/-- Row bound: every row covering at most `k` pairs bounds
the total by `M * k`. -/
theorem count2_le_of_row_le {p : Nat → Nat → Bool} {M N k : Nat}
    (h : ∀ a : Nat, a < M → count (p a) N ≤ k) :
    count2 p M N ≤ M * k := by
  induction M with
  | zero => simp [count2]
  | succ M ih =>
    show count2 p M N + count (p M) N ≤ (M + 1) * k
    have h1 := ih (fun a ha => h a (by omega))
    have h2 := h M (by omega)
    have : (M + 1) * k = M * k + k := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem count2_ge_of_row_ge {p : Nat → Nat → Bool} {M N k : Nat}
    (h : ∀ a : Nat, a < M → k ≤ count (p a) N) :
    M * k ≤ count2 p M N := by
  induction M with
  | zero => simp [count2]
  | succ M ih =>
    show (M + 1) * k ≤ count2 p M N + count (p M) N
    have h1 := ih (fun a ha => h a (by omega))
    have h2 := h M (by omega)
    have hmul : (M + 1) * k = M * k + k := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Row averaging: a total below `M * k` exhibits a row
covering fewer than `k` pairs. -/
theorem exists_row_lt_of_count2_lt {p : Nat → Nat → Bool}
    {M N k : Nat} (h : count2 p M N < M * k) :
    ∃ a : Nat, a < M ∧ count (p a) N < k := by
  apply Classical.byContradiction
  intro hcon
  have hrows : ∀ a : Nat, a < M → k ≤ count (p a) N := by
    intro a ha
    have hnot : ¬ count (p a) N < k :=
      fun hlt => hcon ⟨a, ha, hlt⟩
    omega
  have hle := count2_ge_of_row_ge
    (p := p) (M := M) (N := N) (k := k) hrows
  omega

/-- Column averaging, by transposition. -/
theorem exists_col_lt_of_count2_lt {p : Nat → Nat → Bool}
    {M N k : Nat} (h : count2 p M N < N * k) :
    ∃ b : Nat, b < N ∧ count (fun a => p a b) M < k := by
  rw [count2_transpose] at h
  exact exists_row_lt_of_count2_lt h

/-- Paying every pair class pays every parameter. -/
theorem paid_of_pair_classes {f : Nat → Nat} {M N : Nat}
    (hM : 0 < M) (hN : 0 < N)
    (h : ∀ a b : Nat, a < M → b < N → PairClassPaid f a b M N)
    (u : Nat) :
    Paid (f u) :=
  h (u % M) (u % N) (Nat.mod_lt u hM) (Nat.mod_lt u hN) u rfl rfl

theorem q_of_pair_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M N : Nat}
    (hM : 0 < M) (hN : 0 < N)
    (h : ∀ a b : Nat, a < M → b < N → PairClassPaid f a b M N)
    (u : Nat) :
    Q P (f u) :=
  q_of_paid hinv (paid_of_pair_classes hM hN h u)

/-- Guarded form: a `5 x 8` split of the 40 classes. -/
theorem q_guarded_of_pair_classes_5_8 {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (h : ∀ a b : Nat, a < 5 → b < 8 →
      PairClassPaid (fun u => 82 + 576 * u) a b 5 8)
    (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_pair_classes hinv (by omega) (by omega) h u

/-- Affine Unified-style row form. -/
theorem q_affine_of_pair_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {A S M N : Nat} (hM : 0 < M) (hN : 0 < N)
    (h : ∀ a b : Nat, a < M → b < N →
      PairClassPaid (fun u => A + S * u) a b M N)
    (u : Nat) :
    Q P (A + S * u) :=
  q_of_pair_classes hinv hM hN h u

/-- One-coordinate payment is pair payment ignoring the
second coordinate: `ClassPaid f a M` iff every pair class
over `a` is paid (for `0 < N`). -/
theorem classPaid_iff_pairClassPaid_all {f : Nat → Nat}
    {a M N : Nat} (hN : 0 < N) :
    ClassPaid f a M ↔
      ∀ b : Nat, b < N → PairClassPaid f a b M N := by
  constructor
  · intro h b _ u hu _
    exact h u hu
  · intro h u hu
    exact h (u % N) (Nat.mod_lt u hN) u hu rfl

/-- Gap localization: an unpaid parameter lives in an unpaid
pair class. -/
theorem exists_unpaid_pair_class_of_not_paid
    {f : Nat → Nat} {M N u : Nat}
    (hu : ¬ Paid (f u)) :
    ∃ a b : Nat, (a < M ∨ M = 0) ∧ (b < N ∨ N = 0) ∧
      ¬ PairClassPaid f a b M N := by
  refine ⟨u % M, u % N, ?_, ?_, ?_⟩
  · cases hM : M with
    | zero => exact Or.inr rfl
    | succ M' => exact Or.inl (Nat.mod_lt u (by omega))
  · cases hN : N with
    | zero => exact Or.inr rfl
    | succ N' => exact Or.inl (Nat.mod_lt u (by omega))
  · intro hclass
    exact hu (hclass u rfl rfl)

end ProductCatalogueBridge
