set_option maxRecDepth 10000
/- Interval catalogue bridge for shortcut-invariant predicates.

CatalogueCoverBridge (n-e189173b29) assembles arbitrary
residue catalogues, MonotoneCatalogueBridge (n-4fa150e4fb)
treats upward suffixes and downward prefixes, PartitionBridge
(n-d0e7b5773b) groups residues into blocks, and
ProductCatalogueBridge (n-b2cd6bb2ae) treats two coordinates.
This file is the one-coordinate interval interface: a catalogue
that is exactly a half-open interval `[a, b)` of residues,
its exact count, adjacent-interval merging, intersection,
complement as prefix-or-suffix, and interval/outside payment
assembly.  Standalone, no imports.

* `inInterval a b r` is `a ≤ r ∧ r < b` (Boolean).
  `count_interval` : for `a ≤ b ≤ M` the count below `M` is
  exactly `b - a`; in general it is `min b M - min a M`
  (`count_interval_general`), so an interval catalogue's
  density is its length over `M`, never more.
* Adjacent intervals merge with no double counting:
  `[a,b) ∪ [b,c) = [a,c)` pointwise
  (`interval_union_adjacent`) and counts add
  (`count_interval_adjacent`).  Overlapping intervals do
  not add: the intersection is the interval
  `[max a c, min b d)` (`interval_inter`), and the union
  count is at most the sum (`count_interval_union_le`).
* The complement of an interval is a prefix or a suffix
  (`not_interval_iff`): outside `[a,b)` means `r < a` or
  `b ≤ r`.  An interval short of the whole range leaves a
  concrete uncovered residue (`exists_uncovered_of_interval_lt`):
  interval coverage below full is not full coverage.
* Payment assembly: classes inside `[a,b)` paid plus classes
  outside paid pays every parameter (`q_of_interval_split`),
  with Guarded (`82 + 576 * u`, including the 40-class form)
  and affine Unified-style row forms.  Exhibiting an interval
  decomposition of a concrete Guarded/Unified catalogue and
  paying its classes remains the work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no interval catalogue for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does
not prove Collatz. -/

namespace IntervalBridge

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

/-- The half-open interval catalogue `[a, b)`. -/
def inInterval (a b r : Nat) : Bool :=
  decide (a ≤ r) && decide (r < b)

theorem inInterval_iff {a b r : Nat} :
    inInterval a b r = true ↔ a ≤ r ∧ r < b := by
  simp [inInterval]

theorem inInterval_false_iff {a b r : Nat} :
    inInterval a b r = false ↔ r < a ∨ b ≤ r := by
  constructor
  · intro h
    by_cases h2 : a ≤ r ∧ r < b
    · have : inInterval a b r = true := inInterval_iff.mpr h2
      rw [h] at this
      exact Bool.noConfusion this
    · omega
  · intro h
    cases hI : inInterval a b r with
    | false => rfl
    | true =>
      have h2 := inInterval_iff.mp hI
      omega

/-- Complement of an interval: prefix or suffix. -/
theorem not_interval_iff {a b r : Nat} :
    ¬ (a ≤ r ∧ r < b) ↔ r < a ∨ b ≤ r := by
  omega

theorem count_le (p : Nat → Bool) (M : Nat) :
    count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    show count p M + (if p M then 1 else 0) ≤ M + 1
    split <;> omega

theorem count_mono {p q : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = true → q r = true) :
    count p M ≤ count q M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    show count p M + (if p M then 1 else 0) ≤
      count q M + (if q M then 1 else 0)
    have ih' := ih (fun r hr => h r (by omega))
    by_cases hp : p M = true
    · have hq := h M (by omega) hp
      rw [if_pos hp, if_pos hq]; omega
    · have hp' : p M = false := by
        cases hM : p M with
        | false => rfl
        | true => exact absurd hM hp
      rw [if_neg (by simp [hp'])]
      split <;> omega

/-- Exact interval count below `M`, general form. -/
theorem count_interval_general (a b M : Nat) :
    count (inInterval a b) M = min b M - min a M := by
  induction M with
  | zero => simp [count]
  | succ M ih =>
    show count (inInterval a b) M +
        (if inInterval a b M then 1 else 0) =
      min b (M + 1) - min a (M + 1)
    rw [ih]
    by_cases h : inInterval a b M = true
    · have h2 := inInterval_iff.mp h
      rw [if_pos h]; omega
    · have h2 : inInterval a b M = false := by
        cases hM : inInterval a b M with
        | false => rfl
        | true => exact absurd hM h
      have h3 := inInterval_false_iff.mp h2
      rw [if_neg (by simp [h2])]; omega

/-- Exact interval count when the interval lies in range. -/
theorem count_interval {a b M : Nat} (hab : a ≤ b) (hbM : b ≤ M) :
    count (inInterval a b) M = b - a := by
  rw [count_interval_general]; omega

/-- An interval catalogue never covers more than its length. -/
theorem count_interval_le_length (a b M : Nat) :
    count (inInterval a b) M ≤ b - a := by
  rw [count_interval_general]; omega

/-- Nested intervals: count is monotone in the interval. -/
theorem count_interval_mono {a b c d M : Nat}
    (hca : c ≤ a) (hbd : b ≤ d) :
    count (inInterval a b) M ≤ count (inInterval c d) M := by
  apply count_mono
  intro r _ hr
  have h2 := inInterval_iff.mp hr
  exact inInterval_iff.mpr ⟨by omega, by omega⟩

/-- Adjacent intervals merge pointwise, no overlap. -/
theorem interval_union_adjacent {a b c r : Nat} (hab : a ≤ b)
    (hbc : b ≤ c) :
    (inInterval a b r || inInterval b c r) = inInterval a c r := by
  cases h1 : inInterval a b r <;> cases h2 : inInterval b c r <;>
    cases h3 : inInterval a c r <;> simp_all [inInterval_iff,
      inInterval_false_iff] <;> omega

/-- Adjacent interval counts add exactly. -/
theorem count_interval_adjacent {a b c M : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hcM : c ≤ M) :
    count (inInterval a b) M + count (inInterval b c) M =
      count (inInterval a c) M := by
  rw [count_interval hab (by omega), count_interval hbc hcM,
    count_interval (by omega) hcM]
  omega

/-- Intersection of intervals is an interval. -/
theorem interval_inter {a b c d r : Nat} :
    (inInterval a b r && inInterval c d r) =
      inInterval (max a c) (min b d) r := by
  cases h1 : inInterval a b r <;> cases h2 : inInterval c d r <;>
    cases h3 : inInterval (max a c) (min b d) r <;>
    simp_all [inInterval_iff, inInterval_false_iff] <;> omega

/-- Union of two intervals: count at most the sum
(overlap cannot be added as net coverage). -/
theorem count_interval_union_le (a b c d M : Nat) :
    count (fun r => inInterval a b r || inInterval c d r) M ≤
      count (inInterval a b) M + count (inInterval c d) M := by
  induction M with
  | zero => simp [count]
  | succ M ih =>
    show count _ M + (if (inInterval a b M || inInterval c d M)
        then 1 else 0) ≤
      (count (inInterval a b) M +
        (if inInterval a b M then 1 else 0)) +
      (count (inInterval c d) M +
        (if inInterval c d M then 1 else 0))
    cases h1 : inInterval a b M <;> cases h2 : inInterval c d M <;>
      simp [h1, h2] <;> omega

/-- An interval covering the whole range must start at `0`
and reach `M`. -/
theorem interval_full_iff {a b M : Nat} (hM : 0 < M) :
    count (inInterval a b) M = M ↔ a = 0 ∧ M ≤ b := by
  rw [count_interval_general]
  constructor
  · intro h; omega
  · rintro ⟨rfl, hb⟩; omega

/-- An interval short of full leaves a concrete uncovered
residue below `M`. -/
theorem exists_uncovered_of_interval_lt {a b M : Nat}
    (h : count (inInterval a b) M < M) :
    ∃ r : Nat, r < M ∧ inInterval a b r = false := by
  rw [count_interval_general] at h
  by_cases ha : 0 < a
  · exact ⟨0, by omega, inInterval_false_iff.mpr (Or.inl ha)⟩
  · have ha0 : a = 0 := by omega
    refine ⟨b, by omega, inInterval_false_iff.mpr (Or.inr (Nat.le_refl b))⟩

/-- Splitting at a point: `[0,M)` is `[0,b)` plus `[b,M)`,
counts add to `M`. -/
theorem count_interval_split {b M : Nat} (hbM : b ≤ M) :
    count (inInterval 0 b) M + count (inInterval b M) M = M := by
  rw [count_interval (Nat.zero_le b) hbM,
    count_interval hbM (Nat.le_refl M)]
  omega

/-- Interval/outside payment assembly: classes inside
`[a,b)` paid and classes outside paid pays every parameter. -/
theorem paid_of_interval_split {f : Nat → Nat} {M a b : Nat}
    (hM : 0 < M)
    (hin : ∀ r : Nat, r < M → a ≤ r → r < b → ClassPaid f r M)
    (hout : ∀ r : Nat, r < M → (r < a ∨ b ≤ r) → ClassPaid f r M)
    (u : Nat) :
    Paid (f u) := by
  have hr : u % M < M := Nat.mod_lt u hM
  by_cases h : a ≤ u % M ∧ u % M < b
  · exact hin (u % M) hr h.1 h.2 u rfl
  · have h2 : u % M < a ∨ b ≤ u % M := by omega
    exact hout (u % M) hr h2 u rfl

theorem q_of_interval_split {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M a b : Nat} (hM : 0 < M)
    (hin : ∀ r : Nat, r < M → a ≤ r → r < b → ClassPaid f r M)
    (hout : ∀ r : Nat, r < M → (r < a ∨ b ≤ r) → ClassPaid f r M)
    (u : Nat) :
    Q P (f u) :=
  q_of_paid hinv (paid_of_interval_split hM hin hout u)

/-- Guarded 40-class interval split form. -/
theorem q_guarded40_of_interval_split {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {a b : Nat}
    (hin : ∀ r : Nat, r < 40 → a ≤ r → r < b →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (hout : ∀ r : Nat, r < 40 → (r < a ∨ b ≤ r) →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_interval_split hinv (by omega) hin hout u

/-- Affine Unified-style row interval split form. -/
theorem q_affine_of_interval_split {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {A S M a b : Nat} (hM : 0 < M)
    (hin : ∀ r : Nat, r < M → a ≤ r → r < b →
      ClassPaid (fun u => A + S * u) r M)
    (hout : ∀ r : Nat, r < M → (r < a ∨ b ≤ r) →
      ClassPaid (fun u => A + S * u) r M)
    (u : Nat) :
    Q P (A + S * u) :=
  q_of_interval_split hinv hM hin hout u

/-- Gap localization: an unpaid parameter lives in an
unpaid residue class, inside or outside any interval. -/
theorem exists_unpaid_class_of_not_paid
    {f : Nat → Nat} {M u : Nat}
    (hu : ¬ Paid (f u)) :
    ∃ r : Nat, (r < M ∨ M = 0) ∧ ¬ ClassPaid f r M := by
  refine ⟨u % M, ?_, ?_⟩
  · cases hM : M with
    | zero => exact Or.inr rfl
    | succ M' =>
      left
      exact Nat.mod_lt u (by omega)
  · intro hclass
    exact hu (hclass u rfl)

end IntervalBridge
