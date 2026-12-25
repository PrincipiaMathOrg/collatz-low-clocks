set_option maxRecDepth 10000
/- Majority-vote catalogue bridge for shortcut-invariant
predicates.

PigeonholeBridge (n-e607e7ccd0) treats forced overlap of
catalogues whose counts sum past the modulus,
UnionBoundBridge (n-92eb0ed617) union bounds,
OverlapBridge (n-236d4436cc) inclusion-exclusion, and
ComplementBridge (n-b86ad830de) residual counts.  This
file is the majority interface: the pointwise majority of
three residue catalogues, its exact count inequalities,
the overlap forced between two strict-majority
catalogues, and payment assembly from a full majority.
Standalone, no imports.

* `maj3 p q s r` holds iff at least two of the three
  catalogues cover `r` (`maj3_true_iff`).  It sits between
  the threefold intersection and union, is idempotent and
  absorptive (`maj3 p p q = p`), and is symmetric in its
  arguments, so a majority catalogue cannot be inflated
  by repeating one catalogue.
* Count inequalities, both sharp pointwise: twice the
  majority count is at most the sum of the three counts
  (`two_mul_count_maj3_le`), and the sum of the three
  counts is at most twice the majority count plus the
  modulus (`count_sum_le_two_mul_count_maj3_add`).  In
  particular a full majority forces the three counts to
  sum to at least twice the modulus, and counts summing
  below twice the modulus leave a concrete residue
  covered by at most one catalogue
  (`exists_not_maj3_of_count_sum_lt`).
* Two strict-majority catalogues overlap somewhere
  (`exists_overlap_of_majority`, Guarded-40 form
  `exists_overlap_majority_guarded40`): counts each above
  half the modulus cannot be disjoint, so majority
  coverage of two catalogues is never disjoint new
  coverage.
* Payment assembly: if the majority catalogue is full
  and every class covered by any of the three catalogues
  is paid, every parameter is paid (`q_of_maj3_full`),
  with Guarded (`82 + 576 * u`, including the 40-class
  form) and affine Unified-style row forms.  Exhibiting
  three concrete catalogues, paying their covered
  classes, and showing the majority full remains the
  work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no catalogue for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does
not prove Collatz. -/

namespace MajorityBridge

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

/-- Pointwise majority of three catalogues: at least two cover. -/
def maj3 (p q s : Nat → Bool) (r : Nat) : Bool :=
  (p r && q r) || (p r && s r) || (q r && s r)

/-- Pointwise union of three catalogues. -/
def any3 (p q s : Nat → Bool) (r : Nat) : Bool :=
  p r || q r || s r

/-- Pointwise intersection of three catalogues. -/
def all3 (p q s : Nat → Bool) (r : Nat) : Bool :=
  p r && q r && s r

theorem maj3_true_iff {p q s : Nat → Bool} {r : Nat} :
    maj3 p q s r = true ↔
      (p r = true ∧ q r = true) ∨
      (p r = true ∧ s r = true) ∨
      (q r = true ∧ s r = true) := by
  cases hp : p r <;> cases hq : q r <;> cases hs : s r <;>
    simp [maj3, hp, hq, hs]

theorem maj3_false_iff {p q s : Nat → Bool} {r : Nat} :
    maj3 p q s r = false ↔
      (p r = false ∧ q r = false) ∨
      (p r = false ∧ s r = false) ∨
      (q r = false ∧ s r = false) := by
  cases hp : p r <;> cases hq : q r <;> cases hs : s r <;>
    simp [maj3, hp, hq, hs]

/-- Majority is idempotent: repeating one catalogue
manufactures no coverage. -/
theorem maj3_self (p : Nat → Bool) (r : Nat) :
    maj3 p p p r = p r := by
  cases h : p r <;> simp [maj3, h]

/-- Majority absorbs a repeated catalogue. -/
theorem maj3_absorb (p q : Nat → Bool) (r : Nat) :
    maj3 p p q r = p r := by
  cases hp : p r <;> cases hq : q r <;> simp [maj3, hp, hq]

theorem maj3_swap_left (p q s : Nat → Bool) (r : Nat) :
    maj3 p q s r = maj3 q p s r := by
  cases hp : p r <;> cases hq : q r <;> cases hs : s r <;>
    simp [maj3, hp, hq, hs]

theorem maj3_swap_right (p q s : Nat → Bool) (r : Nat) :
    maj3 p q s r = maj3 p s q r := by
  cases hp : p r <;> cases hq : q r <;> cases hs : s r <;>
    simp [maj3, hp, hq, hs]

theorem all3_le_maj3 {p q s : Nat → Bool} {r : Nat}
    (h : all3 p q s r = true) : maj3 p q s r = true := by
  cases hp : p r <;> cases hq : q r <;> cases hs : s r <;>
    simp_all [all3, maj3]

theorem maj3_le_any3 {p q s : Nat → Bool} {r : Nat}
    (h : maj3 p q s r = true) : any3 p q s r = true := by
  cases hp : p r <;> cases hq : q r <;> cases hs : s r <;>
    simp_all [any3, maj3]

theorem count_mono {p q : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = true → q r = true) :
    count p M ≤ count q M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    have ih' := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    show count p M + (if p M then 1 else 0) ≤
      count q M + (if q M then 1 else 0)
    cases hp : p M <;> cases hq : q M
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · exact absurd (h M (Nat.lt_succ_self M) hp) (by simp [hq])
    · simp [hp, hq]; omega

theorem count_le (p : Nat → Bool) (M : Nat) :
    count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    show count p M + (if p M then 1 else 0) ≤ M + 1
    cases h : p M <;> simp [h] <;> omega

theorem count_eq_of_all {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = true) :
    count p M = M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have ih' := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    show count p M + (if p M then 1 else 0) = M + 1
    rw [h M (Nat.lt_succ_self M)]
    simp [ih']

theorem all_of_count_eq {p : Nat → Bool} {M : Nat}
    (h : count p M = M) :
    ∀ r : Nat, r < M → p r = true := by
  induction M with
  | zero => intro r hr; exact absurd hr (Nat.not_lt_zero r)
  | succ M ih =>
    intro r hr
    have hle := count_le p M
    have h' : count p M + (if p M then 1 else 0) = M + 1 := h
    have hM : p M = true := by
      cases hp : p M with
      | false =>
        rw [hp] at h'
        simp at h'
        omega
      | true => rfl
    have hcount : count p M = M := by
      rw [hM] at h'
      simp at h'
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
    · exact ih hcount r hr'
    · exact hM

theorem exists_false_of_count_lt {p : Nat → Bool} {M : Nat}
    (h : count p M < M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  apply Classical.byContradiction
  intro hc
  have hall : ∀ r : Nat, r < M → p r = true := by
    intro r hr
    cases hp : p r with
    | false => exact absurd ⟨r, hr, hp⟩ hc
    | true => rfl
  rw [count_eq_of_all hall] at h
  exact Nat.lt_irrefl M h

/-- Twice the majority count is at most the sum of the
three counts: each majority residue is counted at least
twice on the right. -/
theorem two_mul_count_maj3_le (p q s : Nat → Bool) (M : Nat) :
    2 * count (maj3 p q s) M ≤
      count p M + count q M + count s M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    show 2 * (count (maj3 p q s) M +
        (if maj3 p q s M then 1 else 0)) ≤
      (count p M + (if p M then 1 else 0)) +
      (count q M + (if q M then 1 else 0)) +
      (count s M + (if s M then 1 else 0))
    cases hp : p M <;> cases hq : q M <;> cases hs : s M <;>
      simp [maj3, hp, hq, hs] <;> omega

/-- The sum of the three counts is at most twice the
majority count plus the modulus: a non-majority residue
is counted at most once on the left. -/
theorem count_sum_le_two_mul_count_maj3_add
    (p q s : Nat → Bool) (M : Nat) :
    count p M + count q M + count s M ≤
      2 * count (maj3 p q s) M + M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    show (count p M + (if p M then 1 else 0)) +
        (count q M + (if q M then 1 else 0)) +
        (count s M + (if s M then 1 else 0)) ≤
      2 * (count (maj3 p q s) M +
        (if maj3 p q s M then 1 else 0)) + (M + 1)
    cases hp : p M <;> cases hq : q M <;> cases hs : s M <;>
      simp [maj3, hp, hq, hs] <;> omega

/-- A full majority forces the three counts to sum to at
least twice the modulus. -/
theorem two_mul_le_count_sum_of_maj3_full
    {p q s : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → maj3 p q s r = true) :
    2 * M ≤ count p M + count q M + count s M := by
  have hcount : count (maj3 p q s) M = M := count_eq_of_all h
  have hle := two_mul_count_maj3_le p q s M
  omega

/-- Counts summing below twice the modulus leave a
concrete residue covered by at most one catalogue. -/
theorem exists_not_maj3_of_count_sum_lt
    {p q s : Nat → Bool} {M : Nat}
    (h : count p M + count q M + count s M < 2 * M) :
    ∃ r : Nat, r < M ∧ maj3 p q s r = false := by
  apply exists_false_of_count_lt
  have hle := two_mul_count_maj3_le p q s M
  omega

theorem count_all3_le_count_maj3 (p q s : Nat → Bool) (M : Nat) :
    count (all3 p q s) M ≤ count (maj3 p q s) M :=
  count_mono (fun r _ hr => all3_le_maj3 hr)

theorem count_maj3_le_count_any3 (p q s : Nat → Bool) (M : Nat) :
    count (maj3 p q s) M ≤ count (any3 p q s) M :=
  count_mono (fun r _ hr => maj3_le_any3 hr)

/-- Disjoint catalogues have counts summing to at most
the modulus. -/
theorem count_add_le_of_disjoint {p q : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → ¬ (p r = true ∧ q r = true)) :
    count p M + count q M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    have ih' := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    show (count p M + (if p M then 1 else 0)) +
        (count q M + (if q M then 1 else 0)) ≤ M + 1
    cases hp : p M <;> cases hq : q M
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · exact absurd ⟨hp, hq⟩ (h M (Nat.lt_succ_self M))

/-- Counts summing past the modulus force an overlap. -/
theorem exists_overlap_of_count_add_gt {p q : Nat → Bool} {M : Nat}
    (h : M < count p M + count q M) :
    ∃ r : Nat, r < M ∧ p r = true ∧ q r = true := by
  apply Classical.byContradiction
  intro hc
  have hdisj : ∀ r : Nat, r < M →
      ¬ (p r = true ∧ q r = true) := by
    intro r hr hboth
    exact hc ⟨r, hr, hboth.1, hboth.2⟩
  have hle := count_add_le_of_disjoint hdisj
  omega

/-- Two strict-majority catalogues overlap somewhere:
majority coverage is never disjoint new coverage. -/
theorem exists_overlap_of_majority {p q : Nat → Bool} {M : Nat}
    (hp : M / 2 < count p M) (hq : M / 2 < count q M) :
    ∃ r : Nat, r < M ∧ p r = true ∧ q r = true := by
  apply exists_overlap_of_count_add_gt
  omega

/-- Guarded-40 form: two catalogues each covering more
than 20 of the 40 classes overlap on some class. -/
theorem exists_overlap_majority_guarded40 {p q : Nat → Bool}
    (hp : 20 < count p 40) (hq : 20 < count q 40) :
    ∃ r : Nat, r < 40 ∧ p r = true ∧ q r = true :=
  exists_overlap_of_count_add_gt (by omega)

/-- Payment assembly from a full majority: every class
covered by any of the three catalogues paid, and the
majority full, pays every parameter. -/
theorem q_of_maj3_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p q s : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → maj3 p q s r = true)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hq : ∀ r : Nat, r < M → q r = true → ClassPaid f r M)
    (hs : ∀ r : Nat, r < M → s r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  rcases maj3_true_iff.mp (hfull (u % M) hr) with
    ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact q_of_paid hinv (hp (u % M) hr h1 u rfl)
  · exact q_of_paid hinv (hp (u % M) hr h1 u rfl)
  · exact q_of_paid hinv (hq (u % M) hr h1 u rfl)

/-- Count form of the majority assembly. -/
theorem q_of_count_maj3_eq {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p q s : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hcount : count (maj3 p q s) M = M)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hq : ∀ r : Nat, r < M → q r = true → ClassPaid f r M)
    (hs : ∀ r : Nat, r < M → s r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) :=
  q_of_maj3_full hinv hM (all_of_count_eq hcount) hp hq hs

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_maj3_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p q s : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → maj3 p q s r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r M)
    (hq : ∀ r : Nat, r < M → q r = true →
      ClassPaid (fun u => 82 + 576 * u) r M)
    (hs : ∀ r : Nat, r < M → s r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_maj3_full hinv hM hfull hp hq hs

/-- Guarded-40 form: majority over the 40 classes. -/
theorem q_guarded40_of_maj3_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p q s : Nat → Bool}
    (hfull : ∀ r : Nat, r < 40 → maj3 p q s r = true)
    (hp : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (hq : ∀ r : Nat, r < 40 → q r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (hs : ∀ r : Nat, r < 40 → s r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_maj3_full hinv (by decide) hfull hp hq hs

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_maj3_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {p q s : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → maj3 p q s r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => a + b * u) r M)
    (hq : ∀ r : Nat, r < M → q r = true →
      ClassPaid (fun u => a + b * u) r M)
    (hs : ∀ r : Nat, r < M → s r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_maj3_full hinv hM hfull hp hq hs

/-- Gap localization: if some parameter is not paid, its
residue class is covered by no catalogue whose classes
are all paid, so the majority there rests only on
catalogues with unpaid classes. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % M, Nat.mod_lt u hM, fun hcp => hu (hcp u rfl)⟩

end MajorityBridge
