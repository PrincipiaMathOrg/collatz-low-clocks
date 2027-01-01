set_option maxRecDepth 10000
/- Hamming-distance catalogue bridge for shortcut-invariant
predicates.

OverlapBridge (n-236d4436cc) treats inclusion-exclusion,
UnionBoundBridge (n-92eb0ed617) union bounds,
ComplementBridge (n-b86ad830de) residual counts, and
MajorityBridge (n-25deb56f11) majority catalogues.  This
file is the Hamming interface: the symmetric-difference
distance between two residue catalogues, its metric
properties, the exact identities tying it to the two
counts and their overlap, and payment assembly when a
paid catalogue is at distance zero from a full one.
Standalone, no imports.

* `dist p q M` counts residues `r < M` where `p` and `q`
  disagree.  It is a metric on catalogues restricted
  below `M`: `dist_self`, `dist_symm`, `dist_triangle`,
  and `dist_eq_zero_iff` (distance zero iff the
  catalogues agree on every residue below `M`), so
  closeness of catalogues can be chained but a positive
  distance is never erased by relabelling.
* Exact identities, all sharp pointwise:
  `dist_add_two_mul_count_and` (distance plus twice the
  overlap count is the sum of the two counts, so the
  sum and the distance have the same parity,
  `exists_count_sum_eq_dist_add_two_mul`),
  `dist_add_count_and_eq_count_or` (distance plus overlap
  is the union count), and `count_add_dist_full`
  (distance to the full catalogue is exactly the
  residual count).  In particular
  `count_le_count_add_dist`: a catalogue's count exceeds
  another's by at most their distance, so a catalogue
  close to a short catalogue is itself short
  (`exists_uncovered_of_close_short`, Guarded-40 form
  `exists_uncovered_guarded40_of_close_short`) -- small
  perturbations of a catalogue cannot manufacture the
  missing coverage.
* Complementation is an isometry
  (`dist_comp_comp`) and a catalogue is at maximal
  distance `M` from its complement (`dist_comp_self`).
* Payment assembly: if every class covered by `p` is
  paid, `q` is full, and `dist p q M = 0`, every
  parameter is paid (`q_of_dist_zero_full`), with
  Guarded (`82 + 576 * u`, including the 40-class form)
  and affine Unified-style row forms.  Exhibiting a
  concrete paid catalogue at distance zero from a full
  one -- equivalently a full paid catalogue -- remains
  the work; positive distance to full is exactly the
  unpaid residual, not coverage.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no catalogue for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does
not prove Collatz. -/

namespace HammingBridge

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

/-- Pointwise symmetric difference of two catalogues. -/
def xorCat (p q : Nat → Bool) (r : Nat) : Bool :=
  Bool.xor (p r) (q r)

/-- Pointwise intersection of two catalogues. -/
def andCat (p q : Nat → Bool) (r : Nat) : Bool :=
  p r && q r

/-- Pointwise union of two catalogues. -/
def orCat (p q : Nat → Bool) (r : Nat) : Bool :=
  p r || q r

/-- Pointwise complement of a catalogue. -/
def comp (p : Nat → Bool) (r : Nat) : Bool :=
  !p r

/-- Hamming distance below `M`: residues where `p` and `q`
disagree. -/
def dist (p q : Nat → Bool) (M : Nat) : Nat :=
  count (xorCat p q) M

theorem count_le (p : Nat → Bool) (M : Nat) :
    count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ M ih =>
    show count p M + (if p M then 1 else 0) ≤ M + 1
    split <;> omega

theorem all_of_count_eq {p : Nat → Bool} {M : Nat}
    (h : count p M = M) : ∀ r : Nat, r < M → p r = true := by
  revert h
  induction M with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    have hle := count_le p n
    have hstep : count p n + (if p n then 1 else 0) = n + 1 := h
    by_cases hrM : r = n
    · by_cases hp : p n = true
      · rw [hrM]; exact hp
      · have hf : p n = false := by
          cases hpm : p n with
          | false => rfl
          | true => exact absurd hpm hp
        rw [hf] at hstep
        simp at hstep
        omega
    · have hr' : r < n := by omega
      have hpM : p n = true := by
        by_cases hp : p n = true
        · exact hp
        · have hf : p n = false := by
            cases hpm : p n with
            | false => rfl
            | true => exact absurd hpm hp
          rw [hf] at hstep
          simp at hstep
          omega
      rw [hpM] at hstep
      simp at hstep
      exact ih hstep r hr'

theorem exists_false_of_count_lt {p : Nat → Bool} {M : Nat}
    (h : count p M < M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  revert h
  induction M with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    have hstep : count p n + (if p n then 1 else 0) < n + 1 := h
    by_cases hp : p n = true
    · rw [hp] at hstep
      simp at hstep
      rcases ih hstep with ⟨r, hr, hpr⟩
      exact ⟨r, by omega, hpr⟩
    · have hf : p n = false := by
        cases hpm : p n with
        | false => rfl
        | true => exact absurd hpm hp
      exact ⟨n, by omega, hf⟩

theorem count_eq_zero_iff {p : Nat → Bool} {M : Nat} :
    count p M = 0 ↔ ∀ r : Nat, r < M → p r = false := by
  constructor
  · intro h
    revert h
    induction M with
    | zero => intro _ r hr; omega
    | succ n ih =>
      intro h r hr
      have hstep : count p n + (if p n then 1 else 0) = 0 := h
      have hc : count p n = 0 := by omega
      by_cases hrM : r = n
      · rw [hrM]
        cases hpm : p n with
        | false => rfl
        | true =>
          rw [hpm] at hstep
          simp at hstep
      · exact ih hc r (by omega)
  · intro h
    revert h
    induction M with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      show count p n + (if p n then 1 else 0) = 0
      rw [h n (by omega)]
      simp [ih (fun r hr => h r (by omega))]

/-- Distance from a catalogue to itself is zero. -/
theorem dist_self (p : Nat → Bool) (M : Nat) :
    dist p p M = 0 := by
  apply count_eq_zero_iff.mpr
  intro r _
  show Bool.xor (p r) (p r) = false
  cases p r <;> rfl

/-- Distance is symmetric. -/
theorem dist_symm (p q : Nat → Bool) (M : Nat) :
    dist p q M = dist q p M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show count (xorCat p q) M + (if xorCat p q M then 1 else 0)
        = count (xorCat q p) M + (if xorCat q p M then 1 else 0)
    have hxy : xorCat p q M = xorCat q p M := by
      show Bool.xor (p M) (q M) = Bool.xor (q M) (p M)
      cases p M <;> cases q M <;> rfl
    rw [hxy]
    have : count (xorCat p q) M = count (xorCat q p) M := ih
    omega

/-- Distance never exceeds the modulus. -/
theorem dist_le (p q : Nat → Bool) (M : Nat) :
    dist p q M ≤ M :=
  count_le (xorCat p q) M

/-- Triangle inequality: chaining closeness through an
intermediate catalogue bounds the end-to-end distance. -/
theorem dist_triangle (p q s : Nat → Bool) (M : Nat) :
    dist p s M ≤ dist p q M + dist q s M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ M ih =>
    show count (xorCat p s) M + (if xorCat p s M then 1 else 0)
        ≤ (count (xorCat p q) M + (if xorCat p q M then 1 else 0))
          + (count (xorCat q s) M + (if xorCat q s M then 1 else 0))
    have hps : count (xorCat p s) M
        ≤ count (xorCat p q) M + count (xorCat q s) M := ih
    cases hp : p M <;> cases hq : q M <;> cases hs : s M <;>
      simp [xorCat, hp, hq, hs] <;> omega

/-- Distance zero iff the catalogues agree below `M`. -/
theorem dist_eq_zero_iff {p q : Nat → Bool} {M : Nat} :
    dist p q M = 0 ↔ ∀ r : Nat, r < M → p r = q r := by
  constructor
  · intro h r hr
    have := count_eq_zero_iff.mp h r hr
    show p r = q r
    cases hp : p r <;> cases hq : q r <;>
      simp [xorCat, hp, hq] at this ⊢
  · intro h
    apply count_eq_zero_iff.mpr
    intro r hr
    show Bool.xor (p r) (q r) = false
    rw [h r hr]
    cases q r <;> rfl

/-- Exact identity: distance plus twice the overlap count
is the sum of the two counts. -/
theorem dist_add_two_mul_count_and (p q : Nat → Bool) (M : Nat) :
    dist p q M + 2 * count (andCat p q) M
      = count p M + count q M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    unfold dist at ih
    show (count (xorCat p q) M + (if xorCat p q M then 1 else 0))
        + 2 * (count (andCat p q) M + (if andCat p q M then 1 else 0))
      = (count p M + (if p M then 1 else 0))
        + (count q M + (if q M then 1 else 0))
    cases hp : p M <;> cases hq : q M <;>
      simp [xorCat, andCat, hp, hq] <;> omega

/-- Parity form: the sum of the counts and the distance
differ by an even number. -/
theorem exists_count_sum_eq_dist_add_two_mul
    (p q : Nat → Bool) (M : Nat) :
    ∃ k : Nat, count p M + count q M = dist p q M + 2 * k :=
  ⟨count (andCat p q) M,
    (dist_add_two_mul_count_and p q M).symm⟩

/-- Exact identity: distance plus overlap is the union
count, so distance is exactly the non-overlapping part
of the union. -/
theorem dist_add_count_and_eq_count_or (p q : Nat → Bool) (M : Nat) :
    dist p q M + count (andCat p q) M = count (orCat p q) M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    unfold dist at ih
    show (count (xorCat p q) M + (if xorCat p q M then 1 else 0))
        + (count (andCat p q) M + (if andCat p q M then 1 else 0))
      = count (orCat p q) M + (if orCat p q M then 1 else 0)
    cases hp : p M <;> cases hq : q M <;>
      simp [xorCat, andCat, orCat, hp, hq] <;> omega

/-- Distance to the full catalogue is exactly the residual
count: positive distance to full is uncovered residue,
not coverage. -/
theorem count_add_dist_full (p : Nat → Bool) (M : Nat) :
    count p M + dist p (fun _ => true) M = M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    unfold dist at ih
    show (count p M + (if p M then 1 else 0))
        + (count (xorCat p (fun _ => true)) M
          + (if xorCat p (fun _ => true) M then 1 else 0))
      = M + 1
    cases hp : p M <;> simp [xorCat, hp] <;> omega

/-- A catalogue's count exceeds another's by at most
their distance. -/
theorem count_le_count_add_dist (p q : Nat → Bool) (M : Nat) :
    count q M ≤ count p M + dist p q M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ M ih =>
    unfold dist at ih
    show count q M + (if q M then 1 else 0)
        ≤ (count p M + (if p M then 1 else 0))
          + (count (xorCat p q) M + (if xorCat p q M then 1 else 0))
    cases hp : p M <;> cases hq : q M <;>
      simp [xorCat, hp, hq] <;> omega

/-- A catalogue close to a short catalogue is itself
short: some residue is uncovered by it.  Small
perturbations cannot manufacture missing coverage. -/
theorem exists_uncovered_of_close_short {p q : Nat → Bool} {M : Nat}
    (h : count p M + dist p q M < M) :
    ∃ r : Nat, r < M ∧ q r = false :=
  exists_false_of_count_lt
    (Nat.lt_of_le_of_lt (count_le_count_add_dist p q M) h)

/-- Guarded-40 form: a catalogue within distance `d` of
one covering fewer than `40 - d` of the 40 classes
leaves some class uncovered. -/
theorem exists_uncovered_guarded40_of_close_short
    {p q : Nat → Bool}
    (h : count p 40 + dist p q 40 < 40) :
    ∃ r : Nat, r < 40 ∧ q r = false :=
  exists_uncovered_of_close_short h

/-- Complementation is an isometry. -/
theorem dist_comp_comp (p q : Nat → Bool) (M : Nat) :
    dist (comp p) (comp q) M = dist p q M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show count (xorCat (comp p) (comp q)) M
        + (if xorCat (comp p) (comp q) M then 1 else 0)
      = count (xorCat p q) M + (if xorCat p q M then 1 else 0)
    have hxy : xorCat (comp p) (comp q) M = xorCat p q M := by
      show Bool.xor (!p M) (!q M) = Bool.xor (p M) (q M)
      cases p M <;> cases q M <;> rfl
    rw [hxy]
    have : count (xorCat (comp p) (comp q)) M
        = count (xorCat p q) M := ih
    omega

/-- A catalogue is at maximal distance from its complement. -/
theorem dist_comp_self (p : Nat → Bool) (M : Nat) :
    dist p (comp p) M = M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show count (xorCat p (comp p)) M
        + (if xorCat p (comp p) M then 1 else 0) = M + 1
    have hxy : xorCat p (comp p) M = true := by
      show Bool.xor (p M) (!p M) = true
      cases p M <;> rfl
    rw [hxy]
    simp
    have : count (xorCat p (comp p)) M = M := ih
    omega

/-- Payment assembly at distance zero from full: every
class covered by `p` paid, `q` full, and `dist p q M = 0`
pays every parameter. -/
theorem q_of_dist_zero_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p q : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hdist : dist p q M = 0)
    (hfull : ∀ r : Nat, r < M → q r = true)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  have hagree := dist_eq_zero_iff.mp hdist (u % M) hr
  have hpr : p (u % M) = true := by
    rw [hagree]; exact hfull (u % M) hr
  exact q_of_paid hinv (hp (u % M) hr hpr u rfl)

/-- Count form of the distance-zero assembly. -/
theorem q_of_count_eq_of_dist_zero {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p q : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hdist : dist p q M = 0)
    (hcount : count q M = M)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) :=
  q_of_dist_zero_full hinv hM hdist (all_of_count_eq hcount) hp

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_dist_zero_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p q : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hdist : dist p q M = 0)
    (hfull : ∀ r : Nat, r < M → q r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_dist_zero_full hinv hM hdist hfull hp

/-- Guarded-40 form: distance zero over the 40 classes. -/
theorem q_guarded40_of_dist_zero_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p q : Nat → Bool}
    (hdist : dist p q 40 = 0)
    (hfull : ∀ r : Nat, r < 40 → q r = true)
    (hp : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_dist_zero_full hinv (by decide) hdist hfull hp

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_dist_zero_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {p q : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hdist : dist p q M = 0)
    (hfull : ∀ r : Nat, r < M → q r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_dist_zero_full hinv hM hdist hfull hp

/-- Gap localization: if some parameter is not paid, its
residue class is not paid, so no catalogue covering that
class can have all its covered classes paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % M, Nat.mod_lt u hM, fun hcp => hu (hcp u rfl)⟩

end HammingBridge
