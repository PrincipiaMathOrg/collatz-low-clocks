set_option maxRecDepth 10000
/- Generating-function catalogue bridge for
shortcut-invariant predicates.

ComplementBridge (n-b86ad830de) treats residual
catalogues, HammingBridge (n-8f407419c3) catalogue
distance, SecondMomentBridge (n-1f79b3e4e8)
multiplicity moments, ClosureBridge (n-5641326ea4)
catalogue completion, and WalshBridge
(n-54d8635d79) the parity character.  This file is
the generating-polynomial interface: for a residue
catalogue `p` below `M`, evaluate

  `gen p M x = sum_{r < M, p r} x^r`

at a natural point `x`, against the full geometric
sum `geom M x = sum_{r < M} x^r`.  Standalone, no
imports.

* Evaluation at `1` is the count (`gen_one`), and
  for `x >= 1` the count is at most the evaluation
  (`count_le_gen`): a large evaluation is weighted
  coverage, with high residues weighted most, not
  plain coverage.
* `gen p M x <= geom M x` (`gen_le_geom`), with
  equality for a full catalogue (`gen_of_full`),
  and `gen p M x + gen (compCat p) M x = geom M x`
  (`gen_add_comp`): the complement evaluation is
  exactly the missing weight.
* For `x >= 1`, equality `gen p M x = geom M x`
  forces fullness (`full_of_gen_eq`), because a
  missing residue `r` contributes `x^r >= 1` to the
  complement evaluation (`pow_le_gen_of_true`).
  At `x = 0` this fails in general: only residue
  `0` is seen.  A short evaluation
  `gen p M x < geom M x` therefore leaves a concrete
  uncovered residue (`exists_uncovered_of_gen_lt`,
  Guarded-40 form at `x = 2`).
* Monotonicity in the catalogue (`gen_mono_cat`)
  and in the evaluation point (`gen_mono_x`),
  congruence below `M` (`gen_congr_below`), and
  inclusion-exclusion at the evaluation level
  `gen (or) + gen (and) = gen p + gen q`
  (`gen_or_add_gen_and`): overlap is counted twice,
  never manufactured.
* Geometric identity `geom M x + x^M = 1 + x *
  geom M x` (`geom_succ_mul`).
* Payment assembly `q_of_gen_full`: an evaluation
  attaining the geometric sum at some `x >= 1`,
  with every covered residue paid, pays every
  parameter, with Guarded (`82 + 576 * u`,
  including the 40-class form at `x = 2`) and
  affine Unified-style row forms.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It
exhibits no concrete Guarded/Unified catalogue,
pays no residue class, does not prove Guarded 40/40
or Unified 40/40, discharges neither callback, and
does not prove Collatz. -/

namespace GeneratingBridge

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

/-- Catalogue inclusion, pointwise. -/
def LeCat (p q : Nat → Bool) : Prop :=
  ∀ r : Nat, p r = true → q r = true

/-- Complement catalogue. -/
def compCat (p : Nat → Bool) (r : Nat) : Bool := !p r

/-- Union catalogue. -/
def orCat (p q : Nat → Bool) (r : Nat) : Bool := p r || q r

/-- Intersection catalogue. -/
def andCat (p q : Nat → Bool) (r : Nat) : Bool := p r && q r

/-- Generating evaluation `sum_{r < M, p r} x^r`. -/
def gen (p : Nat → Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => gen p x M + (if p M then x ^ M else 0)

/-- Full geometric sum `sum_{r < M} x^r`. -/
def geom (x : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => geom x M + x ^ M

/-- Evaluation at `1` is the count. -/
theorem gen_one (p : Nat → Bool) (M : Nat) :
    gen p 1 M = count p M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show gen p 1 n + (if p n then 1 ^ n else 0)
        = count p n + (if p n then 1 else 0)
    rw [ih]
    cases hp : p n <;> simp [hp]

/-- The geometric sum at `1` is the length. -/
theorem geom_one (M : Nat) : geom 1 M = M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show geom 1 n + 1 ^ n = n + 1
    rw [ih]; simp

/-- A covered residue contributes its full weight:
`x^r <= gen p M x` for `r < M` covered. -/
theorem pow_le_gen_of_true {p : Nat → Bool} {x : Nat} :
    ∀ {M r : Nat}, r < M → p r = true → x ^ r ≤ gen p x M := by
  intro M
  induction M with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr hpr
    show x ^ r ≤ gen p x n + (if p n then x ^ n else 0)
    by_cases hr' : r = n
    · subst hr'
      rw [hpr]; simp
    · have ih' := ih (r := r) (by omega) hpr
      cases hpn : p n <;> simp [hpn] <;> omega

/-- Evaluation is monotone in the catalogue. -/
theorem gen_mono_cat {p q : Nat → Bool} {x : Nat}
    (h : LeCat p q) (M : Nat) :
    gen p x M ≤ gen q x M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show gen p x n + (if p n then x ^ n else 0)
        ≤ gen q x n + (if q n then x ^ n else 0)
    cases hp : p n with
    | true => rw [h n hp]; simp; omega
    | false => simp; omega

/-- Evaluation is monotone in the point. -/
theorem gen_mono_x {p : Nat → Bool} {x y : Nat}
    (h : x ≤ y) (M : Nat) :
    gen p x M ≤ gen p y M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show gen p x n + (if p n then x ^ n else 0)
        ≤ gen p y n + (if p n then y ^ n else 0)
    have hpow : x ^ n ≤ y ^ n := Nat.pow_le_pow_left h n
    cases hp : p n <;> simp [hp] <;> omega

/-- For `x >= 1` the count is at most the evaluation:
weighted coverage dominates plain coverage. -/
theorem count_le_gen {p : Nat → Bool} {x : Nat}
    (hx : 1 ≤ x) (M : Nat) :
    count p M ≤ gen p x M := by
  rw [← gen_one]
  exact gen_mono_x hx M

/-- Evaluation never exceeds the geometric sum. -/
theorem gen_le_geom (p : Nat → Bool) (x M : Nat) :
    gen p x M ≤ geom x M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show gen p x n + (if p n then x ^ n else 0)
        ≤ geom x n + x ^ n
    cases hp : p n <;> simp [hp] <;> omega

/-- A full catalogue attains the geometric sum. -/
theorem gen_of_full {p : Nat → Bool} {x M : Nat}
    (hfull : ∀ r : Nat, r < M → p r = true) :
    gen p x M = geom x M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show gen p x n + (if p n then x ^ n else 0)
        = geom x n + x ^ n
    rw [ih (fun r hr => hfull r (by omega)), hfull n (by omega)]
    simp

/-- Catalogue plus complement evaluations are exactly
the geometric sum: the complement evaluation is the
missing weight. -/
theorem gen_add_comp (p : Nat → Bool) (x M : Nat) :
    gen p x M + gen (compCat p) x M = geom x M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show (gen p x n + (if p n then x ^ n else 0))
          + (gen (compCat p) x n
            + (if compCat p n then x ^ n else 0))
        = geom x n + x ^ n
    cases hp : p n <;> simp [compCat, hp] <;> omega

/-- Complement evaluation is the geometric sum minus
the catalogue evaluation. -/
theorem gen_comp (p : Nat → Bool) (x M : Nat) :
    gen (compCat p) x M = geom x M - gen p x M := by
  have h := gen_add_comp p x M
  omega

/-- For `x >= 1`, attaining the geometric sum forces
fullness.  (At `x = 0` only residue `0` is seen and
this fails.) -/
theorem full_of_gen_eq {p : Nat → Bool} {x M : Nat}
    (hx : 1 ≤ x) (h : gen p x M = geom x M) :
    ∀ r : Nat, r < M → p r = true := by
  intro r hr
  cases hp : p r with
  | true => rfl
  | false =>
    exfalso
    have hcomp : compCat p r = true := by simp [compCat, hp]
    have hle := pow_le_gen_of_true (p := compCat p) (x := x) hr hcomp
    have hpow : 1 ≤ x ^ r := Nat.one_le_pow r x hx
    have hadd := gen_add_comp p x M
    omega

/-- A short evaluation at `x >= 1` leaves a concrete
uncovered residue. -/
theorem exists_uncovered_of_gen_lt {p : Nat → Bool} {x M : Nat}
    (hx : 1 ≤ x) (h : gen p x M < geom x M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  by_cases hc : ∃ r : Nat, r < M ∧ p r = false
  · exact hc
  · exfalso
    have hfull : ∀ r : Nat, r < M → p r = true := by
      intro r hr
      cases hp : p r with
      | true => rfl
      | false => exact absurd ⟨r, hr, hp⟩ hc
    rw [gen_of_full hfull] at h
    omega

/-- Guarded-40 forced gap at `x = 2`: an evaluation
below the full geometric sum leaves an uncovered
class among the 40. -/
theorem exists_uncovered_guarded40_of_gen_lt
    {p : Nat → Bool} (h : gen p 2 40 < geom 2 40) :
    ∃ r : Nat, r < 40 ∧ p r = false :=
  exists_uncovered_of_gen_lt (by decide) h

/-- Evaluation depends only on the catalogue below `M`. -/
theorem gen_congr_below {p q : Nat → Bool} {x M : Nat}
    (h : ∀ r : Nat, r < M → p r = q r) :
    gen p x M = gen q x M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show gen p x n + (if p n then x ^ n else 0)
        = gen q x n + (if q n then x ^ n else 0)
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]

/-- Inclusion-exclusion at the evaluation level:
union plus intersection evaluations equal the sum of
the two evaluations; overlap is counted twice. -/
theorem gen_or_add_gen_and (p q : Nat → Bool) (x M : Nat) :
    gen (orCat p q) x M + gen (andCat p q) x M
      = gen p x M + gen q x M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show (gen (orCat p q) x n
            + (if orCat p q n then x ^ n else 0))
          + (gen (andCat p q) x n
            + (if andCat p q n then x ^ n else 0))
        = (gen p x n + (if p n then x ^ n else 0))
          + (gen q x n + (if q n then x ^ n else 0))
    cases hp : p n <;> cases hq : q n <;>
      simp [orCat, andCat, hp, hq] <;> omega

/-- Geometric identity: shifting the sum by one
power. -/
theorem geom_succ_mul (x M : Nat) :
    geom x M + x ^ M = 1 + x * geom x M := by
  induction M with
  | zero => simp [geom]
  | succ n ih =>
    show (geom x n + x ^ n) + x ^ (n + 1)
        = 1 + x * (geom x n + x ^ n)
    have hpow : x ^ (n + 1) = x * x ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_add]
    omega

/-- Payment assembly: an evaluation attaining the
geometric sum at some `x >= 1`, with every covered
residue paid, pays every parameter. -/
theorem q_of_gen_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} {x M : Nat}
    (hM : 0 < M) (hx : 1 ≤ x)
    (hgen : gen p x M = geom x M)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv
    (hp (u % M) hr (full_of_gen_eq hx hgen (u % M) hr) u rfl)

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_gen_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool} {x M : Nat}
    (hM : 0 < M) (hx : 1 ≤ x)
    (hgen : gen p x M = geom x M)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_gen_full hinv hM hx hgen hp

/-- Guarded-40 form at `x = 2`. -/
theorem q_guarded40_of_gen {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool}
    (hgen : gen p 2 40 = geom 2 40)
    (hp : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_gen_full hinv (by decide) (by decide) hgen hp

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_gen_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {p : Nat → Bool} {x M : Nat}
    (hM : 0 < M) (hx : 1 ≤ x)
    (hgen : gen p x M = geom x M)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_gen_full hinv hM hx hgen hp

/-- Gap localization: if some parameter is not paid, its
residue class is not paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % M, Nat.mod_lt u hM, fun hcp => hu (hcp u rfl)⟩

end GeneratingBridge
