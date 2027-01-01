set_option maxRecDepth 10000
/- Closure-operator catalogue bridge for
shortcut-invariant predicates.

ComplementBridge (n-b86ad830de) treats residual
catalogues, MajorityBridge (n-25deb56f11) at-least-two
coverage, HammingBridge (n-8f407419c3) catalogue
distance, and SecondMomentBridge (n-1f79b3e4e8)
multiplicity moments.  This file is the closure
interface: a catalogue-completion rule `cl` that is
extensive (it keeps every covered residue), monotone
(a larger catalogue completes to a larger one), and
idempotent (completing twice adds nothing the second
time) -- for example closing a residue set under a
family of implications, symmetries, or forced
companions.  Standalone, no imports.

* `IsClosure cl` packages extensivity, monotonicity,
  and idempotence.  `Closed cl p` says `p` is already
  complete: `cl p = p` pointwise, equivalently every
  residue the rule would add is already present
  (`closed_iff`).
* Least closed extension: `cl p` is closed
  (`closed_closure`), and it sits inside every closed
  catalogue containing `p`
  (`closure_le_of_le_of_closed`).  So the closure is
  exactly the smallest complete catalogue containing
  `p`, and one completion step always suffices.
* Counts: `count p M <= count (cl p) M`
  (`count_le_count_closure`), and the closure count
  is at most the count of any closed catalogue
  containing `p` (`count_closure_le_of_le_of_closed`).
  A short closure leaves a residue outside even the
  completed catalogue, hence outside `p` itself
  (`exists_uncovered_of_count_closure_lt`, Guarded-40
  form).  Conversely a full closure does not make `p`
  full: the added residues are new obligations, not
  coverage already earned.
* Algebra: the closure of a union is the closure of
  the union of the closures (`closure_or`), the
  closure of an intersection sits inside the
  intersection of the closures (`closure_and_le`,
  with no converse in general), and an intersection
  of closed catalogues is closed (`closed_and`).
* Payment assembly `q_of_closure_full`: if the
  completed catalogue is full below `M` and every
  residue it covers is paid, every parameter is paid,
  with Guarded (`82 + 576 * u`, including the
  40-class form) and affine Unified-style row forms.
  The paid hypothesis must cover the added residues
  too; closure alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no closure rule for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does
not prove Collatz. -/

namespace ClosureBridge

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

/-- Union of two catalogues. -/
def orCat (p q : Nat → Bool) (r : Nat) : Bool :=
  if p r then true else q r

/-- Intersection of two catalogues. -/
def andCat (p q : Nat → Bool) (r : Nat) : Bool :=
  if p r then q r else false

/-- A closure operator on catalogues: extensive,
monotone, and idempotent, all pointwise. -/
def IsClosure (cl : (Nat → Bool) → Nat → Bool) : Prop :=
  (∀ (p : Nat → Bool) (r : Nat), p r = true → cl p r = true) ∧
  (∀ p q : Nat → Bool, LeCat p q → LeCat (cl p) (cl q)) ∧
  (∀ (p : Nat → Bool) (r : Nat), cl (cl p) r = cl p r)

/-- `p` is already complete under `cl`. -/
def Closed (cl : (Nat → Bool) → Nat → Bool) (p : Nat → Bool) : Prop :=
  ∀ r : Nat, cl p r = p r

theorem le_closure {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) (p : Nat → Bool) : LeCat p (cl p) :=
  fun r hr => hcl.1 p r hr

theorem closure_mono {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) {p q : Nat → Bool} (h : LeCat p q) :
    LeCat (cl p) (cl q) :=
  hcl.2.1 p q h

theorem closure_idem {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) (p : Nat → Bool) (r : Nat) :
    cl (cl p) r = cl p r :=
  hcl.2.2 p r

/-- The completed catalogue is complete: one step suffices. -/
theorem closed_closure {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) (p : Nat → Bool) : Closed cl (cl p) :=
  fun r => closure_idem hcl p r

/-- Closed means the rule adds nothing new. -/
theorem closed_iff {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) (p : Nat → Bool) :
    Closed cl p ↔ ∀ r : Nat, cl p r = true → p r = true := by
  constructor
  · intro h r hr
    rw [h r] at hr
    exact hr
  · intro h r
    cases hp : p r with
    | true => exact le_closure hcl p r hp
    | false =>
      cases hc : cl p r with
      | true => rw [h r hc] at hp; exact absurd hp (by decide)
      | false => rfl

/-- Least closed extension: the closure sits inside every
closed catalogue containing `p`. -/
theorem closure_le_of_le_of_closed
    {cl : (Nat → Bool) → Nat → Bool} (hcl : IsClosure cl)
    {p q : Nat → Bool} (hpq : LeCat p q) (hq : Closed cl q) :
    LeCat (cl p) q := by
  intro r hr
  have h := closure_mono hcl hpq r hr
  rw [hq r] at h
  exact h

/-- A closed catalogue is its own closure, and conversely
a catalogue equal to its closure is closed (definitional). -/
theorem closure_eq_self_of_closed
    {cl : (Nat → Bool) → Nat → Bool} {p : Nat → Bool}
    (hp : Closed cl p) (r : Nat) : cl p r = p r :=
  hp r

/-- Closure of a union: complete the parts first, then
complete once more; the result is the same. -/
theorem closure_or {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) (p q : Nat → Bool) (r : Nat) :
    cl (orCat p q) r = cl (orCat (cl p) (cl q)) r := by
  have hle1 : LeCat (orCat p q) (cl (orCat (cl p) (cl q))) := by
    intro s hs
    apply le_closure hcl
    show orCat (cl p) (cl q) s = true
    have hs' : (if p s then true else q s) = true := hs
    show (if cl p s then true else cl q s) = true
    cases hp : p s with
    | true => rw [le_closure hcl p s hp]; simp
    | false =>
      have hq : q s = true := by rw [hp] at hs'; exact hs'
      cases hcp : cl p s with
      | true => rfl
      | false => exact le_closure hcl q s hq
  have hle2 : LeCat (orCat (cl p) (cl q)) (cl (orCat p q)) := by
    intro s hs
    have hs' : (if cl p s then true else cl q s) = true := hs
    cases hp : cl p s with
    | true =>
      exact closure_mono hcl
        (p := p) (q := orCat p q)
        (fun t ht => by
          show (if p t then true else q t) = true
          rw [ht]; simp)
        s hp
    | false =>
      have hq : cl q s = true := by rw [hp] at hs'; exact hs'
      exact closure_mono hcl
        (p := q) (q := orCat p q)
        (fun t ht => by
          show (if p t then true else q t) = true
          cases hp' : p t with
          | true => rfl
          | false => exact ht)
        s hq
  have h1 : LeCat (cl (orCat p q))
      (cl (orCat (cl p) (cl q))) :=
    closure_le_of_le_of_closed hcl hle1
      (closed_closure hcl _)
  have h2 : LeCat (cl (orCat (cl p) (cl q)))
      (cl (orCat p q)) :=
    closure_le_of_le_of_closed hcl hle2
      (closed_closure hcl _)
  cases ha : cl (orCat p q) r with
  | true => exact (h1 r ha).symm
  | false =>
    cases hb : cl (orCat (cl p) (cl q)) r with
    | true => rw [h2 r hb] at ha; exact absurd ha (by decide)
    | false => rfl

/-- Closure of an intersection sits inside the intersection
of the closures.  No converse holds in general: completing
each part separately can add residues neither part forces
jointly. -/
theorem closure_and_le {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) (p q : Nat → Bool) :
    LeCat (cl (andCat p q)) (andCat (cl p) (cl q)) := by
  intro r hr
  show (if cl p r then cl q r else false) = true
  have hp : cl p r = true :=
    closure_mono hcl
      (p := andCat p q) (q := p)
      (fun t ht => by
        have ht' : (if p t then q t else false) = true := ht
        cases hp' : p t with
        | true => rfl
        | false =>
          simp [hp'] at ht')
      r hr
  have hq : cl q r = true :=
    closure_mono hcl
      (p := andCat p q) (q := q)
      (fun t ht => by
        have ht' : (if p t then q t else false) = true := ht
        cases hp' : p t with
        | true => rw [hp'] at ht'; exact ht'
        | false =>
          simp [hp'] at ht')
      r hr
  rw [hp]; exact hq

/-- An intersection of closed catalogues is closed. -/
theorem closed_and {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) {p q : Nat → Bool}
    (hp : Closed cl p) (hq : Closed cl q) :
    Closed cl (andCat p q) := by
  intro r
  have hle : LeCat (cl (andCat p q)) (andCat p q) := by
    intro s hs
    have h := closure_and_le hcl p q s hs
    have h' : (if cl p s then cl q s else false) = true := h
    show (if p s then q s else false) = true
    rw [hp s, hq s] at h'
    exact h'
  cases hc : cl (andCat p q) r with
  | true => exact (hle r hc).symm
  | false =>
    cases ha : andCat p q r with
    | true =>
      rw [le_closure hcl _ r ha] at hc
      exact absurd hc (by decide)
    | false => rfl

theorem count_mono {p q : Nat → Bool} (h : LeCat p q) (M : Nat) :
    count p M ≤ count q M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0)
        ≤ count q n + (if q n then 1 else 0)
    cases hp : p n with
    | true =>
      rw [h n hp]; simp; omega
    | false => simp; omega

/-- Completing a catalogue never loses covered residues. -/
theorem count_le_count_closure {cl : (Nat → Bool) → Nat → Bool}
    (hcl : IsClosure cl) (p : Nat → Bool) (M : Nat) :
    count p M ≤ count (cl p) M :=
  count_mono (le_closure hcl p) M

/-- The closure count is at most the count of any closed
catalogue containing `p`: the least-extension property
at the level of counts. -/
theorem count_closure_le_of_le_of_closed
    {cl : (Nat → Bool) → Nat → Bool} (hcl : IsClosure cl)
    {p q : Nat → Bool} (hpq : LeCat p q) (hq : Closed cl q)
    (M : Nat) :
    count (cl p) M ≤ count q M :=
  count_mono (closure_le_of_le_of_closed hcl hpq hq) M

theorem count_eq_of_full {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = true) : count p M = M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0) = n + 1
    rw [h n (by omega)]
    simp [ih (fun r hr => h r (by omega))]

/-- A short catalogue leaves a concrete uncovered residue. -/
theorem exists_uncovered_of_count_lt {p : Nat → Bool} {M : Nat}
    (h : count p M < M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  by_cases hc : ∃ r : Nat, r < M ∧ p r = false
  · exact hc
  · exfalso
    have hfull : ∀ r : Nat, r < M → p r = true := by
      intro r hr
      cases hp : p r with
      | true => rfl
      | false => exact absurd ⟨r, hr, hp⟩ hc
    rw [count_eq_of_full hfull] at h
    omega

/-- A short closure leaves a residue outside even the
completed catalogue, hence outside `p` itself. -/
theorem exists_uncovered_of_count_closure_lt
    {cl : (Nat → Bool) → Nat → Bool} (hcl : IsClosure cl)
    {p : Nat → Bool} {M : Nat} (h : count (cl p) M < M) :
    ∃ r : Nat, r < M ∧ cl p r = false ∧ p r = false := by
  rcases exists_uncovered_of_count_lt h with ⟨r, hr, hcr⟩
  refine ⟨r, hr, hcr, ?_⟩
  cases hp : p r with
  | false => rfl
  | true =>
    rw [le_closure hcl p r hp] at hcr
    exact absurd hcr (by decide)

/-- Guarded-40 forced-gap form. -/
theorem exists_uncovered_guarded40_of_count_closure_lt
    {cl : (Nat → Bool) → Nat → Bool} (hcl : IsClosure cl)
    {p : Nat → Bool} (h : count (cl p) 40 < 40) :
    ∃ r : Nat, r < 40 ∧ cl p r = false ∧ p r = false :=
  exists_uncovered_of_count_closure_lt hcl h

/-- Payment assembly: a full completed catalogue whose
covered residues -- including every residue the closure
added -- are paid pays every parameter. -/
theorem q_of_closure_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cl : (Nat → Bool) → Nat → Bool} (_hcl : IsClosure cl)
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → cl p r = true)
    (hp : ∀ r : Nat, r < M → cl p r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv (hp (u % M) hr (hfull (u % M) hr) u rfl)

theorem count_lt_of_false {p : Nat → Bool} :
    ∀ {M r : Nat}, r < M → p r = false → count p M < M := by
  intro M
  induction M with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr hfalse
    show count p n + (if p n then 1 else 0) < n + 1
    by_cases hr' : r = n
    · subst hr'
      rw [hfalse]; simp
      have h1 : count p r ≤ r := by
        have h2 : count p r ≤ count (fun _ => true) r :=
          count_mono (fun s _ => rfl) r
        rw [count_eq_of_full (fun s _ => rfl)] at h2
        exact h2
      omega
    · have ih' := ih (r := r) (by omega) hfalse
      cases hcn : p n <;> simp <;> omega

/-- Count form: closure count reaching `M` is fullness. -/
theorem q_of_count_closure_eq {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cl : (Nat → Bool) → Nat → Bool} (hcl : IsClosure cl)
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hcount : M ≤ count (cl p) M)
    (hp : ∀ r : Nat, r < M → cl p r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  apply q_of_closure_full hinv hcl hM _ hp
  intro r hr
  cases hc : cl p r with
  | true => rfl
  | false =>
    have hstrict := count_lt_of_false hr hc
    omega

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_closure_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cl : (Nat → Bool) → Nat → Bool} (hcl : IsClosure cl)
    {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → cl p r = true)
    (hp : ∀ r : Nat, r < M → cl p r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_closure_full hinv hcl hM hfull hp

/-- Guarded-40 form: full closure over the 40 classes. -/
theorem q_guarded40_of_closure_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cl : (Nat → Bool) → Nat → Bool} (hcl : IsClosure cl)
    {p : Nat → Bool}
    (hfull : ∀ r : Nat, r < 40 → cl p r = true)
    (hp : ∀ r : Nat, r < 40 → cl p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_closure_full hinv hcl (by decide) hfull hp

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_closure_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cl : (Nat → Bool) → Nat → Bool} (hcl : IsClosure cl)
    {a b : Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → cl p r = true)
    (hp : ∀ r : Nat, r < M → cl p r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_closure_full hinv hcl hM hfull hp

/-- Gap localization: if some parameter is not paid, its
residue class is not paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % M, Nat.mod_lt u hM, fun hcp => hu (hcp u rfl)⟩

end ClosureBridge
