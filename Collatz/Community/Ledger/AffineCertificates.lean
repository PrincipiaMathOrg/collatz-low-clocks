import Collatz.Community.Ledger.ShortcutBasics

/-!
# Affine certificates for the shortcut map

One closed, decidable check per fact, over the core `shortcutStep`, `shortcutSlope` and
`shortcutOddCount`. A ledger-wide survey (December 2026) counted about 2,600 explicit affine
iterates, 1,600 single affine steps, 840 mergers and 2,800 tripling rows, each proved by its own
script; every one of them is the data of one of the three predicates below.

* `Run k r m b s`: `shortcutStep^[k] (r + m * t) = b + s * t` for every `t`
  (`Run.iterate`, and `Run.label` for an invariant label).
* `Meet k₁ r₁ m₁ k₂ r₂ m₂`:
  `shortcutStep^[k₁] (r₁ + m₁ * t) = shortcutStep^[k₂] (r₂ + m₂ * t)`
  (`Meet.iterate_eq`, `Meet.label`, `Meet.meetsSmaller`).
* `TripleMeet k₁ k₂ r m`: `shortcutStep^[k₁] B = shortcutStep^[k₂] (9 * B - 1)` on
  `B = r + m * t` (`TripleMeet.iterate_eq`, `TripleMeet.label`).

All three are `Decidable`, so a row is `Run.iterate (by decide) t`, or `by decide +kernel` for
long clocks and wide numerals. The modulus is a literal `m` with the side condition
`m % 2 ^ k = 0`, so no rewriting to `2 ^ k * c` is needed. Other surface forms are covered by
`Run.iterate'` (`m * t + r`), `Run.iterate_pow` and `Run.iterate_of_eq`.

Further pieces:

* `Maps` is the proposition certified by `Run`; `Maps.comp` chains two runs over `k₁ + k₂`.
* `walk` is a one-pass evaluator with `walk_eq`; `FastRun` and `FastMeet` are the same
  certificates checked through it. Direct kernel evaluation of `shortcutStep^[k]` runs into
  deep recursion near ten thousand steps; `walk` does not, because it tests the parity of its
  argument at each step.
* `RunCert`, `MeetCert` and `forall_of_all_decide` check a whole table of rows by one `decide`.
* `Form`, `Link`, `helperChainCheck`, `chain_label` and `triple_of_chain` certify
  `P B ↔ P (9 * B - 1)` through a chain of helper forms whose own comparisons are hypotheses.
  The rank argument that supplies those comparisons is not part of this module.

Search keywords: affine iterate, iterate_shift, form_run, arm, up, lower, merger, contact, meet,
tripling row, physical, receipt, laps, tail, btail, ytail, endpoint_value, replay.
-/

namespace CollatzConjecture.AffineCert

open Function

/-! ## Affine iterates -/

/-- `shortcutIterate_add_pow` for a literal modulus divisible by `2 ^ k`, with the divisibility
stated as a remainder so that `decide` can check it. -/
theorem iterate_add_mul {k m : ℕ} (hm : m % 2 ^ k = 0) (r t : ℕ) :
    shortcutStep^[k] (r + m * t) =
      shortcutStep^[k] r + shortcutSlope k r * (m / 2 ^ k) * t :=
  shortcutIterate_add_mul_of_dvd (Nat.dvd_of_mod_eq_zero hm) r t

/-- The odd-count form: a closed evaluation and its odd count give the whole progression. -/
theorem iterate_affine_of_oddCount {k r b o : ℕ} (hb : shortcutStep^[k] r = b)
    (ho : shortcutOddCount k r = o) (c t : ℕ) :
    shortcutStep^[k] (r + (2 ^ k * c) * t) = b + (3 ^ o * c) * t := by
  rw [Nat.mul_assoc (2 ^ k) c t, shortcutIterate_add_pow, hb, shortcutSlope_eq_three_pow, ho,
    Nat.mul_assoc (3 ^ o) c t]

/-- Closed data for `k` shortcut steps on the progression `r + m * t`. -/
def Run (k r m b s : ℕ) : Prop :=
  m % 2 ^ k = 0 ∧ shortcutStep^[k] r = b ∧ shortcutSlope k r * (m / 2 ^ k) = s

instance (k r m b s : ℕ) : Decidable (Run k r m b s) := by
  unfold Run
  infer_instance

theorem Run.iterate {k r m b s : ℕ} (h : Run k r m b s) (t : ℕ) :
    shortcutStep^[k] (r + m * t) = b + s * t := by
  obtain ⟨hm, hb, hs⟩ := h
  rw [iterate_add_mul hm, hb, hs]

/-- Surface form `m * t + r`. -/
theorem Run.iterate' {k r m b s : ℕ} (h : Run k r m b s) (t : ℕ) :
    shortcutStep^[k] (m * t + r) = s * t + b := by
  rw [Nat.add_comm (m * t) r, Nat.add_comm (s * t) b]
  exact h.iterate t

/-- Surface form `r + 2 ^ k * (c * t)`. -/
theorem Run.iterate_pow {k r c b s : ℕ} (h : Run k r (2 ^ k * c) b s) (t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * (c * t)) = b + s * t := by
  rw [← Nat.mul_assoc (2 ^ k) c t]
  exact h.iterate t

/-- Any other surface form, through two linear identities. -/
theorem Run.iterate_of_eq {k r m b s x y : ℕ} (h : Run k r m b s) (t : ℕ)
    (hx : x = r + m * t) (hy : y = b + s * t) : shortcutStep^[k] x = y := by
  rw [hx, hy]
  exact h.iterate t

/-- A single step. -/
theorem Run.step {r m b s : ℕ} (h : Run 1 r m b s) (t : ℕ) :
    shortcutStep (r + m * t) = b + s * t :=
  h.iterate t

theorem Run.label {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {k r m b s : ℕ}
    (h : Run k r m b s) (t : ℕ) : P (r + m * t) ↔ P (b + s * t) := by
  rw [← h.iterate t]
  exact invariantLabel_iterate hP k _

theorem Run.of_oddCount {k r m b o s : ℕ} (hm : m % 2 ^ k = 0)
    (hb : shortcutStep^[k] r = b) (ho : shortcutOddCount k r = o)
    (hs : 3 ^ o * (m / 2 ^ k) = s) : Run k r m b s :=
  ⟨hm, hb, by rw [shortcutSlope_eq_three_pow, ho, hs]⟩

/-- The statement certified by `Run`, as a proposition that composes. -/
def Maps (k r m b s : ℕ) : Prop :=
  ∀ t, shortcutStep^[k] (r + m * t) = b + s * t

theorem Run.maps {k r m b s : ℕ} (h : Run k r m b s) : Maps k r m b s :=
  h.iterate

theorem Maps.comp {k₁ k₂ r m b₁ s₁ b₂ s₂ : ℕ} (h₁ : Maps k₁ r m b₁ s₁)
    (h₂ : Maps k₂ b₁ s₁ b₂ s₂) : Maps (k₁ + k₂) r m b₂ s₂ := fun t => by
  rw [Nat.add_comm k₁ k₂, iterate_add_apply, h₁ t, h₂ t]

/-! ## Mergers -/

/-- Closed data for two progressions meeting at clocks `k₁`, `k₂`. -/
def Meet (k₁ r₁ m₁ k₂ r₂ m₂ : ℕ) : Prop :=
  m₁ % 2 ^ k₁ = 0 ∧ m₂ % 2 ^ k₂ = 0 ∧ shortcutStep^[k₁] r₁ = shortcutStep^[k₂] r₂ ∧
    shortcutSlope k₁ r₁ * (m₁ / 2 ^ k₁) = shortcutSlope k₂ r₂ * (m₂ / 2 ^ k₂)

instance (k₁ r₁ m₁ k₂ r₂ m₂ : ℕ) : Decidable (Meet k₁ r₁ m₁ k₂ r₂ m₂) := by
  unfold Meet
  infer_instance

theorem Meet.iterate_eq {k₁ r₁ m₁ k₂ r₂ m₂ : ℕ} (h : Meet k₁ r₁ m₁ k₂ r₂ m₂) (t : ℕ) :
    shortcutStep^[k₁] (r₁ + m₁ * t) = shortcutStep^[k₂] (r₂ + m₂ * t) := by
  obtain ⟨h₁, h₂, hb, hs⟩ := h
  rw [iterate_add_mul h₁, iterate_add_mul h₂, hb, hs]

theorem Meet.label {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    {k₁ r₁ m₁ k₂ r₂ m₂ : ℕ} (h : Meet k₁ r₁ m₁ k₂ r₂ m₂) (t : ℕ) :
    P (r₁ + m₁ * t) ↔ P (r₂ + m₂ * t) :=
  invariantLabel_of_meet hP (h.iterate_eq t)

theorem Meet.of_runs {k₁ r₁ m₁ k₂ r₂ m₂ b s : ℕ} (h₁ : Run k₁ r₁ m₁ b s)
    (h₂ : Run k₂ r₂ m₂ b s) : Meet k₁ r₁ m₁ k₂ r₂ m₂ :=
  ⟨h₁.1, h₂.1, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩

theorem Maps.meet {k₁ r₁ m₁ k₂ r₂ m₂ b s : ℕ} (h₁ : Maps k₁ r₁ m₁ b s)
    (h₂ : Maps k₂ r₂ m₂ b s) (t : ℕ) :
    shortcutStep^[k₁] (r₁ + m₁ * t) = shortcutStep^[k₂] (r₂ + m₂ * t) :=
  (h₁ t).trans (h₂ t).symm

/-- The core conclusion `MeetsSmaller` is one consequence of a merger. -/
theorem Meet.meetsSmaller {k₁ r₁ m₁ k₂ r₂ m₂ : ℕ} (h : Meet k₁ r₁ m₁ k₂ r₂ m₂)
    (hpos : 0 < r₂) (hlt : r₂ < r₁) (hle : m₂ ≤ m₁) (t : ℕ) :
    MeetsSmaller (r₁ + m₁ * t) := by
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate k₁ (r₁ + m₁ * t)
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k₂ (r₂ + m₂ * t)
  exact ⟨r₂ + m₂ * t, j, i, Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _),
    Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_right t hle),
    hj.trans ((h.iterate_eq t).trans hi.symm)⟩

/-! ## The tripling comparison `B` against `9 * B - 1` -/

/-- Closed data for `shortcutStep^[k₁] B = shortcutStep^[k₂] (9 * B - 1)` on `B = r + m * t`. -/
def TripleMeet (k₁ k₂ r m : ℕ) : Prop :=
  0 < r ∧ Meet k₁ r m k₂ (9 * r - 1) (9 * m)

instance (k₁ k₂ r m : ℕ) : Decidable (TripleMeet k₁ k₂ r m) := by
  unfold TripleMeet
  infer_instance

theorem TripleMeet.iterate_eq {k₁ k₂ r m : ℕ} (h : TripleMeet k₁ k₂ r m) (t : ℕ) :
    shortcutStep^[k₁] (r + m * t) = shortcutStep^[k₂] (9 * (r + m * t) - 1) := by
  rw [nine_mul_add_mul_sub_one h.1]
  exact h.2.iterate_eq t

theorem TripleMeet.label {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    {k₁ k₂ r m : ℕ} (h : TripleMeet k₁ k₂ r m) (t : ℕ) :
    P (r + m * t) ↔ P (9 * (r + m * t) - 1) :=
  invariantLabel_of_meet hP (h.iterate_eq t)

/-! ## A one-pass evaluator -/

/-- Endpoint and accumulated slope of `k` shortcut steps, tail recursive. -/
def walk : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, s => (n, s)
  | k + 1, n, s => if n % 2 = 0 then walk k (n / 2) s else walk k ((3 * n + 1) / 2) (3 * s)

theorem walk_eq (k n s : ℕ) :
    walk k n s = (shortcutStep^[k] n, s * shortcutSlope k n) := by
  induction k generalizing n s with
  | zero => simp [walk, shortcutSlope]
  | succ k ih =>
    by_cases h : n % 2 = 0
    · have he : Even n := Nat.even_iff.mpr h
      have hstep : shortcutStep n = n / 2 := by simp [shortcutStep, he]
      rw [walk, ite_eq_left h, ih, iterate_succ_apply, shortcutSlope, ite_eq_left he, hstep,
        Prod.mk.injEq]
      exact ⟨rfl, by ring⟩
    · have he : ¬ Even n := fun e => h (Nat.even_iff.mp e)
      have hstep : shortcutStep n = (3 * n + 1) / 2 := by simp [shortcutStep, he]
      rw [walk, ite_eq_right h, ih, iterate_succ_apply, shortcutSlope, ite_eq_right he, hstep,
        Prod.mk.injEq]
      exact ⟨rfl, by ring⟩

/-- `Run`, checked in one pass. -/
def FastRun (k r m b s : ℕ) : Prop :=
  m % 2 ^ k = 0 ∧ walk k r (m / 2 ^ k) = (b, s)

instance (k r m b s : ℕ) : Decidable (FastRun k r m b s) := by
  unfold FastRun
  infer_instance

theorem FastRun.run {k r m b s : ℕ} (h : FastRun k r m b s) : Run k r m b s := by
  obtain ⟨hm, hw⟩ := h
  rw [walk_eq, Prod.mk.injEq] at hw
  exact ⟨hm, hw.1, (Nat.mul_comm _ _).trans hw.2⟩

/-- `Meet`, checked in one pass per side. -/
def FastMeet (k₁ r₁ m₁ k₂ r₂ m₂ : ℕ) : Prop :=
  m₁ % 2 ^ k₁ = 0 ∧ m₂ % 2 ^ k₂ = 0 ∧ walk k₁ r₁ (m₁ / 2 ^ k₁) = walk k₂ r₂ (m₂ / 2 ^ k₂)

instance (k₁ r₁ m₁ k₂ r₂ m₂ : ℕ) : Decidable (FastMeet k₁ r₁ m₁ k₂ r₂ m₂) := by
  unfold FastMeet
  infer_instance

theorem FastMeet.meet {k₁ r₁ m₁ k₂ r₂ m₂ : ℕ} (h : FastMeet k₁ r₁ m₁ k₂ r₂ m₂) :
    Meet k₁ r₁ m₁ k₂ r₂ m₂ := by
  obtain ⟨h₁, h₂, hw⟩ := h
  rw [walk_eq, walk_eq, Prod.mk.injEq] at hw
  exact ⟨h₁, h₂, hw.1, (Nat.mul_comm _ _).trans (hw.2.trans (Nat.mul_comm _ _))⟩

/-! ## Certificate records and tables -/

structure RunCert where
  clock : ℕ
  residue : ℕ
  modulus : ℕ
  endpoint : ℕ
  stride : ℕ
  deriving DecidableEq

def RunCert.Valid (c : RunCert) : Prop :=
  Run c.clock c.residue c.modulus c.endpoint c.stride

instance (c : RunCert) : Decidable c.Valid := by
  unfold RunCert.Valid
  infer_instance

theorem RunCert.iterate {c : RunCert} (h : c.Valid) (t : ℕ) :
    shortcutStep^[c.clock] (c.residue + c.modulus * t) = c.endpoint + c.stride * t :=
  Run.iterate h t

structure MeetCert where
  clock₁ : ℕ
  residue₁ : ℕ
  modulus₁ : ℕ
  clock₂ : ℕ
  residue₂ : ℕ
  modulus₂ : ℕ
  deriving DecidableEq

def MeetCert.Valid (c : MeetCert) : Prop :=
  Meet c.clock₁ c.residue₁ c.modulus₁ c.clock₂ c.residue₂ c.modulus₂

instance (c : MeetCert) : Decidable c.Valid := by
  unfold MeetCert.Valid
  infer_instance

theorem MeetCert.iterate_eq {c : MeetCert} (h : c.Valid) (t : ℕ) :
    shortcutStep^[c.clock₁] (c.residue₁ + c.modulus₁ * t) =
      shortcutStep^[c.clock₂] (c.residue₂ + c.modulus₂ * t) :=
  Meet.iterate_eq h t

theorem MeetCert.label {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {c : MeetCert}
    (h : c.Valid) (t : ℕ) :
    P (c.residue₁ + c.modulus₁ * t) ↔ P (c.residue₂ + c.modulus₂ * t) :=
  Meet.label hP h t

/-- One `decide` on a whole table. -/
theorem forall_of_all_decide {α : Type} {p : α → Prop} [DecidablePred p] {L : List α}
    (h : (L.all fun a => decide (p a)) = true) : ∀ a ∈ L, p a :=
  fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

/-! ## Helper chains for `P B ↔ P (9 * B - 1)` -/

/-- The progression `t ↦ base + stride * t`. -/
structure Form where
  base : ℕ
  stride : ℕ

def Form.eval (f : Form) (t : ℕ) : ℕ := f.base + f.stride * t

def Form.triple (f : Form) : Form := ⟨9 * f.base - 1, 9 * f.stride⟩

theorem Form.triple_eval {f : Form} (h : 0 < f.base) (t : ℕ) :
    f.triple.eval t = 9 * f.eval t - 1 :=
  (nine_mul_add_mul_sub_one h f.stride t).symm

def Form.Meets (a b : Form) (i j : ℕ) : Prop :=
  Meet i a.base a.stride j b.base b.stride

instance (a b : Form) (i j : ℕ) : Decidable (a.Meets b i j) := by
  unfold Form.Meets
  infer_instance

theorem Form.Meets.label {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {a b : Form}
    {i j : ℕ} (h : a.Meets b i j) (t : ℕ) : P (a.eval t) ↔ P (b.eval t) :=
  Meet.label hP h t

/-- A helper form, entered on one arm at `entryClock` and left on the other. -/
structure Link where
  helper : Form
  reverse : Bool
  clock : ℕ
  entryClock : ℕ

def Link.entry (l : Link) : Form := cond l.reverse l.helper.triple l.helper

def Link.exit (l : Link) : Form := cond l.reverse l.helper l.helper.triple

theorem Link.label {P : ℕ → Prop} (l : Link) (hpos : 0 < l.helper.base) (t : ℕ)
    (hpay : P (l.helper.eval t) ↔ P (9 * l.helper.eval t - 1)) :
    P (l.entry.eval t) ↔ P (l.exit.eval t) := by
  rw [← Form.triple_eval hpos t] at hpay
  obtain ⟨f, rev, c, e⟩ := l
  cases rev
  · exact hpay
  · exact hpay.symm

/-- From `cur`, pass through the helpers in order; the last exit meets `finish` at `(i, j)`. -/
def helperChainCheck (finish : Form) (i j : ℕ) : Form → List Link → Bool
  | cur, [] => decide (cur.Meets finish i j)
  | cur, l :: ls =>
      decide (0 < l.helper.base ∧ cur.Meets l.entry l.clock l.entryClock) &&
        helperChainCheck finish i j l.exit ls

theorem chain_label {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {finish : Form}
    {i j : ℕ} {links : List Link} {start : Form}
    (h : helperChainCheck finish i j start links = true) (t : ℕ)
    (paid : ∀ l ∈ links, P (l.helper.eval t) ↔ P (9 * l.helper.eval t - 1)) :
    P (start.eval t) ↔ P (finish.eval t) := by
  induction links generalizing start with
  | nil =>
    have h' : start.Meets finish i j := of_decide_eq_true h
    exact Form.Meets.label hP h' t
  | cons l ls ih =>
    rw [helperChainCheck, Bool.and_eq_true] at h
    obtain ⟨hhead, htail⟩ := h
    obtain ⟨hpos, hmeet⟩ := of_decide_eq_true hhead
    exact (Form.Meets.label hP hmeet t).trans
      ((l.label hpos t (paid l (List.mem_cons_self ..))).trans
        (ih htail fun l' hl' => paid l' (List.mem_cons_of_mem _ hl')))

/-- A checked chain from `B` to `9 * B - 1` transfers the helpers' comparisons to `B`. -/
theorem triple_of_chain {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {B : Form}
    {i j : ℕ} {links : List Link} (hB : 0 < B.base)
    (h : helperChainCheck B.triple i j B links = true) (t : ℕ)
    (paid : ∀ l ∈ links, P (l.helper.eval t) ↔ P (9 * l.helper.eval t - 1)) :
    P (B.eval t) ↔ P (9 * B.eval t - 1) := by
  rw [← Form.triple_eval hB t]
  exact chain_label hP h t paid

#print axioms iterate_add_mul
#print axioms iterate_affine_of_oddCount
#print axioms Run.iterate
#print axioms Run.iterate'
#print axioms Run.iterate_pow
#print axioms Run.iterate_of_eq
#print axioms Run.step
#print axioms Run.label
#print axioms Run.of_oddCount
#print axioms Run.maps
#print axioms Maps.comp
#print axioms Meet.iterate_eq
#print axioms Meet.label
#print axioms Meet.of_runs
#print axioms Maps.meet
#print axioms Meet.meetsSmaller
#print axioms TripleMeet.iterate_eq
#print axioms TripleMeet.label
#print axioms walk_eq
#print axioms FastRun.run
#print axioms FastMeet.meet
#print axioms RunCert.iterate
#print axioms MeetCert.iterate_eq
#print axioms MeetCert.label
#print axioms forall_of_all_decide
#print axioms Form.triple_eval
#print axioms Form.Meets.label
#print axioms Link.label
#print axioms chain_label
#print axioms triple_of_chain

end CollatzConjecture.AffineCert
