set_option maxRecDepth 10000
/- Finite-check bridge for shortcut-invariant predicates.

Catalogue work repeatedly reduces an infinite family to a
finite list of residue classes, and then to a Boolean checker
run over those classes (a `decide`, a kernel-checked table, or
an exact-arithmetic replay).  This file isolates that last
step, with no imports:

* `allBelow p M` is the Boolean checker "every residue
  `r < M` passes `p`", defined by recursion so it computes.
  `allBelow_true_iff` says it returns `true` iff every
  `r < M` indeed passes, and
  `exists_fail_of_allBelow_false` extracts a failing residue
  from a `false` verdict: a failed finite check always names
  a concrete uncovered class.
* `allBelow_and` / `allBelow_mono`: checkers compose by
  conjunction, and a pointwise-weaker checker that passes
  implies every stronger one passes.  Splitting a catalogue
  check into two half-checks (or weakening a clock bound)
  therefore neither creates nor destroys coverage.
* `allBelow_refine`: if `p` only depends on `r % M`, then
  checking the refined modulus `k * M` gives the same verdict
  as checking `M`.  Refining a catalogue and re-running the
  same checker is not new coverage (compare
  RefinementBridge / CatalogueDensityBridge).
* Soundness assembly: if the checker is sound for a family
  `f` at modulus `M` -- every passing residue class is paid
  in the mixed arrival/merged/helper sense of
  MixedCatalogueBridge -- and `allBelow p M = true`, then
  `Q P (f u)` holds for every parameter `u`, under the
  explicit invariance hypothesis `hinv`.  Guarded
  (`B = 82 + 576*u`), Guarded-40, and affine Unified-style
  row specializations are included.  With completeness as
  well, the checker verdict is equivalent to every class
  being paid (`allBelow_true_iff_classes_paid`): a sound and
  complete finite check decides the catalogue, no more and
  no less.
* `MeetWithin B K` / `ArriveWithin B K`: bounded-clock
  payment witnesses, monotone in the bound `K`
  (`meetWithin_mono`, `arriveWithin_mono`), each giving
  `Paid B` and hence `Q`.  A checker that verifies a
  bounded witness per class is sound in the sense above;
  exhibiting such witnesses remains the work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
checker, no witness, and no payment for any concrete class,
does not prove Guarded 40/40 or Unified 40/40, discharges
neither callback, and does not prove Collatz.  Building a
sound checker that actually passes remains the work. -/

namespace FiniteCheckBridge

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

/-- The finite checker: every residue `r < M` passes `p`.
Defined by recursion so that it computes on concrete `p`, `M`. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | M + 1 => p M && allBelow p M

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

/-- The checker verdict means exactly that every residue passes. -/
theorem allBelow_true_iff {p : Nat → Bool} {M : Nat} :
    allBelow p M = true ↔ ∀ r : Nat, r < M → p r = true := by
  induction M with
  | zero =>
    constructor
    · intro _ r hr; omega
    · intro _; rfl
  | succ M ih =>
    constructor
    · intro h r hr
      have h' : p M = true ∧ allBelow p M = true := by
        simpa [allBelow, Bool.and_eq_true] using h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · exact ih.mp h'.2 r hr
      · exact h'.1
    · intro h
      have h1 : p M = true := h M (Nat.lt_succ_self M)
      have h2 : allBelow p M = true :=
        ih.mpr (fun r hr => h r (Nat.lt_succ_of_lt hr))
      simp [allBelow, h1, h2]

/-- A failed finite check names a concrete failing residue. -/
theorem exists_fail_of_allBelow_false {p : Nat → Bool} {M : Nat}
    (h : allBelow p M = false) :
    ∃ r : Nat, r < M ∧ p r = false := by
  induction M with
  | zero => simp [allBelow] at h
  | succ M ih =>
    cases hpM : p M with
    | false => exact ⟨M, Nat.lt_succ_self M, hpM⟩
    | true =>
      have h' : allBelow p M = false := by
        cases hall : allBelow p M with
        | false => rfl
        | true =>
          simp [allBelow, hpM, hall] at h
      obtain ⟨r, hr, hpr⟩ := ih h'
      exact ⟨r, Nat.lt_succ_of_lt hr, hpr⟩

/-- Checkers compose by conjunction. -/
theorem allBelow_and {p q : Nat → Bool} {M : Nat} :
    allBelow (fun r => p r && q r) M =
      (allBelow p M && allBelow q M) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [allBelow, ih]
    cases p M <;> cases q M <;>
      cases allBelow p M <;> cases allBelow q M <;> rfl

/-- A pointwise-weaker checker passing implies every stronger
checker passes. -/
theorem allBelow_mono {p q : Nat → Bool} {M : Nat}
    (hpq : ∀ r : Nat, p r = true → q r = true)
    (h : allBelow p M = true) :
    allBelow q M = true := by
  rw [allBelow_true_iff] at h ⊢
  exact fun r hr => hpq r (h r hr)

/-- If `p` only depends on `r % M`, refining the modulus to
`k * M` does not change the verdict: re-running the same
checker on a refined catalogue is not new coverage. -/
theorem allBelow_refine {p : Nat → Bool} {M k : Nat}
    (hM : 0 < M) (hk : 0 < k)
    (hper : ∀ r : Nat, p r = p (r % M)) :
    allBelow p (k * M) = allBelow p M := by
  cases h1 : allBelow p (k * M) with
  | true =>
    rw [allBelow_true_iff] at h1
    exact (allBelow_true_iff.mpr (fun r hr =>
      h1 r (Nat.lt_of_lt_of_le hr
        (Nat.le_mul_of_pos_left M hk)))).symm
  | false =>
    obtain ⟨r, hr, hpr⟩ := exists_fail_of_allBelow_false h1
    cases h2 : allBelow p M with
    | false => rfl
    | true =>
      rw [allBelow_true_iff] at h2
      have hlt : r % M < M := Nat.mod_lt r hM
      have := h2 (r % M) hlt
      rw [← hper r, hpr] at this
      exact False.elim (Bool.false_ne_true this)

/-- Soundness assembly: a sound checker that passes pays the
whole family. -/
theorem q_of_checkAll {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hsound : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hcheck : allBelow p M = true) (u : Nat) :
    Q P (f u) := by
  rw [allBelow_true_iff] at hcheck
  have hlt : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv
    (hsound (u % M) hlt (hcheck (u % M) hlt) u rfl)

/-- With completeness too, the verdict decides the catalogue:
it passes iff every residue class is paid. -/
theorem allBelow_true_iff_classes_paid
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat}
    (hsound : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hcomplete : ∀ r : Nat, r < M → ClassPaid f r M → p r = true) :
    allBelow p M = true ↔
      ∀ r : Nat, r < M → ClassPaid f r M := by
  rw [allBelow_true_iff]
  constructor
  · exact fun h r hr => hsound r hr (h r hr)
  · exact fun h r hr => hcomplete r hr (h r hr)

/-- Guarded specialization: a sound passing checker at any
modulus gives `Q` for every Guarded buyer `B = 82 + 576*u`. -/
theorem q_guarded_of_checkAll {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hsound : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r M)
    (hcheck : allBelow p M = true) (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_checkAll hinv hM hsound hcheck u

/-- Guarded-40 specialization: checking the 40 classes. -/
theorem q_guarded40_of_checkAll {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool}
    (hsound : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (hcheck : allBelow p 40 = true) (u : Nat) :
    Q P (82 + 576 * u) :=
  q_guarded_of_checkAll hinv (by decide) hsound hcheck u

/-- Affine Unified-style row specialization. -/
theorem q_affine_of_checkAll {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {base step : Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hsound : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun n => base + step * n) r M)
    (hcheck : allBelow p M = true) (n : Nat) :
    Q P (base + step * n) :=
  q_of_checkAll hinv hM hsound hcheck n

/-- Bounded-clock equal-clock meeting witness. -/
def MeetWithin (B K : Nat) : Prop :=
  ∃ k : Nat, k ≤ K ∧ iter k B = iter k (9 * B - 1)

/-- Bounded-clock arrival witness for both arms. -/
def ArriveWithin (B K : Nat) : Prop :=
  (∃ a : Nat, a ≤ K ∧ iter a B = 1) ∧
  (∃ b : Nat, b ≤ K ∧ iter b (9 * B - 1) = 1)

theorem meetWithin_mono {B K K' : Nat} (hK : K ≤ K')
    (h : MeetWithin B K) : MeetWithin B K' := by
  obtain ⟨k, hk, hmeet⟩ := h
  exact ⟨k, Nat.le_trans hk hK, hmeet⟩

theorem arriveWithin_mono {B K K' : Nat} (hK : K ≤ K')
    (h : ArriveWithin B K) : ArriveWithin B K' := by
  obtain ⟨⟨a, ha, ha1⟩, ⟨b, hb, hb1⟩⟩ := h
  exact ⟨⟨a, Nat.le_trans ha hK, ha1⟩,
    ⟨b, Nat.le_trans hb hK, hb1⟩⟩

theorem paid_of_meetWithin {B K : Nat} (h : MeetWithin B K) :
    Paid B := by
  obtain ⟨k, -, hk⟩ := h
  exact Or.inr (Or.inl ⟨k, hk⟩)

theorem paid_of_arriveWithin {B K : Nat} (h : ArriveWithin B K) :
    Paid B := by
  obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩⟩ := h
  exact Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

theorem q_of_meetWithin {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B K : Nat}
    (h : MeetWithin B K) : Q P B :=
  q_of_paid hinv (paid_of_meetWithin h)

theorem q_of_arriveWithin {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B K : Nat}
    (h : ArriveWithin B K) : Q P B :=
  q_of_paid hinv (paid_of_arriveWithin h)

/-- A checker verifying a bounded meeting witness per class is
sound, so a passing verdict pays the whole family.  The bound
may depend on the residue class. -/
theorem q_of_checkAll_meetWithin {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    {K : Nat → Nat}
    (hsound : ∀ r : Nat, r < M → p r = true →
      ∀ u : Nat, u % M = r → MeetWithin (f u) (K r))
    (hcheck : allBelow p M = true) (u : Nat) :
    Q P (f u) := by
  apply q_of_checkAll hinv hM _ hcheck u
  intro r hr hpr v hv
  exact paid_of_meetWithin (hsound r hr hpr v hv)

end FiniteCheckBridge
