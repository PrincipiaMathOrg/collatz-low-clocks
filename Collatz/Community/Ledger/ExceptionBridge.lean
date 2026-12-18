set_option maxRecDepth 10000
/- Exception bridge for shortcut-invariant predicates.

Catalogue arguments in this project often have the shape
"every residue class mod `M` is paid, except for a short
explicit list of exceptional classes, which are then handled
one by one" -- or the parameter-level analogue "every
parameter is paid except for finitely many named ones".
This file isolates that assembly step, with no imports:

* `q_of_exception_pred`: if every non-exceptional residue
  class mod `M` is paid and every exceptional class is paid,
  then `Q P (f u)` holds for every parameter `u`, under the
  explicit invariance hypothesis `hinv`.  The exception set
  is an arbitrary predicate `E` on residues, so no
  decidability or finiteness is needed for the assembly
  itself; finiteness only matters for discharging the two
  hypotheses in practice.
* List form `q_of_exceptions` / `paid_of_exceptions` with
  `exc : List Nat`, plus the empty-list, one-exception, and
  two-exception corollaries, and `q_of_exceptions_append`
  (splitting the exception list into two lists handled by
  different arguments neither creates nor destroys
  coverage).
* Guarded (`B = 82 + 576*u`), Guarded-40, and affine
  Unified-style row specializations.
* Parameter-level form `q_of_param_exceptions`: if every
  parameter outside a finite list is paid and every listed
  parameter is paid, the whole family is paid.  Unlike a
  finite-initial-segment-plus-tail split, the exceptional
  parameters may sit anywhere.
* `exists_unpaid_exception_of_not_all`: contrapositive
  bookkeeping -- if some parameter is not paid, then either
  its class is a non-exceptional unpaid class or an
  exceptional unpaid class; an incomplete catalogue always
  localizes its gap to one side or the other.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
exception list, no payment for any concrete class, does
not prove Guarded 40/40 or Unified 40/40, discharges
neither callback, and does not prove Collatz.  Paying the
non-exceptional classes and each exceptional class remains
the work. -/

namespace ExceptionBridge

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

/-- Core assembly, predicate form: non-exceptional classes
paid plus exceptional classes paid pays the whole family.
No decidability or finiteness of `E` is needed. -/
theorem paid_of_exception_pred {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) {E : Nat → Prop}
    (hnon : ∀ r : Nat, r < M → ¬ E r → ClassPaid f r M)
    (hexc : ∀ r : Nat, r < M → E r → ClassPaid f r M)
    (u : Nat) : Paid (f u) := by
  by_cases hE : E (u % M)
  · exact hexc (u % M) (Nat.mod_lt u hM) hE u rfl
  · exact hnon (u % M) (Nat.mod_lt u hM) hE u rfl

theorem q_of_exception_pred {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M : Nat} (hM : 0 < M) {E : Nat → Prop}
    (hnon : ∀ r : Nat, r < M → ¬ E r → ClassPaid f r M)
    (hexc : ∀ r : Nat, r < M → E r → ClassPaid f r M)
    (u : Nat) : Q P (f u) :=
  q_of_paid hinv (paid_of_exception_pred hM hnon hexc u)

/-- List form: `exc` is the explicit finite exception list
of residue classes mod `M`. -/
theorem paid_of_exceptions {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) {exc : List Nat}
    (hnon : ∀ r : Nat, r < M → r ∉ exc → ClassPaid f r M)
    (hexc : ∀ r : Nat, r ∈ exc → ClassPaid f r M)
    (u : Nat) : Paid (f u) :=
  paid_of_exception_pred hM
    (fun r hr hE => hnon r hr hE)
    (fun r _ hE => hexc r hE) u

theorem q_of_exceptions {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M : Nat} (hM : 0 < M) {exc : List Nat}
    (hnon : ∀ r : Nat, r < M → r ∉ exc → ClassPaid f r M)
    (hexc : ∀ r : Nat, r ∈ exc → ClassPaid f r M)
    (u : Nat) : Q P (f u) :=
  q_of_paid hinv (paid_of_exceptions hM hnon hexc u)

/-- No exceptions: the plain catalogue assembly. -/
theorem q_of_no_exceptions {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M : Nat} (hM : 0 < M)
    (hall : ∀ r : Nat, r < M → ClassPaid f r M)
    (u : Nat) : Q P (f u) :=
  q_of_exceptions (exc := ([] : List Nat)) hinv hM (fun r hr _ => hall r hr)
    (fun r hr => by simp at hr) u

/-- One exceptional class, handled separately. -/
theorem q_of_one_exception {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M e : Nat} (hM : 0 < M)
    (hnon : ∀ r : Nat, r < M → r ≠ e → ClassPaid f r M)
    (hexc : ClassPaid f e M)
    (u : Nat) : Q P (f u) :=
  q_of_exceptions (exc := [e]) hinv hM
    (fun r hr hr' => hnon r hr (fun h => hr' (by simp [h])))
    (fun r hr => by
      simp only [List.mem_singleton] at hr
      rw [hr]; exact hexc) u

/-- Two exceptional classes, handled separately. -/
theorem q_of_two_exceptions {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M e₁ e₂ : Nat} (hM : 0 < M)
    (hnon : ∀ r : Nat, r < M → r ≠ e₁ → r ≠ e₂ →
      ClassPaid f r M)
    (hexc₁ : ClassPaid f e₁ M) (hexc₂ : ClassPaid f e₂ M)
    (u : Nat) : Q P (f u) :=
  q_of_exceptions (exc := [e₁, e₂]) hinv hM
    (fun r hr hr' => hnon r hr
      (fun h => hr' (by simp [h]))
      (fun h => hr' (by simp [h])))
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hexc₁
      · exact hexc₂) u

/-- Splitting the exception list into two lists handled by
different arguments neither creates nor destroys coverage. -/
theorem q_of_exceptions_append {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M : Nat} (hM : 0 < M)
    {exc₁ exc₂ : List Nat}
    (hnon : ∀ r : Nat, r < M → r ∉ exc₁ → r ∉ exc₂ →
      ClassPaid f r M)
    (hexc₁ : ∀ r : Nat, r ∈ exc₁ → ClassPaid f r M)
    (hexc₂ : ∀ r : Nat, r ∈ exc₂ → ClassPaid f r M)
    (u : Nat) : Q P (f u) :=
  q_of_exceptions (exc := exc₁ ++ exc₂) hinv hM
    (fun r hr hr' => hnon r hr
      (fun h => hr' (List.mem_append_left exc₂ h))
      (fun h => hr' (List.mem_append_right exc₁ h)))
    (fun r hr => by
      rcases List.mem_append.mp hr with h | h
      · exact hexc₁ r h
      · exact hexc₂ r h) u

/-- Guarded specialization: `B = 82 + 576 * u`. -/
theorem q_guarded_of_exceptions {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {M : Nat} (hM : 0 < M) {exc : List Nat}
    (hnon : ∀ r : Nat, r < M → r ∉ exc →
      ClassPaid (fun u => 82 + 576 * u) r M)
    (hexc : ∀ r : Nat, r ∈ exc →
      ClassPaid (fun u => 82 + 576 * u) r M)
    (u : Nat) : Q P (82 + 576 * u) :=
  q_of_exceptions hinv hM hnon hexc u

/-- Guarded-40 specialization: catalogue mod 40 with an
explicit exception list.  Paying the classes remains the
work; this only assembles. -/
theorem q_guarded40_of_exceptions {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {exc : List Nat}
    (hnon : ∀ r : Nat, r < 40 → r ∉ exc →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (hexc : ∀ r : Nat, r ∈ exc →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (u : Nat) : Q P (82 + 576 * u) :=
  q_guarded_of_exceptions hinv (by omega) hnon hexc u

/-- Affine Unified-style row specialization. -/
theorem q_affine_of_exceptions {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {base step M : Nat} (hM : 0 < M) {exc : List Nat}
    (hnon : ∀ r : Nat, r < M → r ∉ exc →
      ClassPaid (fun n => base + step * n) r M)
    (hexc : ∀ r : Nat, r ∈ exc →
      ClassPaid (fun n => base + step * n) r M)
    (n : Nat) : Q P (base + step * n) :=
  q_of_exceptions hinv hM hnon hexc n

/-- Parameter-level exceptions: every parameter outside a
finite list paid, plus every listed parameter paid, pays
the whole family.  The exceptional parameters may sit
anywhere, not only in an initial segment. -/
theorem paid_of_param_exceptions {f : Nat → Nat}
    {exc : List Nat}
    (hnon : ∀ u : Nat, u ∉ exc → Paid (f u))
    (hexc : ∀ u : Nat, u ∈ exc → Paid (f u))
    (u : Nat) : Paid (f u) := by
  by_cases hu : u ∈ exc
  · exact hexc u hu
  · exact hnon u hu

theorem q_of_param_exceptions {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {exc : List Nat}
    (hnon : ∀ u : Nat, u ∉ exc → Paid (f u))
    (hexc : ∀ u : Nat, u ∈ exc → Paid (f u))
    (u : Nat) : Q P (f u) :=
  q_of_paid hinv (paid_of_param_exceptions hnon hexc u)

theorem q_guarded_of_param_exceptions {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {exc : List Nat}
    (hnon : ∀ u : Nat, u ∉ exc → Paid (82 + 576 * u))
    (hexc : ∀ u : Nat, u ∈ exc → Paid (82 + 576 * u))
    (u : Nat) : Q P (82 + 576 * u) :=
  q_of_param_exceptions hinv hnon hexc u

/-- Contrapositive bookkeeping: if some parameter is not
paid, its residue class is an unpaid class on one side or
the other of the exception split.  An incomplete catalogue
always localizes its gap. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat}
    {M : Nat} (_hM : 0 < M) {exc : List Nat} {u : Nat}
    (hu : ¬ Paid (f u)) :
    (u % M ∉ exc ∧ ¬ ClassPaid f (u % M) M) ∨
    (u % M ∈ exc ∧ ¬ ClassPaid f (u % M) M) := by
  have hclass : ¬ ClassPaid f (u % M) M :=
    fun h => hu (h u rfl)
  by_cases hE : u % M ∈ exc
  · exact Or.inr ⟨hE, hclass⟩
  · exact Or.inl ⟨hE, hclass⟩

end ExceptionBridge
