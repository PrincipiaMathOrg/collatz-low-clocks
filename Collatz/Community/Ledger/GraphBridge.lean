set_option maxRecDepth 10000
/- Graph / component bridge for shortcut-invariant predicates.

CatalogueCoverBridge (n-e189173b29) assembles arbitrary
residue catalogues, PartitionBridge (n-d0e7b5773b) groups
residues into blocks, SymmetryBridge (n-437c660a8f) treats
involution orbits, and OrbitMeetBridge (n-4dae574463)
treats forward-orbit meetings of buyers.  This file is
the connectivity interface on residues: given a step
relation `E` on residues (helper edges, congruence moves,
catalogue symmetries, or any other moves along which
class payment is known to propagate), payment propagates
along finite paths, so paying one representative of each
connected component pays every class, and on a connected
residue graph paying class `0` alone pays everything.
Standalone, no imports.

* `Reach E a b` is finite-path reachability.  It is
  reflexive and transitive for any `E` (`reach_refl`,
  `reach_trans`), and symmetric when `E` is
  (`reach_symm_of_symm`), so components of a symmetric
  step relation are genuine equivalence classes
  (`reach_equivalence_of_symm`).
* A Boolean catalogue constant along edges is constant
  along paths (`catalogue_eq_of_reach`); on a graph where
  every residue `< M` is reachable from `0` its count is
  `0` or `M`, never partial
  (`count_eq_zero_or_full_of_connected`): connectivity
  manufactures no partial coverage.
* Payment assembly: if class payment propagates along
  every edge (`ClassPaidInvariant`) and every residue
  class mod `M` is reachable from a paid representative
  class, every parameter is paid (`paid_of_reps`,
  `q_of_reps`), with Guarded (`82 + 576 * u`, including
  the 40-class form) and affine Unified-style row forms.
  Connected special case: every class reachable from
  class `0` plus class `0` paid pays everything
  (`q_of_connected`).  Gap localization: if some
  parameter is unpaid, some residue class is unpaid
  (`exists_unpaid_class_of_not_paid`), and that class's
  whole component is a candidate gap
  (`unpaid_of_reach_of_invariant` contrapositive form
  `not_classPaid_of_reach`).
  Exhibiting a concrete step relation, proving payment
  propagates along its edges, and paying representatives
  remains the work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no step relation for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does
not prove Collatz. -/

namespace GraphBridge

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

/-- Finite-path reachability along steps `E`. -/
inductive Reach (E : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (a : Nat) : Reach E a a
  | step {a b c : Nat} : E a b → Reach E b c → Reach E a c

theorem reach_refl (E : Nat → Nat → Prop) (a : Nat) :
    Reach E a a :=
  Reach.refl a

theorem reach_step {E : Nat → Nat → Prop} {a b : Nat}
    (h : E a b) : Reach E a b :=
  Reach.step h (Reach.refl b)

theorem reach_trans {E : Nat → Nat → Prop} {a b c : Nat}
    (h₁ : Reach E a b) (h₂ : Reach E b c) :
    Reach E a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hab _ ih => exact Reach.step hab (ih h₂)

theorem reach_symm_of_symm {E : Nat → Nat → Prop}
    (hsymm : ∀ a b : Nat, E a b → E b a)
    {a b : Nat} (h : Reach E a b) :
    Reach E b a := by
  induction h with
  | refl a => exact Reach.refl a
  | step hab _ ih =>
    exact reach_trans ih (reach_step (hsymm _ _ hab))

/-- For symmetric steps, reachability is an equivalence
relation: components are genuine equivalence classes. -/
theorem reach_equivalence_of_symm {E : Nat → Nat → Prop}
    (hsymm : ∀ a b : Nat, E a b → E b a) :
    (∀ a : Nat, Reach E a a) ∧
    (∀ a b : Nat, Reach E a b → Reach E b a) ∧
    (∀ a b c : Nat, Reach E a b → Reach E b c → Reach E a c) :=
  ⟨fun a => Reach.refl a,
   fun _ _ h => reach_symm_of_symm hsymm h,
   fun _ _ _ h₁ h₂ => reach_trans h₁ h₂⟩

/-- `count p M` is the number of residues `r < M` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => count p M + (if p M then 1 else 0)

theorem count_eq_of_all {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = true) :
    count p M = M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show count p M + (if p M then 1 else 0) = M + 1
    rw [ih (fun r hr => h r (by omega)), h M (by omega)]
    simp

theorem count_eq_zero_of_none {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = false) :
    count p M = 0 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show count p M + (if p M then 1 else 0) = 0
    rw [ih (fun r hr => h r (by omega)), h M (by omega)]
    simp

/-- A catalogue constant along edges is constant along paths. -/
theorem catalogue_eq_of_reach {E : Nat → Nat → Prop}
    {p : Nat → Bool}
    (hedge : ∀ a b : Nat, E a b → p a = p b)
    {a b : Nat} (h : Reach E a b) :
    p a = p b := by
  induction h with
  | refl _ => rfl
  | step hab _ ih => exact (hedge _ _ hab).trans ih

/-- On a residue graph where every class `< M` is reachable
from `0`, an edge-constant catalogue covers `0` or all `M`
residues: connectivity manufactures no partial coverage. -/
theorem count_eq_zero_or_full_of_connected
    {E : Nat → Nat → Prop} {p : Nat → Bool} {M : Nat}
    (hedge : ∀ a b : Nat, E a b → p a = p b)
    (hconn : ∀ r : Nat, r < M → Reach E 0 r) :
    count p M = 0 ∨ count p M = M := by
  cases h0 : p 0 with
  | false =>
    left
    apply count_eq_zero_of_none
    intro r hr
    have := catalogue_eq_of_reach hedge (hconn r hr)
    rw [h0] at this
    exact this.symm
  | true =>
    right
    apply count_eq_of_all
    intro r hr
    have := catalogue_eq_of_reach hedge (hconn r hr)
    rw [h0] at this
    exact this.symm

/-- Class payment propagates along every step `E`. -/
def ClassPaidInvariant (E : Nat → Nat → Prop)
    (f : Nat → Nat) (M : Nat) : Prop :=
  ∀ a b : Nat, E a b → ClassPaid f a M → ClassPaid f b M

/-- Class payment propagates along finite paths. -/
theorem classPaid_of_reach {E : Nat → Nat → Prop}
    {f : Nat → Nat} {M a b : Nat}
    (hinvE : ClassPaidInvariant E f M)
    (h : Reach E a b) (ha : ClassPaid f a M) :
    ClassPaid f b M := by
  induction h with
  | refl _ => exact ha
  | step hab _ ih => exact ih (hinvE _ _ hab ha)

/-- Contrapositive: an unpaid class reached from `a` makes
`a` unpaid too, so gaps are unions of whole components
(when steps are symmetric, exactly components). -/
theorem not_classPaid_of_reach {E : Nat → Nat → Prop}
    {f : Nat → Nat} {M a b : Nat}
    (hinvE : ClassPaidInvariant E f M)
    (h : Reach E a b) (hb : ¬ ClassPaid f b M) :
    ¬ ClassPaid f a M :=
  fun ha => hb (classPaid_of_reach hinvE h ha)

/-- Paying one representative of each component pays every
parameter: every residue class mod `M` is reachable from a
paid representative class, and payment propagates along
edges. -/
theorem paid_of_reps {E : Nat → Nat → Prop}
    {f : Nat → Nat} {M : Nat} (hM : 0 < M)
    (hinvE : ClassPaidInvariant E f M)
    (hreps : ∀ r : Nat, r < M →
      ∃ s : Nat, Reach E s r ∧ ClassPaid f s M)
    (u : Nat) :
    Paid (f u) := by
  have hr : u % M < M := Nat.mod_lt u hM
  obtain ⟨s, hreach, hs⟩ := hreps (u % M) hr
  exact classPaid_of_reach hinvE hreach hs u rfl

theorem q_of_reps {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {E : Nat → Nat → Prop} {f : Nat → Nat} {M : Nat}
    (hM : 0 < M)
    (hinvE : ClassPaidInvariant E f M)
    (hreps : ∀ r : Nat, r < M →
      ∃ s : Nat, Reach E s r ∧ ClassPaid f s M)
    (u : Nat) :
    Q P (f u) :=
  q_of_paid hinv (paid_of_reps hM hinvE hreps u)

/-- Connected special case: every class mod `M` reachable
from class `0`, and class `0` paid, pays every parameter. -/
theorem q_of_connected {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {E : Nat → Nat → Prop} {f : Nat → Nat} {M : Nat}
    (hM : 0 < M)
    (hinvE : ClassPaidInvariant E f M)
    (hconn : ∀ r : Nat, r < M → Reach E 0 r)
    (h0 : ClassPaid f 0 M)
    (u : Nat) :
    Q P (f u) :=
  q_of_reps hinv hM hinvE
    (fun r hr => ⟨0, hconn r hr, h0⟩) u

/-- Guarded form: representatives of the 40 classes. -/
theorem q_guarded40_of_reps {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {E : Nat → Nat → Prop}
    (hinvE : ClassPaidInvariant E (fun u => 82 + 576 * u) 40)
    (hreps : ∀ r : Nat, r < 40 →
      ∃ s : Nat, Reach E s r ∧
        ClassPaid (fun u => 82 + 576 * u) s 40)
    (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_reps hinv (by omega) hinvE hreps u

/-- Guarded connected form: class `0` paid on a connected
40-class graph pays every Guarded parameter. -/
theorem q_guarded40_of_connected {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {E : Nat → Nat → Prop}
    (hinvE : ClassPaidInvariant E (fun u => 82 + 576 * u) 40)
    (hconn : ∀ r : Nat, r < 40 → Reach E 0 r)
    (h0 : ClassPaid (fun u => 82 + 576 * u) 0 40)
    (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_connected hinv (by omega) hinvE hconn h0 u

/-- Affine Unified-style row form. -/
theorem q_affine_of_reps {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {E : Nat → Nat → Prop} {A S M : Nat} (hM : 0 < M)
    (hinvE : ClassPaidInvariant E (fun u => A + S * u) M)
    (hreps : ∀ r : Nat, r < M →
      ∃ s : Nat, Reach E s r ∧
        ClassPaid (fun u => A + S * u) s M)
    (u : Nat) :
    Q P (A + S * u) :=
  q_of_reps hinv hM hinvE hreps u

/-- Gap localization: an unpaid parameter lives in an
unpaid residue class. -/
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

end GraphBridge
