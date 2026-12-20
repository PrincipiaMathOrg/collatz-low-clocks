set_option maxRecDepth 10000
/- Refinement bridge for shortcut-invariant predicates.

Catalogue work constantly refines residue classes: a ternary class
modulo 81 lifts to three classes modulo 243 and nine modulo 729, a
dyadic merged class at depth `d` splits into subclasses at every
greater depth, and the 40 Guarded classes refine to `k * 40`
classes for any `k`.  This file is the interface for that move.
`ClassPaid f r M` says every parameter `u` in the class
`u % M = r` of the family `f` is `Paid` (arrival, equal-clock
merged, or helper mode, as in MixedCatalogueBridge).  A paid parent
class pays every subclass at any multiple modulus; conversely a
parent class is paid iff all `k` of its subclasses modulo `k * M`
are paid, and subclasses of distinct parents are disjoint, so
refinement neither creates nor destroys coverage: a catalogue at
modulus `M` and the refined catalogue at modulus `k * M` assemble
to the same conclusion.  Dyadic (`2 ^ d * 40`) and ternary
(`3 ^ d * 40`) Guarded refinements and affine Unified-style rows
are stated explicitly, with explicit `hinv` binders (no
`variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no payment
for any class, pays no residue class, does not prove Guarded
40/40 or Unified 40/40, discharges neither callback, and does
not prove Collatz.  Mixed-mode assembly itself is
MixedCatalogueBridge; arrival-only and helper-only assembly are
CatalogueCoverBridge and HelperCatalogueBridge. -/

namespace RefinementBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- The three catalogue payment modes for one buyer `B`:
arrival (both arms reach 1), merged (arms meet at equal clock),
helper (some `H` whose orbit meets both arms). -/
def Paid (B : Nat) : Prop :=
  ((∃ a : Nat, iter a B = 1) ∧ (∃ b : Nat, iter b (9 * B - 1) = 1)) ∨
  (∃ k : Nat, iter k B = iter k (9 * B - 1)) ∨
  (∃ H a c b d : Nat,
    iter a B = iter c H ∧ iter b (9 * B - 1) = iter d H)

/-- Every parameter in the residue class `u % M = r` of the
family `f` is paid. -/
def ClassPaid (f : Nat → Nat) (r M : Nat) : Prop :=
  ∀ u : Nat, u % M = r → Paid (f u)

/-- Invariance propagates along iterates. -/
theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P (iter k n) ↔ P n := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact (hinv (iter k n)).symm.trans ih

/-- Meeting values agree. -/
theorem p_agree_of_meet {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {x y a c : Nat}
    (h : iter a x = iter c y) : P x ↔ P y := by
  have hx : P x ↔ P (iter a x) := (p_iter hinv a x).symm
  have hy : P y ↔ P (iter c y) := (p_iter hinv c y).symm
  rw [h] at hx
  exact hx.trans hy.symm

/-- Any one payment mode gives the comparison. -/
theorem q_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat}
    (h : Paid B) : Q P B := by
  unfold Q
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ |
    ⟨H, a, c, b, d, ha, hb⟩
  · exact (p_agree_of_meet hinv (x := B) (y := 1)
        (a := a) (c := 0) ha).trans
      (p_agree_of_meet hinv (x := 9 * B - 1) (y := 1)
        (a := b) (c := 0) hb).symm
  · exact p_agree_of_meet hinv hk
  · exact (p_agree_of_meet hinv ha).trans
      (p_agree_of_meet hinv hb).symm

/-- Membership in a subclass at a multiple modulus implies
membership in the parent class. -/
theorem parent_mem {u r M N : Nat} (hN : M ∣ N)
    (hu : u % N = r) : u % M = r % M := by
  have h := Nat.mod_mod_of_dvd u hN
  rw [hu] at h
  exact h.symm

/-- A paid parent class pays every subclass at any multiple
modulus: refinement of a paid class is free, and a lift of a
known class is not new coverage. -/
theorem classPaid_subclass {f : Nat → Nat} {r M s N : Nat}
    (hN : M ∣ N) (hs : s % M = r)
    (h : ClassPaid f r M) : ClassPaid f s N := by
  intro u hu
  apply h
  have := parent_mem hN hu
  rw [hs] at this
  exact this

/-- Subclasses of distinct parents are disjoint: no parameter
lies in a subclass of `r` and a subclass of `r'` with `r ≠ r'`
(both below `M`). -/
theorem subclass_disjoint {u r r' M s s' N : Nat}
    (hN : M ∣ N) (_hr : r < M) (_hr' : r' < M)
    (hs : s % M = r) (hs' : s' % M = r')
    (hu : u % N = s) (hu' : u % N = s') : r = r' := by
  have h1 := parent_mem hN hu
  have h2 := parent_mem hN hu'
  rw [hs] at h1
  rw [hs'] at h2
  omega

/-- Every parameter of the parent class `r` modulo `M` lies in
exactly one of its `k` subclasses `r + j * M` modulo `k * M`:
existence of the subclass index. -/
theorem subclass_index {u r M k : Nat}
    (_hM : 0 < M) (hk : 0 < k) (hr : r < M)
    (hu : u % M = r) :
    ∃ j : Nat, j < k ∧ u % (k * M) = r + j * M := by
  refine ⟨(u / M) % k, Nat.mod_lt _ hk, ?_⟩
  have h1 : u = M * (u / M) + r := by
    have := Nat.div_add_mod u M
    omega
  have h2 : u / M = k * ((u / M) / k) + (u / M) % k := by
    have := Nat.div_add_mod (u / M) k
    omega
  have hlt : r + (u / M) % k * M < k * M := by
    have hj : (u / M) % k + 1 ≤ k := Nat.mod_lt _ hk
    have hmul : ((u / M) % k + 1) * M ≤ k * M :=
      Nat.mul_le_mul_right M hj
    have hexp : ((u / M) % k + 1) * M = (u / M) % k * M + M := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have e1 : M * (u / M)
      = (u / M) % k * M + ((u / M) / k) * (k * M) := by
    have step0 : M * (u / M)
        = M * (k * ((u / M) / k) + (u / M) % k) :=
      congrArg (fun t => M * t) h2
    rw [step0, Nat.mul_add]
    have e2 : M * (k * ((u / M) / k))
        = ((u / M) / k) * (k * M) := by
      rw [Nat.mul_comm M (k * ((u / M) / k)),
        Nat.mul_assoc k ((u / M) / k) M,
        Nat.mul_comm ((u / M) / k) M,
        ← Nat.mul_assoc k M ((u / M) / k),
        Nat.mul_comm (k * M) ((u / M) / k)]
    have e3 : M * ((u / M) % k) = (u / M) % k * M :=
      Nat.mul_comm _ _
    omega
  have hdecomp : u = (r + (u / M) % k * M)
      + ((u / M) / k) * (k * M) := by omega
  have step1 : u % (k * M)
      = ((r + (u / M) % k * M) + ((u / M) / k) * (k * M))
        % (k * M) :=
    congrArg (fun t => t % (k * M)) hdecomp
  rw [step1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Splitting criterion: a parent class is paid iff all `k` of
its subclasses modulo `k * M` are paid.  Refining a catalogue
therefore neither creates nor destroys the work: the subclasses
of an unpaid parent are exactly where the remaining work sits. -/
theorem classPaid_iff_subclasses {f : Nat → Nat} {r M k : Nat}
    (hM : 0 < M) (hk : 0 < k) (hr : r < M) :
    ClassPaid f r M ↔
      ∀ j : Nat, j < k → ClassPaid f (r + j * M) (k * M) := by
  constructor
  · intro h j _
    apply classPaid_subclass (M := M) (N := k * M) _ _ h
    · exact ⟨k, Nat.mul_comm k M⟩
    · have : (r + j * M) % M = r % M := by
        rw [Nat.add_mul_mod_self_right]
      rwa [Nat.mod_eq_of_lt hr] at this
  · intro h u hu
    obtain ⟨j, hj, hju⟩ := subclass_index hM hk hr hu
    exact h j hj u hju

/-- A full catalogue at modulus `M` refines to a full catalogue
at modulus `k * M`, and conversely. -/
theorem catalogue_iff_refined {f : Nat → Nat} {M k : Nat}
    (hM : 0 < M) (hk : 0 < k) :
    (∀ r : Nat, r < M → ClassPaid f r M) ↔
      ∀ s : Nat, s < k * M → ClassPaid f s (k * M) := by
  constructor
  · intro h s hs
    apply classPaid_subclass (M := M) (N := k * M)
      ⟨k, Nat.mul_comm k M⟩ rfl
    exact h (s % M) (Nat.mod_lt s hM)
  · intro h r hr
    rw [classPaid_iff_subclasses hM hk hr]
    intro j hj
    apply h
    have hmul : (j + 1) * M ≤ k * M :=
      Nat.mul_le_mul_right M hj
    have hexp : (j + 1) * M = j * M + M := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Guarded assembly from a refined catalogue: paying all
`k * 40` refined classes, in any mode, gives the comparison for
every Guarded parameter. -/
theorem q_guarded_of_refined_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {k : Nat} (hk : 0 < k)
    (hclass : ∀ s : Nat, s < k * 40 →
      ClassPaid (fun u => 82 + 576 * u) s (k * 40)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  have hM : 0 < k * 40 := Nat.mul_pos hk (by omega)
  exact q_of_paid hinv
    (hclass (u % (k * 40)) (Nat.mod_lt u hM) u rfl)

/-- Dyadic Guarded refinement, depth `d`: `2 ^ d * 40` classes. -/
theorem q_guarded_of_dyadic_refinement {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (d : Nat)
    (hclass : ∀ s : Nat, s < 2 ^ d * 40 →
      ClassPaid (fun u => 82 + 576 * u) s (2 ^ d * 40)) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_refined_classes hinv (Nat.pow_pos (by omega))
    hclass

/-- Ternary Guarded refinement, depth `d`: `3 ^ d * 40` classes. -/
theorem q_guarded_of_ternary_refinement {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (d : Nat)
    (hclass : ∀ s : Nat, s < 3 ^ d * 40 →
      ClassPaid (fun u => 82 + 576 * u) s (3 ^ d * 40)) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_refined_classes hinv (Nat.pow_pos (by omega))
    hclass

/-- Affine-row (Unified-style) assembly from a refined
catalogue at modulus `k * M`. -/
theorem q_affine_of_refined_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {base step M k : Nat}
    (hM : 0 < M) (hk : 0 < k)
    (hclass : ∀ s : Nat, s < k * M →
      ClassPaid (fun n => base + step * n) s (k * M)) :
    ∀ n : Nat, Q P (base + step * n) := by
  intro n
  have hpos : 0 < k * M := Nat.mul_pos hk hM
  exact q_of_paid hinv
    (hclass (n % (k * M)) (Nat.mod_lt n hpos) n rfl)

/-- Ternary lifts are free: a class paid modulo 81 pays its
three lifts modulo 243 and its nine lifts modulo 729.  Such
lifts are not new coverage. -/
theorem paid_lifts_81_243 {f : Nat → Nat} {r s : Nat}
    (hs : s % 81 = r) (h : ClassPaid f r 81) :
    ClassPaid f s 243 :=
  classPaid_subclass ⟨3, by omega⟩ hs h

theorem paid_lifts_81_729 {f : Nat → Nat} {r s : Nat}
    (hs : s % 81 = r) (h : ClassPaid f r 81) :
    ClassPaid f s 729 :=
  classPaid_subclass ⟨9, by omega⟩ hs h

/-- Dyadic lifts are free: a class paid at depth `d` pays every
subclass at depth `d + e`. -/
theorem paid_lifts_dyadic {f : Nat → Nat} {r s d e : Nat}
    (hs : s % 2 ^ d = r) (h : ClassPaid f r (2 ^ d)) :
    ClassPaid f s (2 ^ (d + e)) := by
  apply classPaid_subclass _ hs h
  exact ⟨2 ^ e, by rw [Nat.pow_add]⟩

/-- Ternary lifts are free at every depth, likewise. -/
theorem paid_lifts_ternary {f : Nat → Nat} {r s d e : Nat}
    (hs : s % 3 ^ d = r) (h : ClassPaid f r (3 ^ d)) :
    ClassPaid f s (3 ^ (d + e)) := by
  apply classPaid_subclass _ hs h
  exact ⟨3 ^ e, by rw [Nat.pow_add]⟩

end RefinementBridge
