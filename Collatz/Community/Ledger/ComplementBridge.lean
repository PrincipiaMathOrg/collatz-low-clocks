set_option maxRecDepth 10000
/- Complement catalogue bridge for shortcut-invariant predicates.

OverlapBridge (n-236d4436cc) treats inclusion-exclusion,
UnionBoundBridge (n-92eb0ed617) union bounds,
CatalogueDensityBridge (n-f17225a239) densities,
WeightedCatalogueBridge (n-f379e23373) weighted residual
mass, and IntervalBridge (n-bac0abc79c) the complement of
an interval as prefix-or-suffix.  This file is the Boolean
complement interface for an arbitrary residue catalogue:
exact residual counts, De Morgan laws for two catalogues
and for lists of catalogues, disjoint/full characterizations
through complements, and residual-zero payment assembly.
Standalone, no imports.

* `comp p r = !p r`.  Covered plus residual counts to the
  whole range exactly (`count_add_count_comp`), so the
  residual count is `M - count p M` (`count_comp`): a
  catalogue short of full has a nonempty residual and a
  concrete uncovered residue (`exists_uncovered_iff`), and
  full iff residual empty (`count_eq_full_iff_comp_empty`).
* De Morgan: complement of a union is the intersection of
  complements and vice versa, pointwise and for lists
  (`comp_anyCat`, `comp_allCat`).  Disjointness and joint
  fullness are complement inclusions
  (`disjoint_iff_le_comp`, `union_full_iff_comp_le`), so
  overlap cannot be hidden by passing to complements.
* Payment assembly: classes in `p` paid plus classes in
  the residual `comp p` paid pays every parameter
  (`q_of_comp_split`); in particular covered classes paid
  with zero residual count pays everything
  (`q_of_paid_of_residual_zero`), with Guarded
  (`82 + 576 * u`, including the 40-class form) and affine
  Unified-style row forms.  Exhibiting a concrete catalogue,
  paying its covered classes, and showing the residual is
  empty remains the work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no catalogue for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does
not prove Collatz. -/

namespace ComplementBridge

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

/-- The complement (residual) catalogue. -/
def comp (p : Nat → Bool) (r : Nat) : Bool := !(p r)

theorem comp_true_iff {p : Nat → Bool} {r : Nat} :
    comp p r = true ↔ p r = false := by
  cases h : p r <;> simp [comp, h]

theorem comp_false_iff {p : Nat → Bool} {r : Nat} :
    comp p r = false ↔ p r = true := by
  cases h : p r <;> simp [comp, h]

/-- Double complement is the original catalogue. -/
theorem comp_comp (p : Nat → Bool) (r : Nat) :
    comp (comp p) r = p r := by
  cases h : p r <;> simp [comp, h]

theorem count_le (p : Nat → Bool) (M : Nat) :
    count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    show count p M + (if p M then 1 else 0) ≤ M + 1
    split <;> omega

/-- Covered plus residual counts to the whole range exactly:
nothing is lost or double-counted by complementing. -/
theorem count_add_count_comp (p : Nat → Bool) (M : Nat) :
    count p M + count (comp p) M = M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show (count p M + (if p M then 1 else 0)) +
        (count (comp p) M + (if comp p M then 1 else 0)) = M + 1
    cases h : p M <;> simp [comp, h] <;> omega

/-- The residual count is exactly the shortfall from full. -/
theorem count_comp (p : Nat → Bool) (M : Nat) :
    count (comp p) M = M - count p M := by
  have h := count_add_count_comp p M
  have hle := count_le p M
  omega

theorem count_comp_comp (p : Nat → Bool) (M : Nat) :
    count (comp (comp p)) M = count p M := by
  have h1 := count_comp (comp p) M
  have h2 := count_comp p M
  have hle := count_le p M
  omega

/-- Full iff the residual is empty. -/
theorem count_eq_full_iff_comp_empty {p : Nat → Bool} {M : Nat} :
    count p M = M ↔ count (comp p) M = 0 := by
  have h := count_add_count_comp p M
  omega

/-- Empty iff the residual is full. -/
theorem count_eq_zero_iff_comp_full {p : Nat → Bool} {M : Nat} :
    count p M = 0 ↔ count (comp p) M = M := by
  have h := count_add_count_comp p M
  omega

theorem count_pos_of_mem {p : Nat → Bool} {r M : Nat}
    (hr : r < M) (hpr : p r = true) :
    0 < count p M := by
  induction M with
  | zero => omega
  | succ M ih =>
    show 0 < count p M + (if p M then 1 else 0)
    by_cases hrM : r = M
    · subst hrM
      simp [hpr]
    · have ih' := ih (by omega)
      split <;> omega

theorem exists_uncovered_of_count_lt {p : Nat → Bool} {M : Nat}
    (h : count p M < M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hp : p M = false
    · exact ⟨M, by omega, hp⟩
    · have hp' : p M = true := by
        cases hM : p M with
        | false => exact absurd hM hp
        | true => rfl
      have h' : count p M < M := by
        show count p M < M
        have : count p (M + 1) = count p M + 1 := by
          show count p M + (if p M then 1 else 0) = count p M + 1
          simp [hp']
        omega
      rcases ih h' with ⟨r, hr, hpr⟩
      exact ⟨r, by omega, hpr⟩

/-- A concrete uncovered residue exists iff the catalogue is
short of full, iff the residual count is positive. -/
theorem exists_uncovered_iff {p : Nat → Bool} {M : Nat} :
    (∃ r : Nat, r < M ∧ p r = false) ↔
      count p M < M ∧ 0 < count (comp p) M := by
  constructor
  · rintro ⟨r, hr, hpr⟩
    have hcomp : 0 < count (comp p) M :=
      count_pos_of_mem hr (comp_true_iff.mpr hpr)
    have h := count_add_count_comp p M
    omega
  · rintro ⟨h, -⟩
    exact exists_uncovered_of_count_lt h

/-- De Morgan: complement of a union is the intersection of
complements. -/
theorem comp_or (p q : Nat → Bool) (r : Nat) :
    comp (fun s => p s || q s) r = (comp p r && comp q r) := by
  cases hp : p r <;> cases hq : q r <;> simp [comp, hp, hq]

/-- De Morgan: complement of an intersection is the union of
complements. -/
theorem comp_and (p q : Nat → Bool) (r : Nat) :
    comp (fun s => p s && q s) r = (comp p r || comp q r) := by
  cases hp : p r <;> cases hq : q r <;> simp [comp, hp, hq]

/-- `p` is contained in `q` below `M`. -/
def LeCat (p q : Nat → Bool) (M : Nat) : Prop :=
  ∀ r : Nat, r < M → p r = true → q r = true

theorem leCat_comp_iff {p q : Nat → Bool} {M : Nat} :
    LeCat p (comp q) M ↔ LeCat q (comp p) M := by
  constructor
  · intro h r hr hqr
    cases hp : p r with
    | false => exact comp_true_iff.mpr hp
    | true =>
      have hc := h r hr hp
      have hqfalse : q r = false := comp_true_iff.mp hc
      rw [hqfalse] at hqr
      exact Bool.noConfusion hqr
  · intro h r hr hpr
    cases hq : q r with
    | false => exact comp_true_iff.mpr hq
    | true =>
      have hc := h r hr hq
      have hpfalse : p r = false := comp_true_iff.mp hc
      rw [hpfalse] at hpr
      exact Bool.noConfusion hpr

/-- Two catalogues are disjoint below `M` iff each is contained
in the other's complement: overlap cannot be hidden. -/
theorem disjoint_iff_le_comp {p q : Nat → Bool} {M : Nat} :
    (∀ r : Nat, r < M → ¬ (p r = true ∧ q r = true)) ↔
      LeCat p (comp q) M := by
  constructor
  · intro h r hr hpr
    cases hq : q r with
    | false => exact comp_true_iff.mpr hq
    | true => exact absurd ⟨hpr, hq⟩ (h r hr)
  · intro h r hr ⟨hpr, hqr⟩
    have hc := h r hr hpr
    have hqfalse : q r = false := comp_true_iff.mp hc
    rw [hqfalse] at hqr
    exact Bool.noConfusion hqr

/-- Two catalogues jointly cover below `M` iff the complement
of each is contained in the other. -/
theorem union_full_iff_comp_le {p q : Nat → Bool} {M : Nat} :
    (∀ r : Nat, r < M → p r = true ∨ q r = true) ↔
      LeCat (comp p) q M := by
  constructor
  · intro h r hr hcr
    have hp : p r = false := comp_true_iff.mp hcr
    rcases h r hr with h1 | h2
    · rw [hp] at h1; exact Bool.noConfusion h1
    · exact h2
  · intro h r hr
    cases hp : p r with
    | true => exact Or.inl rfl
    | false =>
      exact Or.inr (h r hr (comp_true_iff.mpr hp))

/-- Some catalogue in a list covers `r`. -/
def anyCat : List (Nat → Bool) → Nat → Bool
  | [], _ => false
  | p :: ps, r => p r || anyCat ps r

/-- Every catalogue in a list covers `r`. -/
def allCat : List (Nat → Bool) → Nat → Bool
  | [], _ => true
  | p :: ps, r => p r && allCat ps r

/-- List De Morgan: complement of a list union is the list
intersection of complements. -/
theorem comp_anyCat (ps : List (Nat → Bool)) (r : Nat) :
    comp (anyCat ps) r = allCat (ps.map comp) r := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show comp (fun s => p s || anyCat ps s) r =
      (comp p r && allCat (ps.map comp) r)
    rw [comp_or, ← ih]

/-- List De Morgan: complement of a list intersection is the
list union of complements. -/
theorem comp_allCat (ps : List (Nat → Bool)) (r : Nat) :
    comp (allCat ps) r = anyCat (ps.map comp) r := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show comp (fun s => p s && allCat ps s) r =
      (comp p r || anyCat (ps.map comp) r)
    rw [comp_and, ← ih]

/-- Covered/residual payment split: classes in `p` paid plus
classes in the residual paid pays every parameter. -/
theorem paid_of_comp_split {f : Nat → Nat} {p : Nat → Bool}
    {M : Nat} (hM : 0 < M)
    (hin : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hout : ∀ r : Nat, r < M → comp p r = true → ClassPaid f r M)
    (u : Nat) :
    Paid (f u) := by
  have hr : u % M < M := Nat.mod_lt u hM
  cases hp : p (u % M) with
  | true => exact hin (u % M) hr hp u rfl
  | false =>
    exact hout (u % M) hr (comp_true_iff.mpr hp) u rfl

theorem q_of_comp_split {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hin : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hout : ∀ r : Nat, r < M → comp p r = true → ClassPaid f r M)
    (u : Nat) :
    Q P (f u) :=
  q_of_paid hinv (paid_of_comp_split hM hin hout u)

/-- Residual-zero assembly: covered classes paid and residual
count zero pays every parameter; no residual class needs
separate payment because there is none. -/
theorem q_of_paid_of_residual_zero {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hin : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hres : count (comp p) M = 0)
    (u : Nat) :
    Q P (f u) := by
  apply q_of_comp_split hinv hM hin _ u
  intro r hr hcr
  exfalso
  have hpos : 0 < count (comp p) M := count_pos_of_mem hr hcr
  omega

/-- Guarded 40-class complement split form. -/
theorem q_guarded40_of_comp_split {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {p : Nat → Bool}
    (hin : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (hout : ∀ r : Nat, r < 40 → comp p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_comp_split hinv (by omega) hin hout u

/-- Guarded 40-class residual-zero form. -/
theorem q_guarded40_of_residual_zero {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {p : Nat → Bool}
    (hin : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (hres : count (comp p) 40 = 0)
    (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_paid_of_residual_zero hinv (by omega) hin hres u

/-- Affine Unified-style row complement split form. -/
theorem q_affine_of_comp_split {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {A S M : Nat} {p : Nat → Bool} (hM : 0 < M)
    (hin : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => A + S * u) r M)
    (hout : ∀ r : Nat, r < M → comp p r = true →
      ClassPaid (fun u => A + S * u) r M)
    (u : Nat) :
    Q P (A + S * u) :=
  q_of_comp_split hinv hM hin hout u

/-- Affine Unified-style row residual-zero form. -/
theorem q_affine_of_residual_zero {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {A S M : Nat} {p : Nat → Bool} (hM : 0 < M)
    (hin : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => A + S * u) r M)
    (hres : count (comp p) M = 0)
    (u : Nat) :
    Q P (A + S * u) :=
  q_of_paid_of_residual_zero hinv hM hin hres u

/-- Gap localization: an unpaid parameter lives in an unpaid
residue class, covered or residual. -/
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

end ComplementBridge
