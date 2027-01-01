set_option maxRecDepth 10000
/- Compactness (König's lemma) bridge for dyadic catalogues.

Dyadic catalogue arguments in this project refine residue
classes mod `2^d` to classes mod `2^(d+1)`, splitting each
class `r` into `r` and `r + 2^d`.  RefinementBridge records
that a paid class pays its subclasses, so "uncovered at
depth `d`" is a prefix-closed property of the binary tree
of residues.  This file isolates the compactness step that
such arguments use implicitly, with no imports:

* `exists_branch_of_arbitrarily_long` (König's lemma): a
  prefix-closed set `U` of binary strings containing
  arbitrarily long strings contains every prefix of some
  infinite branch `f : Nat → Bool`.
* `exists_uncovered_branch`: for a refinement-monotone
  catalogue `cat d r` (covered classes stay covered under
  both dyadic lifts), if every depth `d` leaves some
  residue `r < 2^d` uncovered, then some branch is
  uncovered at every depth.  The branch is a 2-adic
  parameter that no finite-depth catalogue pays.
* `finite_depth_of_branchwise` (the contrapositive, and
  the usable direction): if every branch is covered at
  some depth, then one finite depth already covers every
  residue.  Pointwise-in-the-branch coverage collapses to
  a finite catalogue; there is no genuinely infinitary
  dyadic catalogue.
* Catalogue assembly: with `cat d r := ClassPaid f r (2^d)`
  (monotonicity is exactly refinement), branchwise paid
  classes give `Q P (f u)` for every parameter `u`, under
  the explicit invariance hypothesis `hinv`, with Guarded
  (`B = 82 + 576*u`) and affine Unified-style row
  specializations, plus the converse
  `branchwise_of_finite_depth` and the dichotomy form
  `finite_depth_or_uncovered_branch`.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).  In-project
compactness discussions (never-set / cylinder criteria)
are credited; this is only the abstract assembly step.

This is an assembly/interface lemma only.  It exhibits no
branch, no catalogue, and no payment for any concrete
class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz.
Showing every branch is eventually paid -- equivalently,
finding the finite depth -- remains the work. -/

namespace CompactnessBridge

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

/-! ## Binary residues -/

/-- Value of a binary string, least significant bit first:
`val (b :: p)` has low bit `b` and higher bits `p`, so
appending a bit at the end adds it at position `p.length`,
matching dyadic refinement `r ↦ r` / `r + 2^d`. -/
def val : List Bool → Nat
  | [] => 0
  | b :: p => (if b then 1 else 0) + 2 * val p

/-- The length-`n` prefix of an infinite branch. -/
def prefixOf (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => prefixOf f n ++ [f n]

theorem length_prefixOf (f : Nat → Bool) (n : Nat) :
    (prefixOf f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf, ih]

theorem val_append_singleton (p : List Bool) (b : Bool) :
    val (p ++ [b]) = val p + (if b then 2 ^ p.length else 0) := by
  induction p with
  | nil => cases b <;> simp [val]
  | cons a p ih =>
    cases b <;> cases a <;>
      simp [val, ih, List.length_cons, Nat.pow_succ] <;> omega

theorem pow_two_pos : ∀ d : Nat, 0 < 2 ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_two_pos d) (by omega)

theorem val_lt (p : List Bool) : val p < 2 ^ p.length := by
  induction p with
  | nil => simp [val]
  | cons b p ih =>
    cases b <;> simp [val, List.length_cons, Nat.pow_succ] <;> omega

/-- Every residue mod `2^d` is the value of a length-`d`
binary string. -/
theorem exists_val_eq (d r : Nat) (hr : r < 2 ^ d) :
    ∃ p : List Bool, p.length = d ∧ val p = r := by
  induction d generalizing r with
  | zero =>
    simp at hr
    exact ⟨[], rfl, by simp [val, hr]⟩
  | succ d ih =>
    have hhalf : r / 2 < 2 ^ d := by
      rw [Nat.pow_succ] at hr
      omega
    obtain ⟨p, hlen, hval⟩ := ih (r / 2) hhalf
    refine ⟨(r % 2 = 1) :: p, by simp [hlen], ?_⟩
    have hmod : r % 2 < 2 := Nat.mod_lt r (by omega)
    by_cases hr2 : r % 2 = 1 <;> simp [val, hval, hr2] <;> omega

/-! ## König's lemma -/

/-- `U` is prefix-closed: membership of an extension
implies membership of the prefix. -/
def PrefixClosed (U : List Bool → Prop) : Prop :=
  ∀ p q : List Bool, U (p ++ q) → U p

/-- `p` has arbitrarily long extensions in `U`. -/
def ArbitrarilyLong (U : List Bool → Prop) (p : List Bool) : Prop :=
  ∀ n : Nat, ∃ q : List Bool, U (p ++ q) ∧ n ≤ q.length

theorem exists_bound_of_not_arbitrarily_long
    {U : List Bool → Prop} {p : List Bool}
    (h : ¬ ArbitrarilyLong U p) :
    ∃ N : Nat, ∀ q : List Bool, U (p ++ q) → q.length < N := by
  unfold ArbitrarilyLong at h
  obtain ⟨N, hN⟩ : ∃ N : Nat,
      ¬ ∃ q : List Bool, U (p ++ q) ∧ N ≤ q.length :=
    Classical.byContradiction (fun hnex =>
      h (fun n => Classical.byContradiction (fun hnq =>
        hnex ⟨n, hnq⟩)))
  refine ⟨N, fun q hq => ?_⟩
  by_cases hlt : q.length < N
  · exact hlt
  · exfalso
    exact hN ⟨q, hq, Nat.le_of_not_lt hlt⟩

/-- One of the two children of an arbitrarily-long node is
arbitrarily long. -/
theorem arbitrarily_long_child {U : List Bool → Prop}
    {p : List Bool} (hp : ArbitrarilyLong U p) :
    ArbitrarilyLong U (p ++ [false]) ∨
      ArbitrarilyLong U (p ++ [true]) := by
  by_cases hf : ArbitrarilyLong U (p ++ [false])
  · exact Or.inl hf
  · right
    by_cases ht : ArbitrarilyLong U (p ++ [true])
    · exact ht
    · exfalso
      obtain ⟨Nf, hNf⟩ := exists_bound_of_not_arbitrarily_long hf
      obtain ⟨Nt, hNt⟩ := exists_bound_of_not_arbitrarily_long ht
      obtain ⟨q, hq, hlen⟩ := hp (max Nf Nt + 1)
      cases q with
      | nil => simp at hlen
      | cons b q' =>
        have hq' : U ((p ++ [b]) ++ q') := by
          have : p ++ (b :: q') = (p ++ [b]) ++ q' := by
            simp [List.append_assoc]
          rwa [this] at hq
        cases b with
        | false =>
          have := hNf q' hq'
          simp [List.length_cons] at hlen
          omega
        | true =>
          have := hNt q' hq'
          simp [List.length_cons] at hlen
          omega

/-- The state of the branch construction: an
arbitrarily-long node, extended by the chosen child bit
at each step. -/
def branchState {U : List Bool → Prop}
    (next : {p : List Bool // ArbitrarilyLong U p} → Bool)
    (hnext : ∀ s : {p : List Bool // ArbitrarilyLong U p},
      ArbitrarilyLong U (s.1 ++ [next s]))
    (hroot : ArbitrarilyLong U []) :
    Nat → {p : List Bool // ArbitrarilyLong U p}
  | 0 => ⟨[], hroot⟩
  | n + 1 =>
    let s := branchState next hnext hroot n
    ⟨s.1 ++ [next s], hnext s⟩

/-- König's lemma: a prefix-closed set of binary strings
with arbitrarily long members contains every prefix of
some infinite branch. -/
theorem exists_branch_of_arbitrarily_long
    {U : List Bool → Prop} (hpc : PrefixClosed U)
    (hroot : ArbitrarilyLong U []) :
    ∃ f : Nat → Bool, ∀ n : Nat, U (prefixOf f n) := by
  have hex : ∀ s : {p : List Bool // ArbitrarilyLong U p},
      ∃ b : Bool, ArbitrarilyLong U (s.1 ++ [b]) := by
    intro s
    rcases arbitrarily_long_child s.2 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨next, hnext⟩ :
      ∃ next : {p : List Bool // ArbitrarilyLong U p} → Bool,
        ∀ s, ArbitrarilyLong U (s.1 ++ [next s]) :=
    ⟨fun s => Classical.choose (hex s),
     fun s => Classical.choose_spec (hex s)⟩
  refine ⟨fun n => next (branchState next hnext hroot n), fun n => ?_⟩
  have hpre : ∀ n : Nat,
      prefixOf (fun k => next (branchState next hnext hroot k)) n =
        (branchState next hnext hroot n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show prefixOf _ n ++ [next (branchState next hnext hroot n)] = _
      rw [ih]
      rfl
  rw [hpre n]
  obtain ⟨q, hq, -⟩ := (branchState next hnext hroot n).2 0
  exact hpc _ q hq

/-- If `U` has a member of every length, it has a branch. -/
theorem exists_branch_of_mem_length
    {U : List Bool → Prop} (hpc : PrefixClosed U)
    (h : ∀ n : Nat, ∃ p : List Bool, p.length = n ∧ U p) :
    ∃ f : Nat → Bool, ∀ n : Nat, U (prefixOf f n) := by
  apply exists_branch_of_arbitrarily_long hpc
  intro n
  obtain ⟨p, hlen, hp⟩ := h n
  exact ⟨p, by simpa using hp, by omega⟩

/-! ## Dyadic catalogues -/

/-- A catalogue `cat d r` is refinement-monotone if a
covered class `r < 2^d` stays covered under both lifts
to depth `d + 1`. -/
def RefinementMonotone (cat : Nat → Nat → Prop) : Prop :=
  ∀ d r : Nat, r < 2 ^ d → cat d r →
    cat (d + 1) r ∧ cat (d + 1) (r + 2 ^ d)

theorem cat_extend {cat : Nat → Nat → Prop}
    (hmono : RefinementMonotone cat) :
    ∀ (q p : List Bool), cat p.length (val p) →
      cat (p ++ q).length (val (p ++ q)) := by
  intro q
  induction q with
  | nil => intro p h; simpa using h
  | cons b q ih =>
    intro p h
    have hstep : cat (p ++ [b]).length (val (p ++ [b])) := by
      have hlen : (p ++ [b]).length = p.length + 1 := by simp
      rw [hlen, val_append_singleton]
      cases b with
      | false =>
        simpa using (hmono p.length (val p) (val_lt p) h).1
      | true =>
        simpa using (hmono p.length (val p) (val_lt p) h).2
    have heq : p ++ (b :: q) = (p ++ [b]) ++ q := by
      simp [List.append_assoc]
    rw [heq]
    exact ih (p ++ [b]) hstep

/-- Uncovered nodes of a refinement-monotone catalogue
form a prefix-closed tree. -/
theorem prefixClosed_uncovered {cat : Nat → Nat → Prop}
    (hmono : RefinementMonotone cat) :
    PrefixClosed (fun p => ¬ cat p.length (val p)) := by
  intro p q hq hp
  exact hq (cat_extend hmono q p hp)

/-- If every depth leaves a residue uncovered, some branch
is uncovered at every depth: a 2-adic parameter no
finite-depth catalogue pays. -/
theorem exists_uncovered_branch {cat : Nat → Nat → Prop}
    (hmono : RefinementMonotone cat)
    (h : ∀ d : Nat, ∃ r : Nat, r < 2 ^ d ∧ ¬ cat d r) :
    ∃ f : Nat → Bool,
      ∀ n : Nat, ¬ cat n (val (prefixOf f n)) := by
  obtain ⟨f, hf⟩ := exists_branch_of_mem_length
    (prefixClosed_uncovered hmono) (fun d => by
      obtain ⟨r, hr, hcat⟩ := h d
      obtain ⟨p, hlen, hval⟩ := exists_val_eq d r hr
      exact ⟨p, hlen, by rw [hlen, hval]; exact hcat⟩)
  exact ⟨f, fun n => by
    have := hf n
    rwa [length_prefixOf] at this⟩

/-- Compactness, usable direction: if every branch is
covered at some depth, one finite depth covers every
residue. -/
theorem finite_depth_of_branchwise {cat : Nat → Nat → Prop}
    (hmono : RefinementMonotone cat)
    (hbranch : ∀ f : Nat → Bool,
      ∃ n : Nat, cat n (val (prefixOf f n))) :
    ∃ d : Nat, ∀ r : Nat, r < 2 ^ d → cat d r := by
  by_cases hfin : ∃ d : Nat, ∀ r : Nat, r < 2 ^ d → cat d r
  · exact hfin
  · exfalso
    have hgap : ∀ d : Nat, ∃ r : Nat, r < 2 ^ d ∧ ¬ cat d r := by
      intro d
      by_cases hd : ∃ r : Nat, r < 2 ^ d ∧ ¬ cat d r
      · exact hd
      · exfalso
        apply hfin
        refine ⟨d, fun r hr => ?_⟩
        by_cases hcat : cat d r
        · exact hcat
        · exfalso
          exact hd ⟨r, hr, hcat⟩
    obtain ⟨f, hf⟩ := exists_uncovered_branch hmono hgap
    obtain ⟨n, hn⟩ := hbranch f
    exact hf n hn

/-- Converse: a finite full depth covers every branch at
that depth. -/
theorem branchwise_of_finite_depth {cat : Nat → Nat → Prop}
    (h : ∃ d : Nat, ∀ r : Nat, r < 2 ^ d → cat d r) :
    ∀ f : Nat → Bool, ∃ n : Nat, cat n (val (prefixOf f n)) := by
  obtain ⟨d, hd⟩ := h
  intro f
  refine ⟨d, hd _ ?_⟩
  have := val_lt (prefixOf f d)
  rwa [length_prefixOf] at this

/-- Dichotomy: either some finite depth covers everything,
or some branch is uncovered at every depth.  No third
possibility, and in particular no infinitary-only
catalogue. -/
theorem finite_depth_or_uncovered_branch
    {cat : Nat → Nat → Prop}
    (hmono : RefinementMonotone cat) :
    (∃ d : Nat, ∀ r : Nat, r < 2 ^ d → cat d r) ∨
    (∃ f : Nat → Bool,
      ∀ n : Nat, ¬ cat n (val (prefixOf f n))) := by
  by_cases hfin : ∃ d : Nat, ∀ r : Nat, r < 2 ^ d → cat d r
  · exact Or.inl hfin
  · right
    apply exists_uncovered_branch hmono
    intro d
    by_cases hd : ∃ r : Nat, r < 2 ^ d ∧ ¬ cat d r
    · exact hd
    · exfalso
      apply hfin
      refine ⟨d, fun r hr => ?_⟩
      by_cases hcat : cat d r
      · exact hcat
      · exfalso
        exact hd ⟨r, hr, hcat⟩

/-! ## Paid-class catalogue assembly -/

/-- Paid dyadic classes are refinement-monotone: this is
RefinementBridge's subclass step at moduli `2^d`. -/
theorem refinementMonotone_classPaid (f : Nat → Nat) :
    RefinementMonotone (fun d r => ClassPaid f r (2 ^ d)) := by
  intro d r hr hcat
  have hdvd : 2 ^ d ∣ 2 ^ (d + 1) :=
    ⟨2, by rw [Nat.pow_succ]⟩
  constructor
  · intro u hu
    apply hcat u
    have h1 : u % 2 ^ d = (u % 2 ^ (d + 1)) % 2 ^ d :=
      (Nat.mod_mod_of_dvd u hdvd).symm
    rw [hu, Nat.mod_eq_of_lt hr] at h1
    exact h1
  · intro u hu
    apply hcat u
    have h1 : u % 2 ^ d = (u % 2 ^ (d + 1)) % 2 ^ d :=
      (Nat.mod_mod_of_dvd u hdvd).symm
    rw [hu, Nat.add_mod_right, Nat.mod_eq_of_lt hr] at h1
    exact h1

/-- Branchwise paid dyadic classes collapse to a finite
full catalogue depth. -/
theorem exists_finite_depth_paid {f : Nat → Nat}
    (hbranch : ∀ g : Nat → Bool,
      ∃ n : Nat, ClassPaid f (val (prefixOf g n)) (2 ^ n)) :
    ∃ d : Nat, ∀ r : Nat, r < 2 ^ d → ClassPaid f r (2 ^ d) :=
  finite_depth_of_branchwise (refinementMonotone_classPaid f) hbranch

/-- If every branch's dyadic class is paid at some depth,
the whole family is paid and `Q` holds for every
parameter.  Exhibiting the branchwise payments (or the
finite depth) remains the work. -/
theorem q_of_branchwise_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f : Nat → Nat}
    (hbranch : ∀ g : Nat → Bool,
      ∃ n : Nat, ClassPaid f (val (prefixOf g n)) (2 ^ n))
    (u : Nat) : Q P (f u) := by
  obtain ⟨d, hd⟩ := exists_finite_depth_paid hbranch
  have hpos : 0 < 2 ^ d := pow_two_pos d
  exact q_of_paid hinv (hd (u % 2 ^ d) (Nat.mod_lt u hpos) u rfl)

/-- Guarded specialization: `B = 82 + 576 * u`. -/
theorem q_guarded_of_branchwise_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (hbranch : ∀ g : Nat → Bool,
      ∃ n : Nat,
        ClassPaid (fun u => 82 + 576 * u)
          (val (prefixOf g n)) (2 ^ n))
    (u : Nat) : Q P (82 + 576 * u) :=
  q_of_branchwise_paid hinv hbranch u

/-- Affine Unified-style row specialization:
`B = a + s * u`. -/
theorem q_affine_of_branchwise_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {a s : Nat}
    (hbranch : ∀ g : Nat → Bool,
      ∃ n : Nat,
        ClassPaid (fun u => a + s * u)
          (val (prefixOf g n)) (2 ^ n))
    (u : Nat) : Q P (a + s * u) :=
  q_of_branchwise_paid hinv hbranch u

/-- If no finite dyadic depth pays every class of the
family, some branch is unpaid at every depth. -/
theorem exists_unpaid_branch_of_no_finite_depth
    {f : Nat → Nat}
    (h : ¬ ∃ d : Nat,
      ∀ r : Nat, r < 2 ^ d → ClassPaid f r (2 ^ d)) :
    ∃ g : Nat → Bool,
      ∀ n : Nat, ¬ ClassPaid f (val (prefixOf g n)) (2 ^ n) := by
  rcases finite_depth_or_uncovered_branch
      (refinementMonotone_classPaid f) with hfin | hbranch
  · exact absurd hfin h
  · exact hbranch

end CompactnessBridge
