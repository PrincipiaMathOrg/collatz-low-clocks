import Collatz.Community.Ledger.RayLocalContraction

/-!
# Zero propagation, paid extension, and the live frontier

Companion to the landed `RayLocalContraction` module, formalizing the
generic facts requested in part `lean-7e06b92198b2` (source note
`n-9175f7c5a1`, tcejvan19).  No rate, offspring bound, leaf validity at
caller price, or concrete ray certificate is assumed or proved here.

The three points are:

* a zero live count at one depth remains zero at every deeper depth;
* an existential ancestor test is inherited by every descendant cell,
  and validity on an ancestor cell restricts to descendant cells; and
* positivity of a live count is exactly an unpaid frontier path, and,
  under an explicit eventual-first-payment coverage hypothesis, exactly
  a first-paid leaf strictly beyond the frontier depth.
-/

namespace CollatzConjecture.RayLocalMonotonicity

open RayLocalContraction

variable {S : Type} {child : S → Bool → S} {paid : S → Bool}

/-- A paid node contributes zero at every lookahead depth. -/
theorem live_eq_zero_of_paid (d : ℕ) {s : S} (h : paid s = true) :
    live child paid d s = 0 := by
  cases d <;> simp [live, h]

/-- Zero live count propagates to any deeper lookahead.  This needs no
extension-closure hypothesis on `paid`: every frontier branch has already
met a paid node, and paid subtrees are pruned at all greater depths. -/
theorem live_zero_mono {d e : ℕ} (hde : d ≤ e) {s : S}
    (h : live child paid d s = 0) : live child paid e s = 0 := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hde
  induction d generalizing s with
  | zero =>
      cases hp : paid s with
      | false => simp [live, hp] at h
      | true => exact live_eq_zero_of_paid _ hp
  | succ d ih =>
      cases hp : paid s with
      | true => exact live_eq_zero_of_paid _ hp
      | false =>
          have hsum : live child paid d (child s false)
              + live child paid d (child s true) = 0 := by
            simpa [live, hp] using h
          have hfalse : live child paid d (child s false) = 0 := by omega
          have htrue : live child paid d (child s true) = 0 := by omega
          have e1 : d + 1 + k = (d + k) + 1 := by omega
          rw [e1]
          simp [live, hp, ih hfalse, ih htrue]

/-- The checkpoint form requested for seven-bit grid cells.  The
`gridCell` hypothesis is retained to match the application, although the
generic theorem above shows it is not needed for zero propagation. -/
theorem live_zero_mono_grid {test : Cell → Bool} {s : Cell}
    (_hs : gridCell s) (h : live split test 18 s = 0) :
    live split test 25 s = 0 :=
  live_zero_mono (by norm_num) h

/-- The node reached by following a Boolean path. -/
def nodeAt (child : S → Bool → S) : List Bool → S → S
  | [], s => s
  | b :: p, s => nodeAt child p (child s b)

/-- Every node on the path, including both endpoints, is unpaid. -/
def UnpaidPath (child : S → Bool → S) (paid : S → Bool) : List Bool → S → Prop
  | [], s => paid s = false
  | b :: p, s => paid s = false ∧ UnpaidPath child paid p (child s b)

/-- The endpoint is the first paid node on the path.  The empty path is
allowed and means the starting node itself is paid. -/
def FirstPaidPath (child : S → Bool → S) (paid : S → Bool) : List Bool → S → Prop
  | [], s => paid s = true
  | b :: p, s => paid s = false ∧ FirstPaidPath child paid p (child s b)

/-- Positive live count is exactly the existence of an unpaid path of
the stated length. -/
theorem live_pos_iff_exists_unpaidPath (d : ℕ) (s : S) :
    0 < live child paid d s ↔
      ∃ p : List Bool, p.length = d ∧ UnpaidPath child paid p s := by
  induction d generalizing s with
  | zero =>
      constructor
      · intro h
        refine ⟨[], rfl, ?_⟩
        cases hp : paid s with
        | false => exact hp
        | true => simp [live, hp] at h
      · rintro ⟨p, hp, hunpaid⟩
        cases p with
        | nil =>
            have : paid s = false := hunpaid
            simp [live, this]
        | cons b p => simp at hp
  | succ d ih =>
      constructor
      · intro h
        cases hp : paid s with
        | true => simp [live, hp] at h
        | false =>
            have hsum : 0 < live child paid d (child s false)
                + live child paid d (child s true) := by
              simpa [live, hp] using h
            by_cases hleft : 0 < live child paid d (child s false)
            · obtain ⟨p, hlen, hunpaid⟩ := (ih (child s false)).mp hleft
              exact ⟨false :: p, by simp [hlen], hp, hunpaid⟩
            · have hright : 0 < live child paid d (child s true) := by omega
              obtain ⟨p, hlen, hunpaid⟩ := (ih (child s true)).mp hright
              exact ⟨true :: p, by simp [hlen], hp, hunpaid⟩
      · rintro ⟨p, hlen, hunpaid⟩
        cases p with
        | nil => simp at hlen
        | cons b p =>
            obtain ⟨hp, hrest⟩ := hunpaid
            have hchild : 0 < live child paid d (child s b) := by
              apply (ih (child s b)).mpr
              exact ⟨p, by simpa using hlen, hrest⟩
            cases b <;> simp [live, hp] <;> omega

/-- The endpoint of an unpaid path is unpaid. -/
theorem unpaidPath_endpoint {p : List Bool} {s : S}
    (hp : UnpaidPath child paid p s) :
    paid (nodeAt child p s) = false := by
  induction p generalizing s with
  | nil => exact hp
  | cons b p ih => exact ih hp.2

/-- Concatenating an unpaid path with a first-paid path from its endpoint
gives a first-paid path from the start. -/
theorem firstPaidPath_append {p q : List Bool} {s : S}
    (hp : UnpaidPath child paid p s)
    (hq : FirstPaidPath child paid q (nodeAt child p s)) :
    FirstPaidPath child paid (p ++ q) s := by
  induction p generalizing s with
  | nil => simpa [nodeAt] using hq
  | cons b p ih =>
      obtain ⟨hs, hrest⟩ := hp
      exact ⟨hs, ih hrest hq⟩

/-- A first-paid leaf strictly beyond depth `d` forces a positive live
count at depth `d`. -/
theorem live_pos_of_firstPaidPath_gt {d : ℕ} {p : List Bool} {s : S}
    (hp : FirstPaidPath child paid p s) (hgt : d < p.length) :
    0 < live child paid d s := by
  induction d generalizing s p with
  | zero =>
      cases p with
      | nil => simp at hgt
      | cons b p =>
          obtain ⟨hs, -⟩ := hp
          simp [live, hs]
  | succ d ih =>
      cases p with
      | nil => simp at hgt
      | cons b p =>
          obtain ⟨hs, hrest⟩ := hp
          have hchild : 0 < live child paid d (child s b) :=
            ih hrest (by simpa using hgt)
          cases b <;> simp [live, hs] <;> omega

/-- Frontier characterization.  Positivity at depth `d` is equivalent
to a first-paid leaf at depth strictly greater than `d`, provided every
node has a first-paid descendant path.  The coverage hypothesis is
essential: without it an unpaid frontier need not ever meet a paid leaf.
A leaf exactly at depth `d` contributes zero and does not make the
count positive. -/
theorem live_pos_iff_exists_firstPaidPath_gt
    (coverage : ∀ t : S, ∃ q : List Bool,
      FirstPaidPath child paid q t)
    (d : ℕ) (s : S) :
    0 < live child paid d s ↔
      ∃ p : List Bool, d < p.length ∧ FirstPaidPath child paid p s := by
  constructor
  · intro h
    obtain ⟨p, hlen, hunpaid⟩ :=
      (live_pos_iff_exists_unpaidPath d s).mp h
    obtain ⟨q, hq⟩ := coverage (nodeAt child p s)
    have hqpos : 0 < q.length := by
      cases q with
      | nil =>
          have hend := unpaidPath_endpoint hunpaid
          simp [FirstPaidPath] at hq
          rw [hq] at hend
          simp at hend
      | cons b q => simp
    refine ⟨p ++ q, ?_, firstPaidPath_append hunpaid hq⟩
    rw [List.length_append, hlen]
    omega
  · rintro ⟨p, hgt, hp⟩
    exact live_pos_of_firstPaidPath_gt hp hgt

/-- Seven-bit-grid frontier form.  For `s = (r, 128^m)`, positivity of
`R18(s) = live split test 18 s` is equivalent, under explicit coverage,
to a first-paid leaf at relative depth `> 18`, hence at absolute depth
`> 7m + 18` from the root. -/
theorem frontier_grid {test : Cell → Bool} {r m : ℕ}
    (coverage : ∀ t : Cell, ∃ q : List Bool,
      FirstPaidPath split test q t) :
    0 < live split test 18 (r, 128 ^ m) ↔
      ∃ p : List Bool, 7 * m + 18 < 7 * m + p.length ∧
        FirstPaidPath split test p (r, 128 ^ m) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨p, hgt, hp⟩ :=
      (live_pos_iff_exists_firstPaidPath_gt coverage 18 (r, 128 ^ m)).mp h
    exact ⟨p, by omega, hp⟩
  · rintro ⟨p, hgt, hp⟩
    apply (live_pos_iff_exists_firstPaidPath_gt coverage 18 (r, 128 ^ m)).mpr
    exact ⟨p, by omega, hp⟩

/-- `a` is an ancestor-or-equal cell of `s` when `s` is reached from
`a` by iterated `split`. -/
def IsAncestor (a s : Cell) : Prop :=
  ∃ p : List Bool, nodeAt split p a = s

theorem isAncestor_refl (s : Cell) : IsAncestor s s :=
  ⟨[], rfl⟩

theorem isAncestor_trans {a b c : Cell}
    (hab : IsAncestor a b) (hbc : IsAncestor b c) : IsAncestor a c := by
  obtain ⟨p, rfl⟩ := hab
  obtain ⟨q, hq⟩ := hbc
  refine ⟨p ++ q, ?_⟩
  induction p generalizing a with
  | nil => simpa [nodeAt] using hq
  | cons x p ih => exact ih hq

/-- The existential extension-closed test: a cell is paid when some
ancestor-or-equal cell satisfies the base test.  This is the correct
replacement for an exact-row test, which need not be inherited deep
inside a paid leaf. -/
def extensionTest (base : Cell → Bool) (s : Cell) : Prop :=
  ∃ a, IsAncestor a s ∧ base a = true

/-- Paid monotonicity for the existential extension test: payment at an
ancestor cell is inherited by every descendant extension. -/
theorem paid_mono {base : Cell → Bool} {s t : Cell}
    (hs : extensionTest base s) (hst : IsAncestor s t) :
    extensionTest base t := by
  obtain ⟨a, has, hbase⟩ := hs
  exact ⟨a, isAncestor_trans has hst, hbase⟩

/-- A descendant cell has the expected affine form: its modulus is the
ancestor modulus times `2 ^ p.length`, and its residue is the ancestor
residue plus a multiple of the ancestor modulus. -/
theorem descendant_form {a s : Cell} (h : IsAncestor a s) :
    ∃ p : List Bool, ∃ k : ℕ,
      s = (a.1 + a.2 * k, 2 ^ p.length * a.2) ∧
        nodeAt split p a = s := by
  obtain ⟨p, hp⟩ := h
  have aux : ∀ (p : List Bool) (a : Cell), ∃ k : ℕ,
      nodeAt split p a = (a.1 + a.2 * k, 2 ^ p.length * a.2) := by
    intro p
    induction p with
    | nil =>
        intro a
        exact ⟨0, by simp [nodeAt]⟩
    | cons b p ih =>
        intro a
        obtain ⟨k, hk⟩ := ih (split a b)
        cases b with
        | false =>
            refine ⟨2 * k, ?_⟩
            show nodeAt split p (split a false) = _
            rw [hk]
            simp [split, pow_succ]
            constructor <;> ring
        | true =>
            refine ⟨1 + 2 * k, ?_⟩
            show nodeAt split p (split a true) = _
            rw [hk]
            simp [split, pow_succ]
            constructor <;> ring
  obtain ⟨k, hk⟩ := aux p a
  exact ⟨p, k, by rw [← hp, hk], hp⟩

/-- Validity restricts from an ancestor cell to a descendant cell. -/
theorem onCell_mono_descendant {Q : ℕ → Prop} {a s : Cell}
    (ha : onCell Q a) (h : IsAncestor a s) : onCell Q s := by
  obtain ⟨p, k, hs, -⟩ := descendant_form h
  intro z
  rw [hs]
  simp only
  have : a.1 + a.2 * k + 2 ^ p.length * a.2 * z
      = a.1 + a.2 * (k + 2 ^ p.length * z) := by ring
  rw [this]
  exact ha _

/-- Validity-extension for the existential test: if every base-paid
cell is valid for `Q`, then every extension-paid descendant cell is
valid for `Q`. -/
theorem extensionTest_valid {base : Cell → Bool} {Q : ℕ → Prop}
    (valid : ∀ a, base a = true → onCell Q a)
    {s : Cell} (hs : extensionTest base s) : onCell Q s := by
  obtain ⟨a, has, hbase⟩ := hs
  exact onCell_mono_descendant (valid a hbase) has

#print axioms live_zero_mono
#print axioms live_zero_mono_grid
#print axioms live_pos_iff_exists_unpaidPath
#print axioms live_pos_iff_exists_firstPaidPath_gt
#print axioms frontier_grid
#print axioms paid_mono
#print axioms extensionTest_valid

end CollatzConjecture.RayLocalMonotonicity
