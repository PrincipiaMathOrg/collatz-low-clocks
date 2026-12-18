import Collatz.Community.Ledger.Row224OptimizedIntervalAuditCore

/-! A row-224 cofactor progression can be certified by a bought walk joining
the two arms, or by two bought walks into the caller's native interval. -/
namespace CollatzConjecture.Row224OffsetWalks

open TriplingNineStackedThree ThreeRow314Height41 Row224IndependentIntervalWalks
  Row224OptimizedIntervalAudit
open private fastArm_eq fastWalk_eq fastPath_eq from Collatz.Community.Ledger.Row224OptimizedIntervalAuditCore

abbrev Gates := List (ℕ × ℕ × ℕ)

structure Cell where
  twos : ℕ
  threes : ℕ
  residue : ℕ
  direct : Bool
  lower : Gates
  upper : Gates
  deriving Inhabited

def Cell.period (c : Cell) := 2^c.twos * 3^(c.threes+2)

/-- A helper centre is an affine function of the physical parent. Its slope
has fixed dyadic and ternary exponent differences from the parent's slope. -/
structure GateForm where
  dyadic : ℤ
  ternary : ℤ
  numerator : ℕ
  denominator : ℕ
  offset : ℤ
  deriving Inhabited

def GateForm.atParent (b s e : ℕ) (g : GateForm) : ℕ × ℕ × ℕ :=
  (((g.numerator : ℤ)*b+g.offset).toNat/g.denominator,
    ((s : ℤ)+g.dyadic).toNat, ((e : ℤ)+g.ternary).toNat)

structure Recipe where
  direct : Bool
  lower : List ℕ
  upper : List ℕ
  deriving Inhabited

def decode (forms : ℕ → GateForm) (recipes : ℕ → Recipe) (j d root : ℕ)
    (code : ℕ × ℕ × ℕ × ℕ) : Cell :=
  let t := d+code.1
  let z := code.2.1
  let r := root+9*2^d*code.2.2.1
  let b := 20+2^(j+2)*r
  let plan := recipes code.2.2.2
  let gate := fun index => (forms index).atParent b (j+2+t) (z+2)
  ⟨t, z, r, plan.direct, plan.lower.map gate, plan.upper.map gate⟩

def Cell.check (j : ℕ) (c : Cell) : Bool :=
  let b := 20 + 2^(j+2)*c.residue
  let s := j+2+c.twos
  let e := c.threes+2
  let stride := 2^s*3^e
  let lo := fastArm b s e
  let hi := fastArm (9*b-1) s (e+2)
  if c.direct then
    c.lower.all (okH b stride) && decide (fastWalk lo c.lower = some hi)
  else
    fastPath b stride lo c.lower && fastPath b stride hi c.upper

theorem Cell.sound {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (j : ℕ) (c : Cell) (ok : c.check j = true) (k n : ℕ)
    (hh : 56+72*k = 2^j*n) (hr : n % c.period = c.residue)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  let b := 20+2^(j+2)*c.residue
  let s := j+2+c.twos
  let e := c.threes+2
  let m := n / c.period
  have hb : 0 < b := by dsimp [b]; positivity
  simp only [Cell.check, fastArm_eq, fastWalk_eq, fastPath_eq] at ok
  split at ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨gates, follows⟩ := ok
    have form : n = c.residue + c.period*m := by
      have h := Nat.mod_add_div n c.period
      rwa [hr, eq_comm] at h
    have parent : 244+288*k = b+2^s*3^e*m := calc
      244+288*k = 20+4*(56+72*k) := by ring
      _ = 20+2^(j+2)*n := by rw [hh, pow_add]; ring
      _ = b+2^s*3^e*m := by rw [form]; simp only [Cell.period, b, s, e, pow_add]; ring
    have bottom : Bottom (b+2^s*3^e*m) := by rw [← parent]; exact Or.inl (by omega)
    have upper : 9*(b+2^s*3^e*m)-1 = (9*b-1)+2^s*3^(e+2)*m := by
      have fee : 9*(2^s*3^e*m) = 2^s*3^(e+2)*m := by rw [pow_add]; ring
      rw [Nat.mul_add, fee]
      omega
    rw [parent] at below ⊢
    rw [upper]
    exact (arm_iff hp b s e m).trans
      ((walk_sound hp b _ m bottom below c.lower _ _ gates follows).trans
        (arm_iff hp (9*b-1) s (e+2) m).symm)
  · let lo := arm b s e
    let hi := arm (9*b-1) s (e+2)
    let entry : Entry := ⟨c.twos, c.threes, c.residue,
      ⟨(walk lo c.lower).getD (0,0), c.lower⟩,
      ⟨(walk hi c.upper).getD (0,0), c.upper⟩⟩
    simp only [Bool.and_eq_true] at ok
    apply entry.sound hp j _ k n hh hr below
    simp only [Entry.check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hb, ok.1⟩, ok.2⟩

/-- Old entries use the published decoder. Fresh entries may also be direct meetings. -/
structure Row where
  root : ℕ
  grid : ℕ
  complete : Bool
  oldCodes : List ℕ
  fresh : List Cell

def Row.old (j d : ℕ) (row : Row) :=
  Row224PaidCofactorClasses.decodeWhole j d (row.root, row.grid, row.oldCodes)

private def hit (n gridPeriod period residue : ℕ) : Bool :=
  decide (period ∣ gridPeriod) && decide (n % period = residue)

def Row.check (j d : ℕ) (row : Row) : Bool :=
  let D := 9*2^d
  row.fresh.all (Cell.check j) &&
    if row.complete then
      fastSlices j d (row.root, row.grid, row.oldCodes) &&
      decide (0 < row.grid) &&
      (List.range row.grid).all (fun q =>
        row.fresh.any (fun c => hit (row.root+D*q) (D*row.grid) c.period c.residue) ||
        (row.old j d).children.any (fun c => hit (row.root+D*q) (D*row.grid) c.period c.residue))
    else true

def Row.paid (d n : ℕ) (row : Row) : Bool :=
  (n % (9*2^d) == row.root) && (row.complete || row.fresh.any (fun c => n%c.period == c.residue))

open private residueThroughGrid from Collatz.Community.Ledger.Row224IndependentIntervalWalks

theorem Row.sound {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (j d : ℕ) (row : Row) (ok : row.check j d = true) (k n : ℕ)
    (hh : 56+72*k = 2^j*n) (paid : row.paid d n = true)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  simp only [Row.check, Bool.and_eq_true] at ok
  simp only [Row.paid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at paid
  obtain ⟨root, full | slice⟩ := paid
  · rw [full] at ok
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq, fastSlices_eq] at ok
    obtain ⟨freshOK, ⟨oldOK, gridPos⟩, cover⟩ := ok
    let D := 9*2^d
    have Dpos : 0 < D := by dsimp [D]; positivity
    have atGrid := List.all_eq_true.mp cover (n/D%row.grid)
      (List.mem_range.mpr (Nat.mod_lt _ gridPos))
    have project (period residue : ℕ) (h : hit (row.root+D*(n/D%row.grid))
        (D*row.grid) period residue = true) : n%period = residue := by
      simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [← Nat.mod_mod_of_dvd n h.1, residueThroughGrid n D row.grid Dpos gridPos, root]
      exact h.2
    rcases Bool.or_eq_true_iff.mp atGrid with new | old
    · obtain ⟨c, mem, h⟩ := List.any_eq_true.mp new
      exact c.sound hp j (List.all_eq_true.mp freshOK c mem) k n hh (project _ _ h) below
    · obtain ⟨c, mem, h⟩ := List.any_eq_true.mp old
      exact c.sound hp j (List.all_eq_true.mp oldOK c mem) k n hh (project _ _ h) below
  · obtain ⟨c, mem, h⟩ := List.any_eq_true.mp slice
    exact c.sound hp j (List.all_eq_true.mp ok.1 c mem) k n hh (beq_iff_eq.mp h) below

end CollatzConjecture.Row224OffsetWalks
