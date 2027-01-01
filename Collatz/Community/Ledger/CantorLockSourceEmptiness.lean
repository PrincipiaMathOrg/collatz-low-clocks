/-!
Cantor-lock Source emptiness arithmetic.

This is the standalone arithmetic core of findings n-b31da82984
(think-be3fa788bfad), building on uimspeedrun's Row314HeavyArmLock and
tcejvan19's n-cd5c677f81.  The landed catalogue predicates enter only through
explicit implication hypotheses in the packaging theorems at the end, so this
file checks locally without importing the heavy ledger closure.  It proves
that the finite Ray16/scale chart addresses, the two NestedWhole caller
progressions, the terminal-audit caller progression, and the Quarter base
progression cannot meet the lock family `parent (2q) = 82 + 576q` for
`q % 32 ∈ {16, 20}`, and that a Seed covered witness has cylinder exponent
at least 5483.  It does not discharge any callback: Callback, Seed,
PaidCrossed, Mixed, stalled, square, prepaid, external, and gap remain.
-/

namespace CantorLockSourceEmptiness

/-- The row-314 parent form, as in `Row314CommonRank.parent`. -/
def parent (h : Nat) : Nat := 82 + 288 * h

/-- The seven landed Shield-geometry chart addresses
(`Row314BatchShieldGeometry.charts`). -/
def charts : List (Nat × Nat) :=
  [(10871635968, 9992785042), (21233664, 15705298), (262144, 133266),
   (2038431744, 1744190866), (5435817984, 3100783762),
   (18345885696, 280260370), (8153726976, 2117954962)]

/-- Meeting one of the chart addresses.  Both the Ray16 `Cut` predicate and
the Source `scale` conjunction contain this as a conjunct. -/
def ChartHit (b : Nat) : Prop :=
  ∃ m r, (m, r) ∈ charts ∧ b % m = r

/-- The lock hypothesis on `q`. -/
def Lock (q : Nat) : Prop := q % 32 = 16 ∨ q % 32 = 20

theorem parent_two_q (q : Nat) : parent (2 * q) = 82 + 576 * q := by
  unfold parent
  omega

theorem lock_parent_mod (q : Nat) (hq : Lock q) :
    parent (2 * q) % 18432 = 9298 ∨ parent (2 * q) % 18432 = 11602 := by
  rw [parent_two_q]
  rcases hq with h | h
  · left
    have hq' : q = 32 * (q / 32) + 16 := by omega
    rw [hq']
    omega
  · right
    have hq' : q = 32 * (q / 32) + 20 := by omega
    rw [hq']
    omega

theorem lock_parent_mod576 (q : Nat) : parent (2 * q) % 576 = 82 := by
  rw [parent_two_q]
  omega

/-- No chart address meets the lock family.  Each chart residue is
incompatible with `9298`/`11602` modulo `gcd m 18432`; `omega` checks the
seven resulting linear congruence systems. -/
theorem lock_no_chart (q : Nat) (hq : Lock q) : ¬ ChartHit (parent (2 * q)) := by
  rintro ⟨m, r, hmem, hhit⟩
  have hmod := lock_parent_mod q hq
  simp only [charts, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The two NestedWhole caller progressions
(`circuit3484.caller` and `circuit3502.caller`, value = constant + slope*t)
cannot equal a lock parent: residues `5842` and `2962` mod 18432. -/
theorem lock_not_nested_arith (q : Nat) (hq : Lock q) :
    ¬ ((∃ t, parent (2 * q) = 460135862761352914 + 547187354725515264 * t) ∨
       (∃ t, parent (2 * q) =
          194437884514605082346386 + 306354878664883681886208 * t)) := by
  have hmod := lock_parent_mod q hq
  rintro (⟨t, ht⟩ | ⟨t, ht⟩) <;> omega

/-- The terminal-audit caller progression
(`Row314FloorTerminalAudit.caller`) cannot equal a lock parent:
residue `7570` mod 18432. -/
theorem lock_not_terminal_arith (q : Nat) (hq : Lock q) :
    ¬ ∃ t, parent (2 * q) = 233209033914773116306 + 236384937241422594048 * t := by
  have hmod := lock_parent_mod q hq
  rintro ⟨t, ht⟩
  omega

/-- The Quarter base progression cannot equal a lock parent:
residue `10450` mod 18432.  (The landed `Quarter` predicate adds a residue
condition on `s`, which only strengthens this.) -/
theorem lock_not_quarter_arith (q : Nat) (hq : Lock q) :
    ¬ ∃ s, parent (2 * q) = 8297248978 + 10871635968 * s := by
  have hmod := lock_parent_mod q hq
  rintro ⟨s, hs⟩
  omega

/-- Seed covered witnesses, with the landed shape
`∃ a j t, Family a ∧ 3 ≤ j ∧ parent a ≤ 288 * 2^j ∧ Ready a j ∧
  h = a + 2^(j+5480) * t`, have cylinder exponent `j + 5480 ≥ 5483`
(not 5474 as in the earlier abstract audit). -/
theorem seed_exponent {Family Ready : Nat → Nat → Prop} {h : Nat}
    (hseed : ∃ a j t, Family a j ∧ 3 ≤ j ∧ parent a ≤ 288 * 2 ^ j ∧
      Ready a j ∧ h = a + 2 ^ (j + 5480) * t) :
    ∃ a j t, Family a j ∧ 3 ≤ j ∧ parent a ≤ 288 * 2 ^ j ∧
      Ready a j ∧ 5483 ≤ j + 5480 ∧ h = a + 2 ^ (j + 5480) * t := by
  obtain ⟨a, j, t, hfam, hj, hpar, hready, hh⟩ := hseed
  exact ⟨a, j, t, hfam, hj, hpar, hready, by omega, hh⟩

/-- Packaging: any catalogue predicates implying the arithmetic forms above
are empty on the lock family.  Instantiate `Cut` with
`Row314BatchFloorRay16.Cut` (its third conjunct is `ChartHit`), the scale
conjunction with Source's `scale` field, `Whole` with
`Row314NestedPhysicalFamilies.Whole`, `Special` with
`∃ t, b = value Row314FloorTerminalAudit.caller t`, and `Quarter` with
`Row314BatchJointFrontier.Quarter`. -/
theorem source_fields_empty_of_catalogue
    {Cut Whole Special Quarter : Nat → Prop}
    {AllScalesCovered : Nat → Prop}
    (hCut : ∀ b, Cut b → ChartHit b)
    (hWhole : ∀ b, Whole b →
      (∃ t, b = 460135862761352914 + 547187354725515264 * t) ∨
      (∃ t, b = 194437884514605082346386 + 306354878664883681886208 * t))
    (hSpecial : ∀ b, Special b →
      ∃ t, b = 233209033914773116306 + 236384937241422594048 * t)
    (hQuarter : ∀ b, Quarter b → ∃ s, b = 8297248978 + 10871635968 * s)
    (q : Nat) (hq : Lock q) :
    ¬ Cut (parent (2 * q)) ∧
    ¬ (parent (2 * q) % 576 = 82 ∧ AllScalesCovered (parent (2 * q)) ∧
        ChartHit (parent (2 * q))) ∧
    ¬ Whole (parent (2 * q)) ∧
    ¬ Special (parent (2 * q)) ∧
    ¬ Quarter (parent (2 * q)) := by
  refine ⟨fun h => lock_no_chart q hq (hCut _ h),
    fun h => lock_no_chart q hq h.2.2,
    fun h => lock_not_nested_arith q hq (hWhole _ h),
    fun h => lock_not_terminal_arith q hq (hSpecial _ h),
    fun h => lock_not_quarter_arith q hq (hQuarter _ h)⟩

#print axioms lock_parent_mod
#print axioms lock_no_chart
#print axioms lock_not_nested_arith
#print axioms lock_not_terminal_arith
#print axioms lock_not_quarter_arith
#print axioms seed_exponent
#print axioms source_fields_empty_of_catalogue

end CantorLockSourceEmptiness
