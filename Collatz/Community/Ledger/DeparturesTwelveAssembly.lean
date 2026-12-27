import Mathlib
import Collatz.Community.Ledger.DeparturesTwelve

/-!
# Departures ≥ 12 for the (3,26) relation return: assembly
(lean-d lane; delegate `lean-91cda8ca8ea5`, notes `n-30af0a551b`,
`n-df427ed489`)

Stage 2, on top of the landed stage-1 file
`Collatz/Community/Ledger/DeparturesTwelve.lean` (pair-state
transition, grade bookkeeping, finite ascent closure `S0`–`S3`, sign
invariants).

Theorem: any return path from `(3,26)` to `(3,26)` with at least one
departure has at least 12 departures.  The departure hypothesis is
essential: the agreement loop `[true]` fixes `(3,26)` with 0
departures, so the statement without it is false.

Proof.  Strip initial `true` agreements (they fix `(3,26)`); the
first `false` agreement reaches `(3,13)`, where the bound
`2e ≤ 3^g - 1` holds with equality.  Suppose the remaining path had
`≤ 5` up-departures (equivalently `≤ 10` departures, since a grade
return has equally many up and down).  We track a two-phase region
along the path, by induction on the bit list with the remaining
up-budget `≤ 5` and final grade `3` as hypotheses:

* Phase A (before any visit to grade `-2`): `g ≥ 0 ∧ 2e ≤ 3^g - 1`,
  or `g = -1 ∧ e > 0`.  Preserved by every step except the descent
  `-1 → -2`, which lands at `e ≥ 2`.  In particular a path staying
  in phase A ends at grade 3 with `e ≤ 13 ≠ 26`: this is the
  forced-visit argument of `n-df427ed489` §2 (crossing `0 → -1`
  enters at `e ≥ 2`, positive `e` at `g = -1` stays positive under
  agreements, exit `-1 → 0` is nonpositive, and the bound
  `2e ≤ 3^g - 1` at `g ≥ 0` excludes `e = 26` at `g = 3`).
* Phase B (after visiting `-2`): grade `-2` with `e = -1 ∨ e > 0`,
  grade `-1` in the closure `{-1,-2,-4,-7} ∪ [0,∞)`, or the finite
  ascent region of stage 1.  Landing at `-2` with final grade 3
  and `≤ 5` up-departures remaining forces 0 down-departures
  remaining (`-2 + ups - downs = 3`), so phase B only ever sees
  agreements and up-departures, under which it is preserved
  (stage-1 sign invariants and `S0`–`S3` closure; a departure at
  grade `≥ 3` would exceed the up-budget).  Phase B at grade 3
  excludes `e = 26` since `26 ∉ S3` and the nonpositive part
  cannot reach 26: this is the exactly-10 exclusion of
  `n-30af0a551b`.

Hence `≤ 5` up-departures cannot close the return, departures are
even, and departures `≥ 12`.  Nothing about `S`, `StepOnS`,
callbacks or ChartAsk is claimed; Collatz is not proved.
-/

namespace DeparturesTwelveAssembly

open DeparturesTwelve

/-- Phase A region: the bound `2e ≤ 3^g - 1` at nonnegative grade,
or positive error at grade `-1` (before any visit to `-2`). -/
def RegionA (g e : ℤ) : Prop :=
  (0 ≤ g ∧ 2 * e ≤ 3 ^ g.natAbs - 1) ∨ (g = -1 ∧ 0 < e)

/-- Phase B region: after visiting grade `-2`, with no
down-departures remaining. -/
def RegionB (g e : ℤ) : Prop :=
  (g = -2 ∧ (e = -1 ∨ 0 < e)) ∨
  (g = -1 ∧ (e = -1 ∨ e = -2 ∨ e = -4 ∨ e = -7 ∨ 0 ≤ e)) ∨
  AscentRegion g e

/-- The tracked region, with `d` down-departures remaining. -/
def Region (s : ℤ × ℤ) (d : ℕ) : Prop :=
  RegionA s.1 s.2 ∨ (d = 0 ∧ RegionB s.1 s.2)

/-- A step from phase A stays in phase A, except the descent
`-1 → -2`, which lands in phase B at grade `-2`. -/
theorem regionA_step (g e : ℤ) (hA : RegionA g e) (b : Bool) :
    RegionA (stepG g e b) (stepE g e b) ∨
      (stepG g e b = -2 ∧ RegionB (stepG g e b) (stepE g e b)) := by
  have hpow : (1 : ℤ) ≤ 3 ^ g.natAbs := one_le_pow₀ (by norm_num)
  rcases hA with ⟨hg, hbound⟩ | ⟨rfl, hpos⟩
  · by_cases hev : Even e
    · left
      have hg2 : stepG g e b = g := by simp [stepG, hev]
      rw [hg2]
      refine Or.inl ⟨hg, ?_⟩
      cases b <;> simp [stepE, hev] <;> omega
    · cases b with
      | true =>
        left
        have hg2 : stepG g e true = g + 1 := by simp [stepG, hev]
        have he2 : stepE g e true = (3 * e + 1) / 2 := by
          simp [stepE, hev, hg]
        have hnat : (g + 1).natAbs = g.natAbs + 1 := by
          have h1 : ((g + 1).natAbs : ℤ) = g + 1 :=
            Int.natAbs_of_nonneg (by omega)
          have h2 : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg hg
          omega
        rw [hg2, he2]
        refine Or.inl ⟨by omega, ?_⟩
        rw [hnat, pow_succ]
        omega
      | false =>
        by_cases hg1 : 1 ≤ g
        · left
          have hg2 : stepG g e false = g - 1 := by simp [stepG, hev]
          have he2 : stepE g e false = (e - 3 ^ (g - 1).toNat) / 2 := by
            simp [stepE, hev, hg1]
          have hnat : g.natAbs = (g - 1).natAbs + 1 := by
            have h1 : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg hg
            have h2 : ((g - 1).natAbs : ℤ) = g - 1 :=
              Int.natAbs_of_nonneg (by omega)
            omega
          have hto : (g - 1).toNat = (g - 1).natAbs := by
            have h1 : ((g - 1).toNat : ℤ) = g - 1 :=
              Int.toNat_of_nonneg (by omega)
            have h2 : ((g - 1).natAbs : ℤ) = g - 1 :=
              Int.natAbs_of_nonneg (by omega)
            omega
          have hpowQ : (1 : ℤ) ≤ 3 ^ (g - 1).natAbs :=
            one_le_pow₀ (by norm_num)
          have hpow' : (3 : ℤ) ^ g.natAbs = 3 * 3 ^ (g - 1).natAbs := by
            rw [hnat, pow_succ]; ring
          rw [hg2, he2, hto]
          refine Or.inl ⟨by omega, ?_⟩
          omega
        · left
          have hg0 : g = 0 := by omega
          subst hg0
          have hg2 : stepG 0 e false = -1 := by simp [stepG, hev]
          rw [hg2]
          refine Or.inr ⟨rfl, ?_⟩
          have he0 : e ≤ 0 := by
            norm_num at hbound; omega
          have := crossing_zero_negOne e hev he0
          omega
  · by_cases hev : Even e
    · left
      have hg2 : stepG (-1) e b = -1 := by simp [stepG, hev]
      rw [hg2]
      refine Or.inr ⟨rfl, ?_⟩
      obtain ⟨k, hk⟩ := hev
      rw [hk] at hpos ⊢
      have hev' : Even (k + k) := ⟨k, rfl⟩
      cases b <;> simp [stepE, hev'] <;> omega
    · cases b with
      | true =>
        left
        have hg2 : stepG (-1) e true = 0 := by simp [stepG, hev]
        have he2 : stepE (-1) e true = (1 - e) / 2 := by
          simp [stepE, hev]
        rw [hg2, he2]
        refine Or.inl ⟨le_refl 0, ?_⟩
        norm_num
        omega
      | false =>
        right
        have hg2 : stepG (-1) e false = -2 := by simp [stepG, hev]
        rw [hg2]
        refine ⟨rfl, Or.inl ⟨rfl, Or.inr ?_⟩⟩
        have := descent_negOne_negTwo e hev hpos
        omega

/-- A step from phase B with no down-departure and no departure at
grade `≥ 3` stays in phase B. -/
theorem regionB_step (g e : ℤ) (hB : RegionB g e) (b : Bool)
    (hb : Even e ∨ b = true) (hgrade : ¬ Even e → g ≤ 2) :
    RegionB (stepG g e b) (stepE g e b) := by
  rcases hB with ⟨rfl, he⟩ | ⟨rfl, he⟩ | hreg
  · by_cases hev : Even e
    · have hg2 : stepG (-2) e b = -2 := by simp [stepG, hev]
      rw [hg2]
      exact Or.inl ⟨rfl, (negTwo_region e he b).1 hev⟩
    · have hb' : b = true := hb.resolve_left hev
      subst hb'
      have hg2 : stepG (-2) e true = -1 := by simp [stepG, hev]
      rw [hg2]
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      have hge := (negTwo_region e he true).2 hev rfl
      omega
  · by_cases hev : Even e
    · have hg2 : stepG (-1) e b = -1 := by simp [stepG, hev]
      rw [hg2]
      exact Or.inr (Or.inl ⟨rfl, (negOne_region e he b).1 hev⟩)
    · have hb' : b = true := hb.resolve_left hev
      subst hb'
      have hg2 : stepG (-1) e true = 0 := by simp [stepG, hev]
      rw [hg2]
      refine Or.inr (Or.inr ?_)
      by_cases hpos : 0 < stepE (-1) e true
      · rcases (negOne_region e he true).2 hev rfl hpos with h1 | h4
        · exact Or.inl ⟨rfl, by rw [h1]; decide⟩
        · exact Or.inl ⟨rfl, by rw [h4]; decide⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨le_refl 0, by omega⟩)))
  · exact Or.inr (Or.inr (ascentRegion_step (g, e) b hreg hb hgrade))

/-- With at most 5 up-departures remaining and final grade 3, a
path starting in the tracked region cannot end at `e = 26`. -/
theorem region_run_ne26 (bs : List Bool) (s : ℤ × ℤ)
    (hu : ups bs s ≤ 5) (hfin : (run bs s).1 = 3)
    (hreg : Region s (downs bs s)) : (run bs s).2 ≠ 26 := by
  induction bs generalizing s with
  | nil =>
    rcases hreg with hA | ⟨-, hB⟩
    · rcases hA with ⟨-, hbound⟩ | ⟨h1, -⟩
      · simp only [run] at hfin ⊢
        rw [hfin] at hbound
        norm_num at hbound
        omega
      · simp only [run] at hfin
        omega
    · rcases hB with ⟨h2, -⟩ | ⟨h1, -⟩ | hreg
      · simp only [run] at hfin
        omega
      · simp only [run] at hfin
        omega
      · exact ascentRegion_grade_three_ne [] s hreg trivial hfin
  | cons b bs ih =>
    have hups : ups (b :: bs) s =
        (if Even s.2 then 0 else if b then 1 else 0) +
          ups bs (step s b) := rfl
    have hdowns : downs (b :: bs) s =
        (if Even s.2 then 0 else if b then 0 else 1) +
          downs bs (step s b) := rfl
    have hu' : ups bs (step s b) ≤ 5 := by omega
    have hfin' : (run bs (step s b)).1 = 3 := hfin
    have hgrade' : (step s b).1 + (ups bs (step s b) : ℤ) -
        (downs bs (step s b) : ℤ) = 3 := by
      have h := run_grade bs (step s b)
      rw [hfin'] at h
      omega
    have hreg' : Region (step s b) (downs bs (step s b)) := by
      rcases hreg with hA | ⟨hd0, hB⟩
      · rcases regionA_step s.1 s.2 hA b with hA' | ⟨hg2, hB'⟩
        · exact Or.inl hA'
        · refine Or.inr ⟨?_, hB'⟩
          have hstep1 : (step s b).1 = -2 := hg2
          omega
      · have hd' : downs bs (step s b) = 0 := by omega
        have hb : Even s.2 ∨ b = true := by
          by_cases hev : Even s.2
          · exact Or.inl hev
          · right
            cases b with
            | true => rfl
            | false =>
              simp [hev] at hdowns
              omega
        have hgrade : ¬ Even s.2 → s.1 ≤ 2 := by
          intro hev
          have hb' : b = true := hb.resolve_left hev
          subst hb'
          simp [hev] at hups
          have h := run_grade (true :: bs) s
          rw [hfin] at h
          omega
        exact Or.inr ⟨hd', regionB_step s.1 s.2 hB b hb hgrade⟩
    exact ih (step s b) hu' hfin' hreg'

/-- Strip initial `true` agreements at `(3,26)`: a path with a
departure is, after the first `false` agreement, a path from
`(3,13)` with the same departures, ups, downs and endpoint. -/
theorem exists_strip (bs : List Bool)
    (hdep : 0 < departures bs (3, 26)) :
    ∃ bs', departures bs' (3, 13) = departures bs (3, 26) ∧
      ups bs' (3, 13) = ups bs (3, 26) ∧
      downs bs' (3, 13) = downs bs (3, 26) ∧
      run bs' (3, 13) = run bs (3, 26) := by
  induction bs with
  | nil => simp [departures] at hdep
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : step (3, 26) false = (3, 13) := by decide
      have hev : Even (26 : ℤ) := ⟨13, by norm_num⟩
      refine ⟨bs, ?_, ?_, ?_, ?_⟩ <;>
        simp [departures, ups, downs, run, hstep, hev]
    | true =>
      have hstep : step (3, 26) true = (3, 26) := by decide
      have hev : Even (26 : ℤ) := ⟨13, by norm_num⟩
      have hdep' : 0 < departures bs (3, 26) := by
        have h : departures (true :: bs) (3, 26) =
            departures bs (3, 26) := by
          simp [departures, hstep, hev]
        omega
      obtain ⟨bs', h1, h2, h3, h4⟩ := ih hdep'
      refine ⟨bs', ?_, ?_, ?_, ?_⟩ <;>
        simp [departures, ups, downs, run, hstep, hev, h1, h2, h3, h4]

/-- Departures ≥ 12: any return path from `(3,26)` to `(3,26)`
with at least one departure has at least 12 departures. -/
theorem departures_ge_twelve (bs : List Bool)
    (hdep : 0 < departures bs (3, 26))
    (hrun : run bs (3, 26) = (3, 26)) :
    12 ≤ departures bs (3, 26) := by
  obtain ⟨bs', hdep', hups', hdowns', hrun'⟩ := exists_strip bs hdep
  rw [hrun] at hrun'
  by_contra hlt
  push_neg at hlt
  have hupdown : ups bs' (3, 13) = downs bs' (3, 13) :=
    ups_eq_downs_of_run_grade_eq bs' (3, 13) (by rw [hrun'])
  have hdepeq : departures bs' (3, 13) =
      ups bs' (3, 13) + downs bs' (3, 13) :=
    departures_eq_ups_add_downs bs' (3, 13)
  have hu : ups bs' (3, 13) ≤ 5 := by omega
  have hne := region_run_ne26 bs' (3, 13) hu (by rw [hrun'])
    (Or.inl (Or.inl ⟨by norm_num, by norm_num⟩))
  rw [hrun'] at hne
  exact hne rfl

end DeparturesTwelveAssembly
