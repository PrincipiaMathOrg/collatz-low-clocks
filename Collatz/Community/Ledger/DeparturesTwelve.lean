import Mathlib

/-!
# Departures ≥ 12 for the (3,26) relation return: core definitions,
finite ascent closure, and sign invariants (lean-d lane;
delegate `lean-91cda8ca8ea5`, notes `n-30af0a551b`, `n-7a1c8c76f9`)

Stage 1 of the formalization.  The `(g, e)` pair-state transition of
`audit/verify_thinking_b_flagbound_closure.py`: a step chooses a bit
`b`; the other bit is `a = b XOR (e odd)`.  Agreements (`e` even) keep
the grade `g`; departures (`e` odd) move `g` up (`b = true`) or down
(`b = false`).  `stepE` is the closed form of that transition in all
grade regimes (checked against the script's `step`):

* agreement, `b = false`: `e / 2`;
* agreement, `b = true`: `(3e + 1 - 3^|g|) / 2`;
* departure up: `(3e + 1) / 2` for `g ≥ 0`, `(1 - e) / 2` for
  `g = -1`, `(e - 3^(-g-1)) / 2` for `g ≤ -2`;
* departure down: `(e - 3^(g-1)) / 2` for `g ≥ 1`,
  `(-3e + 1) / 2` for `g = 0`, `(3e + 1) / 2` for `g ≤ -1`.

Established here (sorry-free): grade/departure bookkeeping for a path
(`run_grade`, `departures_eq_ups_add_downs`, hence a return to the
starting grade has an even number of departures, half up and half
down); the finite ascent closure sets `S0`–`S3` of `n-30af0a551b`
(agreements stay inside, up-departures enter the next set, and
`26 ∉ S3`); and the sign invariants at grades `-2`, `-1` and `g ≥ 0`
used in the exactly-10 exclusion.  The remaining assembly (forced
visit to `g = -2`, hence ≥ 10 departures; budget monotonicity in the
exactly-10 case; descent/ascent split) is the next stage and is NOT
claimed here.  Nothing about `S`, `StepOnS`, callbacks or ChartAsk is
claimed; Collatz is not proved.
-/

namespace DeparturesTwelve

/-- Grade after one step choosing bit `b` at error `e`. -/
def stepG (g e : ℤ) (b : Bool) : ℤ :=
  if Even e then g else if b then g + 1 else g - 1

/-- Error after one step choosing bit `b` at state `(g, e)`. -/
def stepE (g e : ℤ) (b : Bool) : ℤ :=
  if Even e then
    if b then (3 * e + 1 - 3 ^ g.natAbs) / 2 else e / 2
  else if b then
    if 0 ≤ g then (3 * e + 1) / 2
    else if g = -1 then (1 - e) / 2
    else (e - 3 ^ (-g - 1).toNat) / 2
  else
    if 1 ≤ g then (e - 3 ^ (g - 1).toNat) / 2
    else if g = 0 then (-3 * e + 1) / 2
    else (3 * e + 1) / 2

/-- One step of the pair-state transition. -/
def step (s : ℤ × ℤ) (b : Bool) : ℤ × ℤ :=
  (stepG s.1 s.2 b, stepE s.1 s.2 b)

/-- Run a list of chosen bits from a starting state. -/
def run : List Bool → ℤ × ℤ → ℤ × ℤ
  | [], s => s
  | b :: bs, s => run bs (step s b)

/-- Number of departures (`e` odd) along a path. -/
def departures : List Bool → ℤ × ℤ → ℕ
  | [], _ => 0
  | b :: bs, s => (if Even s.2 then 0 else 1) + departures bs (step s b)

/-- Number of up-departures along a path. -/
def ups : List Bool → ℤ × ℤ → ℕ
  | [], _ => 0
  | b :: bs, s =>
      (if Even s.2 then 0 else if b then 1 else 0) + ups bs (step s b)

/-- Number of down-departures along a path. -/
def downs : List Bool → ℤ × ℤ → ℕ
  | [], _ => 0
  | b :: bs, s =>
      (if Even s.2 then 0 else if b then 0 else 1) + downs bs (step s b)

theorem departures_eq_ups_add_downs (bs : List Bool) (s : ℤ × ℤ) :
    departures bs s = ups bs s + downs bs s := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [departures, ups, downs, ih]
    by_cases he : Even s.2 <;> cases b <;> simp [he] <;> omega

theorem run_grade (bs : List Bool) (s : ℤ × ℤ) :
    (run bs s).1 = s.1 + (ups bs s : ℤ) - (downs bs s : ℤ) := by
  induction bs generalizing s with
  | nil => simp [run, ups, downs]
  | cons b bs ih =>
    have hstep : (step s b).1 = s.1 +
        (if Even s.2 then 0 else if b then 1 else 0 : ℤ) -
        (if Even s.2 then 0 else if b then 0 else 1 : ℤ) := by
      by_cases he : Even s.2 <;> cases b <;> simp [step, stepG, he]
    simp only [run, ups, downs]
    rw [ih, hstep]
    by_cases he : Even s.2 <;> cases b <;> simp [he] <;> omega

/-- A return to the starting grade has equally many up- and
down-departures, hence an even total. -/
theorem ups_eq_downs_of_run_grade_eq (bs : List Bool) (s : ℤ × ℤ)
    (h : (run bs s).1 = s.1) : ups bs s = downs bs s := by
  have hg := run_grade bs s
  rw [h] at hg
  omega

theorem departures_even_of_run_grade_eq (bs : List Bool) (s : ℤ × ℤ)
    (h : (run bs s).1 = s.1) : Even (departures bs s) := by
  rw [departures_eq_ups_add_downs,
    ups_eq_downs_of_run_grade_eq bs s h]
  exact ⟨downs bs s, by ring⟩

/-- Finite ascent closure at grade 0 from positive entries `{1, 4}`
(`n-30af0a551b`). -/
def S0 : List ℤ := [1, 2, 3, 4, 6, 9]

/-- Finite ascent closure at grade 1, entries `{2, 5, 14}`. -/
def S1 : List ℤ := [1, 2, 5, 7, 10, 14, 20, 29]

/-- Finite ascent closure at grade 2, entries `{2, 8, 11, 44}`. -/
def S2 : List ℤ := [-1, 1, 2, 4, 8, 11, 22, 29, 31, 44, 62, 89]

/-- Finite ascent closure at grade 3, entries `{-1, 2, 17, 44, 47, 134}`;
`26 ∉ S3` is the exactly-10 exclusion. -/
def S3 : List ℤ :=
  [-109, -64, -61, -55, -37, -34, -32, -28, -25, -19, -17, -16, -14,
   -10, -8, -7, -5, -4, -2, -1, 1, 2, 4, 5, 8, 10, 11, 16, 17, 20, 22,
   32, 35, 44, 47, 53, 64, 67, 83, 94, 128, 134, 179, 188, 269]

theorem not_mem_S3 : (26 : ℤ) ∉ S3 := by decide

/-- Agreements at grade 0 stay in `S0`; up-departures enter `S1`. -/
theorem S0_step (e : ℤ) (he : e ∈ S0) (b : Bool) :
    (Even e → stepE 0 e b ∈ S0) ∧ (¬ Even e → b = true → stepE 0 e b ∈ S1) := by
  simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/-- Agreements at grade 1 stay in `S1`; up-departures enter `S2`. -/
theorem S1_step (e : ℤ) (he : e ∈ S1) (b : Bool) :
    (Even e → stepE 1 e b ∈ S1) ∧ (¬ Even e → b = true → stepE 1 e b ∈ S2) := by
  simp only [S1, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/-- Agreements at grade 2 stay in `S2`; up-departures enter `S3`. -/
theorem S2_step (e : ℤ) (he : e ∈ S2) (b : Bool) :
    (Even e → stepE 2 e b ∈ S2) ∧ (¬ Even e → b = true → stepE 2 e b ∈ S3) := by
  simp only [S2, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/-- Agreements at grade 3 stay in `S3` (no departure budget remains in
the exactly-10 ascent, so odd `e ∈ S3` is dead). -/
theorem S3_agreement (e : ℤ) (he : e ∈ S3) (b : Bool) :
    Even e → stepE 3 e b ∈ S3 := by
  simp only [S3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/-- At grade `-2`, agreements preserve `{-1} ∪ {e > 0}`; an
up-departure from that region lands at `e ≥ -2` at grade `-1`
(in fact `e = -2` from `e = -1`, `e ≥ -1` from positive odd `e`). -/
theorem negTwo_region (e : ℤ) (he : e = -1 ∨ 0 < e) (b : Bool) :
    (Even e → stepE (-2) e b = -1 ∨ 0 < stepE (-2) e b) ∧
    (¬ Even e → b = true → -2 ≤ stepE (-2) e b) := by
  constructor
  · intro hev
    obtain ⟨k, hk⟩ := hev
    rw [hk] at he ⊢
    have hev' : Even (k + k) := ⟨k, rfl⟩
    cases b <;> simp [stepE, hev'] <;> omega
  · intro hodd hb
    subst hb
    obtain ⟨k, hk⟩ : Odd e := Int.not_even_iff_odd.mp hodd
    rw [hk] at he ⊢
    have hodd' : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp [stepE, hodd'] <;> omega

/-- At grade `-1`, agreements preserve `{-1, -2, -4, -7} ∪ {e ≥ 0}`;
an up-departure to grade 0 is positive only from `e ∈ {-1, -7}`,
giving entries `1` and `4` respectively. -/
theorem negOne_region (e : ℤ)
    (he : e = -1 ∨ e = -2 ∨ e = -4 ∨ e = -7 ∨ 0 ≤ e) (b : Bool) :
    (Even e → stepE (-1) e b = -1 ∨ stepE (-1) e b = -2 ∨
      stepE (-1) e b = -4 ∨ stepE (-1) e b = -7 ∨ 0 ≤ stepE (-1) e b) ∧
    (¬ Even e → b = true → 0 < stepE (-1) e b →
      stepE (-1) e b = 1 ∨ stepE (-1) e b = 4) := by
  constructor
  · intro hev
    obtain ⟨k, hk⟩ := hev
    rw [hk] at he ⊢
    have hev' : Even (k + k) := ⟨k, rfl⟩
    cases b <;> simp [stepE, hev'] <;> omega
  · intro hodd hb hpos
    subst hb
    obtain ⟨k, hk⟩ : Odd e := Int.not_even_iff_odd.mp hodd
    rw [hk] at he hpos ⊢
    have hodd' : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp [stepE, hodd'] at hpos ⊢
    omega

/-- Nonpositive error at nonnegative grade stays nonpositive under
agreements and up-departures (the ascent regime: no down-departures,
so the `0 → -1` crossing, which flips sign, does not occur). -/
theorem nonpos_preserved (g e : ℤ) (hg : 0 ≤ g) (he : e ≤ 0) (b : Bool)
    (hb : Even e ∨ b = true) : stepE g e b ≤ 0 := by
  have hpow : (1 : ℤ) ≤ 3 ^ g.natAbs := one_le_pow₀ (by norm_num)
  by_cases hev : Even e
  · obtain ⟨k, hk⟩ := hev
    rw [hk] at he ⊢
    have hev' : Even (k + k) := ⟨k, rfl⟩
    cases b <;> simp [stepE, hev'] <;> omega
  · have hb' : b = true := hb.resolve_left hev
    subst hb'
    obtain ⟨k, hk⟩ : Odd e := Int.not_even_iff_odd.mp hev
    rw [hk] at he ⊢
    have hodd' : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp [stepE, hodd', hg] <;> omega

/-- Crossing `0 → -1` (down-departure at grade 0) from nonpositive
odd `e` enters grade `-1` at `e ≥ 2`. -/
theorem crossing_zero_negOne (e : ℤ) (he : ¬ Even e) (hnn : e ≤ 0) :
    2 ≤ stepE 0 e false := by
  obtain ⟨k, hk⟩ : Odd e := Int.not_even_iff_odd.mp he
  rw [hk] at hnn ⊢
  have hodd' : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
  simp [stepE, hodd'] <;> omega

/-- Descent `-1 → -2` from positive odd `e` enters at `e ≥ 2`. -/
theorem descent_negOne_negTwo (e : ℤ) (he : ¬ Even e) (hpos : 0 < e) :
    2 ≤ stepE (-1) e false := by
  obtain ⟨k, hk⟩ : Odd e := Int.not_even_iff_odd.mp he
  rw [hk] at hpos ⊢
  have hodd' : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
  simp [stepE, hodd'] <;> omega

/-- Ascent region: finite closure sets at grades `0`–`3`, or
nonpositive error at nonnegative grade.  `26` is not in the grade-3
part. -/
def AscentRegion (g e : ℤ) : Prop :=
  (g = 0 ∧ e ∈ S0) ∨ (g = 1 ∧ e ∈ S1) ∨ (g = 2 ∧ e ∈ S2) ∨
  (g = 3 ∧ e ∈ S3) ∨ (0 ≤ g ∧ e ≤ 0)

/-- A path segment with no down-departures and no departure at
grade `≥ 3` (the exactly-10 ascent budget: five up-departures take
grade `-2` to `3`, leaving none). -/
def AscentOK : List Bool → ℤ × ℤ → Prop
  | [], _ => True
  | b :: bs, s =>
      (Even s.2 ∨ b = true) ∧ (¬ Even s.2 → s.1 ≤ 2) ∧
        AscentOK bs (step s b)

theorem ascentRegion_step (s : ℤ × ℤ) (b : Bool)
    (hreg : AscentRegion s.1 s.2)
    (hb : Even s.2 ∨ b = true) (hgrade : ¬ Even s.2 → s.1 ≤ 2) :
    AscentRegion (step s b).1 (step s b).2 := by
  obtain ⟨g, e⟩ := s
  simp only [step, stepG]
  by_cases hev : Even e
  · rw [if_pos hev]
    rcases hreg with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ |
      ⟨hg, he⟩
    · exact Or.inl ⟨rfl, (S0_step e he b).1 hev⟩
    · exact Or.inr (Or.inl ⟨rfl, (S1_step e he b).1 hev⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, (S2_step e he b).1 hev⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, S3_agreement e he b hev⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hg, nonpos_preserved g e hg he b hb⟩)))
  · have hb' : b = true := hb.resolve_left hev
    subst hb'
    rw [if_neg hev, if_pos rfl]
    rcases hreg with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ |
      ⟨hg, he⟩
    · exact Or.inr (Or.inl ⟨by norm_num, (S0_step e he true).2 hev rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by norm_num, (S1_step e he true).2 hev rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by norm_num, (S2_step e he true).2 hev rfl⟩)))
    · exact absurd (hgrade hev) (by norm_num)
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by omega, nonpos_preserved g e hg he true hb⟩)))

theorem ascentRegion_run (bs : List Bool) (s : ℤ × ℤ)
    (hreg : AscentRegion s.1 s.2) (hok : AscentOK bs s) :
    AscentRegion (run bs s).1 (run bs s).2 := by
  induction bs generalizing s with
  | nil => exact hreg
  | cons b bs ih =>
    obtain ⟨hb, hgrade, hrest⟩ := hok
    exact ih (step s b) (ascentRegion_step s b hreg hb hgrade) hrest

/-- The ascent region at grade 3 excludes `e = 26`: an exactly-10
ascent segment satisfying `AscentOK` cannot close the return. -/
theorem ascentRegion_grade_three_ne (bs : List Bool) (s : ℤ × ℤ)
    (hreg : AscentRegion s.1 s.2) (hok : AscentOK bs s)
    (hg : (run bs s).1 = 3) : (run bs s).2 ≠ 26 := by
  have h := ascentRegion_run bs s hreg hok
  rw [hg] at h
  rcases h with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, he⟩ | ⟨-, he⟩
  · norm_num at h0
  · norm_num at h1
  · norm_num at h2
  · exact fun h26 => not_mem_S3 (h26 ▸ he)
  · omega

theorem run_append (bs cs : List Bool) (s : ℤ × ℤ) :
    run (bs ++ cs) s = run cs (run bs s) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => exact ih (step s b)

theorem departures_append (bs cs : List Bool) (s : ℤ × ℤ) :
    departures (bs ++ cs) s =
      departures bs s + departures cs (run bs s) := by
  induction bs generalizing s with
  | nil => simp [departures, run]
  | cons b bs ih =>
    simp only [List.cons_append, departures, run, ih]
    omega

theorem ups_append (bs cs : List Bool) (s : ℤ × ℤ) :
    ups (bs ++ cs) s = ups bs s + ups cs (run bs s) := by
  induction bs generalizing s with
  | nil => simp [ups, run]
  | cons b bs ih =>
    simp only [List.cons_append, ups, run, ih]
    omega

theorem downs_append (bs cs : List Bool) (s : ℤ × ℤ) :
    downs (bs ++ cs) s = downs bs s + downs cs (run bs s) := by
  induction bs generalizing s with
  | nil => simp [downs, run]
  | cons b bs ih =>
    simp only [List.cons_append, downs, run, ih]
    omega


end DeparturesTwelve
