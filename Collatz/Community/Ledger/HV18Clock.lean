import Collatz.Community.Ledger.RestrictedMinimaPaths

/-! The actual HV18 shell, a one-run exclusion, and its exact characterization by a capped positive-path clock. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.RestrictedMinimaRunBounds

open RestrictedMinima RestrictedMinima.Letter

theorem path_append_split {V W : List Letter} {w u : ℕ}
    (h : Path (V ++ W) w u) :
    ∃ x, Path V w x ∧ Path W x u := by
  induction V generalizing w with
  | nil => exact ⟨w, .nil w, h⟩
  | cons l V ih =>
    cases h with
    | cons hs ht =>
      obtain ⟨x, hV, hW⟩ := ih ht
      exact ⟨x, .cons hs hV, hW⟩

theorem path_A_run_eq {a w u : ℕ} (h : Path (List.replicate a A) w u) :
    2 ^ a * u = 3 ^ a * w := by
  induction a generalizing w with
  | zero => cases h; simp
  | succ a ih =>
    cases h with
    | cons hs ht =>
      rename_i v
      have hh := ih ht
      simp only [StepOK] at hs
      calc
        2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by ring
        _ = 2 * (3 ^ a * v) := by rw [hh]
        _ = 3 ^ a * (2 * v) := by ring
        _ = 3 ^ a * (3 * w) := by rw [hs]
        _ = 3 ^ (a + 1) * w := by ring

theorem path_B_run_eq {b w u : ℕ} (h : Path (List.replicate b B) w u) :
    8 ^ b * (u + 1) = 9 ^ b * (w + 1) := by
  induction b generalizing w with
  | zero => cases h; simp
  | succ b ih =>
    cases h with
    | cons hs ht =>
      rename_i v
      have hh := ih ht
      simp only [StepOK] at hs
      have he : 8 * (v + 1) = 9 * (w + 1) := by omega
      calc
        8 ^ (b + 1) * (u + 1) = 8 * (8 ^ b * (u + 1)) := by ring
        _ = 8 * (9 ^ b * (v + 1)) := by rw [hh]
        _ = 9 ^ b * (8 * (v + 1)) := by ring
        _ = 9 ^ b * (9 * (w + 1)) := by rw [he]
        _ = 9 ^ (b + 1) * (w + 1) := by ring

theorem path_A_run_ternary_le {a w u : ℕ}
    (h : Path (List.replicate a A) w u) (hw : 0 < w) :
    3 ^ a ≤ u := by
  have hf := path_A_run_eq h
  have hd : 3 ^ a ∣ u :=
    (Nat.Coprime.pow a a (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left ⟨w, hf⟩
  exact Nat.le_of_dvd (hw.trans_le (path_le h)) hd

theorem path_B_run_ternary_le {b w u : ℕ}
    (h : Path (List.replicate b B) w u) :
    9 ^ b ≤ u + 1 := by
  have hf := path_B_run_eq h
  have hd : 9 ^ b ∣ u + 1 :=
    (Nat.Coprime.pow b b (by decide : Nat.Coprime 9 8)).dvd_of_dvd_mul_left
      ⟨w + 1, hf⟩
  exact Nat.le_of_dvd (by omega) hd

theorem one_B_run_ternary_cube_le {a b c w u : ℕ}
    (h : Path (List.replicate a A ++ List.replicate b B ++
      List.replicate c A) w u) (hw : 0 < w) :
    3 ^ (3 * (a + 2 * b + c)) ≤ 8 * u ^ 7 := by
  obtain ⟨y, hab, hc⟩ := path_append_split h
  obtain ⟨x, ha, hb⟩ := path_append_split hab
  have hx := path_A_run_ternary_le ha hw
  have hypos : 0 < y := hw.trans_le ((path_le ha).trans (path_le hb))
  have hCy := path_A_run_ternary_le hc hypos
  have hfC := path_A_run_eq hc
  have hfB := path_B_run_eq hb
  have hB := path_B_run_ternary_le hb
  have h2c : 1 ≤ (2 : ℕ) ^ c := Nat.one_le_pow c 2 (by decide)
  have h9 : (9 : ℕ) ^ b = 3 ^ (2 * b) := by
    rw [pow_mul]; norm_num
  have h8 : (8 : ℕ) ^ b = 2 ^ (3 * b) := by
    rw [pow_mul]; norm_num
  have hbc : 9 ^ b * 3 ^ c ≤ 2 ^ (c + 1) * u := by
    calc
      9 ^ b * 3 ^ c ≤ (y + 1) * 3 ^ c := Nat.mul_le_mul_right _ hB
      _ = 2 ^ c * u + 3 ^ c := by nlinarith [hfC]
      _ ≤ 2 ^ c * u + 2 ^ c * u := by nlinarith [hCy]
      _ = 2 ^ (c + 1) * u := by ring
  have h89 : (8 : ℕ) ^ b ≤ 9 ^ b := Nat.pow_le_pow_left (by decide) b
  have hxB : x * 9 ^ b ≤ 8 ^ b * y := by nlinarith [hfB]
  have ht : 3 ^ (a + 2 * b + c) ≤ u * 2 ^ (3 * b + c) := by
    calc
      3 ^ (a + 2 * b + c) = 3 ^ a * 9 ^ b * 3 ^ c := by
        rw [h9]; simp only [pow_add]
      _ ≤ x * 9 ^ b * 3 ^ c := by gcongr
      _ ≤ (8 ^ b * y) * 3 ^ c := Nat.mul_le_mul_right _ hxB
      _ = u * 2 ^ (3 * b + c) := by
        calc
          _ = 8 ^ b * (3 ^ c * y) := by ring
          _ = 8 ^ b * (2 ^ c * u) := by rw [hfC]
          _ = _ := by rw [h8]; ring
  have hnum : (2 : ℕ) ^ (9 * b + 6 * c) ≤ 3 ^ (6 * b + 4 * c) := by
    calc
      2 ^ (9 * b + 6 * c) = (512 : ℕ) ^ b * 64 ^ c := by
        simp only [pow_add, pow_mul]; norm_num
      _ ≤ (729 : ℕ) ^ b * 81 ^ c :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) b)
          (Nat.pow_le_pow_left (by decide) c)
      _ = 3 ^ (6 * b + 4 * c) := by
        simp only [pow_add, pow_mul]; norm_num
  have hp : 2 ^ (9 * b + 3 * c) ≤ 8 * u ^ 4 := by
    have hh : 2 ^ (3 * c) * 2 ^ (9 * b + 3 * c) ≤
        2 ^ (3 * c) * (8 * u ^ 4) := by
      calc
        2 ^ (3 * c) * 2 ^ (9 * b + 3 * c) =
            (2 : ℕ) ^ (9 * b + 6 * c) := by
          rw [← pow_add]; congr 1; ring
        _ ≤ 3 ^ (6 * b + 4 * c) := hnum
        _ = (9 ^ b * 3 ^ c) ^ 3 * 3 ^ c := by
          rw [h9]; simp only [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ (2 ^ (c + 1) * u) ^ 3 * u :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hbc 3) hCy
        _ = 2 ^ (3 * c) * (8 * u ^ 4) := by
          simp only [mul_pow, ← pow_mul]
          rw [show (c + 1) * 3 = 3 * c + 3 by ring, pow_add]
          norm_num
          ring
    exact Nat.le_of_mul_le_mul_left hh (by positivity)
  calc
    3 ^ (3 * (a + 2 * b + c)) = (3 ^ (a + 2 * b + c)) ^ 3 := by
      rw [← pow_mul]; congr 1; ring
    _ ≤ (u * 2 ^ (3 * b + c)) ^ 3 := Nat.pow_le_pow_left ht 3
    _ = u ^ 3 * 2 ^ (9 * b + 3 * c) := by
      simp only [mul_pow, ← pow_mul]
      congr 2; ring
    _ ≤ u ^ 3 * (8 * u ^ 4) := Nat.mul_le_mul_left _ hp
    _ = 8 * u ^ 7 := by ring

theorem no_deep_one_B_run {a b c w u K : ℕ}
    (h : Path (List.replicate a A ++ List.replicate b B ++
      List.replicate c A) w u) (hw : 0 < w)
    (hu : u < 2 ^ (K + 1)) (hK : 20 ≤ K)
    (hdeep : 2 ^ (5 * K) ≤ 3 ^ (2 * (a + 2 * b + c))) : False := by
  have hb := one_B_run_ternary_cube_le h hw
  have hl : (2 : ℕ) ^ (15 * K) ≤ 3 ^ (6 * (a + 2 * b + c)) := by
    simpa only [← pow_mul, show 5 * K * 3 = 15 * K by ring,
      show 2 * (a + 2 * b + c) * 3 = 6 * (a + 2 * b + c) by ring] using
      Nat.pow_le_pow_left hdeep 3
  have hh : (3 : ℕ) ^ (6 * (a + 2 * b + c)) ≤ 64 * u ^ 14 := by
    have hh := Nat.pow_le_pow_left hb 2
    simpa only [mul_pow, ← pow_mul, show 3 * (a + 2 * b + c) * 2 =
      6 * (a + 2 * b + c) by ring, show 7 * 2 = 14 by decide,
      show (8 : ℕ) ^ 2 = 64 by decide] using hh
  have hu' : u ^ 14 < (2 ^ (K + 1)) ^ 14 :=
    Nat.pow_lt_pow_left hu (by decide)
  have hlast : 64 * u ^ 14 < 2 ^ (14 * K + 20) := by
    calc
      64 * u ^ 14 < 64 * (2 ^ (K + 1)) ^ 14 :=
        Nat.mul_lt_mul_of_pos_left hu' (by decide)
      _ = 2 ^ (14 * K + 20) := by
        rw [← pow_mul]
        calc
          64 * 2 ^ ((K + 1) * 14) = 2 ^ 6 * 2 ^ ((K + 1) * 14) := by norm_num
          _ = _ := by rw [← pow_add]; congr 1; ring
  have he : 15 * K < 14 * K + 20 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((hl.trans hh).trans_lt hlast)
  omega

theorem ternaryCost_append (V W : List Letter) :
    ternaryCost (V ++ W) = ternaryCost V + ternaryCost W := by
  induction V with
  | nil =>
    change ternaryCost W = 0 + ternaryCost W
    omega
  | cons l V ih =>
    change tcost l + ternaryCost (V ++ W) = (tcost l + ternaryCost V) + ternaryCost W
    rw [ih]
    omega

theorem ternaryCost_replicate (l : Letter) (n : ℕ) :
    ternaryCost (List.replicate n l) = n * tcost l := by
  induction n with
  | zero => change 0 = 0 * tcost l; simp
  | succ n ih =>
    change tcost l + ternaryCost (List.replicate n l) = (n + 1) * tcost l
    rw [ih]
    ring

/-- Exactly the finite words having at most one contiguous B-run. -/
def AtMostOneBRun (V : List Letter) : Prop :=
  ∃ a b c : ℕ, V = List.replicate a A ++ List.replicate b B ++ List.replicate c A

theorem no_deep_atMostOneBRun {V : List Letter} {w u K : ℕ}
    (h : Path V w u) (hw : 0 < w) (hu : u < 2 ^ (K + 1))
    (hK : 20 ≤ K) (hdeep : 2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost V)) :
    ¬AtMostOneBRun V := by
  rintro ⟨a, b, c, rfl⟩
  apply no_deep_one_B_run h hw hu hK
  simpa only [ternaryCost_append, ternaryCost_replicate, tcost,
    Nat.mul_one, Nat.mul_comm b 2] using hdeep

/-- The actual joint shell: a legal forward precision of at least 2^K,
and a positive legal backward precision of at least 2^(5K/2).
The squared inequality is exact and avoids rounding a logarithm. -/
def JointShell (K u : ℕ) : Prop :=
  2 ^ K ≤ u ∧ u < 2 ^ (K + 1) ∧
  (∃ F v, Path F u v ∧ K ≤ binaryCost F) ∧
  ∃ V w, 0 < w ∧ Path V w u ∧ 2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost V)

/-- Every full joint-shell point in these shells needs a backward witness
with at least two separated B-runs; the forward history is unrestricted. -/
theorem jointShell_backward_witness_not_one_B_run {K u : ℕ}
    (hJ : JointShell K u) (hK : 20 ≤ K) :
    ∃ V w, 0 < w ∧ Path V w u ∧
      2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost V) ∧ ¬AtMostOneBRun V := by
  obtain ⟨_hlo, hhi, _hf, V, w, hw, hV, hdeep⟩ := hJ
  exact ⟨V, w, hw, hV, hdeep, no_deep_atMostOneBRun hV hw hhi hK hdeep⟩

#print axioms one_B_run_ternary_cube_le
#print axioms no_deep_one_B_run
#print axioms no_deep_atMostOneBRun
#print axioms jointShell_backward_witness_not_one_B_run

end CollatzConjecture.RestrictedMinimaRunBounds

set_option maxHeartbeats 0

namespace CollatzConjecture.RestrictedMinimaPotential

open RestrictedMinima RestrictedMinimaRunBounds

/-- The full actual forward qualification, at the original shell scale. -/
def ForwardQualified (K u : ℕ) : Prop :=
  2 ^ K ≤ u ∧ u < 2 ^ (K + 1) ∧
    ∃ F v, Path F u v ∧ K ≤ binaryCost F

/-- The potential is unrestricted apart from positivity and its exact increments
on legal edges with positive source. The zero self-edge is deliberately excluded. -/
def ClockPotential (P : ℕ → ℝ) : Prop :=
  (∀ u, 0 ≤ P u) ∧ ∀ (l : Letter) (x y : ℕ), 0 < x → StepOK l x y →
    P x + (tcost l : ℝ) * Real.log 3 ≤ P y

def EventuallyCapped (P : ℕ → ℝ) : Prop :=
  ∃ K0 : ℕ, ∀ K ≥ K0, ∀ u, ForwardQualified K u →
    P u < (5 / 2 : ℝ) * K * Real.log 2

def EventuallyEmpty : Prop :=
  ∃ K0 : ℕ, ∀ K ≥ K0, ∀ u, ¬JointShell K u

theorem clockPotential_path {P : ℕ → ℝ} (hP : ClockPotential P)
    {V : List Letter} {w u : ℕ} (h : Path V w u) (hw : 0 < w) :
    P w + (ternaryCost V : ℝ) * Real.log 3 ≤ P u := by
  revert hw
  induction h with
  | nil w =>
    intro hw
    change P w + (0 : ℝ) * Real.log 3 ≤ P w
    simp
  | @cons l V w x u hs ht ih =>
    intro hw
    have hx : 0 < x := hw.trans_le (path_le (.cons hs (.nil x)))
    have he := hP.2 l w x hw hs
    have hp := ih hx
    change P w + ((tcost l + ternaryCost V : ℕ) : ℝ) * Real.log 3 ≤ P u
    push_cast
    linarith

/-- Exact conversion of the card's integer precision threshold. -/
theorem deep_iff_log (K t : ℕ) :
    2 ^ (5 * K) ≤ 3 ^ (2 * t) ↔
      (5 / 2 : ℝ) * K * Real.log 2 ≤ (t : ℝ) * Real.log 3 := by
  have hp2 : (0 : ℝ) < 2 ^ (5 * K) := by positivity
  have hp3 : (0 : ℝ) < 3 ^ (2 * t) := by positivity
  constructor
  · intro h
    have hc : (2 : ℝ) ^ (5 * K) ≤ 3 ^ (2 * t) := by exact_mod_cast h
    have hl := (Real.log_le_log_iff hp2 hp3).mpr hc
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith
  · intro h
    have hl : Real.log ((2 : ℝ) ^ (5 * K)) ≤ Real.log ((3 : ℝ) ^ (2 * t)) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    have hc := (Real.log_le_log_iff hp2 hp3).mp hl
    exact_mod_cast hc

theorem eventuallyCapped_implies_eventuallyEmpty {P : ℕ → ℝ}
    (hP : ClockPotential P) (hcap : EventuallyCapped P) : EventuallyEmpty := by
  obtain ⟨K0, hcap⟩ := hcap
  refine ⟨K0, ?_⟩
  intro K hK u hJ
  obtain ⟨hlo, hhi, hf, V, w, hw, hV, hdeep⟩ := hJ
  have hupper := hcap K hK u ⟨hlo, hhi, hf⟩
  have hlower := (deep_iff_log K (ternaryCost V)).mp hdeep
  have hpath := clockPotential_path hP hV hw
  have hwP := hP.1 w
  linarith

/-- Each positive step increases the integer state by at least one.
Since a letter has ternary cost at most two, this gives a finite exact budget. -/
theorem path_ternaryCost_add_source_le {V : List Letter} {w u : ℕ}
    (h : Path V w u) (hw : 0 < w) :
    ternaryCost V + 2 * w ≤ 2 * u := by
  revert hw
  induction h with
  | nil w =>
    intro hw
    change 0 + 2 * w ≤ 2 * w
    omega
  | @cons l V w x u hs ht ih =>
    intro hw
    have hx : 0 < x := hw.trans_le (path_le (.cons hs (.nil x)))
    have hh := ih hx
    have he : tcost l + 2 * w ≤ 2 * x := by
      cases l <;> simp only [StepOK, tcost] at hs ⊢ <;> omega
    change tcost l + ternaryCost V + 2 * w ≤ 2 * u
    omega

def RealizedCost (u t : ℕ) : Prop :=
  ∃ V w, 0 < w ∧ Path V w u ∧ ternaryCost V = t

noncomputable def backwardCosts (u : ℕ) : Finset ℕ := by
  classical
  exact insert 0 ((Finset.range (2 * u + 1)).filter (RealizedCost u))

theorem backwardCosts_nonempty (u : ℕ) : (backwardCosts u).Nonempty := by
  classical
  exact ⟨0, by simp only [backwardCosts, Finset.mem_insert, true_or]⟩

noncomputable def backwardCost (u : ℕ) : ℕ :=
  (backwardCosts u).max' (backwardCosts_nonempty u)

theorem realizedCost_le_backwardCost {V : List Letter} {w u : ℕ}
    (h : Path V w u) (hw : 0 < w) :
    ternaryCost V ≤ backwardCost u := by
  classical
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_, V, w, hw, h, rfl⟩
  have hh := path_ternaryCost_add_source_le h hw
  omega

theorem backwardCost_realized {u : ℕ} (hu : 0 < u) :
    RealizedCost u (backwardCost u) := by
  classical
  have hm : backwardCost u ∈ backwardCosts u :=
    Finset.max'_mem _ _
  change backwardCost u ∈ insert 0
    ((Finset.range (2 * u + 1)).filter (RealizedCost u)) at hm
  rcases Finset.mem_insert.mp hm with hz | hm
  · refine ⟨[], u, hu, .nil u, ?_⟩
    change 0 = backwardCost u
    exact hz.symm
  · exact (Finset.mem_filter.mp hm).2

theorem path_append {V W : List Letter} {w x u : ℕ}
    (hV : Path V w x) (hW : Path W x u) : Path (V ++ W) w u := by
  induction hV with
  | nil w => exact hW
  | cons hs ht ih => exact .cons hs (ih hW)

theorem backwardCost_step {l : Letter} {x y : ℕ}
    (hx : 0 < x) (hs : StepOK l x y) :
    backwardCost x + tcost l ≤ backwardCost y := by
  obtain ⟨V, w, hw, hV, hcost⟩ := backwardCost_realized hx
  have hpath : Path (V ++ [l]) w y := path_append hV (.cons hs (.nil y))
  have hh := realizedCost_le_backwardCost hpath hw
  simpa only [ternaryCost_append, ternaryCost, Nat.add_zero, hcost] using hh

noncomputable def canonicalPotential (u : ℕ) : ℝ :=
  (backwardCost u : ℝ) * Real.log 3

theorem canonicalPotential_is_clockPotential : ClockPotential canonicalPotential := by
  constructor
  · intro u
    unfold canonicalPotential
    positivity
  · intro l x y hx hs
    have hh : ((backwardCost x + tcost l : ℕ) : ℝ) ≤ backwardCost y := by
      exact_mod_cast backwardCost_step hx hs
    have hlog : 0 ≤ Real.log 3 := by positivity
    have hc := mul_le_mul_of_nonneg_right hh hlog
    simpa only [canonicalPotential, Nat.cast_add, add_mul] using hc

/-- The realized-clock construction is pointwise minimal among all the
unrestricted nonnegative clock potentials, on positive states. -/
theorem canonicalPotential_le {P : ℕ → ℝ} (hP : ClockPotential P)
    {u : ℕ} (hu : 0 < u) : canonicalPotential u ≤ P u := by
  obtain ⟨V, w, hw, hV, hcost⟩ := backwardCost_realized hu
  have hp := clockPotential_path hP hV hw
  rw [hcost] at hp
  have hwP := hP.1 w
  unfold canonicalPotential
  linarith

/-- An exact pointwise characterization of the full joint shell, before
taking any eventual quantifier. -/
theorem jointShell_iff_canonicalPotential (K u : ℕ) :
    JointShell K u ↔ ForwardQualified K u ∧
      (5 / 2 : ℝ) * K * Real.log 2 ≤ canonicalPotential u := by
  constructor
  · rintro ⟨hlo, hhi, hf, V, w, hw, hV, hdeep⟩
    refine ⟨⟨hlo, hhi, hf⟩, ?_⟩
    have hlow := (deep_iff_log K (ternaryCost V)).mp hdeep
    have hcost : (ternaryCost V : ℝ) ≤ backwardCost u := by
      exact_mod_cast realizedCost_le_backwardCost hV hw
    exact hlow.trans (mul_le_mul_of_nonneg_right hcost (by positivity))
  · rintro ⟨⟨hlo, hhi, hf⟩, hlog⟩
    have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ K) hlo
    obtain ⟨V, w, hw, hV, hcost⟩ := backwardCost_realized hu
    refine ⟨hlo, hhi, hf, V, w, hw, hV, ?_⟩
    apply (deep_iff_log K (ternaryCost V)).mpr
    simpa only [canonicalPotential, hcost] using hlog

theorem eventuallyEmpty_implies_canonicalPotential_capped
    (hempty : EventuallyEmpty) : EventuallyCapped canonicalPotential := by
  obtain ⟨K0, hempty⟩ := hempty
  refine ⟨K0, ?_⟩
  intro K hK u hu
  obtain ⟨hlo, hhi, hf⟩ := hu
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ K) hlo
  obtain ⟨V, w, hw, hV, hcost⟩ := backwardCost_realized hu0
  by_contra hnot
  have hlog : (5 / 2 : ℝ) * K * Real.log 2 ≤
      (backwardCost u : ℝ) * Real.log 3 := le_of_not_gt hnot
  have hdeep : 2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost V) := by
    apply (deep_iff_log K (ternaryCost V)).mpr
    simpa only [hcost] using hlog
  exact hempty K hK u ⟨hlo, hhi, hf, V, w, hw, hV, hdeep⟩

theorem exists_clockPotential_iff_eventually_empty :
    (∃ P : ℕ → ℝ, ClockPotential P ∧ EventuallyCapped P) ↔ EventuallyEmpty := by
  constructor
  · rintro ⟨P, hP, hcap⟩
    exact eventuallyCapped_implies_eventuallyEmpty hP hcap
  · intro h
    exact ⟨canonicalPotential, canonicalPotential_is_clockPotential,
      eventuallyEmpty_implies_canonicalPotential_capped h⟩

#print axioms clockPotential_path
#print axioms canonicalPotential_is_clockPotential
#print axioms canonicalPotential_le
#print axioms jointShell_iff_canonicalPotential
#print axioms exists_clockPotential_iff_eventually_empty

end CollatzConjecture.RestrictedMinimaPotential
