import Collatz.Community.Ledger.TerminalPathOrdinaryTime

/-!
# Odd predecessors of a fixed target in logarithmic ordinary time

The target a is positive and prime to three. For every sufficiently large Y
a positive fraction of the interval consists of odd x in [Y/32,Y) reaching a
in at most (523/50) log(x/a) ordinary steps. Constants may depend on a.

The count retains the actual good terminal incidence at each source. The
existing depth bound and TerminalPathOrdinaryTime apply to this same incidence.
The terminal root is a single fixed seed. A small coefficient margin pays for
the seed's fixed path and the change from log x to log(x/a).

Adapted from GeneralTargetPredecessorCount, GeneralTargetPositiveDensity and
Geom2ShiftedWideSymmetricOrdinaryTen46Clock, Copyright 2026 Lech Mazur,
Apache-2.0. Modifications retain selection data and a strict time margin,
and count odd starts with a prescribed endpoint. See the project notices.
See also Jack Richardson on odd sources (n-1e60521f51, n-8a47621f6a)
and uimspeedrun on the path clock (n-24b8f459a2, n-c5dbe5ffbe).
-/

namespace CollatzConjecture.OddClockPredecessors

open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

/-- A source together with the hypotheses of the existing numerical depth bound. -/
def Selected (r x : ℕ) : Prop :=
  ∃ (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (shift : (U.forwardIterate cap n).state.Label → ℕ)
    (z : U.FullTerminalAt cap n shift 1),
    U.floor = 2^80 ∧ U.state.root (fullTerminalAncestor z) = r ∧
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z = x ∧
    U.forwardCore cap ndRootCoreWidth n
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) ∧
    ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)

/-- The useful input for a second restriction, such as a bound on the path maximum. -/
def Supply (a : ℕ) : Prop :=
  ∃ r : ℕ, reachesTarget a r ∧ ∃ c : ℝ, 0 < c ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
    ∃ s : Finset ℕ, (∀ x ∈ s, Y ≤ 32*x ∧ x < Y ∧ Odd x ∧ Selected r x) ∧
      c * Y ≤ (s.card : ℝ)

private theorem selected_from_mass
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (r : ℕ)
    (hroot : ∀ i, U.state.root i = r) (hb : U.floor = 2^80)
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (cap : ℕ → ℕ) {e L : ℕ} (he : U.rootSpan e)
    (hcap : ∀ n, cap n ≤ L * (n + 1))
    {eta : ℝ} (hP : 0 < U.parentSourcePotential)
    (N H : ℕ) (hN : 1000000000 * (e + L + 3) ≤ N)
    (hH : ∀ i : (U.iterate cap N).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.iterate cap N).floor
        ((U.iterate cap N).state.root i) ≤ H)
    (hmass : ∀ n, N ≤ n →
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
        (hi : ∀ i : V.state.Label,
          ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
        eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n (V.fullTerminalShift X hX hi) 1) :
    ∀ Y : ℕ, 32 * (H + 1) ≤ Y →
      ∃ s : Finset ℕ, (∀ x ∈ s, Y ≤ 32*x ∧ x < Y ∧ Odd x ∧ Selected r x) ∧
        eta / (32 * U.parentSourcePotential) * Y ≤ (s.card : ℝ) := by
  classical
  intro Y hY
  have hYlarge : 32 * ((H : ℝ) + 1) ≤ Y := by exact_mod_cast hY
  let X := (Y : ℝ) / 32
  have hX : 0 < X := by dsimp [X]; have := Nat.cast_nonneg (α := ℝ) H; linarith
  have hHX : (H : ℝ) < X := by dsimp [X]; linarith
  obtain ⟨n, hn, hi⟩ := U.exists_unstopped_generation_all_intervals_contain he cap hcap
    N hN X (fun i => (hH i).trans_lt hHX)
  have hif : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) := by
    rw [U.forwardIterate_eq_iterate cap n]
    exact hi
  let V := U.forwardIterate cap n
  let shift := V.fullTerminalShift X hX hif
  let _ := V.state.labelFintype
  let sources := U.fullGoodCoreTerminalSources cap ndRootCoreWidth n shift 1
  have hlow : eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n shift 1 :=
    hmass n hn X hX hif
  have hwindow : ∀ z : U.FullTerminalAt cap n shift 1,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X :=
    fun z => V.fullTerminal_source_window X hX hif z
  have hrange : sources ⊆ Finset.range Y := by
    intro source hs
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
    have h := (hwindow z).2
    have hlt : (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < Y := by
      dsimp [X] at h
      linarith
    exact Finset.mem_range.mpr (by exact_mod_cast hlt)
  refine ⟨sources, ?_, ?_⟩
  · intro x hx
    have hlt : x < Y := Finset.mem_range.mp (hrange hx)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hlowx := (hwindow z).1
    dsimp [X] at hlowx
    rw [div_le_iff₀ (by norm_num), mul_comm] at hlowx
    exact ⟨by exact_mod_cast hlowx, hlt, (U.fullTerminalPath cap n shift 1 z).sourceOdd,
      U, cap, n, shift, z, hb, hroot _, rfl, (Finset.mem_filter.mp hz).2⟩
  have hcharge := U.fullGoodCoreTerminal_mass_mul_lower_le_frozenPotential_mul_card_of_nonreturningSeed
    cap ndRootCoreWidth n shift 1 hseed X hX (fun z => (hwindow z).1)
  have htotal : X * eta ≤ U.parentSourcePotential * (sources.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hlow hX.le).trans hcharge
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * U.parentSourcePotential)).2
  dsimp [X] at htotal
  nlinarith only [htotal]

theorem selected_supply {a : ℕ} (ha : 0 < a) (hthree : ¬3 ∣ a) :
    Supply a := by
  let b : ℕ := 2 ^ 80
  let C : ℕ := explicitSyracuseMixingCoefficient
  let N := explicitLogarithmicSeedGeneration b C
  let Nmark := explicitLogarithmicGoodMarkedStart b C N
  have hmix : Erdos1135.Tao.syracFineScaleMixingAt 6 (C : ℝ) := explicitSyracuseMixing_six
  obtain ⟨r, hr, hl, ht, hnonreturn, _hunit, hgood⟩ :=
    exists_generalTarget_uniform_twoThirds_seed ha hthree (b := b) le_rfl C hmix
      (N := N) le_rfl
  have hb200 : 200 ≤ b := by dsimp [b]; norm_num
  let U := ndRootCoreSingletonState b r hb200 hr hl
  let cap := fun j : ℕ => 16 + j / 100
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hcap : ∀ j, cap j ≤ 17 * (j + 1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have hroot : ∀ i, U.state.root i = r := fun _ => rfl
  have hb : U.floor = 2^80 := rfl
  have hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i :=
    fun _ => hnonreturn
  have hP : U.parentSourcePotential = (r : ℝ) := by
    change ndGeom2PredictableRootSideParentSourcePotential (Finset.univ : Finset Unit)
      (fun _ => (1 : ℝ)) (fun _ => r) = _
    simp [ndGeom2PredictableRootSideParentSourcePotential]
  have hPpos : 0 < U.parentSourcePotential := by rw [hP]; exact_mod_cast hr.pos
  let m : ℕ := 132 * r * C + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmdef : (m : ℝ) = 132 * (r : ℝ) * (C : ℝ) + 1 := by
    dsimp [m]
    push_cast
    ring
  have hsquare : 88 * U.parentSourcePotential * (C : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) ^ 2 := by
    rw [hP]
    nlinarith [sq_nonneg ((m : ℝ) - 1)]
  have hquadratic : ndExplicitQuadraticMixingAt (C : ℝ) m :=
    explicitMixing_quadratic (Nat.cast_nonneg C) hmix hm
  let J := Nmark + 2 * m + 20 * 10 ^ 9
  let H := ndExplicitRootIntervalHeight b 17 r J
  let eta : ℝ := 9 * (2 / 3 : ℝ) / (16 * ((3 ^ m : ℕ) : ℝ))
  have heta : 0 < eta := by dsimp [eta]; positivity
  refine ⟨r, ht, eta / (32 * U.parentSourcePotential), by positivity,
    32*(H+1), ?_⟩
  apply selected_from_mass U r hroot hb hseed cap he hcap hPpos J H
    (by dsimp [J]; omega)
    (fun i => U.iterate_physicalIntervalMax_le_explicit cap 17 r hcap (fun _ => le_rfl) J i)
  intro n hn V X hX hi
  have hroom := U.explicitConductor_quarter_room cap m n (by dsimp [J] at hn; omega)
  exact U.fullGoodCoreTerminalMass_ge_of_square_budget_and_height_of_nonreturningSeed
    cap ndRootCoreWidth n (cap n) m ((U.forwardIterate cap n).floor / 4)
    hm hroom.1 hroom.2 hseed (Nat.cast_nonneg C) hquadratic (by norm_num)
    hsquare (3 ^ m) (by positivity) (unitReferenceDensity_finite_upper m)
    X hX hi (hgood n (by dsimp [J] at hn; omega) X hX hi)

private theorem clock_coefficient :
    (34881 / 10000 : ℝ) * (Real.log 2 + Real.log (12289 / 4096 : ℝ)) + 1 ≤
      (104599 / 10000 : ℝ) * Real.log 2 := by
  have hsmall := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12289 / 12288)
  have hinc : Real.log (12289 / 4096 : ℝ) ≤ Real.log 3 + 1 / 12288 := by
    rw [show (12289 / 4096 : ℝ) = 3 * (12289 / 12288) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith only [hsmall]
  linarith only [Real.log_three_lt_d9, hinc, Real.log_two_gt_d9]

/-- The good terminal source reaches the fixed seed, with a small time margin. -/
theorem Selected.to_seed {r x : ℕ} (hs : Selected r x) :
    ∃ t : ℕ, collatzStep^[t] x = r ∧
      (t : ℝ) ≤ (104599 / 10000 : ℝ) * Real.log (x : ℝ) := by
  obtain ⟨U, cap, n, shift, z, hb, rfl, rfl, hc, hg⟩ := hs
  let p := U.fullTerminalPath cap n shift 1 z
  let y := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  have hb₁ : 512^5 ≤ U.floor := by rw [hb]; norm_num
  have hd := U.fullGoodCoreTerminalPath_depth_add_one_le_ten46_budget hb₁ cap n shift 1 z hc hg
  have hu := TerminalPathOrdinaryTime.path_weight_log_upper p 4096 (by norm_num)
    (fun j hj => U.fullTerminalPath_history_floor_4096 cap n shift 1 z j hj.le)
  rw [show (3 + 1 / ((4096 : ℕ) : ℝ)) = 12289 / 4096 by norm_num] at hu
  have hroot := Real.log_nonneg (show (1 : ℝ) ≤ U.state.root (fullTerminalAncestor z) by
    exact_mod_cast (U.state.root_odd (fullTerminalAncestor z)).pos)
  have hy : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast p.sourceOdd.pos)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hA := add_nonneg hl.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 12289 / 4096))
  have hcoeff := mul_le_mul_of_nonneg_right clock_coefficient hy
  have hd' := mul_le_mul_of_nonneg_right hd hA
  refine ⟨_, TerminalPathOrdinaryTime.path_collatz_iterate_eq p, ?_⟩
  apply (mul_le_mul_iff_left₀ hl).mp
  dsimp only [p, y] at *
  push_cast at hd' ⊢
  linarith only [hu, hd', hA, hroot, hcoeff]

/-- Absorb the fixed path r → a and the change of logarithm into the time margin. -/
theorem time_from_seed {r a : ℕ} (ha : 0 < a) (hr : reachesTarget a r) :
    ∃ L : ℕ, ∀ x ≥ L, Selected r x → ∃ t : ℕ, collatzStep^[t] x = a ∧
      (t : ℝ) ≤ (523 / 50 : ℝ) * Real.log ((x : ℝ) / a) := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨L, hL⟩ := exists_nat_gt
    (Real.exp (10000 * ((i : ℝ) + 523 / 50 * Real.log (a : ℝ))))
  refine ⟨L, ?_⟩
  intro x hx hs
  obtain ⟨t, ht, ht'⟩ := hs.to_seed
  have he := hL.trans_le (show (L : ℝ) ≤ x by exact_mod_cast hx)
  have hxp := (Real.exp_pos _).trans he
  have hbig := Real.log_lt_log (Real.exp_pos _) he
  rw [Real.log_exp] at hbig
  refine ⟨i+t, by rw [Function.iterate_add_apply, ht, hi], ?_⟩
  rw [Nat.cast_add, Real.log_div hxp.ne' (by exact_mod_cast ha.ne')]
  linarith only [ht', hbig]

/-- Odd, positive, distinct predecessors of every fixed positive target prime to three.
The witness time is ordinary Collatz time. The logarithm is natural. -/
theorem odd_clock_predecessors {a : ℕ} (ha : 0 < a) (hthree : ¬3 ∣ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      ∃ s : Finset ℕ, c * Y ≤ (s.card : ℝ) ∧ ∀ x ∈ s,
        Y ≤ 32*x ∧ x < Y ∧ Odd x ∧ ∃ t : ℕ, collatzStep^[t] x = a ∧
          (t : ℝ) ≤ (523 / 50 : ℝ) * Real.log ((x : ℝ) / a) := by
  obtain ⟨r, hr, c, hc, M, hs⟩ := selected_supply ha hthree
  obtain ⟨L, hL⟩ := time_from_seed ha hr
  refine ⟨c, hc, max M (32*L), ?_⟩
  intro Y hY
  obtain ⟨s, h, hcount⟩ := hs Y (by omega)
  refine ⟨s, hcount, ?_⟩
  intro x hx
  obtain ⟨hx₁, hx₂, ho, hp⟩ := h x hx
  exact ⟨hx₁, hx₂, ho, hL x (by omega) hp⟩

end CollatzConjecture.OddClockPredecessors
