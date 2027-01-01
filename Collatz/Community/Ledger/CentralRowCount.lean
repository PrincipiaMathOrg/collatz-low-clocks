import Collatz.Community.Ledger.HarmonicCentral
import Collatz.Community.Ledger.ShortcutSparsity

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Counting the central row at 4. A local limit with a trit constant

For n>0 take the finite set of odd x whose shortcut endpoint after
2n-2 steps is 4, with n odd departures in those steps.

* harmonic_central_count. Its cardinality times 2*3^n/(2n choose n)
  tends to rootValue(1)/4. Equivalently its cardinality times
  8*3^n/(2n choose n) differs from shiftedH n 1 by o(1).
* harmonic_central_height. Compare the normalized height (3/4)^n*x
  under the reciprocal measure on this row with firstWeight 1 on
  an ordinary sample. The comparison holds for all 1-Lipschitz
  tests vanishing at zero, without matching the two sample sizes.
* harmonic_central_transfer. More generally the same limit holds
  for a test supported on the basin of 1, bounded by 1, constant
  under doubling and changing by at most 1/x on an odd departure
  above 1. This is uniform in the whole class.
* maple_visit. A fixed odd vertex on a path to 1 can be imposed
  by removing the suffix after it. The shift in both clocks has
  a vanishing effect on the central normalization by maple_cut.
  Uniform sparse occupation bounds the combined cost of high sites.

Uses the project's first arrival clocks, limiting trit values and
sample laws. The unweighted count recovers a discounted constant.
The density of reaching 1 remains open.
-/

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

/-- Split the ideal duration in two. One block smooths a single
point and the other block smooths a displacement of that point. -/
lemma maple_step (w : 2*a^2+4 ≤ m) (k x : ℕ) :
    (a:ℝ)^2*|pineClock m (firAt k) x - pineClock m (firAt k) (x+1)| ≤ 1 := by
  let i := a^2+1
  let j := m-(i+1)
  have h : PineTest (fun y => (a:ℝ)*pineClock j (firAt k) y) :=
    fir_atom_test (by unfold j i;omega) (by unfold j i;omega) k
  have v := pine_smooth (show 0 < i by unfold i;omega) (show a^2 ≤ i by unfold i;omega) h x
  rw [fir_clock_mul,fir_clock_mul,pine_compose (fir_test_at k),
    show i+1+j=m by unfold j i;omega,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg a),
    ← mul_assoc,← sq] at v
  exact v

lemma maple_depth (w : 2*a^2+4 ≤ m) (k : ℕ) :
    (a:ℝ)^2*|pineClock m (firAt k) 0 - pineClock (m+1) (firAt k) 0| ≤ 2 := by
  have p := maple_step w k 0
  have v := maple_step (a:=a) (m:=m+1) (by omega) k 0
  have d := pine_clock_step m (fir_test_at k) 0
  rw [show pineClock m (firAt k) 0 - pineClock (m+1) (firAt k) 0 =
      (pineClock m (firAt k) 0 - pineClock m (firAt k) (0+1)) +
      (pineClock (m+1) (firAt k) 0 - pineClock (m+1) (firAt k) (0+1)) by linarith only [d]]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add p v).trans_eq (by norm_num)

lemma maple_levels (w : 2*a^2+4 ≤ m) (d k : ℕ) :
    (a:ℝ)^2*|pineClock m (firAt k) 0 - pineClock (m+d) (firAt k) 0| ≤ 2*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _
      (pineClock (m+d) (firAt k) 0) _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact (add_le_add ih (maple_depth (a:=a) (m:=m+d) (by omega) k)).trans_eq (by ring)

lemma maple_shifts (w : 2*a^2+4 ≤ m) (b k : ℕ) :
    (a:ℝ)^2*|pineClock m (firAt k) b - pineClock m (firAt k) 0| ≤ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _
      (pineClock m (firAt k) b) _) (sq_nonneg _)).trans ?_
    rw [mul_add,abs_sub_comm _ (pineClock m (firAt k) b),Nat.cast_succ,add_comm]
    exact add_le_add ih (maple_step w k b)

theorem maple_move (u : 0 < n) (w : 2*a^2+4 ≤ m) (v : m+d=n) (y : b ≤ 2*n) :
    (a:ℝ)^2*|pineClock m (firAt (2*n-b)) 0 - firCenter n| ≤ b+2*d := by
  have q : pineClock m (firAt (2*n-b)) 0 = pineClock m (firAt (2*n)) b := by
    unfold pineClock firAt
    congr 1
    funext l
    split_ifs <;> first | omega | rfl
  rw [q,← fir_center_eq u]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _
    (pineClock m (firAt (2*n)) 0) _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  have z := maple_levels w d (2*n)
  rw [v] at z
  exact add_le_add (maple_shifts w b _) z

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

lemma maple_tiny (C : ℝ) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      (firRoot (m/128):ℝ)^2*x ≤ C → (firRoot (m/128):ℝ)*x < ε := by
  obtain ⟨K,h⟩ := exists_nat_gt (C/ε)
  have v := (div_lt_iff₀ e).mp h
  filter_upwards [eventually_ge_atTop (128*(K^2+2))] with m g
  intro x f
  have l : K ≤ firRoot (m/128) := Nat.le_sqrt'.mpr (by omega)
  have r : 0 < firRoot (m/128) :=
    Nat.sqrt_pos.mpr (by omega : 0 < m/128-1)
  have y : C < firRoot (m/128) * ε :=
    v.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast l) e.le)
  exact lt_of_mul_lt_mul_left (by rw [← mul_assoc,← sq];exact f.trans_lt y)
    (show (0:ℝ) < firRoot (m/128) by positivity).le

lemma maple_root (p : 256 ≤ m) (q : n ≤ 2*m) :
    2*(firRoot (m/128))^2+4 ≤ m ∧ n ≤ 1024*(2*firRoot (m/128))^2 := by
  have h := fir_root (by omega : 2 ≤ m/128)
  rw [mul_pow]
  omega

lemma maple_theory (d b : ℕ) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (firRoot (m/128):ℝ) *
      |pineClock m (firAt (2*(m+d)-b)) 0 - firCenter (m+d)| < ε := by
  filter_upwards [eventually_ge_atTop (d+b+256),maple_tiny ((b:ℝ)+2*d) e] with m h f
  apply f
  exact maple_move (by omega) (maple_root (by omega : 256 ≤ m)
    (by omega : m+d ≤ 2*m)).1 rfl (by omega)

/-- Removing a fixed suffix of d odd and b total shortcut departures
does not change the limiting central normalization. -/
theorem maple_limit (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (d b : ℕ) :
    Tendsto (fun m => cedarMass S m 0 (firAt (2*(m+d)-b)) / firCenter (m+d))
      atTop (𝓝 (scale*ρ)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have w : 0 < ε/512 := by positivity
  have h : 0 < |scale*ρ|+1 := by positivity
  filter_upwards [harmonic_clock_local s v w,
    maple_theory d b (div_pos w h),eventually_ge_atTop (256+d+8*b)] with m a z f
  let k := 2*(m+d)-b
  let r : ℝ := firRoot (m/128)
  have u : 0 ≤ r := Nat.cast_nonneg _
  have g : r*|scale*ρ*pineClock m (firAt k) 0 - scale*ρ*firCenter (m+d)| < ε/512 := by
    rw [← mul_sub,abs_mul,mul_left_comm]
    have p : 0 ≤ r*|pineClock m (firAt k) 0 - firCenter (m+d)| :=
      mul_nonneg u (abs_nonneg _)
    rw [lt_div_iff₀ h] at z
    unfold r k at *
    linarith only [z,p]
  have c := a k (by unfold k;omega)
  have y := (mul_le_mul_of_nonneg_left (abs_sub_le (cedarMass S m 0 (firAt k))
    (scale*ρ*pineClock m (firAt k) 0) (scale*ρ*firCenter (m+d))) u)
  rw [mul_add] at y
  rw [Real.dist_eq]
  refine (fir_normalize (by omega : 0 < m+d)
    (maple_root (by omega : 256 ≤ m) (by omega : m+d ≤ 2*m)).2 _ _).trans_lt ?_
  push_cast
  unfold r k at *
  linarith only [g,c,y]

theorem maple_cut (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (d b : ℕ) :
    Tendsto (fun n => cedarMass S (n-d) 0 (firAt (2*n-b)) / firCenter n)
      atTop (𝓝 (scale*ρ)) := by
  rw [← tendsto_add_atTop_iff_nat d]
  simpa only [Nat.add_sub_cancel] using maple_limit s v d b

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

def MapleGood (z : ℕ) := Odd z ∧ Arrive 1 z

lemma maple_reach (x z : ℕ) : AshReach {z} x ↔ Arrive z x := by
  simp only [AshReach,Arrive,mem_singleton]

lemma maple_set (o : Odd z) : AshSet {z} := by
  intro i h
  rwa [mem_singleton.mp h]

lemma maple_pass (h : Arrive z x) (g : Arrive y z) : Arrive y x := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,w⟩ := g
  exact ⟨j+i,by rwa [Function.iterate_add_apply]⟩

lemma maple_one (o : Odd z) (g : Arrive z 1) : z = 1 := by
  obtain ⟨i,rfl⟩ := g
  have := fir_cycle i
  have := Nat.odd_iff.mp o
  omega

lemma maple_split (p : MapleGood z) (h : Arrive z x) :
    ashDepth {1} x = ashDepth {z} x + ashDepth {1} z ∧
    cedarTime {1} x = cedarTime {z} x + cedarTime {1} z := by
  obtain ⟨i,m⟩ := h
  induction i generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at m
    subst x
    have d := ((ash_date (maple_set p.1) 0 z).mp
      ((ash_base p.1).mpr (mem_singleton_self _))).2
    have t : cedarTime {z} z = 0 := Nat.eq_zero_of_le_zero (le_of_not_gt fun a =>
      (cedar_first ((maple_reach ..).mpr (arrive_zero z))).2 0 a (mem_singleton_self _))
    simp [d,t]
  | succ i ih =>
    by_cases q : x = z
    · subst x
      have d := ((ash_date (maple_set p.1) 0 z).mp
        ((ash_base p.1).mpr (mem_singleton_self _))).2
      have t : cedarTime {z} z = 0 := Nat.eq_zero_of_le_zero (le_of_not_gt fun a =>
        (cedar_first ((maple_reach ..).mpr (arrive_zero z))).2 0 a (mem_singleton_self _))
      simp [d,t]
    rw [Function.iterate_succ_apply] at m
    have v : Arrive z (T x) := ⟨i,m⟩
    have a : x ∉ ({1}:Finset ℕ) := by
      rw [mem_singleton]
      intro e
      exact q (e.trans (maple_one p.1 (e ▸ arrive_pre v)).symm)
    have b : x ∉ ({z}:Finset ℕ) := mt mem_singleton.mp q
    have r := (maple_reach ..).mpr v
    have l := (maple_reach ..).mpr (maple_pass v p.2)
    obtain ⟨u,w⟩ := ih m
    rw [elm_date ash_one a l,elm_date (maple_set p.1) b r,
      cedar_step a ((ash_reach_step a).mp l),cedar_step b ((ash_reach_step b).mp r),u,w]
    simp only [add_assoc,and_self]

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

noncomputable def mapleRow (n : ℕ) :=
  (range (4^n/3^n+1)).filter (FirFour n)

noncomputable def mapleMass (n : ℕ) (f : ℕ → ℝ) :=
  (∑ x ∈ mapleRow n, (1/(x:ℝ))*f x) / firCenter n

lemma maple_mem (p : 0 < n) : x ∈ mapleRow n ↔ FirFour n x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
  exact fir_four_ceiling p h

lemma maple_total (n : ℕ) : mapleMass n (fun _ => 1) = harmonicCentral n := by
  simp only [mapleMass,mapleRow,mul_one,sum_filter,harmonicCentral,firFourSum]

lemma maple_iff (p : MapleGood z) (v : 0 < n)
    (l : ashDepth {1} z ≤ n) (r : cedarTime {1} z ≤ 2*n) :
    (x ∈ mapleRow n ∧ Arrive z x) ↔
      (Odd x ∧ AshHit {z} (n-ashDepth {1} z) x) ∧
        cedarTime {z} x = 2*n-cedarTime {1} z := by
  rw [maple_mem v,fir_dates_four v,ash_date ash_one,ash_date (maple_set p.1),
    maple_reach,maple_reach]
  by_cases h : Arrive z x
  · have a := maple_pass h p.2
    obtain ⟨g,b⟩ := maple_split p h
    simp only [g,b,h,a,true_and,and_true]
    by_cases o : Odd x <;> simp only [o,true_and,false_and]
    omega
  simp [h]

lemma maple_mass (p : MapleGood z) (v : 0 < n)
    (l : ashDepth {1} z ≤ n) (r : cedarTime {1} z ≤ 2*n) :
    mapleMass n (fun x => flag (Arrive z x)) =
      cedarMass {z} (n-ashDepth {1} z) 0 (firAt (2*n-cedarTime {1} z)) / firCenter n := by
  have g (x : ℕ) :
      cedarWeight {z} (n-ashDepth {1} z) 0 (firAt (2*n-cedarTime {1} z)) x =
        if x ∈ mapleRow n ∧ Arrive z x then 1/(x:ℝ) else 0 := by
    simp only [cedarWeight,Nat.zero_le,ite_true,ashWeight,firAt,maple_iff p v l r]
    split_ifs <;> first | tauto | simp_all
  rw [mapleMass,cedarMass]
  simp_rw [g]
  rw [tsum_eq_sum (s:=mapleRow n)
    (fun x h => ite_eq_right (fun k : x ∈ mapleRow n ∧ Arrive z x => h k.1))]
  congr 1
  refine sum_congr rfl fun x h => ?_
  by_cases q : Arrive z x
  · rw [flag_yes q,ite_eq_left (And.intro h q),mul_one]
  rw [flag_no q,ite_eq_right (fun w => q w.2),mul_zero]

/-- Every fixed odd vertex on a path to 1 is seen with the natural
frequency of visiting that vertex, times the common scale. -/
theorem maple_visit (p : MapleGood z)
    (v : Tendsto (positiveStartsFraction (Arrive z)) atTop (𝓝 ρ)) :
    Tendsto (fun n => mapleMass n (fun x => flag (Arrive z x))) atTop (𝓝 (scale*ρ)) := by
  have w : AshReach {z} = Arrive z := funext fun _ => propext (maple_reach ..)
  rw [← w] at v
  refine (maple_cut (maple_set p.1) v (ashDepth {1} z) (cedarTime {1} z)).congr' ?_
  filter_upwards [eventually_ge_atTop (1+ashDepth {1} z+cedarTime {1} z)] with n a
  exact (maple_mass p (by omega : 0 < n) (by omega) (by omega)).symm

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

/-- A uniformly bounded test on the basin. It is unchanged by
deleting an even first step and can change by at most 1/x on an
odd departure above 1. -/
structure MapleClass (f : ℕ → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ 1
  miss : ∀ x, ¬Arrive 1 x → f x = 0
  even : ∀ x, ¬Odd x → f x = f (T x)
  step : ∀ x, 1 < x → |f x - f (T x)| ≤ 1/(x:ℝ)

noncomputable def mapleBill (f : ℕ → ℝ) (z : ℕ) :=
  if z=1 then f 1 else f z - f (T z)

noncomputable def mapleCell (f : ℕ → ℝ) (x z : ℕ) :=
  if MapleGood z ∧ Arrive z x then mapleBill f z else 0

noncomputable def mapleClip (K : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  ∑ z ∈ range K, mapleCell f x z

lemma maple_end (f : ℕ → ℝ) (k : 1 < K) : mapleClip K f 1 = f 1 := by
  have g : MapleGood 1 := ⟨odd_one,arrive_zero _⟩
  rw [mapleClip,sum_eq_single_of_mem 1 (mem_range.mpr k)]
  · simp [mapleCell,g,arrive_zero,mapleBill]
  intro z _ h
  exact ite_eq_right (fun v => h (maple_one v.1.1 v.2))

lemma maple_drop (h : MapleClass f) (p : Arrive 1 x) (q : x ≠ 1) (k : x < K) :
    mapleClip K f x = f x - f (T x) + mapleClip K f (T x) := by
  have a : mapleCell f x x = f x-f (T x) := by
    by_cases o : Odd x
    · rw [mapleCell,ite_eq_left (And.intro (show MapleGood x from ⟨o,p⟩) (arrive_zero x)),
        mapleBill,ite_eq_right q]
    rw [mapleCell,ite_eq_right (fun u => o u.1.1),h.even x o,sub_self]
  have b : mapleCell f (T x) x = 0 := by
    unfold mapleCell
    refine ite_eq_right fun r => ?_
    have w := (maple_split r.1 r.2).2
    have d := cedar_step (S:={1}) (x:=x) (mt mem_singleton.mp q) ((maple_reach ..).mpr p)
    omega
  rw [mapleClip,mapleClip,← add_sum_erase _ _ (mem_range.mpr k),
    ← add_sum_erase _ (mapleCell f (T x)) (mem_range.mpr k),a,b,zero_add]
  congr 1
  refine sum_congr rfl fun z m => ?_
  rw [mapleCell,mapleCell,arrive_step (Ne.symm (mem_erase.mp m).1)]

lemma maple_stable (h : MapleClass f) (x : ℕ) :
    ∀ᶠ K : ℕ in atTop, mapleClip K f x = f x := by
  by_cases a : Arrive 1 x
  · obtain ⟨i,u⟩ := a
    induction i generalizing x with
    | zero =>
      rw [Function.iterate_zero_apply] at u
      subst x
      exact (eventually_gt_atTop 1).mono fun _ q => maple_end f q
    | succ i ih =>
      by_cases q : x = 1
      · subst x
        exact (eventually_gt_atTop 1).mono fun _ v => maple_end f v
      rw [Function.iterate_succ_apply] at u
      filter_upwards [ih (T x) u,eventually_gt_atTop x] with K v l
      rw [maple_drop h (arrive_pre ⟨i,u⟩) q l,v,sub_add_cancel]
  exact Eventually.of_forall fun K => by
    rw [h.miss x a]
    exact sum_eq_zero fun _ _ => ite_eq_right (fun v => a (maple_pass v.2 v.1.2))

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

def mapleCut (i : ℕ) := 2^(20*(i+1))
noncomputable def mapleCost (i : ℕ) := 1701*2^19*(1/2:ℝ)^i

lemma maple_cut_mono (i : ℕ) : mapleCut i ≤ mapleCut (i+1) :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

lemma maple_cost (i : ℕ) :
    (1701:ℝ)*524272^(i+2) * (1/(mapleCut i:ℝ)) ≤ mapleCost i - mapleCost (i+1) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (show (524272:ℝ) ≤ 2^19 by norm_num) (i+2))
    (by norm_num : (0:ℝ) ≤ 1701)) (by positivity : 0 ≤ 1/(mapleCut i:ℝ))).trans ?_
  unfold mapleCut mapleCost
  push_cast
  rw [← pow_mul,show 20*(i+1)=19*(i+2)+i-18 by omega,
    show 19*(i+2)+i-18=19*i+20+i by omega,show 19*(i+2)=19*i+20+18 by omega,
    pow_add (2:ℝ) _ 18,pow_add (2:ℝ) _ i,pow_succ (1/2:ℝ),one_div (2:ℝ),inv_pow]
  field_simp
  norm_num

lemma maple_cell (h : MapleClass f) (x i z : ℕ) (u : mapleCut i ≤ z) :
    |mapleCell f x z| ≤ if Arrive z x then 1/(mapleCut i:ℝ) else 0 := by
  have t : 1 < mapleCut i :=
    one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  rw [mapleCell]
  by_cases a : MapleGood z ∧ Arrive z x
  · rw [ite_eq_left a,ite_eq_left a.2,mapleBill,ite_eq_right (by omega : z ≠ 1)]
    exact (h.step z (by omega)).trans (one_div_le_one_div_of_le
      (by exact_mod_cast (show 0 < mapleCut i by omega)) (by exact_mod_cast u))
  rw [ite_eq_right a,abs_zero]
  split <;> positivity

lemma maple_band (h : MapleClass f) (x i : ℕ) :
    |mapleClip (mapleCut (i+1)) f x - mapleClip (mapleCut i) f x| ≤
      mapleCost i - mapleCost (i+1) := by
  rw [mapleClip,mapleClip,← sum_range_add_sum_Ico _ (maple_cut_mono i),add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (fun z hz => maple_cell h x i z (mem_Ico.mp hz).1)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have v : ((Ico (mapleCut i) (mapleCut (i+1))).filter fun z => Arrive z x).card ≤
      1701*524272^(i+2) := by
    refine le_trans (card_le_card ?_) (orbit_twentieth x (i+2))
    intro z hz
    obtain ⟨m,a⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp m).2,a⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast v :
    (↑((Ico (mapleCut i) (mapleCut (i+1))).filter fun z => Arrive z x).card:ℝ)
      ≤ 1701*524272^(i+2)) (by positivity)).trans (maple_cost i)

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

noncomputable def mapleGap (n N z : ℕ) :=
  if MapleGood z then mapleMass n (fun x => flag (Arrive z x)) -
    scale*positiveStartsFraction (Arrive z) N else 0

lemma maple_gap_limit (z : ℕ) :
    Tendsto (fun p : ℕ × ℕ => mapleGap p.1 p.2 z) atTop (𝓝 0) := by
  by_cases a : MapleGood z
  · obtain ⟨ρ,v,_⟩ := harmonic_law (maple_set a.1)
    rw [show AshReach {z} = Arrive z from funext fun _ => propext (maple_reach ..)] at v
    have g := ((maple_visit a v).comp (tendsto_fst : Tendsto (@Prod.fst ℕ ℕ)
      (atTop ×ˢ atTop) atTop)).sub ((v.const_mul scale).comp tendsto_snd)
    rw [sub_self,Filter.prod_atTop_atTop_eq] at g
    simp only [mapleGap,a,ite_true]
    exact g
  simp only [mapleGap,a,ite_false]
  exact tendsto_const_nhds

lemma maple_gap_small (K : ℕ) (e : 0 < ε) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ N ≥ B, ∑ z ∈ range K, |mapleGap n N z| < ε := by
  have g : Tendsto (fun p : ℕ × ℕ => ∑ z ∈ range K, |mapleGap p.1 p.2 z|)
      atTop (𝓝 0) := by
    simpa only [abs_zero,sum_const_zero] using tendsto_finsetSum (range K)
      (fun z _ => (maple_gap_limit z).abs)
  obtain ⟨⟨a,b⟩,q⟩ := eventually_atTop.1 (g.eventually (gt_mem_nhds e))
  exact ⟨max a b,fun n h N l => q (n,N) ⟨(le_max_left ..).trans h,(le_max_right ..).trans l⟩⟩

lemma maple_cell_fit (n N z : ℕ) (f : ℕ → ℝ) :
    mapleMass n (fun x => mapleCell f x z) -
    scale*initialMean N (fun x => mapleCell f x z) = mapleBill f z * mapleGap n N z := by
  by_cases g : MapleGood z
  · have w (x : ℕ) : mapleCell f x z = mapleBill f z * flag (Arrive z x) := by
      by_cases h : Arrive z x <;> simp [mapleCell,g,h,flag]
    rw [mapleGap,ite_eq_left g,← sample_flag]
    simp only [mapleMass,initialMean,w,mul_left_comm (1/(_ : ℝ)) (mapleBill f z),
      ← mul_sum, mul_div_assoc]
    ring
  simp [mapleGap,mapleMass,initialMean,mapleCell,g]

lemma maple_compare (h : MapleClass f) (n N K : ℕ) :
    |mapleMass n (mapleClip K f) - scale*initialMean N (mapleClip K f)| ≤
      2*∑ z ∈ range K, |mapleGap n N z| := by
  have q : mapleMass n (mapleClip K f) =
      ∑ z ∈ range K, mapleMass n (fun x => mapleCell f x z) := by
    simp only [mapleMass,mapleClip,mul_sum,← sum_div]
    rw [sum_comm]
  have u : initialMean N (mapleClip K f) =
      ∑ z ∈ range K, initialMean N (fun x => mapleCell f x z) := by
    simp only [initialMean,mapleClip,← sum_div]
    rw [sum_comm]
  rw [q,u,mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [maple_cell_fit,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [mapleBill]
  split
  · exact (h.bound 1).trans (by norm_num)
  exact (abs_sub ..).trans ((add_le_add (h.bound z) (h.bound _)).trans_eq (by norm_num))

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

lemma maple_cost_nn (i : ℕ) : 0 ≤ mapleCost i := by unfold mapleCost;positivity

lemma maple_telescoping (h : MapleClass f) (x : ℕ) (u : i ≤ j) :
    |mapleClip (mapleCut j) f x - mapleClip (mapleCut i) f x| ≤
      mapleCost i - mapleCost j := by
  induction j, u using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    refine (abs_sub_le _ (mapleClip (mapleCut j) f x) _).trans ?_
    exact (add_le_add (maple_band h x j) ih).trans_eq (by ring)

lemma maple_approx (h : MapleClass f) (x i : ℕ) :
    |f x - mapleClip (mapleCut i) f x| ≤ mapleCost i := by
  obtain ⟨K,q⟩ := eventually_atTop.1 (maple_stable h x)
  have w : K ≤ mapleCut (i+K) := by
    unfold mapleCut
    have := Nat.lt_two_pow_self (n:=20*(i+K+1))
    omega
  have v := maple_telescoping h x (Nat.le_add_right i K)
  rw [q _ w] at v
  exact v.trans (sub_le_self _ (maple_cost_nn _))

theorem maple_light (e : 0 < ε) :
    ∃ K : ℕ, ∀ (f : ℕ → ℝ), MapleClass f → ∀ x, |f x - mapleClip K f x| ≤ ε := by
  have v : Tendsto mapleCost atTop (𝓝 0) := by
    unfold mapleCost
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul ((1701:ℝ)*2^19)
  obtain ⟨i,u⟩ := (v.eventually (gt_mem_nhds e)).exists
  exact ⟨mapleCut i,fun _ h x => (maple_approx h x i).trans u.le⟩

lemma maple_mass_error (n : ℕ) (w : ∀ x, |f x - F x| ≤ ε) :
    |mapleMass n f - mapleMass n F| ≤ ε*harmonicCentral n := by
  rw [mapleMass,mapleMass,← sub_div,abs_div,abs_of_pos (fir_center_pos n),← maple_total,
    mapleMass,← mul_div_assoc,← sum_sub_distrib,mul_sum]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (fir_center_pos n).le
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(x:ℝ)),mul_one,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (w _) (by positivity)

lemma maple_mean_error (p : 0 < N) (w : ∀ x, |f x - F x| ≤ ε) :
    |initialMean N f - initialMean N F| ≤ ε := by
  rw [initialMean,initialMean,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => w x)).trans_eq ?_)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_comm]

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

lemma maple_ceiling : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, harmonicCentral n ≤ C := by
  obtain ⟨ρ,l,_⟩ := harmonic_law ash_one
  rw [ash_home] at l
  obtain ⟨B,h⟩ := (harmonic_central_limit l).bddAbove_range
  exact ⟨max 0 B,le_max_left ..,fun n => (h (Set.mem_range_self n)).trans (le_max_right ..)⟩

/-- Uniform in the function and with no matching of the two sample
sizes. Only f values on the basin of 1 can contribute. -/
theorem harmonic_central_transfer (e : 0 < ε) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ N ≥ B, ∀ f : ℕ → ℝ, MapleClass f →
      |mapleMass n f - scale*initialMean N f| < ε := by
  obtain ⟨Y,y,v⟩ := maple_ceiling
  have p := scale_pos
  let δ := ε/(Y+scale+2)
  have w : 0 < δ := by unfold δ;positivity
  have g : δ*(Y+scale+2) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨K,h⟩ := maple_light w
  obtain ⟨B,b⟩ := maple_gap_small K w
  refine ⟨B+1,fun n u N q f c => ?_⟩
  have a := (maple_mass_error n (h f c)).trans (mul_le_mul_of_nonneg_left (v n) w.le)
  have d := (maple_compare c n N K).trans_lt
    (mul_lt_mul_of_pos_left (b n (by omega) N (by omega)) (by norm_num : (0:ℝ) < 2))
  have r := mul_le_mul_of_nonneg_left (maple_mean_error (by omega : 0 < N) (h f c)) p.le
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p] at r
  rw [abs_le] at a r
  rw [abs_lt] at d ⊢
  constructor <;> linarith only [a,r,d,g]

lemma maple_match (h : MapleClass f) :
    Tendsto (fun n => mapleMass n f - scale*initialMean n f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨B,w⟩ := harmonic_central_transfer e
  filter_upwards [eventually_ge_atTop B] with n q
  rw [Real.dist_eq,sub_zero]
  exact w n q n q f h

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

lemma maple_first : MapleClass (firstWeight 1) := by
  constructor
  · intro x
    exact (abs_of_nonneg (first_range 1 x).1).trans_le (first_range 1 x).2
  · intro x h
    rw [firstWeight,dite_eq_right h]
  · intro x g
    have e : x ≠ 1 := fun q => g (q ▸ odd_one)
    rw [hit_weight_step e,factor,ite_eq_right g,one_mul]
  intro x u
  have v := first_range 1 (T x)
  have w : 0 ≤ 1 - factor x := sub_nonneg.mpr (factor_le x)
  rw [hit_weight_step (show x ≠ 1 by omega),abs_sub_comm,← one_sub_mul,
    abs_of_nonneg (mul_nonneg w v.1)]
  refine (mul_le_of_le_one_right w v.2).trans ?_
  have a : ((x-1:ℕ):ℝ)+1 = x := by exact_mod_cast Nat.sub_add_cancel u.le
  rw [← a]
  exact UniformFirstWeight.factor_fee (by omega)

/-- On any path to 1, use the product up to first contact. On a
miss use zero. A 1-Lipschitz observable vanishing at zero is allowed. -/
lemma maple_lipschitz (φ : ℝ → ℝ) (z : φ 0=0)
    (l : ∀ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
      |φ a - φ b| ≤ |a-b|) : MapleClass (fun x => φ (firstWeight 1 x)) := by
  constructor
  · intro x
    have h := l (firstWeight 1 x) 0 (first_range ..) ⟨le_rfl,zero_le_one⟩
    rw [z,sub_zero,sub_zero] at h
    exact h.trans (maple_first.bound _)
  · intro x q
    exact congrArg φ (maple_first.miss _ q) |>.trans z
  · intro x q
    exact congrArg φ (maple_first.even _ q)
  intro x q
  exact (l _ _ (first_range ..) (first_range ..)).trans (maple_first.step _ q)

lemma maple_lap : hitTrace 1 = rootValue 1 / 4 := by
  have g : firstWeight 1 (T 1) = 1 := by
    rw [show T 1 = 2 by decide,hit_weight_step (by decide : 2 ≠ 1),
      show T 2 = 1 by decide,at_anchor,factor,ite_eq_right (by decide : ¬Odd 2),mul_one]
  rw [hitTrace,lapGap,g,factor,ite_eq_left odd_one]
  norm_num
  ring

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

lemma maple_time (a : Arrive 1 x) : Nat.find a = cedarTime {1} x := by
  have v := cedar_first ((maple_reach ..).mpr a)
  exact le_antisymm (Nat.find_min' a (mem_singleton.mp v.1))
    (le_of_not_gt fun q => v.2 _ q (mem_singleton.mpr (Nat.find_spec a)))

/-- The height coordinate on the central row is exactly the product
of the odd-step corrections until first contact. -/
theorem maple_height (u : 0 < n) (v : x ∈ mapleRow n) :
    firstWeight 1 x = (3/4:ℝ)^n*x := by
  obtain ⟨_,z,b⟩ := (fir_dates_four u).mp ((maple_mem u).mp v)
  obtain ⟨l,r⟩ := (ash_date ash_one ..).mp z
  have h := (maple_reach ..).mp l
  have q := fee_numerator x (cedarTime {1} x)
  rw [odds_count,fir_dates ash_one l,r,mem_singleton.mp (cedar_first l).1,b,
    Nat.cast_one,mul_one,pow_mul,show (2:ℝ)^2=4 by norm_num] at q
  rw [firstWeight,dite_eq_left h,maple_time h,b,div_pow,div_mul_eq_mul_div,
    eq_div_iff (by positivity)]
  exact q

noncomputable def centralCount (n : ℕ) :=
  (mapleRow n).card

lemma maple_single (u : 0 < n) (v : x ∈ mapleRow n) :
    1/(x:ℝ)*firstWeight 1 x = (3/4:ℝ)^n := by
  have p := ((maple_mem u).mp v).1.pos
  rw [maple_height u v]
  field_simp

lemma maple_count (u : 0 < n) :
    mapleMass n (firstWeight 1) = 2*3^n*(centralCount n:ℝ)/n.centralBinom := by
  have g : (∑ x ∈ mapleRow n, 1/(x:ℝ)*firstWeight 1 x) =
      ∑ _x ∈ mapleRow n, (3/4:ℝ)^n := sum_congr rfl fun _ v => maple_single u v
  have h := Nat.centralBinom_pos n
  rw [mapleMass,g,sum_const,nsmul_eq_mul,centralCount,firCenter,div_pow]
  field_simp

end CollatzConjecture.Ceiling.CentralRowCount

namespace CollatzConjecture.Ceiling.CentralRowCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw HarmonicCentral TritCollision ShortcutSparsity MaximalOccupation UniformFirstWeight
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

variable {η : ℝ}

/-- The unweighted count in one row detects the actual limiting
trit value at 1. There is no assumption on misses. -/
theorem harmonic_central_count :
    Tendsto (fun n => 2*3^n*(centralCount n:ℝ)/n.centralBinom)
      atTop (𝓝 (rootValue 1 / 4)) := by
  have t := (maple_match maple_first).add (initial_first_limit (by decide : 0 < 1))
  rw [zero_add,maple_lap] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n q
  exact (sub_add_cancel ..).trans (maple_count q)

theorem harmonic_central_trace :
    Tendsto (fun n => 8*3^n*(centralCount n:ℝ)/n.centralBinom - shiftedH n 1)
      atTop (𝓝 0) := by
  have t := (harmonic_central_count.const_mul 4).sub (root_limit 1)
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),sub_self] at t
  exact t.congr fun n => by ring

/-- All 1-Lipschitz tests of normalized height, anchored at zero.
This compares actual starts with actual finite central rows. -/
theorem harmonic_central_height (e : 0 < ε) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ N ≥ B, ∀ φ : ℝ → ℝ, φ 0=0 →
      (∀ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
        |φ a - φ b| ≤ |a-b|) →
      |mapleMass n (fun x => φ ((3/4:ℝ)^n*x)) -
        scale*initialMean N (fun x => φ (firstWeight 1 x))| < ε := by
  obtain ⟨B,h⟩ := harmonic_central_transfer e
  refine ⟨B+1,fun n u N q φ z l => ?_⟩
  have a : mapleMass n (fun x => φ ((3/4:ℝ)^n*x)) =
      mapleMass n (fun x => φ (firstWeight 1 x)) := by
    rw [mapleMass,mapleMass]
    congr 1
    exact sum_congr rfl fun x v => by rw [maple_height (by omega : 0 < n) v]
  rw [a]
  exact h n (by omega) N (by omega) _ (maple_lipschitz φ z l)

end CollatzConjecture.Ceiling.CentralRowCount
