import Collatz.Community.Ledger.HarmonicProgressions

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
# First arrival in both clocks. A negative binomial law in total variation

Take a fixed finite set S of positive odd targets. Count only odd starts.
Write n for the number of odd departures to first contact with S,
tau for the exact number of shortcut steps to that contact, and
rho for the natural density of visiting S among all positive starts.

* harmonic_clock_tv and harmonic_clock_law. Uniformly in every
  test f taking values in [0,1], as n tends to infinity,
    sum_{d_S(x)=n, x odd} f(tau(x))/x
      = log(4/3)/2 * rho * E f(G_1 + ... + G_n) + o(1),
  with independent G_i on the positive integers of mass 2^(-k)
  at k. The RHS coefficient at n+l before normalization is
  (n+l-1 choose n-1)/2^(n+l).
* cedar_record. A relative trit comparison above a height cutoff,
  uniform in the exact generation and the test of shortcut time.
* pine_advance. Pull a whole block of j odd steps back to the
  previous inverse generation with error at most a constant over j.
  Count one binary word only when its endpoint is odd, so across
  durations the source sets are disjoint.
* pine_cascade. Sum the losses on geometric scales down to a fixed
  terminal band. A one-sided comparison avoids repeated loss on
  small endpoints. The comparison becomes two-sided using the
  known total mass and taking complementary tests.
* pine_smooth and pine_stitch. The ideal law forgets any fixed
  starting shift, uniformly over all bounded tests.

Built on the project's trit transport, first-arrival and progression
laws. Compare n-ef2221ec57 and the central dates considered by
Sven Ullrich in n-69b77ac9cb. This is reciprocal weighting in one
inverse generation. There is no assertion of a local relative error
at a single central date or of full density at 1.
-/

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- Erase a progression from any bounded observation of the shortcut
endpoint and odd count. No first-arrival restriction at this step. -/
def CedarEstimate (a D : ℕ) (C : ℝ) :=
  ∀ (t p r N : ℕ), 0 < t → D*p ≤ t → r < 3^p → 16^t ≤ N →
  ∀ g : ℕ → ℕ → ℝ, (∀ i x, |g i x| ≤ 1) →
    (3:ℝ)^p * |∑ x ∈ range N, elmMask (3^p) r x * elmRead t g x| ≤ elmRate a C t * N

theorem cedar_estimate (a : ℕ) : ∃ D C, 2 ≤ D ∧ 0 < C ∧ CedarEstimate a D C := by
  obtain ⟨B,C,_,hc,h⟩ := track_erase a
  refine ⟨max 2 B,C,le_max_left ..,hc,?_⟩
  intro t p r N v b g z f hf
  let Q := 3^p * 2^t
  let U := N/Q
  have w : 2*p ≤ t := (Nat.mul_le_mul_right _ (le_max_left ..)).trans b
  have x : Q ≤ 4^t :=
    (Nat.mul_le_mul_right (2^t) (elm_mid w)).trans_eq (by rw [← mul_pow];norm_num)
  have j : Q ≤ N := x.trans ((Nat.pow_le_pow_left (by decide) t).trans z)
  have k : 0 < Q := by unfold Q;positivity
  have l : 0 < U := Nat.div_pos j k
  have u : 3^p*(2^t*U) ≤ N := by rw [← mul_assoc];exact Nat.mul_div_le N Q
  have m : N-3^p*(2^t*U) ≤ 4^t := by
    rw [← mul_assoc,← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt N k).le.trans x
  have h₁ := h t p r 0 U 1 v ((Nat.mul_le_mul_right _ (le_max_right ..)).trans b)
    l le_rfl (by simpa using g.le) f hf
  rw [← elm_track g] at h₁
  apply elm_budget a hc.le z u w h₁
  have e := elm_round (f:=elmRead t f) (by positivity : 0 < (3:ℕ)^p) r
    (fun x => hf _ _) u
  have y : ((N-3^p*(2^t*U):ℕ):ℝ) ≤ 4^t := by exact_mod_cast m
  have i := abs_sub_abs_le_abs_sub
    (∑ x ∈ range N, elmMask (3^p) r x * elmRead t f x)
    (∑ x ∈ range (3^p*(2^t*U)), elmMask (3^p) r x * elmRead t f x)
  linarith only [e,y,i,show (0:ℝ) ≤ 4^t by positivity]

def CedarRead (t : ℕ) (f : ℕ → ℝ) :=
  ∀ u ≥ t, ∃ g : ℕ → ℕ → ℝ, (∀ i x, |g i x| ≤ 1) ∧
    ∀ x ≥ 16^u, f x = elmRead u g x

noncomputable def cedarWindow (p r : ℕ) (f : ℕ → ℝ) (L N : ℕ) :=
  ∑ x ∈ Ico L N, elmMask (3^p) r x * f x / (x:ℝ)

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma cedar_window (hc : 0 < C) (h : CedarEstimate a D C)
    (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (hf : CedarRead t f) :
    (3:ℝ)^p * |cedarWindow p r f L (16*L)| ≤ 17 * elmRate a C t := by
  have P : 0 < L := lt_of_lt_of_le (by positivity) d₀
  obtain ⟨g,d,q⟩ := hf t le_rfl
  let G (N : ℕ) := ∑ x ∈ range N, elmMask (3^p) r x * elmRead t g x
  have w (i : ℕ) (e : i ≥ L) :
      |G i| ≤ elmRate a C t / (3:ℝ)^p * i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact h _ _ _ _ u b z (d₀.trans e) g d
  have m := elm_abel_bound (div_nonneg (elm_nn a hc.le t) (by positivity)) P
    (by omega : L ≤ 16*L) le_rfl w
  have m₁ (i : ℕ) : G (i+1) - G i =
      elmMask (3^p) r i * elmRead t g i := by
    unfold G
    rw [sum_range_succ,add_sub_cancel_left]
  simp_rw [m₁,← mul_div_assoc] at m
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) m
  exact congrArg abs (sum_congr rfl fun x i => by rw [q x (d₀.trans (mem_Ico.mp i).1)])

lemma cedar_pieces (hc : 0 < C) (h : CedarEstimate a D C)
    (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (hf : CedarRead t f) (n : ℕ) :
    (3:ℝ)^p * |cedarWindow p r f L (16^n*L)| ≤
      17 * ∑ j ∈ range n, elmRate a C (t+j) := by
  induction n with
  | zero => simp [cedarWindow]
  | succ n ih =>
    have e : CedarRead (t+n) f := fun j y => hf j (by omega)
    have q : 16^(t+n) ≤ 16^n*L := by
      rw [Nat.add_comm,pow_add]
      exact Nat.mul_le_mul_left _ d₀
    have d := cedar_window hc h (by omega) (by omega : D*p ≤ t+n) z q e
    have r₀ : L ≤ 16^n*L := Nat.le_mul_of_pos_left L (by positivity)
    have g : cedarWindow p r f L (16*(16^n*L)) =
        cedarWindow p r f L (16^n*L) + cedarWindow p r f (16^n*L) (16*(16^n*L)) := by
      unfold cedarWindow
      rw [sum_Ico_consecutive _ r₀ (by omega)]
    rw [pow_succ',mul_assoc,g,sum_range_succ,mul_add]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity : 0 ≤ (3:ℝ)^p)).trans ?_
    rw [mul_add]
    exact add_le_add ih d

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

noncomputable def cedarAt (p r : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  elmOdd (fun y => elmMask (3^p) r y * f y / (y:ℝ)) x

lemma cedar_half (h : L ≤ N) (f : ℕ → ℝ)
    (w : ∀ x, elmMask (3^p) r (2*x) = elmMask (3^p) b x) :
    ∑ x ∈ Ico (2*L) (2*N), cedarAt p r f x =
      cedarWindow p r f (2*L) (2*N) - cedarWindow p b (fun x => f (2*x)) L N / 2 := by
  unfold cedarAt cedarWindow
  rw [elm_odd _ h,sum_div]
  refine congrArg (_ - ·) (sum_congr rfl fun x _ => ?_)
  rw [w]
  push_cast
  ring

lemma cedar_odd_bound (hc : 0 < C) (h : CedarEstimate a D C)
    (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (hf : CedarRead t f) (hg : CedarRead t (fun x => f (2*x))) (n : ℕ) :
    (3:ℝ)^p * |∑ x ∈ Ico (2*L) (2*(16^n*L)), cedarAt p r f x| ≤
      26 * ∑ j ∈ range n, elmRate a C (t+j) := by
  obtain ⟨i,r₀,w⟩ := elm_inverse z
  rw [cedar_half (Nat.le_mul_of_pos_left L (by positivity)) f w]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ (3:ℝ)^p)).trans ?_
  have e := cedar_pieces hc h u b z (by omega : 16^t ≤ 2*L) hf n
  have g := cedar_pieces hc h u b r₀ d₀ hg n
  have m : 0 ≤ ∑ j ∈ range n, elmRate a C (t+j) := sum_nonneg fun _ _ => elm_nn _ hc.le _
  rw [mul_add,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_div_assoc,
    show 2*(16^n*L) = 16^n*(2*L) by ring]
  linarith only [e,g,m]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- First contact in the shortcut clock. A miss is assigned zero,
but can never contribute to a positive first-arrival weight. -/
noncomputable def cedarTime (S : Finset ℕ) (x : ℕ) : ℕ :=
  if v : ∃ t, T^[t] x ∈ S then Nat.find v else 0

lemma cedar_first (v : AshReach S x) :
    T^[cedarTime S x] x ∈ S ∧ ∀ i < cedarTime S x, T^[i] x ∉ S := by
  unfold AshReach at v
  rw [cedarTime,dite_eq_left v]
  exact ⟨Nat.find_spec v,fun _ l => Nat.find_min v l⟩

lemma cedar_step (z : x ∉ S) (v : AshReach S x) :
    cedarTime S x = 1+cedarTime S (T x) := by
  obtain ⟨j,f⟩ := cedar_first v
  obtain ⟨k,g⟩ := cedar_first ((ash_reach_step z).mpr v)
  have q : cedarTime S x ≤ cedarTime S (T x)+1 :=
    le_of_not_gt fun h => f _ h (by rwa [Function.iterate_succ_apply])
  cases l : cedarTime S x with
  | zero => rw [l] at j;exact (z j).elim
  | succ a =>
    rw [l,Function.iterate_succ_apply] at j
    have := le_of_not_gt fun h : a < cedarTime S (T x) => g a h j
    omega

lemma cedar_clock (v : S ⊆ range R) (u : 2^t*R ≤ x) (m : AshReach S x) :
    AshReach S (T^[t] x) ∧ cedarTime S x = t + cedarTime S (T^[t] x) := by
  induction t with
  | zero => exact ⟨m,by simp⟩
  | succ t ih =>
    have h : 2^t*R ≤ x :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_succ t))) u
    have e : T^[t] x ∉ S := fun p => (lt_irrefl x)
      ((lower_clock x t).trans_lt ((Nat.mul_lt_mul_of_pos_left
        (mem_range.mp (v p)) (by positivity)).trans_le h))
    obtain ⟨j,k⟩ := ih h
    rw [Function.iterate_succ_apply']
    exact ⟨(ash_reach_step e).mpr j,by rw [k,cedar_step e j,add_assoc]⟩

lemma cedar_double (s : AshSet S) (v : AshReach S (2*x)) :
    cedarTime S (2*x) = 1+cedarTime S x := by
  have q : 2*x ∉ S := fun h =>
    Nat.not_odd_iff_even.mpr (show Even (2*x) from ⟨x,two_mul _⟩) (s _ h)
  rw [cedar_step q v,T_even]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

noncomputable def cedarTake (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  flag (AshHit S n x) * f (cedarTime S x)

lemma cedar_access (s : AshSet S) (v : S ⊆ range (2^t)) (n : ℕ)
    (h : ∀ i, |f i| ≤ 1) : CedarRead t (cedarTake S n f) := by
  intro l e
  let g (j x : ℕ) := elmTake S (willowRead n) j x * f (l+cedarTime S x)
  refine ⟨g,fun i x => ?_,fun x u => ?_⟩
  · have a (k : ℕ) : |willowRead n k| ≤ 1 := by
      rw [willowRead,abs_of_nonneg (flag_bounds _).1]
      exact (flag_bounds _).2
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (elm_bounded S a _ _)).trans (h _)
  have w : 2^l * 2^t ≤ x := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) e)) ?_
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (by decide) _).trans u
  unfold elmRead g
  rw [← elm_clock s v w,willow_read s,cedarTake]
  by_cases z : AshHit S n x
  · rw [(cedar_clock v w ((ash_date s ..).mp z).1).2]
    rfl
  rw [flag_no z,zero_mul,zero_mul]

lemma cedar_twice (s : AshSet S) (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    cedarTake S n f (2*x) = cedarTake S n (fun i => f (1+i)) x := by
  rw [cedarTake,cedarTake]
  by_cases z : AshHit S n (2*x)
  · rw [cedar_double s ((ash_date s ..).mp z).1,ash_even]
  rw [flag_no z,flag_no (mt (ash_even S n x).mpr z),zero_mul,zero_mul]

lemma cedar_both (s : AshSet S) (v : S ⊆ range (2^t)) (n : ℕ)
    (h : ∀ i, |f i| ≤ 1) : CedarRead t (fun x => cedarTake S n f (2*x)) := by
  simp_rw [cedar_twice s]
  exact cedar_access s v n fun _ => h _

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- Test the shortcut time on one exact first-arrival generation. -/
noncomputable def cedarWeight (S : Finset ℕ) (n L : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  if L ≤ x then ashWeight S n x * f (cedarTime S x) else 0

noncomputable def cedarMass (S : Finset ℕ) (n L : ℕ) (f : ℕ → ℝ) :=
  ∑' x, cedarWeight S n L f x

noncomputable def cedarClass (S : Finset ℕ) (p r n L : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  if x%3^p = r then cedarWeight S n L f x else 0

noncomputable def cedarShare (S : Finset ℕ) (p r n L : ℕ) (f : ℕ → ℝ) :=
  ∑' x, cedarClass S p r n L f x

lemma cedar_bound (S : Finset ℕ) (n L : ℕ) (h : ∀ i, |f i| ≤ 1) (x : ℕ) :
    |cedarWeight S n L f x| ≤ ashWeight S n x := by
  rw [cedarWeight]
  split
  · rw [abs_mul,abs_of_nonneg (birch_nonneg ..)]
    exact mul_le_of_le_one_right (birch_nonneg ..) (h _)
  rw [abs_zero]
  exact birch_nonneg ..

lemma cedar_sum (S : Finset ℕ) (n L : ℕ) (h : ∀ i, |f i| ≤ 1) :
    Summable (cedarWeight S n L f) := by
  refine Summable.of_norm_bounded (harmonic_summable S n) fun x => ?_
  rw [Real.norm_eq_abs]
  exact cedar_bound S n L h x

lemma cedar_class_sum (S : Finset ℕ) (p r n L : ℕ) (h : ∀ i, |f i| ≤ 1) :
    Summable (cedarClass S p r n L f) := by
  refine Summable.of_norm_bounded (harmonic_summable S n) fun x => ?_
  rw [Real.norm_eq_abs,cedarClass]
  split
  · exact cedar_bound S n L h x
  rw [abs_zero]
  exact birch_nonneg ..

lemma cedar_diff (S : Finset ℕ) (p r n L : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    cedarClass S p r n L f x - cedarWeight S n L f x / (3:ℝ)^p =
      if L ≤ x then cedarAt p r (cedarTake S n f) x else 0 := by
  unfold cedarClass cedarWeight
  by_cases u : L ≤ x
  · simp only [u,ite_true,cedarAt,elmOdd,cedarTake,elmMask,ashWeight]
    push_cast
    by_cases o : Odd x
    · by_cases d : AshHit S n x
      · rw [flag_yes d,ite_eq_left o]
        simp only [o,d,and_self,ite_true]
        split <;> ring
      rw [flag_no d]
      simp [d]
    simp [o]
  simp [u]

lemma cedar_window_eq (S : Finset ℕ) (p r n L M : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range M, (cedarClass S p r n L f x - cedarWeight S n L f x / (3:ℝ)^p) =
      ∑ x ∈ Ico L M, cedarAt p r (cedarTake S n f) x := by
  have g : (range M).filter (fun x => L ≤ x) = Ico L M := by ext x;simp [and_comm]
  rw [← g,sum_filter]
  exact sum_congr rfl fun x _ => cedar_diff ..

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- Start in one trit class above 2L. At every exact odd
generation, keep any bounded test of the actual shortcut date. -/
theorem cedar_record (e : 1 < a) (hc : 0 < C) (h : CedarEstimate a D C)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (b : D*p ≤ t) (z : r < 3^p) (d₀ : 16^t ≤ L) (n : ℕ) (hf : ∀ i, |f i| ≤ 1) :
    |(3:ℝ)^p*cedarShare S p r n (2*L) f - cedarMass S n (2*L) f| ≤ elmTail a C t := by
  have P₁ : 0 < L := lt_of_lt_of_le (by positivity) d₀
  have w : Tendsto (fun n : ℕ => 2*(16^n*L)) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => 16^n) (fun n => ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    exact (Nat.le_mul_of_pos_right _ P₁).trans (by omega)
  have a₁ := cedar_class_sum S p r n (2*L) hf
  have a₂ := cedar_sum S n (2*L) hf
  have g := ((a₁.sub (a₂.div_const ((3:ℝ)^p))).hasSum.tendsto_sum_nat.comp w).abs.const_mul
    ((3:ℝ)^p)
  have k : (3:ℝ)^p*|∑' x, (cedarClass S p r n (2*L) f -
      (fun x => cedarWeight S n (2*L) f x / (3:ℝ)^p)) x| =
      |(3:ℝ)^p*cedarShare S p r n (2*L) f - cedarMass S n (2*L) f| := by
    simp only [Pi.sub_apply]
    rw [a₁.tsum_sub (a₂.div_const _),tsum_div_const,← abs_of_pos (by positivity : 0 < (3:ℝ)^p),
      ← abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^p),mul_sub,mul_div_cancel₀ _ (by positivity)]
    rfl
  rw [← k]
  refine le_of_tendsto' g fun j => ?_
  change (3:ℝ)^p * |∑ x ∈ range (2*(16^j*L)), (cedarClass S p r n (2*L) f x -
    cedarWeight S n (2*L) f x/(3:ℝ)^p)| ≤ elmTail a C t
  rw [cedar_window_eq]
  exact (cedar_odd_bound hc h u b z d₀ (cedar_access s v n hf)
    (cedar_both s v n hf) j).trans (elm_tail e hc t j)

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- Number of extra even steps before j fair odd departures. -/
noncomputable def pineLaw : ℕ → ℕ → ℝ
  | 0, l => if l=0 then 1 else 0
  | j+1, l => ((l+j).choose j:ℝ) * (1/2:ℝ)^(j+1+l)

lemma pine_nn (j l : ℕ) : 0 ≤ pineLaw j l := by
  cases j with
  | zero => rw [pineLaw];split <;> norm_num
  | succ j => rw [pineLaw];positivity

theorem pine_law (j : ℕ) : HasSum (pineLaw j) 1 := by
  cases j with
  | zero =>
    simp_rw [show pineLaw 0 = (fun l : ℕ => if l=0 then (1:ℝ) else 0) by funext l;rw [pineLaw]]
    exact hasSum_ite_eq _ _
  | succ j =>
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one j
      (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left ((1/2:ℝ)^(j+1))
    rw [show (1:ℝ)-1/2=1/2 by norm_num,mul_one_div,div_self (by positivity)] at h
    exact h.congr_fun (fun i => by rw [pineLaw,pow_add];ring)

def PineTest (f : ℕ → ℝ) := ∀ i, f i ∈ Set.Icc (0:ℝ) 1

lemma pine_test (h : PineTest f) (i : ℕ) : |f i| ≤ 1 := by
  rw [abs_of_nonneg (h i).1]
  exact (h i).2

noncomputable def pineAverage (j : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑' l, pineLaw j l * f l

lemma pine_paid (j : ℕ) (h : PineTest f) : Summable (fun l => pineLaw j l * f l) :=
  Summable.of_nonneg_of_le (fun l => mul_nonneg (pine_nn ..) (h l).1)
    (fun l => mul_le_of_le_one_right (pine_nn ..) (h l).2) (pine_law j).summable

lemma pine_range (j : ℕ) (h : PineTest f) :
    pineAverage j f ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨tsum_nonneg fun l => mul_nonneg (pine_nn ..) (h l).1,?_⟩
  refine le_trans ?_ (pine_law j).tsum_eq.le
  exact Summable.tsum_le_tsum (fun l => mul_le_of_le_one_right
    (pine_nn ..) (h l).2) (pine_paid j h) (pine_law j).summable

/-- Add j independent geometric waiting times, each starting at 1. -/
noncomputable def pineClock (j : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  pineAverage j (fun l => f (j+l+x))

lemma pine_clock_test (j : ℕ) (h : PineTest f) : PineTest (pineClock j f) :=
  fun x => pine_range j (f:=fun l => f (j+l+x)) fun _ => h _

lemma pine_clock_zero (f : ℕ → ℝ) : pineClock 0 f = f := by
  funext x
  simp [pineClock,pineAverage,pineLaw]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_start (j : ℕ) : pineLaw j 0 = (1/2:ℝ)^j := by
  cases j <;> simp [pineLaw]

lemma pine_pascal (j l : ℕ) : 2*pineLaw (j+1) (l+1) = pineLaw j (l+1) + pineLaw (j+1) l := by
  cases j with
  | zero =>
    simp [pineLaw]
    ring
  | succ j =>
    rw [pineLaw,pineLaw,pineLaw,show l+1+(j+1)=(l+j+1)+1 by omega,Nat.choose_succ_succ]
    rw [show l+1+j=l+j+1 by omega,show l+(j+1)=l+j+1 by omega,
      show j+1+(l+1)=j+1+1+l by omega,
      show j+1+1+(l+1)=j+1+1+l+1 by omega,pow_succ]
    push_cast
    ring

lemma pine_first_moment (u : 0 < j) (l : ℕ) :
    (j+(l:ℝ))*pineLaw j l = 2*j*pineLaw (j+1) l := by
  cases j with
  | zero => omega
  | succ j =>
    have h : ((l:ℝ)+j+1)*((l+j).choose j:ℝ) =
        ((l+j+1).choose (j+1):ℝ)*(j+1) := by exact_mod_cast Nat.add_one_mul_choose_eq (l+j) j
    rw [pineLaw,pineLaw,show l+(j+1)=l+j+1 by omega,
      show j+1+1+l=j+1+l+1 by omega,pow_succ _ (j+1+l)]
    push_cast
    linear_combination ((1/2:ℝ)^(j+1+l))*h

theorem pine_clock_step (j : ℕ) (h : PineTest f) (x : ℕ) :
    2*pineClock (j+1) f x = pineClock j f (x+1) + pineClock (j+1) f (x+1) := by
  let G (l : ℕ) := f (j+1+l+x)
  have w : PineTest G := fun _ => h _
  have g : pineClock j f (x+1) = pineAverage j G := by
    unfold pineClock
    congr 1
    funext l
    unfold G
    rw [show j+l+(x+1)=j+1+l+x by omega]
  rw [g,show pineClock (j+1) f x = pineAverage (j+1) G from rfl,
    pineAverage,pineAverage,(pine_paid (j+1) w).tsum_eq_zero_add,
    (pine_paid j w).tsum_eq_zero_add,mul_add]
  have z : 2*(pineLaw (j+1) 0*G 0) = pineLaw j 0*G 0 := by
    rw [pine_start,pine_start,pow_succ]
    ring
  rw [z,add_assoc]
  congr 1
  have b : Summable (fun l => pineLaw (j+1) l * G (l+1)) :=
    pine_paid (j+1) (f:=fun l => G (l+1)) (fun _ => w _)
  have d : pineClock (j+1) f (x+1) = ∑' l, pineLaw (j+1) l * G (l+1) :=
    tsum_congr fun l => by dsimp only [G];rw [show j+1+l+(x+1)=j+1+(l+1)+x by omega]
  rw [d,← tsum_mul_left,← ((summable_nat_add_iff 1).mpr (pine_paid j w)).tsum_add b]
  exact tsum_congr fun l => by rw [← mul_assoc,pine_pascal,add_mul]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_mean (u : 0 < j) : HasSum (fun l : ℕ => (l:ℝ)*pineLaw j l) j := by
  have g := ((pine_law (j+1)).mul_left (2*(j:ℝ))).sub ((pine_law j).mul_left (j:ℝ))
  rw [show 2*(j:ℝ)*1-j*1=j by ring] at g
  exact g.congr_fun (fun l => by rw [← pine_first_moment u];ring)

lemma pine_second (u : 0 < j) :
    HasSum (fun l : ℕ => (l:ℝ)^2*pineLaw j l) ((j:ℝ)^2+2*j) := by
  have g := ((pine_mean (by omega : 0 < j+1)).mul_left (2*(j:ℝ))).sub
    ((pine_mean u).mul_left (j:ℝ))
  rw [show 2*(j:ℝ)*↑(j+1)-j*j=(j:ℝ)^2+2*j by push_cast;ring] at g
  refine g.congr_fun fun l => ?_
  rw [mul_left_comm (2*(j:ℝ)),← pine_first_moment u]
  ring

lemma pine_variance (u : 0 < j) :
    HasSum (fun l : ℕ => ((l:ℝ)-j)^2*pineLaw j l) (2*j) := by
  have g := ((pine_second u).sub ((pine_mean u).mul_left (2*(j:ℝ)))).add
    ((pine_law j).mul_left ((j:ℝ)^2))
  rw [show (j:ℝ)^2+2*j-2*j*j+j^2*1=(2*(j:ℝ)) by ring] at g
  exact g.congr_fun (fun l => by ring)

lemma pine_clock_sum (j x : ℕ) (h : PineTest f) :
    HasSum (fun l => pineLaw j l * f (j+l+x)) (pineClock j f x) :=
  (pine_paid j (f:=fun l => f (j+l+x)) (fun _ => h _)).hasSum

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_unique (u : PineTest f) (v : PineTest F) (e : ∀ x, 2*f x-F₁ x = f (x+1))
    (d : ∀ x, 2*F x-F₁ x = F (x+1)) : f=F := by
  funext x
  have g (i : ℕ) : f (x+i) - F (x+i) = (2:ℝ)^i*(f x - F x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc,← e,← d,pow_succ',mul_assoc,← ih]
      ring
  have w (i : ℕ) : |f x-F x| ≤ (1/2:ℝ)^i := by
    rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm,
      ← abs_of_pos (by positivity : 0 < (2:ℝ)^i),← abs_mul,← g,abs_le]
    constructor <;> linarith [(u (x+i)).1,(u (x+i)).2,(v (x+i)).1,(v (x+i)).2]
  have z := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) w
  exact sub_eq_zero.mp (abs_nonpos_iff.mp z)

theorem pine_compose (h : PineTest f) (i j : ℕ) :
    pineClock i (pineClock j f) = pineClock (i+j) f := by
  induction i with
  | zero => rw [pine_clock_zero,zero_add]
  | succ i ih =>
    rw [Nat.succ_add]
    refine pine_unique (F₁:=fun x => pineClock (i+j) f (x+1))
      (pine_clock_test _ (pine_clock_test _ h)) (pine_clock_test _ h) ?_ ?_
    · intro x
      rw [pine_clock_step i (pine_clock_test j h),ih,add_sub_cancel_left]
    intro x
    rw [pine_clock_step (i+j) h,add_sub_cancel_left]

lemma pine_comm (h : PineTest f) (i j : ℕ) :
    pineClock i (pineClock j f) = pineClock j (pineClock i f) := by
  rw [pine_compose h,pine_compose h,Nat.add_comm]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_law_step (u : 0 < j) (l : ℕ) :
    2*(j:ℝ)*(pineLaw j l - pineLaw (j+1) l) = ((j:ℝ)-l)*pineLaw j l := by
  linarith only [pine_first_moment u l]

lemma pine_dominate (u : 0 < j) (q : k^2 ≤ j) (v : c ∈ Set.Icc (0:ℝ) 1) (l : ℕ) :
    |4*k*j*(pineLaw j l*c - pineLaw (j+1) l*c)| ≤
      ((l:ℝ)-j)^2*pineLaw j l + j*pineLaw j l := by
  have g : (k:ℝ)^2 ≤ j := by exact_mod_cast q
  rw [← sub_mul,show 4*(k:ℝ)*j=(2*k)*(2*j) by ring,mul_assoc (2*(k:ℝ)),
    ← mul_assoc (2*(j:ℝ)),pine_law_step u,abs_mul,abs_mul _ c,abs_mul _ (pineLaw j l),abs_of_nonneg v.1,
    abs_of_nonneg (pine_nn ..),abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ)),← add_mul]
  rw [← mul_assoc,← mul_assoc]
  refine (mul_le_of_le_one_right (by have := pine_nn j l;positivity) v.2).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pine_nn ..)
  nlinarith [sq_nonneg (|(j:ℝ)-l|-k),sq_abs ((j:ℝ)-l)]

/-- Shift the full distribution by one. The bound is uniform over
every test between zero and one and every initial shift. -/
theorem pine_smooth (u : 0 < j) (q : k^2 ≤ j) (h : PineTest f) (x : ℕ) :
    (k:ℝ) * |pineClock (j+1) f x - pineClock (j+1) f (x+1)| ≤ 1 := by
  have w := ((pine_clock_sum j (x+1) h).sub (pine_clock_sum (j+1) x h)).mul_left
    (4*(k:ℝ)*j)
  have g := (pine_variance u).add ((pine_law j).mul_left (j:ℝ))
  have a : |4*(k:ℝ)*j*(pineClock j f (x+1) - pineClock (j+1) f x)| ≤ 2*j+j*1 := by
    refine le_of_tendsto_of_tendsto w.tendsto_sum_nat.abs g.tendsto_sum_nat ?_
    refine Eventually.of_forall fun N => (abs_sum_le_sum_abs ..).trans ?_
    refine sum_le_sum fun l _ => ?_
    rw [show j+l+(x+1)=j+1+l+x by omega]
    exact pine_dominate u q (h _) l
  have z : pineClock (j+1) f x - pineClock (j+1) f (x+1) =
      pineClock j f (x+1) - pineClock (j+1) f x := by linarith [pine_clock_step j h x]
  rw [z]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(k:ℝ)*j)] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(j:ℝ))
  linarith only [a,show 0 ≤ (j:ℝ) by positivity]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_shift (q : k^2 + 2 ≤ j) (h : PineTest f) (x : ℕ) :
    (k:ℝ) * |pineClock j f x - pineClock j f 0| ≤ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (pineClock j f x) _) (by positivity)).trans ?_
    have g : (k:ℝ)*|pineClock j f x - pineClock j f (x+1)| ≤ 1 := by
      cases j with
      | zero => omega
      | succ j => exact pine_smooth (by omega) (by omega) h _
    rw [abs_sub_comm (pineClock j f (x+1))]
    push_cast
    linarith only [ih,g]

lemma pine_clock_mean (u : 0 < j) : HasSum (fun l : ℕ => pineLaw j l * ((j:ℝ)+l)) (2*j) := by
  have v := ((pine_law j).mul_left (j:ℝ)).add (pine_mean u)
  rw [show (j:ℝ)*1+j=2*j by ring] at v
  exact v.congr_fun (fun l => by ring)

lemma pine_stitch (q : k^2+2 ≤ j) (h : PineTest f) (m : ℕ) :
    (k:ℝ)*|pineClock (m+j) f 0 - pineClock j f 0| ≤ 2*m := by
  rcases Nat.eq_zero_or_pos m with rfl|u
  · simp
  rw [← pine_compose h]
  let g := pineClock j f
  have a := (pine_clock_sum m 0 (pine_clock_test j h)).sub ((pine_law m).mul_right (g 0))
  rw [one_mul] at a
  refine le_of_tendsto_of_tendsto (a.tendsto_sum_nat.abs.const_mul (k:ℝ))
    (pine_clock_mean u).tendsto_sum_nat ?_
  refine Eventually.of_forall fun N => ?_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  dsimp only [g]
  rw [Nat.add_zero,← mul_sub,abs_mul,abs_of_nonneg (pine_nn ..),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using pine_shift q h (m+l)) (pine_nn ..)

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

def pineWords (t j : ℕ) :=
  (range (2^t)).filter fun r => Odd r ∧ shortcutOddCount t r = j

lemma pine_add (x : ℕ) (u : 0 < t) (i : ℕ) : Odd (x+2^t*i) ↔ Odd x := by
  cases t with
  | zero => omega
  | succ t =>
    rw [pow_succ',mul_assoc,Nat.odd_iff,Nat.odd_iff,Nat.add_mul_mod_self_left]

lemma pine_children (h : 0 < t) (j : ℕ) (x : ℕ) :
    (if Odd x ∧ shortcutOddCount (t+1) x = j+1 then (1:ℝ) else 0) +
    (if Odd (x+2^t) ∧ shortcutOddCount (t+1) (x+2^t) = j+1 then 1 else 0) =
    (if Odd x ∧ shortcutOddCount t x = j then 1 else 0) +
    (if Odd x ∧ shortcutOddCount t x = j+1 then 1 else 0) := by
  have v := child_parity t x
  have o := pine_add x h 1
  have w := shortcutOddCount_add_pow t x 1
  rw [mul_one] at o w
  rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last,w]
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] x) with e|e
  · have d : shortcutStep^[t] (x+2^t)%2=1 := by omega
    simp only [o,e,d,add_zero,Nat.add_left_inj]
    rw [add_comm]
  have d : shortcutStep^[t] (x+2^t)%2=0 := by omega
  simp only [o,e,d,add_zero,Nat.add_left_inj]

lemma pine_double (u : 0 < t) (j : ℕ) :
    ((pineWords (t+1) (j+1)).card:ℝ) =
      (pineWords t j).card + ((pineWords t (j+1)).card:ℝ) := by
  unfold pineWords
  simp only [← sum_boole,binary_sum (t:=t)]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => pine_children u j x

lemma pine_mono (x : ℕ) : Monotone (fun t => shortcutOddCount t x) :=
  monotone_nat_of_le_succ (fun t => by rw [shortcutOddCount_succ_last];omega)

lemma pine_empty (u : 0 < t) : pineWords t 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x m
  obtain ⟨_,o,h⟩ := mem_filter.mp m
  have z : shortcutOddCount 1 x = 1 := by
    rw [shortcutOddCount_succ_last,Function.iterate_zero_apply,Nat.odd_iff.mp o]
    rfl
  have f := pine_mono x (show 1 ≤ t from u)
  change shortcutOddCount 1 x ≤ shortcutOddCount t x at f
  omega

lemma pine_count (t j : ℕ) : ((pineWords (t+1) (j+1)).card:ℝ) = t.choose j := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero =>
      norm_num [pineWords,show range (2^1) = {0,1} by decide,shortcutOddCount]
      decide
    | succ j =>
      have g : pineWords (0+1) (j+1+1) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x m
        have h : shortcutOddCount 1 x = j+1+1 := (mem_filter.mp m).2.2
        have := shortcutOddCount_le 1 x
        omega
      simp [g]
  | succ t ih =>
    rw [pine_double (by omega),ih]
    cases j with
    | zero => simp [pine_empty (by omega : 0 < t+1)]
    | succ j => rw [ih,Nat.choose_succ_succ,Nat.cast_add]

lemma pine_binomial (u : 0 < j) (l : ℕ) :
    (pineWords (j+l) j).card * (1/2:ℝ)^(j+l) = pineLaw j l := by
  cases j with
  | zero => omega
  | succ j =>
    rw [pineLaw,show j+1+l=l+j+1 by omega,pine_count]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- Among prefixes with j odd departures only one can end at an odd
value. Its length is the exact shortcut duration to this odd row. -/
def PineEnd (b r x : ℕ) := x%2^b = r ∧ Odd (shortcutStep^[b] x)

lemma pine_end_count (w : r ∈ pineWords b j) (m : PineEnd b r x) :
    shortcutOddCount b x = j := by
  rw [← shortcutOddCount_mod_pow b x,m.1]
  exact (mem_filter.mp w).2.2

lemma pine_end_late (w : r ∈ pineWords b j) (m : PineEnd b r x) (q : b < U) :
    j < shortcutOddCount U x := by
  have g : shortcutOddCount (b+1) x ≤ shortcutOddCount U x := pine_mono x q
  rw [shortcutOddCount_succ_last,pine_end_count w m,Nat.odd_iff.mp m.2] at g
  exact g

lemma pine_end_unique (w : r ∈ pineWords b j) (m : PineEnd b r x)
    (w' : a ∈ pineWords U j) (m' : PineEnd U a x) : b=U ∧ r=a := by
  have g : b=U := by
    rcases lt_trichotomy b U with q|q|q
    · exact (ne_of_lt (pine_end_late w m q) (pine_end_count w' m').symm).elim
    · exact q
    exact (ne_of_lt (pine_end_late w' m' q) (pine_end_count w m).symm).elim
  subst U
  exact ⟨rfl,m.1.symm.trans m'.1⟩

noncomputable def pinePiece (S : Finset ℕ) (n K b r : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  if PineEnd b r x then cedarWeight S n K f x else 0

noncomputable def pinePart (S : Finset ℕ) (n K b r : ℕ) (f : ℕ → ℝ) :=
  ∑' x, pinePiece S n K b r f x

lemma cedar_nn (S : Finset ℕ) (n K : ℕ) (h : PineTest f) (x : ℕ) :
    0 ≤ cedarWeight S n K f x := by
  rw [cedarWeight]
  split
  · exact mul_nonneg (birch_nonneg ..) (h _).1
  exact le_rfl

lemma pine_piece_nn (S : Finset ℕ) (n K b r : ℕ) (h : PineTest f) (x : ℕ) :
    0 ≤ pinePiece S n K b r f x := by
  rw [pinePiece]
  split
  · exact cedar_nn _ _ _ h _
  exact le_rfl

lemma pine_piece_sum (S : Finset ℕ) (n K b r : ℕ) (h : PineTest f) :
    Summable (pinePiece S n K b r f) := by
  refine Summable.of_nonneg_of_le (pine_piece_nn S n K b r h) ?_ (cedar_sum S n K (pine_test h))
  intro x
  rw [pinePiece]
  split
  · exact le_rfl
  exact cedar_nn _ _ _ h _

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- The extra interval factor restores the height of the source,
even though we are reading its clock from a smaller endpoint. -/
lemma pine_restore (z : r < 2^b) (w : shortcutOddCount b r = j)
    (u : 0 < t) (v : 2*j ≤ t) (d : 16^t ≤ L) (a : 3^j*K ≤ 2^b*L)
    (e : 2*L ≤ y) (m : y%3^j = shortcutStep^[b] r % 3^j) :
    ∃ x, 0 < x ∧ 2^b*2^t ≤ x ∧ K ≤ x ∧ x%2^b = r ∧ shortcutStep^[b] x = y := by
  have g : shortcutStep^[b] r ≤ 2*3^j := by
    have := willow_edge (p:=0) (b:=b) (r:=r) (by simpa using z)
    simpa [w] using this
  have c := willow_power v
  obtain ⟨i,f,h⟩ := willow_lift u c (by positivity) g (by omega : 2*16^t ≤ y) m
  have z₁ : 2*3^j ≤ L := by
    have H : 2 ≤ 2^t := by have := Nat.lt_two_pow_self (n:=t);omega
    refine le_trans (Nat.mul_le_mul H c) ?_
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (by decide) _).trans d
  have j₁ : L ≤ 3^j*i := by omega
  have k : K ≤ 2^b*i := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^j)
    rw [mul_left_comm]
    exact a.trans (Nat.mul_le_mul_left _ j₁)
  have p := (Nat.mul_le_mul_left (2^b) f).trans (Nat.le_add_left _ r)
  refine ⟨_,lt_of_lt_of_le (by positivity) p,p,k.trans (Nat.le_add_left ..),?_,?_⟩
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z]
  rw [shortcutIterate_add_two_pow_mul,w,h]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_value (S : Finset ℕ) (n : ℕ) (o : Odd x) :
    ashWeight S n x = willow S n x := by
  rw [ashWeight,willow_value]
  by_cases v : AshHit S n x
  · rw [ite_eq_left ⟨o,v⟩,flag_yes v]
  rw [ite_eq_right (fun g => v g.2),flag_no v,zero_div]

lemma pine_word_odd (w : r ∈ pineWords b j) (m : x%2^b=r) : Odd x := by
  obtain ⟨v,o,_⟩ := mem_filter.mp w
  have g : 0 < b := Nat.pos_of_ne_zero fun z => by
    have := mem_range.mp v
    rw [z,pow_zero] at this
    have := o.pos
    omega
  have a : Odd (r + 2^b*(x/2^b)) := (pine_add r g _).mpr o
  rwa [← m,Nat.mod_add_div] at a

lemma pine_pay (s : AshSet S) (v : S ⊆ range (2^t)) (u : 2^b*2^t ≤ x)
    (w : r ∈ pineWords b j) (o : 0 < x)
    (m : x%2^b=r) (l : K ≤ x) (h : PineTest f) (n L : ℕ) :
    (3:ℝ)^j * cedarWeight S n L (fun i => f (b+i)) (shortcutStep^[b] x) ≤
      (2:ℝ)^b * pinePiece S (j+n) K b r f x := by
  by_cases z : Odd (shortcutStep^[b] x) ∧ L ≤ shortcutStep^[b] x ∧
      AshHit S n (shortcutStep^[b] x)
  · obtain ⟨a,d,e⟩ := z
    have g : PineEnd b r x := ⟨m,a⟩
    have k := pine_end_count w g
    have p := willow_pay s v u j k o (p:=0) (r:=r) (by simpa using m) n
    simp only [pow_zero,mul_one,add_zero,willowClass,m,ite_true] at p
    have c : AshHit S (j+n) x := by
      by_contra b₀
      have i := willow_date s v u j k n
      rw [flag_no b₀,flag_yes e] at i
      norm_num at i
    have y := (cedar_clock v u ((ash_date s ..).mp c).1).2
    rw [pinePiece,ite_eq_left g,cedarWeight,cedarWeight,ite_eq_left d,ite_eq_left l,
      pine_value S n a,pine_value S _ (pine_word_odd w m),y,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right p (h _).1
  have g : cedarWeight S n L (fun i => f (b+i)) (shortcutStep^[b] x) = 0 := by
    rw [cedarWeight]
    split
    · rename_i d
      rw [ashWeight,ite_eq_right (fun q => z ⟨q.1,d,q.2⟩),zero_mul]
    rfl
  rw [g,mul_zero]
  exact mul_nonneg (by positivity) (pine_piece_nn S _ _ _ _ h x)

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_finite (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (w : r ∈ pineWords b j) (c : 2*j ≤ t) (d : 16^t ≤ L) (a : 3^j*K ≤ 2^b*L)
    (h : PineTest f) (n M : ℕ) :
    (3:ℝ)^j * (∑ y ∈ range M,
      cedarClass S j (shortcutStep^[b] r % 3^j) n (2*L) (fun i => f (b+i)) y) ≤
      (2:ℝ)^b * pinePart S (j+n) K b r f := by
  let A := (range M).filter (fun y => 2*L ≤ y ∧ y%3^j = shortcutStep^[b] r % 3^j)
  have f₁ (y : ℕ) (m : y ∈ A) := pine_restore (mem_range.mp (mem_filter.mp w).1)
    (mem_filter.mp w).2.2 u c d a (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
  choose! F o k z q i using f₁
  have g : Set.InjOn F A := by
    intro x h y l m
    rw [← i x h,← i y l,m]
  have y := (pine_piece_sum S (j+n) K b r h).sum_le_tsum (A.image F)
    (fun _ _ => pine_piece_nn S _ _ _ _ h _)
  have e : (∑ y ∈ range M, cedarClass S j (shortcutStep^[b] r % 3^j) n (2*L)
      (fun i => f (b+i)) y) =
      ∑ y ∈ A, cedarWeight S n (2*L) (fun i => f (b+i)) y := by
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases v : 2*L ≤ y <;> simp [cedarClass,cedarWeight,v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (2:ℝ)^b))
  rw [sum_image g,e,mul_sum,mul_sum]
  refine sum_le_sum fun x l => ?_
  have p := pine_pay s v (k x l) w (o x l) (q x l) (z x l) h n (2*L)
  rw [i x l] at p
  exact p

lemma pine_share (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (w : r ∈ pineWords b j) (c : 2*j ≤ t) (d : 16^t ≤ L) (a : 3^j*K ≤ 2^b*L)
    (h : PineTest f) (n : ℕ) :
    (3:ℝ)^j * cedarShare S j (shortcutStep^[b] r % 3^j) n (2*L) (fun i => f (b+i)) ≤
      (2:ℝ)^b * pinePart S (j+n) K b r f := by
  have g := cedar_class_sum S j (shortcutStep^[b] r % 3^j) n (2*L)
    (f:=fun i => f (b+i)) (fun _ => pine_test h _)
  exact le_of_tendsto' (g.hasSum.tendsto_sum_nat.const_mul _) (pine_finite s v u w c d a h n)

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_disjoint (S : Finset ℕ) (n K j x : ℕ) (A : Finset ℕ) (h : PineTest f) :
    (∑ l ∈ A, ∑ r ∈ pineWords (j+l) j, pinePiece S n K (j+l) r f x) ≤
      cedarWeight S n K f x := by
  by_cases v : ∃ l ∈ A, ∃ r ∈ pineWords (j+l) j, PineEnd (j+l) r x
  · obtain ⟨l,m,r,w,e⟩ := v
    rw [sum_eq_single_of_mem l m]
    · rw [sum_eq_single_of_mem r w]
      · rw [pinePiece,ite_eq_left e]
      intro a z d
      rw [pinePiece,ite_eq_right (fun g => d (pine_end_unique z g w e).2)]
    intro b _ q
    refine sum_eq_zero fun a z => ?_
    rw [pinePiece,ite_eq_right (fun g => q (Nat.add_left_cancel (pine_end_unique z g w e).1))]
  refine le_trans (le_of_eq ?_) (cedar_nn _ _ _ h _)
  refine sum_eq_zero fun l m => sum_eq_zero fun r w => ?_
  rw [pinePiece,ite_eq_right (fun e => v ⟨l,m,r,w,e⟩)]

lemma pine_parts (S : Finset ℕ) (n K j : ℕ) (A : Finset ℕ) (h : PineTest f) :
    (∑ l ∈ A, ∑ r ∈ pineWords (j+l) j, pinePart S n K (j+l) r f) ≤
      cedarMass S n K f := by
  have v (l : ℕ) (r : ℕ) (_ : r ∈ pineWords (j+l) j) :=
    pine_piece_sum S n K (j+l) r h
  have u (l : ℕ) (_ : l ∈ A) := summable_sum (v l)
  unfold pinePart
  simp_rw [← Summable.tsum_finsetSum (v _)]
  rw [← Summable.tsum_finsetSum u]
  exact (summable_sum u).tsum_le_tsum (fun x => pine_disjoint S n K j x A h)
    (cedar_sum S n K (pine_test h))

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- Pull a full binomial layer of endpoints through a fixed-length
prefix. No hypothesis about the future of a small start. -/
theorem pine_pull (e : 1 < a) (hc : 0 < C) (h : CedarEstimate a D C) (d : 2 ≤ D)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (z : 0 < j) (c : D*j ≤ t) (w : 16^t ≤ L) (α : 3^j*K ≤ 2^(j+l)*L)
    (hf : PineTest f) (n : ℕ) :
    pineLaw j l * (cedarMass S n (2*L) (fun i => f (j+l+i)) - elmTail a C t) ≤
      ∑ r ∈ pineWords (j+l) j, pinePart S (j+n) K (j+l) r f := by
  let G := fun i => f (j+l+i)
  have f₁ (r : ℕ) (m : r ∈ pineWords (j+l) j) :
      (1/2:ℝ)^(j+l) * (cedarMass S n (2*L) G - elmTail a C t) ≤
        pinePart S (j+n) K (j+l) r f := by
    have q := pine_share s v u m ((Nat.mul_le_mul_right _ d).trans c) w α hf n
    have g := (abs_le.mp (cedar_record e hc h s v u c
      (Nat.mod_lt (shortcutStep^[j+l] r) (by positivity)) w n
      (f:=G) (fun _ => pine_test hf _))).1
    rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
    unfold G at *
    linarith only [q,g]
  have y := sum_le_sum f₁
  rw [sum_const,nsmul_eq_mul,← mul_assoc,pine_binomial z] at y
  exact y

lemma pine_sum (e : 1 < a) (hc : 0 < C) (h : CedarEstimate a D C) (d : 2 ≤ D)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (z : 0 < j) (c : D*j ≤ t) (w : 16^t ≤ L) (α : ∀ l ∈ A, 3^j*K ≤ 2^(j+l)*L)
    (hf : PineTest f) (n : ℕ) :
    (∑ l ∈ A, pineLaw j l * cedarMass S n (2*L) (fun i => f (j+l+i))) ≤
      cedarMass S (j+n) K f + elmTail a C t := by
  have g := (sum_le_sum (fun l m => pine_pull e hc h d s v u z c w (α l m) hf n)).trans
    (pine_parts S (j+n) K j A hf)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at g
  have y : ∑ l ∈ A, pineLaw j l ≤ 1 :=
    ((pine_law j).summable.sum_le_tsum A (fun _ _ => pine_nn ..)).trans_eq (pine_law j).tsum_eq
  have i : 0 ≤ elmTail a C t :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => elm_nn _ hc.le _)
  linarith only [g,mul_le_of_le_one_left i y]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_mass_nn (S : Finset ℕ) (n K : ℕ) (h : PineTest f) :
    0 ≤ cedarMass S n K f := tsum_nonneg fun _ => cedar_nn S n K h _

lemma pine_mass_le (S : Finset ℕ) (n K : ℕ) (h : PineTest f) :
    cedarMass S n K f ≤ harmonicLevel S n :=
  Summable.tsum_le_tsum (fun x => (le_abs_self _).trans (cedar_bound S n K (pine_test h) x))
    (cedar_sum S n K (pine_test h)) (harmonic_summable S n)

lemma pine_shift_test (h : PineTest f) (j l : ℕ) : PineTest (fun i => f (j+l+i)) :=
  fun _ => h _

noncomputable def pinePortion (S : Finset ℕ) (n K j : ℕ) (f : ℕ → ℝ) (l : ℕ) :=
  pineLaw j l * cedarMass S n K (fun i => f (j+l+i))

lemma pine_portion_nn (S : Finset ℕ) (n K j : ℕ) (h : PineTest f) (l : ℕ) :
    0 ≤ pinePortion S n K j f l :=
  mul_nonneg (pine_nn ..) (pine_mass_nn S n K (pine_shift_test h j l))

theorem pine_average (S : Finset ℕ) (n K j : ℕ) (h : PineTest f) :
    HasSum (pinePortion S n K j f) (cedarMass S n K (pineClock j f)) := by
  let G (p : ℕ × ℕ) := pineLaw j p.1 *
    cedarWeight S n K (fun i => f (j+p.1+i)) p.2
  have v (l : ℕ) : Summable (fun x => G (l,x)) :=
    (cedar_sum S n K (f:=fun i => f (j+l+i)) (fun _ => pine_test h _)).mul_left (pineLaw j l)
  have g : Summable (pinePortion S n K j f) := by
    refine Summable.of_nonneg_of_le (pine_portion_nn S n K j h) ?_
      ((pine_law j).summable.mul_right (harmonicLevel S n))
    intro l
    rw [pinePortion]
    exact mul_le_mul_of_nonneg_left (pine_mass_le S n K (pine_shift_test h j l)) (pine_nn j l)
  have a (l : ℕ) : ∑' x, G (l,x) = pinePortion S n K j f l := by
    dsimp only [G,pinePortion,cedarMass]
    rw [tsum_mul_left]
  have z : Summable G := by
    apply (summable_prod_of_nonneg (f:=G) (fun p =>
      mul_nonneg (pine_nn j p.1) (cedar_nn S n K (pine_shift_test h j p.1) p.2))).mpr
    exact ⟨v,g.congr fun l => (a l).symm⟩
  have b (x : ℕ) : ∑' l, G (l,x) = cedarWeight S n K (pineClock j f) x := by
    by_cases w : K ≤ x
    · simp only [G,cedarWeight,w,ite_true,pineClock,pineAverage]
      rw [← tsum_mul_left]
      exact tsum_congr fun l => by ring
    simp [G,cedarWeight,w]
  have y : ∑' l, pinePortion S n K j f l = cedarMass S n K (pineClock j f) := by
    simp_rw [← a]
    rw [← z.tsum_prod,← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) G]
    change (∑' p : ℕ×ℕ, G p.swap) = _
    rw [z.prod_symm.tsum_prod]
    exact tsum_congr b
  rw [← y]
  exact g.hasSum

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- The fair duration is less than 7j/4 only on a small submass.
The estimate is used even if a test depends on the exact duration. -/
lemma pine_unusual (u : 0 < j) (h : PineTest f) (g : harmonicLevel S n ≤ C)
    (hc : 0 ≤ C) (m : 4*l < 3*j) (K : ℕ) :
    pinePortion S n K j f l ≤
      (16*C/(j:ℝ)^2) * (((l:ℝ)-j)^2 * pineLaw j l) := by
  have v : (4:ℝ)*l ≤ 3*j := by exact_mod_cast m.le
  have q : (j:ℝ)^2 ≤ 16*((l:ℝ)-j)^2 := by
    have := pow_le_pow_left₀ (show 0 ≤ (j:ℝ) by positivity)
      (show (j:ℝ) ≤ 4*((j:ℝ)-l) by linarith) 2
    linarith
  refine (mul_le_mul_of_nonneg_left ((pine_mass_le S n K (pine_shift_test h j l)).trans g)
    (pine_nn ..)).trans ?_
  have e := mul_le_mul_of_nonneg_right q (mul_nonneg (pine_nn j l) hc)
  field_simp
  linarith

lemma pine_fair (e : 1 < a) (hc : 0 < C) (h : CedarEstimate a D C) (d : 2 ≤ D)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (z : 0 < j) (c : D*j ≤ t) (w : 16^t ≤ L) (α : ∀ l, 3*j ≤ 4*l → 3^j*K ≤ 2^(j+l)*L)
    (hf : PineTest f) (g : harmonicLevel S n ≤ a₁) (ha : 0 ≤ a₁) :
    cedarMass S n (2*L) (pineClock j f) ≤
      cedarMass S (j+n) K f + elmTail a C t + 32*a₁/j := by
  have v₁ := (pine_variance z).mul_left (16*a₁/(j:ℝ)^2)
  have q : (16*a₁/(j:ℝ)^2)*(2*j) = 32*a₁/j := by field_simp;ring
  rw [q] at v₁
  refine le_of_tendsto' (pine_average S n (2*L) j hf).tendsto_sum_nat fun N => ?_
  let A := (range N).filter (fun l => 3*j ≤ 4*l)
  let B := (range N).filter (fun l => ¬3*j ≤ 4*l)
  have m := pine_sum e hc h d s v u z c w
    (A:=A) (fun l y => α l (mem_filter.mp y).2) hf n
  have p := v₁.summable.sum_le_tsum B (fun _ _ =>
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (pine_nn ..)))
  rw [v₁.tsum_eq] at p
  rw [← sum_filter_add_sum_filter_not (s:=range N) (fun l => 3*j ≤ 4*l)]
  refine add_le_add m ((sum_le_sum ?_).trans p)
  exact fun l y => pine_unusual z hf g ha (lt_of_not_ge (mem_filter.mp y).2) (2*L)

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- Height cutoff at generation n. -/
def pineBase (n : ℕ) := 16^(n/1024)

lemma pine_scale (u : 64 ≤ j) (v : 3*j ≤ 4*l) (n : ℕ) :
    3^j*(2*pineBase (j+n)) ≤ 2^(j+l)*pineBase n := by
  unfold pineBase
  have g : (3^j)^5 ≤ 2^(8*j) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow (2:ℕ),mul_pow (2^(j+l))]
  refine (Nat.mul_le_mul_right _ g).trans ?_
  simp only [show (16:ℕ)=2^4 by rfl,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

lemma pine_base_count (s : AshSet S) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, birchSmall S (4*(n/1024)+1) n < ε := by
  obtain ⟨B,h⟩ := birch_late s e
  filter_upwards [eventually_ge_atTop (4*B + 1024)] with n g
  exact h _ _ (by omega)

lemma pine_cost_sum (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, (t:ℝ)*elmTail 4 C t ≤ B := by
  let F (i : ℕ) := (i:ℝ)*elmRate 4 C i
  have w (i : ℕ) : 0 ≤ F i := mul_nonneg (by positivity) (elm_nn 4 hc i)
  have f : Summable F := birch_weighted C
  refine ⟨26 * ∑' i, F i,mul_nonneg (by norm_num) (tsum_nonneg w),fun t => ?_⟩
  have z : Summable (fun i => elmRate 4 C (i+t)) :=
    (summable_nat_add_iff t).mpr (elm_rate_sum (by decide) C)
  have q : ∑' i, F (i+t) ≤ ∑' i, F i := by
    rw [← f.sum_add_tsum_nat_add t]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => w _)
  rw [elmTail,mul_left_comm,← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ q) (by norm_num)
  simp_rw [Nat.add_comm t]
  refine (z.mul_left (t:ℝ)).tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff t).mpr f)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) (elm_nn 4 hc _)

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- In a high part of a first-arrival generation keep both clocks.
A test is read in the shortcut clock and the index counts odd steps. -/
noncomputable def pineHigh (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) :=
  cedarMass S n (2*pineBase n) f

lemma pine_ceiling (s : AshSet S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, harmonicLevel S n ≤ B := by
  obtain ⟨ρ,_,g⟩ := harmonic_law s
  obtain ⟨B,h⟩ := g.bddAbove_range
  exact ⟨max 0 B,le_max_left ..,fun n => (h (Set.mem_range_self n)).trans (le_max_right ..)⟩

theorem pine_advance (s : AshSet S) :
    ∃ (Q I : ℕ) (B : ℝ), 1 ≤ Q ∧ 0 < I ∧ 0 ≤ B ∧
      ∀ j n : ℕ, I ≤ j → Q*j ≤ n →
      ∀ f : ℕ → ℝ, PineTest f →
      pineHigh S n (pineClock j f) ≤ pineHigh S (j+n) f + B/j := by
  obtain ⟨D,C,d,hc,h⟩ := cedar_estimate 4
  obtain ⟨A,z,g⟩ := pine_cost_sum hc.le
  obtain ⟨V,u,w⟩ := pine_ceiling s
  obtain ⟨R,l⟩ := exists_nat_subset_range S
  refine ⟨1024*D,64+R,A+32*V,by omega,by omega,by positivity,fun j n a b f hf => ?_⟩
  let t := D*j
  have y : j ≤ t := Nat.le_mul_of_pos_left j (by omega)
  have p : 0 < j := by omega
  have q : S ⊆ range (2^t) :=
    l.trans (range_mono (by have := Nat.lt_two_pow_self (n:=t);omega))
  have r : 16^t ≤ pineBase n := by
    refine Nat.pow_le_pow_right (by decide) ?_
    rw [Nat.mul_assoc] at b
    unfold t
    omega
  have i : 0 ≤ elmTail 4 C t :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => elm_nn _ hc.le _)
  have E : elmTail 4 C t ≤ A/j := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast y) i).trans (g t)
  have x := pine_fair (by decide) hc h d s q (by omega) p le_rfl r
    (fun l m => pine_scale (by omega : 64 ≤ j) m n) hf (w n) u
  unfold pineHigh
  rw [add_div]
  linarith only [x,E]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_price (z : 0 ≤ c) (p : 0 < j) (v : 0 < m) (q : j+m ≤ K*j) :
    c/j + (K:ℝ)^2*c/(↑(j+m):ℝ) ≤ (K:ℝ)^2*c/m := by
  have g : ((j:ℝ)+m)*m ≤ K^2*(j:ℝ)^2 := by
    have u : (j:ℝ)+m ≤ K*j := by exact_mod_cast q
    rw [← mul_pow,pow_two]
    exact mul_le_mul u (by linarith) (by positivity) (by positivity)
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right g z]

lemma pine_split (q : 1 ≤ D) (u : 0 < U)
    (y : (D+1)*U ≤ N) (t : 2*N ≤ n) :
    ∃ j m : ℕ, n=j+m ∧ N ≤ m ∧ U ≤ j ∧ D*j ≤ m ∧ j+m ≤ 2*(D+1)*j := by
  let j := n/(D+1)
  have a : U ≤ j := (Nat.le_div_iff_mul_le (by omega : 0 < D+1)).mpr
    (by rw [Nat.mul_comm];omega)
  have b : (D+1)*j ≤ n := Nat.mul_div_le ..
  have r : n%(D+1) < D+1 := Nat.mod_lt _ (by omega)
  have g : n%(D+1)+(D+1)*j=n := Nat.mod_add_div ..
  have p := Nat.le_mul_of_pos_right (D+1) (show 0 < j by omega)
  have w := Nat.le_mul_of_pos_left j (by omega : 0 < D)
  refine ⟨j,n-j,?_⟩
  rw [Nat.mul_assoc]
  rw [Nat.add_mul,one_mul] at g p b ⊢
  omega

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

/-- Start at a fixed terminal band [M,2M) and compare at arbitrary
later generations. The sum of the errors is bounded independently
of how many stages are used. -/
theorem pine_cascade (s : AshSet S) :
    ∃ (L : ℕ) (B : ℝ), 0 < L ∧ 0 ≤ B ∧
      ∀ M ≥ L, ∀ n ≥ M, ∃ m ∈ Ico M (2*M), m ≤ n ∧
        ∀ f : ℕ → ℝ, PineTest f →
          pineHigh S m (pineClock (n-m) f) + B/n ≤ pineHigh S n f + B/m := by
  obtain ⟨Q,I,A,q,u,z,g⟩ := pine_advance s
  let B : ℝ := ((↑(2*(Q+1)) : ℝ)^2)*A
  refine ⟨(Q+1)*I,B,by positivity,by unfold B;positivity,fun M l n r => ?_⟩
  have P : 0 < M := lt_of_lt_of_le (by positivity) l
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n (2*M) with v|v
    · exact ⟨n,mem_Ico.mpr ⟨r,v⟩,le_rfl,fun f _ => by rw [Nat.sub_self,pine_clock_zero]⟩
    obtain ⟨j,b,rfl,y,a,h,d⟩ := pine_split q u l v
    have e : 0 < j := u.trans_le a
    obtain ⟨m,w,p,f⟩ := ih b (by omega) y
    refine ⟨m,w,by omega,fun F hF => ?_⟩
    have t := f (pineClock j F) (pine_clock_test j hF)
    rw [pine_compose hF,show b-m+j=j+b-m by omega] at t
    have i : A/j + B/(↑(j+b):ℝ) ≤ B/b := pine_price z e (P.trans_le y) d
    linarith only [i,t,g j b a h F hF]

lemma pine_reserve (s : AshSet S) (e : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ n ≥ M, ∃ m ∈ Ico M (2*M), m ≤ n ∧
      ∀ f : ℕ → ℝ, PineTest f → pineHigh S m (pineClock (n-m) f) ≤ pineHigh S n f + ε := by
  obtain ⟨L,B,g,h,w⟩ := pine_cascade s
  obtain ⟨N,l⟩ := exists_nat_gt (B/ε)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop N] with M u q
  intro n v
  obtain ⟨m,y,a,d⟩ := w M u n v
  have z : 0 < m := (g.trans_le u).trans_le (mem_Ico.mp y).1
  have t : B/(m:ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ e]
    exact l.le.trans (by exact_mod_cast q.trans (mem_Ico.mp y).1)
  exact ⟨m,y,a,fun f hf => by linarith only [d f hf,t,show 0 ≤ B/n by positivity]⟩

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_time_smooth (m x : ℕ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, PineTest f →
      pineClock n f 0 ≤ pineClock (n-m) f x + ε := by
  obtain ⟨k,g⟩ := exists_nat_gt ((2*(m:ℝ)+x)/ε)
  have p : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) g
  rw [div_lt_iff₀ e] at g
  filter_upwards [eventually_ge_atTop (m+k^2+2)] with n a
  intro f h
  have v := pine_shift (by omega : k^2 + 2 ≤ n-m) h x
  have w := pine_stitch (by omega : k^2+2 ≤ n-m) h m
  rw [Nat.add_sub_of_le (by omega : m ≤ n)] at w
  have y := mul_le_mul_of_nonneg_left (le_abs_self (pineClock n f 0 - pineClock (n-m) f 0)) p.le
  have z := mul_le_mul_of_nonneg_left (neg_le_abs (pineClock (n-m) f x - pineClock (n-m) f 0)) p.le
  apply le_of_mul_le_mul_left _ p
  linarith only [g,w,y,v,z]

lemma pine_one : PineTest (fun _ => 1) := fun _ => ⟨zero_le_one,le_rfl⟩

lemma pine_weight_eq (S : Finset ℕ) (n K x : ℕ) (f : ℕ → ℝ) :
    cedarWeight S n K f x =
      cedarWeight S n K (fun _ => 1) x * f (cedarTime S x) := by
  rw [cedarWeight,cedarWeight]
  split <;> simp

lemma pine_at_start (S : Finset ℕ) (m K x : ℕ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, PineTest f →
      cedarWeight S m K (fun _ => 1) x * pineClock n f 0 ≤
      cedarWeight S m K (pineClock (n-m) f) x + ε := by
  let c := cedarWeight S m K (fun _ => 1) x
  have z : 0 ≤ c := cedar_nn _ _ _ pine_one _
  have g : c*(ε/(c+1)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [pine_time_smooth m (cedarTime S x) (show 0 < ε/(c+1) by positivity)] with n u
  intro f h
  rw [pine_weight_eq S m K x (pineClock _ _)]
  exact (mul_le_mul_of_nonneg_left (u f h) z).trans (by rw [mul_add];exact add_le_add le_rfl g)

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_terminal (S : Finset ℕ) (m K : ℕ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, PineTest f →
      cedarMass S m K (fun _ => 1)*pineClock n f 0 ≤
      cedarMass S m K (pineClock (n-m) f) + ε := by
  let G := cedarWeight S m K (fun _ => 1)
  have t : Tendsto (fun N => ∑ x ∈ range N, G x) atTop
      (𝓝 (cedarMass S m K (fun _ => 1))) :=
    (cedar_sum S m K (pine_test pine_one)).hasSum.tendsto_sum_nat
  obtain ⟨R,a⟩ := (t.eventually (lt_mem_nhds (sub_lt_self _ (half_pos e)))).exists
  let u := ε/2/((R:ℝ)+1)
  have g : (R:ℝ)*u ≤ ε/2 := by
    unfold u
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have v := (eventually_all_finset (range R)).mpr
    (fun x _ => pine_at_start S m K x (show 0 < u by unfold u;positivity))
  filter_upwards [v] with n q
  intro f h
  have y := sum_le_sum (s:=range R) (fun x z => q x z f h)
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at y
  have w := (cedar_sum S m K (pine_test (pine_clock_test (n-m) h))).sum_le_tsum (range R)
    (fun x _ => cedar_nn S m K (pine_clock_test _ h) x)
  obtain ⟨l,r⟩ := pine_clock_test n h 0
  have z := mul_le_mul_of_nonneg_right a.le l
  have x := mul_le_of_le_one_right (half_pos e).le r
  unfold G cedarMass at *
  linarith only [w,x,y,z,g]

lemma pine_low (S : Finset ℕ) (n : ℕ) :
    harmonicLevel S n - pineHigh S n (fun _ => 1) = birchSmall S (4*(n/1024)+1) n := by
  let A := 2*pineBase n
  have v := cedar_sum S n A (pine_test pine_one)
  rw [pineHigh,harmonicLevel,cedarMass,birchSmall,birch_height]
  change ((∑' x, ashWeight S n x) - ∑' x, cedarWeight S n A (fun _ => 1) x) =
    ∑ x ∈ range A, ashWeight S n x
  rw [← (harmonic_summable S n).tsum_sub v,tsum_eq_sum (s:=range A)]
  · exact sum_congr rfl fun x h => by rw [cedarWeight,ite_eq_right
      (not_le.mpr (mem_range.mp h)),sub_zero]
  intro x h
  rw [cedarWeight,ite_eq_left (not_lt.mp (mt mem_range.mpr h)),mul_one,sub_self]

lemma pine_high_limit (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (fun n => pineHigh S n (fun _ => 1)) atTop (𝓝 (scale*ρ)) := by
  have g : Tendsto (fun n => birchSmall S (4*(n/1024)+1) n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [pine_base_count s e] with n h
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (birch_small_nn ..)]
  have z := (harmonic_limit s v).sub g
  rw [sub_zero] at z
  exact z.congr fun n => by rw [← pine_low,sub_sub_cancel]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_all (S : Finset ℕ) (n : ℕ) (h : PineTest f) :
    pineHigh S n f ≤ cedarMass S n 0 f := by
  refine Summable.tsum_le_tsum ?_ (cedar_sum S n (2*pineBase n) (pine_test h))
    (cedar_sum S n 0 (pine_test h))
  intro x
  rw [cedarWeight,cedarWeight,ite_eq_left (Nat.zero_le _)]
  split
  · exact le_rfl
  exact mul_nonneg (birch_nonneg ..) (h _).1

theorem pine_lower (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, PineTest f →
      scale*ρ*pineClock n f 0 ≤ cedarMass S n 0 f + ε := by
  have a : 0 < ε/3 := by positivity
  have z : ∀ᶠ M : ℕ in atTop, ∀ m ≥ M, scale*ρ-ε/3 < pineHigh S m (fun _ => 1) := by
    obtain ⟨N,l⟩ := eventually_atTop.1 ((pine_high_limit s v).eventually
      (lt_mem_nhds (sub_lt_self _ a)))
    exact (eventually_ge_atTop N).mono fun _ d _ b => l _ (d.trans b)
  obtain ⟨M,w,g⟩ := ((pine_reserve s a).and z).exists
  have r := (eventually_all_finset (Ico M (2*M))).mpr fun m _ =>
    pine_terminal S m (2*pineBase m) a
  filter_upwards [eventually_ge_atTop M,r] with n q b
  intro f h
  obtain ⟨m,y,_,d⟩ := w n q
  obtain ⟨l,u⟩ := pine_clock_test n h 0
  have p := mul_le_mul_of_nonneg_right (g m (mem_Ico.mp y).1).le l
  have c := b m y f h
  change pineHigh S m (fun _ => 1)*pineClock n f 0 ≤
    pineHigh S m (pineClock (n-m) f) + ε/3 at c
  linarith only [c,p,d f h,pine_all S n h,mul_le_of_le_one_right a.le u]

end CollatzConjecture.Ceiling.HarmonicClockLaw

namespace CollatzConjecture.Ceiling.HarmonicClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions TritCollision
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

lemma pine_opposite (h : PineTest f) : PineTest (fun i => 1-f i) :=
  fun i => ⟨sub_nonneg.mpr (h i).2,sub_le_self _ (h i).1⟩

lemma pine_complement (j : ℕ) (h : PineTest f) :
    pineClock j (fun i => 1-f i) 0 = 1 - pineClock j f 0 := by
  refine HasSum.unique (pine_clock_sum j 0 (pine_opposite h)) ?_
  exact ((pine_law j).sub (pine_clock_sum j 0 h)).congr_fun fun l => by ring

lemma pine_balance (S : Finset ℕ) (n : ℕ) (h : PineTest f) :
    cedarMass S n 0 (fun i => 1-f i) = harmonicLevel S n - cedarMass S n 0 f := by
  rw [harmonicLevel,cedarMass,cedarMass,← (harmonic_summable S n).tsum_sub
    (cedar_sum S n 0 (pine_test h))]
  refine tsum_congr fun x => ?_
  simp only [cedarWeight,Nat.zero_le,ite_true]
  ring

/-- The fair negative binomial law for the full shortcut clock
at an exact first-arrival generation. Tests can vary with n. -/
theorem harmonic_clock_tv (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, PineTest f →
      |cedarMass S n 0 f - scale*ρ*pineClock n f 0| < ε := by
  have a : 0 < ε/3 := by positivity
  filter_upwards [pine_lower s v a, (harmonic_limit s v).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ a))] with n q b
  intro f h
  have u := q _ (pine_opposite h)
  rw [pine_balance S n h,pine_complement n h] at u
  rw [abs_lt]
  constructor <;> linarith only [e,b,q f h,u]

/-- At time n, l extra even steps have mass (n+l-1 choose n-1)/2^(n+l).
The common prefactor is lambda times the density of visiting S. -/
theorem harmonic_clock_law (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, PineTest f →
      |(∑' x, ashWeight S (n+1) x * f (cedarTime S x)) -
        scale*ρ*(∑' l, ((l+n).choose n:ℝ)*(1/2:ℝ)^(n+1+l)*f (n+1+l))| < ε := by
  have w : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [w.eventually (harmonic_clock_tv s v e)] with n q
  intro f h
  simpa only [cedarMass,cedarWeight,Nat.zero_le,ite_true,pineClock,pineAverage,pineLaw,
    Nat.add_zero] using q f h

end CollatzConjecture.Ceiling.HarmonicClockLaw
