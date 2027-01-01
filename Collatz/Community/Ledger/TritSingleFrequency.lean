import Collatz.Community.Ledger.TritScheduledMoments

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
# One prescribed frequency at the two scheduled tables

For n>0 put m=slotFrequency n, determined by n alone, 1<=m<=n^2.
Let Z be chordRaw from TritRawMoments and put
    F(n) = |Z(n^2+n,m)-Z(n^2,m)| / n,  F(0)=0.

* slot_test. All orbits are bounded iff F tends to zero.
  Equivalently the lower limit of its arithmetic means is zero.
* slot_proportion. If any trajectory escapes, F exceeds
  netLimit/8 on a set of positive lower natural density.
* slot_misses. In that case there is a fixed block length P such
  that the indices a of blocks [aP,(a+1)P) with no such reading
  have summable 1/(a+1).

The schedule uses the exponent v of 2 in n, b=floor(sqrt(v)),
d=v-b^2+1, P=2^((b+1)^2) and E the next strictly larger
multiple of P. For L=16*(b+1)*E choose the least positive q<=L
with distance of q log_2(3) to an integer at most 1/(L+1).
Use min(n^2,q*d). The proof assigns the b+1 useful multipliers
to positions having their designated exponent of 2. Thus the
same denominator is used throughout these positions in a block.
One variation estimate from TritScheduledMoments controls the
whole block. The test also applies to the clipped statistic.

There is no upper bound proving the required zero lower limit
and no exclusion of any extra cycle.
-/

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- For block type b there are b+1 useful positions. The family of
all block types is allocated disjointly using the exponent of two. -/
def slotSize (b : ℕ) := 2 ^ ((b+1)^2)
def slotStart (b a : ℕ) := a * slotSize b
def slotEnd (b a : ℕ) := (a+1) * slotSize b
def slotAt (b a i : ℕ) := slotStart b a + 2^(b^2+i)

lemma slot_size (b : ℕ) : 0 < slotSize b := by unfold slotSize;positivity
lemma slot_end_pos (b a : ℕ) : 0 < slotEnd b a := Nat.mul_pos (Nat.succ_pos a) (slot_size _)

lemma slot_range (a : ℕ) (u : i ≤ b) :
    slotStart b a ≤ slotAt b a i ∧ slotAt b a i < slotEnd b a := by
  have t : 2^(b^2+i) < slotSize b := Nat.pow_lt_pow_right (by decide)
    (by nlinarith : b^2+i < (b+1)^2)
  rw [slotAt,slotEnd,Nat.succ_mul,slotStart]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left t _⟩

lemma slot_order (a : ℕ) (u : i ≤ b) :
    multiplicity 2 (slotAt b a i) = b^2+i := by
  let t := b^2+i
  have g : 2^(t+1) ∣ slotStart b a := dvd_mul_of_dvd_right
    (Nat.pow_dvd_pow _ (show t+1 ≤ (b+1)^2 by unfold t; nlinarith)) _
  have f : 2^t ∣ slotStart b a := dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ t)) g
  refine multiplicity_eq_of_dvd_of_not_dvd (dvd_add f (dvd_refl _)) ?_
  intro r
  have d : 2^(t+1) ∣ (2:ℕ)^t := (Nat.dvd_add_right g).mp r
  exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self t)))
    (Nat.le_of_dvd (by positivity) d)

lemma slot_sqrt (u : i ≤ b) : Nat.sqrt (b^2+i) = b := by
  have g := Nat.sqrt_le (b^2+i)
  have f := Nat.lt_succ_sqrt (b^2+i)
  rcases lt_trichotomy (Nat.sqrt (b^2+i)) b with h|h|h
  · have j := Nat.mul_self_le_mul_self (show Nat.sqrt (b^2+i)+1 ≤ b by omega)
    nlinarith
  · exact h
  have j := Nat.mul_self_le_mul_self (show b+1 ≤ Nat.sqrt (b^2+i) by omega)
  nlinarith

end CollatzConjecture.Ceiling.TritSingleFrequency

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma slot_parameter (b a : ℕ) : 0 < 16*(b+1)*slotEnd b a :=
  Nat.mul_pos (by positivity) (slot_end_pos ..)

/-- Least q up to L=16*(b+1)*slotEnd b a with
distance of q log_2(3) to an integer at most 1/(L+1). -/
noncomputable def slotQ (b a : ℕ) :=
  Nat.find (Real.exists_nat_abs_mul_sub_round_le (Real.log 3 / Real.log 2) (slot_parameter b a))

lemma slot_q_range (b a : ℕ) :
    0 < slotQ b a ∧ slotQ b a ≤ 16*(b+1)*slotEnd b a ∧
    ∀ r ≤ (b+1)*slotEnd b a, ‖(prism 3:ℂ)^(slotQ b a*r) - 1‖ ≤ (1:ℝ)/2 := by
  obtain ⟨h,g,j⟩ := Nat.find_spec
    (Real.exists_nat_abs_mul_sub_round_le (Real.log 3 / Real.log 2) (slot_parameter b a))
  refine ⟨h,g,fun r e => ?_⟩
  have v : (r:ℝ) ≤ ((b+1:ℕ):ℝ)*(slotEnd b a:ℝ) := by exact_mod_cast e
  unfold slotQ
  refine le_trans (prism_dilate _ r _) ((mul_le_mul
    (mul_le_mul j v (by positivity) (by positivity))
    (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) (by positivity) (by positivity)).trans ?_)
  push_cast
  field_simp
  linarith

/-- One positive frequency for each positive n. It depends only
on n, never on a row or on a trajectory. -/
noncomputable def slotFrequency (n : ℕ) :=
  let v := multiplicity 2 n
  let b := Nat.sqrt v
  min (n^2) (slotQ b (n / slotSize b) * (v-b^2+1))

lemma slot_frequency_pos (u : 0 < n) : 0 < slotFrequency n := by
  unfold slotFrequency
  dsimp only
  exact lt_min (by positivity) (Nat.mul_pos (slot_q_range ..).1 (Nat.succ_pos _))

lemma slot_frequency_le (n : ℕ) : slotFrequency n ≤ n^2 := min_le_left .. 

lemma slot_frequency (a : ℕ) (u : i ≤ b) :
    slotFrequency (slotAt b a i) =
      min ((slotAt b a i)^2) (slotQ b a * (i+1)) := by
  have v := slot_range a u
  have h : slotAt b a i / slotSize b = a := Nat.div_eq_of_lt_le v.1 v.2
  simp only [slotFrequency,slot_order a u,slot_sqrt u,h,Nat.add_sub_cancel_left]

end CollatzConjecture.Ceiling.TritSingleFrequency

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

def slotFactor (b : ℕ) := 16*(b+1)*(b+1)

lemma slot_factor_pos (b : ℕ) : 0 < slotFactor b := by unfold slotFactor;positivity

lemma slot_start (b a : ℕ) : a ≤ slotStart b a :=
  Nat.le_mul_of_pos_right _ (slot_size _)

lemma slot_end (b : ℕ) (u : 0 < a) : slotEnd b a ≤ 2*slotStart b a := by
  rw [slotStart,slotEnd,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

lemma slot_bound (a : ℕ) (u : i ≤ b) :
    slotQ b a * (i+1) ≤ slotFactor b * slotEnd b a := by
  refine (Nat.mul_le_mul (slot_q_range b a).2.1 (Nat.succ_le_succ u)).trans_eq ?_
  unfold slotFactor
  rw [Nat.succ_eq_add_one]
  ring

lemma slot_exact (v : 2*slotFactor b ≤ a) (u : i ≤ b) :
    slotFrequency (slotAt b a i) = slotQ b a * (i+1) := by
  have t := slot_factor_pos b
  have e := (slot_start b a).trans (slot_range a u).1
  have g : slotEnd b a ≤ 2*slotAt b a i :=
    (slot_end b (by omega)).trans (Nat.mul_le_mul_left _ (slot_range a u).1)
  rw [slot_frequency _ u,min_eq_right]
  refine (slot_bound _ u).trans ((Nat.mul_le_mul_left _ g).trans ?_)
  rw [← Nat.mul_assoc,Nat.mul_comm (slotFactor b),sq]
  exact Nat.mul_le_mul_right _ (v.trans e)

lemma slot_arc (a : ℕ) (u : i ≤ b) :
    (slotAt b a i:ℝ)/2 ≤ ‖prismArc (slotQ b a * (i+1)) (slotAt b a i)‖ := by
  apply prism_arc_size
  intro j h
  rw [Nat.mul_assoc]
  exact (slot_q_range b a).2.2 _ (Nat.mul_le_mul (Nat.succ_le_succ u)
    (h.trans (slot_range a u).2).le)

end CollatzConjecture.Ceiling.TritSingleFrequency

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def slotCost (b a : ℕ) := strideCost ((slotStart b a)^2)
noncomputable def slotLoss (b a : ℕ) := slotCost b a - slotCost b (a+1)

lemma slot_loss_nn (b a : ℕ) : 0 ≤ slotLoss b a := by
  apply sub_nonneg.mpr
  apply stride_cost
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ a)) _

lemma slot_loss_sum (b : ℕ) : Summable (slotLoss b) := by
  refine summable_of_sum_range_le (c:=slotCost b 0) (slot_loss_nn b) fun N => ?_
  have t := sum_range_sub (slotCost b) N
  rw [sum_sub_distrib] at t
  have v : 0 ≤ slotCost b N := tsum_nonneg fun x =>
    mul_nonneg (stride_pos _ _).le (norm_nonneg _)
  unfold slotLoss
  rw [sum_sub_distrib]
  linarith

lemma slot_cost_le (u : (slotStart b a)^2 ≤ k) (v : j ≤ (slotEnd b a)^2) :
    strideCost k - strideCost j ≤ slotLoss b a :=
  sub_le_sub (stride_cost u) (stride_cost v)

lemma slot_charge_le (u : (slotStart b a)^2 ≤ k) (v : j ≤ (slotEnd b a)^2)
    (w : k ≤ j) (h : m ≤ slotFactor b * slotEnd b a)
    (g : (slotEnd b a:ℝ)*slotLoss b a ≤ C/(strideRate*slotFactor b)) :
    strideRate*m*(strideCost k-strideCost j) ≤ C := by
  have f := slot_factor_pos b
  have d := stride_rate_pos
  have r : (m:ℝ) ≤ slotFactor b * (slotEnd b a:ℝ) := by exact_mod_cast h
  have y := (le_div_iff₀ (by positivity : 0 < strideRate*slotFactor b)).mp g
  refine (mul_le_mul (mul_le_mul_of_nonneg_left r d.le) (slot_cost_le u v)
    (sub_nonneg.mpr (stride_cost w)) (by positivity)).trans ?_
  linarith only [y]

end CollatzConjecture.Ceiling.TritSingleFrequency

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def slotReading (Z : ℕ → ℕ → ℂ) (n : ℕ) :=
  ‖strideSpan Z n (slotFrequency n)‖ / n

lemma slot_nn (Z : ℕ → ℕ → ℂ) (n : ℕ) : 0 ≤ slotReading Z n := by
  unfold slotReading
  positivity

lemma slot_calm {Z : ℕ → ℕ → ℂ} (v : strideNear Z) (p : NoDivergentOrbit) :
    Tendsto (slotReading Z) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [stride_quiet v p _ (half_pos e),eventually_gt_atTop 0] with n f a
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (slot_nn ..),slotReading]
  refine lt_of_le_of_lt ?_ (half_lt_self e)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact f _ (slot_frequency_pos a) (slot_frequency_le _)

lemma slot_choice (p : ¬Bounded x) :
    ∃ b : ℕ, ∀ k a : ℕ, ∃ i ≤ b,
      netLimit/2 < ‖strideValue k (slotQ b a * (i+1))‖ := by
  obtain ⟨D,u,h⟩ := stride_multiples (half_pos (net_pos p))
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  refine ⟨b,fun k a => ?_⟩
  obtain ⟨d,l,r,j⟩ := h k (slotQ b a)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  refine ⟨i,by omega,?_⟩
  have z := norm_sub_norm_le (netLimit:ℂ) (strideValue k (slotQ b a * (i+1)))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (net_pos p),← dist_eq_norm,dist_comm] at z
  linarith

lemma slot_read {Z : ℕ → ℕ → ℂ} (n m : ℕ) (u : 0 < n) (r : slotFrequency n = m)
    (h : (n:ℝ)/2 ≤ ‖prismArc m n‖)
    (v : netLimit/2 < ‖strideValue k m‖)
    (d : ‖strideValue (n^2) m - strideValue k m‖ ≤ netLimit/32)
    (j : strideRate*m*(strideCost (n^2)-strideCost (n^2+n)) ≤ netLimit/32)
    (w : ∀ i < n, strideErr (n^2+i) ≤ netLimit/32)
    (z : ‖strideSpan Z n m - strideSpan prismTable n m‖ ≤ n*(netLimit/32))
    (p : 0 < netLimit) : netLimit/8 < slotReading Z n := by
  have q := norm_sub_norm_le (strideValue k m) (strideValue (n^2) m)
  rw [norm_sub_rev (strideValue k m)] at q
  have l : netLimit/2-netLimit/32 < ‖strideValue (n^2) m‖ := by linarith
  have a := (mul_lt_mul_of_pos_left l (by positivity : 0 < (n:ℝ)/2)).trans_le
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have g := (abs_le.mp (stride_window m (n^2) n w)).1
  have f := norm_sub_norm_le (strideSpan prismTable n m) (strideSpan Z n m)
  rw [norm_sub_rev (strideSpan prismTable n m)] at f
  rw [slotReading,r,lt_div_iff₀ (by positivity)]
  unfold strideSpan at *
  linarith only [f,z,a,g,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg n),
    (by positivity : 0 < (n:ℝ)*netLimit)]

end CollatzConjecture.Ceiling.TritSingleFrequency

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

def slotQuiet (Z : ℕ → ℕ → ℂ) (b a : ℕ) :=
  ∀ n ∈ Ico (slotStart b a) (slotEnd b a), slotReading Z n ≤ netLimit/8

lemma slot_force {Z : ℕ → ℕ → ℂ} (s : strideNear Z) (p : ¬Bounded x) :
    ∃ b : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ᶠ a in atTop, slotQuiet Z b a →
      η < (slotEnd b a:ℝ)*slotLoss b a := by
  obtain ⟨b,h⟩ := slot_choice p
  have f := slot_factor_pos b
  have e := net_pos p
  have r := stride_rate_pos
  have ε : 0 < netLimit/32 := by positivity
  obtain ⟨K,g⟩ := eventually_atTop.mp (s _ ε)
  obtain ⟨L,w⟩ := eventually_atTop.mp (stride_err_limit.eventually (gt_mem_nhds ε))
  refine ⟨b,netLimit/32/(strideRate*slotFactor b),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*slotFactor b),eventually_ge_atTop K,
    eventually_ge_atTop L] with a v t y u
  by_contra! no
  obtain ⟨i,l,c⟩ := h ((slotStart b a)^2) a
  let n := slotAt b a i
  let m := slotQ b a * (i+1)
  have z : slotStart b a ≤ n ∧ n < slotEnd b a := slot_range a l
  have b1 := (slot_start b a).trans z.1
  have nn : 0 < n := by omega
  have hz : n^2+n ≤ (slotEnd b a)^2 := by
    have := Nat.pow_le_pow_left (show n+1 ≤ slotEnd b a by omega) 2
    nlinarith
  have hl : (slotStart b a)^2 ≤ n^2 := Nat.pow_le_pow_left z.1 _
  have hm : slotFrequency n = m := slot_exact v l
  have hq : m ≤ slotFactor b * slotEnd b a := slot_bound a l
  apply (u n (mem_Ico.mpr z)).not_gt
  refine slot_read n m nn hm (slot_arc a l) c ?_ ?_ ?_ ?_ e
  · exact (stride_change m hl).trans
      (slot_charge_le le_rfl ((Nat.le_add_right ..).trans hz) hl hq no)
  · exact slot_charge_le hl hz (Nat.le_add_right ..) hq no
  · intro j _
    exact (w _ (by nlinarith : L ≤ n^2+j)).le
  rw [← hm]
  exact g n (t.trans b1) _ (slot_frequency_pos nn) (slot_frequency_le _)

noncomputable def slotMiss (Z : ℕ → ℕ → ℂ) (b a : ℕ) : ℝ :=
  if slotQuiet Z b a then 1 else 0

theorem slot_misses {Z : ℕ → ℕ → ℂ} (s : strideNear Z) (p : ¬Bounded x) :
    ∃ b : ℕ, Summable (fun a : ℕ => slotMiss Z b a / (a+1:ℝ)) := by
  obtain ⟨b,η,e,v⟩ := slot_force s p
  refine ⟨b,Summable.of_norm_bounded_eventually_nat
    (((slot_loss_sum b).mul_left (slotSize b:ℝ)).div_const η) ?_⟩
  filter_upwards [v] with a g
  have r := slot_loss_nn b a
  rw [slotMiss]
  split
  · rename_i h
    have t := (g h).le
    rw [slotEnd,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at t
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_div_iff₀ (by positivity) e]
    linarith only [t]
  rw [zero_div,norm_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) r) e.le

end CollatzConjecture.Ceiling.TritSingleFrequency

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def slotMean (f : ℕ → ℝ) (N : ℕ) :=
  (N⁻¹:ℝ) * ∑ i ∈ range N, f i

lemma slot_parts (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, f i) =
      N*(∑ i ∈ range N, f i/(i+1:ℝ)) -
      ∑ j ∈ range N, ∑ i ∈ range j, f i/(i+1:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ,sum_range_succ,ih,Nat.cast_succ]
    have t : ((N:ℝ)+1)*(f N/(N+1:ℝ)) = f N := mul_div_cancel₀ _ (by positivity)
    linarith only [t]

lemma slot_zero {f : ℕ → ℝ} (p : Summable (fun a : ℕ => f a/(a+1:ℝ))) :
    Tendsto (slotMean f) atTop (𝓝 0) := by
  have v := p.hasSum.tendsto_sum_nat
  have e := v.sub v.cesaro
  rw [sub_self] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n u
  rw [slotMean,slot_parts f n,mul_sub,inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

noncomputable def slotFlag (Z : ℕ → ℕ → ℂ) (n : ℕ) : ℝ :=
  if netLimit/8 < slotReading Z n then 1 else 0

lemma slot_flag_nn (Z : ℕ → ℕ → ℂ) (n : ℕ) : 0 ≤ slotFlag Z n := by
  unfold slotFlag
  split <;> norm_num

lemma slot_each (Z : ℕ → ℕ → ℂ) (b a : ℕ) :
    1 - slotMiss Z b a ≤ ∑ n ∈ Ico (slotStart b a) (slotEnd b a), slotFlag Z n := by
  rw [slotMiss]
  split
  · rw [sub_self];exact sum_nonneg fun _ _ => slot_flag_nn ..
  rename_i h
  unfold slotQuiet at h
  push Not at h
  obtain ⟨n,u,f⟩ := h
  rw [sub_zero]
  exact (le_of_eq (ite_eq_left f).symm).trans
    (single_le_sum (f:=slotFlag Z) (fun _ _ => slot_flag_nn ..) u)

lemma slot_pile (Z : ℕ → ℕ → ℂ) (b N : ℕ) :
    N - (∑ a ∈ range N, slotMiss Z b a) ≤
      ∑ n ∈ range (slotStart b N), slotFlag Z n := by
  have v := sum_le_sum (s:=range N) fun a _ => slot_each Z b a
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at v
  refine v.trans_eq ?_
  let f (a : ℕ) := ∑ n ∈ range (slotStart b a), slotFlag Z n
  have h (a : ℕ) : slotStart b a ≤ slotEnd b a :=
    Nat.mul_le_mul_right _ (Nat.le_succ a)
  simp_rw [fun a => sum_Ico_eq_sub (slotFlag Z) (h a)]
  change (∑ a ∈ range N, (f (a+1)-f a)) = f N
  rw [sum_range_sub]
  simp [f,slotStart]

end CollatzConjecture.Ceiling.TritSingleFrequency

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Z : ℕ → ℕ → ℂ}

lemma slot_spread (h : 0 < N) (v : slotStart b N ≤ M) (u : M < slotEnd b N)
    (r : slotMean (slotMiss Z b) N < 1/2) :
    1/(4*(slotSize b:ℝ)) ≤ slotMean (slotFlag Z) M := by
  have g := slot_size b
  have l := (slot_start b N).trans v
  have w : 0 < M := h.trans_le l
  have t : M ≤ 2*(N*slotSize b) := u.le.trans (slot_end b h)
  have f : (M:ℝ) ≤ 2*((N:ℝ)*(slotSize b:ℝ)) := by exact_mod_cast t
  rw [slotMean,inv_mul_eq_div,div_lt_iff₀ (by positivity)] at r
  have a := (slot_pile Z b N).trans (sum_le_sum_of_subset_of_nonneg (range_mono v)
    (fun _ _ _ => slot_flag_nn ..))
  rw [slotMean,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have q : (N:ℝ)/2 ≤ ∑ n ∈ range M, slotFlag Z n := by linarith
  linarith only [f,mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (slotSize b))]

/-- Escape would force a positive lower density of positive readings
at one fixed threshold on the single prescribed frequency schedule. -/
theorem slot_proportion (s : strideNear Z) (p : ¬Bounded x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ slotMean (slotFlag Z) N := by
  obtain ⟨b,h⟩ := slot_misses s p
  have g := slot_size b
  obtain ⟨K,f⟩ := eventually_atTop.mp ((slot_zero h).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨1/(4*(slotSize b:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((K+1)*slotSize b)] with M y
  have q := (Nat.le_div_iff_mul_le g).mpr y
  exact slot_spread (by omega : 0 < M/slotSize b) (Nat.div_mul_le_self ..)
    (by rw [slotEnd,Nat.mul_comm]; exact Nat.lt_mul_div_succ M g)
    (f _ (by omega))

theorem slot_mean_lower (s : strideNear Z) (p : ¬Bounded x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ slotMean (slotReading Z) N := by
  obtain ⟨δ,u,v⟩ := slot_proportion s p
  have h := net_pos p
  refine ⟨δ*(netLimit/8),by positivity,?_⟩
  filter_upwards [v] with N g
  refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ netLimit/8)).trans ?_
  rw [slotMean,slotMean,mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  rw [slotFlag]
  split
  · rw [one_mul]; exact le_of_lt (by assumption)
  rw [zero_mul]
  exact slot_nn ..

end CollatzConjecture.Ceiling.TritSingleFrequency

namespace CollatzConjecture.Ceiling.TritSingleFrequency
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

def slotSmall (Z : ℕ → ℕ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ N ≥ K, slotMean (slotReading Z) N < ε

lemma slot_small_of_limit {Z : ℕ → ℕ → ℂ}
    (h : Tendsto (slotReading Z) atTop (𝓝 0)) : slotSmall Z := by
  intro ε e K
  exact ((eventually_ge_atTop K).and (h.cesaro.eventually (gt_mem_nhds e))).exists

theorem slot_small_test {Z : ℕ → ℕ → ℂ} (s : strideNear Z) :
    NoDivergentOrbit ↔ slotSmall Z := by
  refine ⟨fun p => slot_small_of_limit (slot_calm s p),?_⟩
  intro h x _
  by_contra v
  obtain ⟨δ,u,t⟩ := slot_mean_lower s v
  obtain ⟨K,f⟩ := eventually_atTop.mp t
  obtain ⟨N,g,r⟩ := h δ u K
  exact r.not_ge (f N g)

/-- A single frequency at two prescribed tables per n.
The lower limit of the arithmetic means being zero already
suffices. The same test applies to the clipped table. -/
theorem slot_test :
    (NoDivergentOrbit ↔ Tendsto (slotReading chordRaw) atTop (𝓝 0)) ∧
    (NoDivergentOrbit ↔ slotSmall chordRaw) ∧ (NoDivergentOrbit ↔ slotSmall prismPeak) := by
  exact ⟨⟨slot_calm sweep_raw,fun h => (slot_small_test sweep_raw).mpr
    (slot_small_of_limit h)⟩,slot_small_test sweep_raw,slot_small_test stride_peak⟩

end CollatzConjecture.Ceiling.TritSingleFrequency
