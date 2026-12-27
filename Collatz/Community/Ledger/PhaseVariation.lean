import Collatz.Community.Ledger.TritBandScreen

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
# A single finite sequence and recurrent drops forced by escape

Uses TritBandScreen, IntegerTritTrace and the project irrationality
input in InvariantDensity. Compare the moving spike and the
first-crossing test of n-d9117b2da8. Keep the normalizations of jtsonis.

Write l(y) = 1+floor(log_3 y). A high column satisfies 2*y >= 3^l(y).
Form one finite number at each extra depth n (finitePhase):

  F(n) = sum_{y < 2^n, high} |h(l(y)+n+1,y)-h(l(y)+n,y)| / 3^l(y).

* NoDivergentOrbit implies F(n) tends to zero (finite_zero).
* Otherwise some fixed positive drop F(b)-F(b+1) >= e occurs
  at least once in every sufficiently long interval (phase_jumps).
  The mean positive drop is bounded below, uniformly in the
  beginning of the interval (persistent_loss).
* Consequently ANY limit of the full sequence is enough. So are
  pointwise decay of first differences or arbitrarily small mean
  positive drop on arbitrarily long selected intervals. These
  are equivalences, including in the presence of other cycles.
  phase_complete uses the project's remaining cycle hypothesis.

Proof. Weight the variation of newTrit n by p(y)=y/3^l(y).
Take k>0 with R=3^k/2^m just above one. From a high y, let
d be the number of shortcuts in k returns and let g be their
discount. Then g*p(turn^[k] y)=2^(m-d)*R*p(y). Necessarily
d >= m. Thus global growth costs at most (R-1)*variation 0.
When d>m, subtract at least |newTrit n y|/4 as well (phase_drop).
Otherwise p rises by at least (R-1)/2. A moving column of fixed
positive weight must incur the extra charge in bounded time, and
all other columns together have too little budget to hide it.
The mass beyond the finite window tends to zero by summable
domination. Telescoping gives the claim.

No estimate establishing SmallDrops unconditionally is asserted.
-/

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma variation_zero (q : NoDivergentOrbit) : Tendsto variation atTop (𝓝 0) := by
  refine squeeze_zero variation_nonneg ?_ (unspent_vanish q)
  intro n
  have t := variation_push 0 n
  rw [zero_add] at t
  exact t

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma inside_late (x : ℕ) : ∀ᶠ n in atTop, turn^[n] x < 2^n := by
  by_cases a : Bounded x
  · obtain ⟨B,h⟩ := a
    filter_upwards [eventually_gt_atTop B] with n l
    obtain ⟨i,e⟩ := clock_reach return_clock x n
    exact lt_of_le_of_lt (e ▸ h i) (l.trans (Nat.lt_two_pow_self))
  exact turn_window a

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## A positive return in the logarithmic phase

Use the community's irrationality input. The sign matters since
we move the trit precision forward.
-/

lemma reflect_gap (f : 0 < a₁) (p : 0 < a₂) (e : 0 < ρ) (r : ρ < a₁)
    (w : ρ = (m:ℝ)*a₁ - k*a₂) :
    ∃ i j : ℕ, 0 < j ∧ 0 < (j:ℝ)*a₂-i*a₁ ∧ (j:ℝ)*a₂-i*a₁ ≤ ρ := by
  have b : 0 < m := Nat.pos_of_ne_zero fun u => by
    subst m
    rw [Nat.cast_zero,zero_mul] at w
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p.le]
  have c : 0 < k := Nat.pos_of_ne_zero fun u => by
    subst k
    rw [Nat.cast_zero,zero_mul] at w
    linarith [le_mul_of_one_le_left f.le (show (1:ℝ) ≤ m by exact_mod_cast b)]
  obtain ⟨n,h⟩ := exists_nat_gt (a₁/ρ)
  have ex : ∃ n : ℕ, a₁ ≤ n*ρ := ⟨n,((div_lt_iff₀ e).mp h).le⟩
  let L := Nat.find ex
  have q : a₁ ≤ (L:ℝ)*ρ := Nat.find_spec ex
  have v : 1 < L := by
    by_contra! h
    linarith [mul_le_of_le_one_left e.le (show (L:ℝ) ≤ 1 by exact_mod_cast h)]
  have l : ((↑(L-1):ℝ))*ρ < a₁ :=
    lt_of_not_ge (Nat.find_min ex (show L-1 < L by omega))
  have g : (↑(L-1):ℝ)+1 = L := by exact_mod_cast (show L-1+1=L by omega)
  have a : 0 < (L-1)*m := Nat.mul_pos (by omega) b
  refine ⟨(L-1)*m-1,(L-1)*k,Nat.mul_pos (by omega) c,?_⟩
  have z : ((↑((L-1)*k):ℝ))*a₂-(↑((L-1)*m-1):ℝ)*a₁ = a₁-(↑(L-1):ℝ)*ρ := by
    rw [w,Nat.cast_sub (by omega : 1 ≤ (L-1)*m),Nat.cast_one,Nat.cast_mul,Nat.cast_mul]
    ring
  rw [z]
  exact ⟨by linarith, by linarith only [q,congrArg (fun z : ℝ => z*ρ) g]⟩

lemma forward_gap (h : 0 < ε) :
    ∃ m k : ℕ, 0 < k ∧ 0 < (k:ℝ)*Real.log 3-m*Real.log 2 ∧
        (k:ℝ)*Real.log 3-m*Real.log 2 < ε := by
  have f := Real.log_pos (by norm_num : (1:ℝ)<2)
  have p := Real.log_pos (by norm_num : (1:ℝ)<3)
  have dn := dense_addSubgroupClosure_pair_iff.mpr irr
  obtain ⟨z,hz,g,r⟩ := dn.exists_between (lt_min h f)
  obtain ⟨u,v,b⟩ := AddSubgroup.mem_closure_pair.mp hz
  rw [zsmul_eq_mul,zsmul_eq_mul] at b
  have w := lt_min_iff.mp r
  rcases le_or_gt v 0 with a|a
  · have l : 0 ≤ u := by
      by_contra! l
      linarith [mul_nonpos_of_nonpos_of_nonneg (show (u:ℝ) ≤ 0 by exact_mod_cast l.le) f.le,
        mul_nonpos_of_nonpos_of_nonneg (show (v:ℝ) ≤ 0 by exact_mod_cast a) p.le]
    have m : (u.toNat:ℝ) = u := by exact_mod_cast Int.toNat_of_nonneg l
    have j : ((-v).toNat:ℝ) = -(v:ℝ) := by
      rw [← Int.cast_neg];exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -v)
    obtain ⟨i,k,q,d,t⟩ := reflect_gap f p g w.2 (m:=u.toNat) (k:=(-v).toNat)
      (by rw [m,j];linarith)
    exact ⟨i,k,q,d,t.trans_lt w.1⟩
  have l : u ≤ 0 := by
    by_contra! l
    have : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    linarith [le_mul_of_one_le_left f.le this,
      mul_nonneg (show (0:ℝ) ≤ v by exact_mod_cast a.le) p.le]
  have j : (v.toNat:ℝ) = v := by exact_mod_cast Int.toNat_of_nonneg a.le
  have m : ((-u).toNat:ℝ) = -(u:ℝ) := by
    rw [← Int.cast_neg];exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -u)
  refine ⟨(-u).toNat,v.toNat,by omega,?_⟩
  rw [m,j]
  constructor <;> linarith

theorem phase_ratio (h : 0 < δ) :
    ∃ k m : ℕ, 0 < k ∧ 1 < (3:ℝ)^k/2^m ∧ (3:ℝ)^k/2^m < 1+δ := by
  obtain ⟨m,k,v,l,g⟩ := forward_gap (Real.log_pos (show 1 < 1+δ by linarith))
  refine ⟨k,m,v,?_⟩
  have f : Real.log ((3:ℝ)^k/2^m) = (k:ℝ)*Real.log 3-m*Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  constructor
  · exact (Real.log_lt_log_iff (by norm_num) (by positivity)).mp (by rwa [f,Real.log_one])
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by rwa [f])

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## A narrow forward change of scale and an unavoidable extra halving
-/

lemma position_nn (x : ℕ) : 0 ≤ position x := by unfold position;positivity

lemma discount_position_lt (x k : ℕ) :
    discount x k * position (turn^[k] x) < 1 :=
  (mul_le_of_le_one_left (position_nn _) (discount_le ..)).trans_lt (position_lt _)

lemma phase_exact (x m k : ℕ) :
    (2:ℝ)^m*((3:ℝ)^k/2^m * position x) =
      2^duration x k * (discount x k * position (turn^[k] x)) := by
  rw [← mul_assoc,← mul_assoc,phase_identity,mul_div_cancel₀ _ (by positivity)]

lemma phase_floor (a : High x) (q : 1 < (3:ℝ)^k/2^m) :
    m ≤ duration x k := by
  by_contra! h
  have f : (2:ℝ)^(duration x k+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at f
  have u : (1:ℝ)/2 ≤ (3:ℝ)^k/2^m * position x :=
    (position_ge a).trans (le_mul_of_one_le_left (position_nn x) q.le)
  have w := mul_le_mul f u (by norm_num) (by positivity)
  have t := mul_lt_mul_of_pos_left (discount_position_lt x k)
    (show (0:ℝ) < 2^duration x k by positivity)
  linarith only [w,t,phase_exact x m k]

lemma phase_base (a : High x) (q : 1 < (3:ℝ)^k/2^m) :
    discount x k * position (turn^[k] x) ≤ (3:ℝ)^k/2^m * position x := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^m by positivity)
  rw [phase_exact]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (phase_floor a q))
    (mul_nonneg (discount_pos ..).le (position_nn _))

lemma phase_extra (a : High x) (q : 1 < (3:ℝ)^k/2^m) (l : m < duration x k) :
    discount x k * position (turn^[k] x) + 1/4 ≤ (3:ℝ)^k/2^m * position x := by
  have f : (2:ℝ)*2^m ≤ 2^duration x k := by
    rw [← pow_succ'];exact pow_le_pow_right₀ (by norm_num) l
  have g : 2*(discount x k * position (turn^[k] x)) ≤ (3:ℝ)^k/2^m * position x := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^m by positivity)
    rw [phase_exact,← mul_assoc,mul_comm ((2:ℝ)^m)]
    exact mul_le_mul_of_nonneg_right f (mul_nonneg (discount_pos ..).le (position_nn _))
  have u := (position_ge a).trans (le_mul_of_one_le_left (position_nn x) q.le)
  linarith only [g,u]

lemma phase_grow (a : High x) (q : 1 < (3:ℝ)^k/2^m) (l : duration x k ≤ m) :
    position x + ((3:ℝ)^k/2^m - 1)/2 ≤ position (turn^[k] x) := by
  have v := phase_exact x m k
  rw [le_antisymm l (phase_floor a q)] at v
  have z := mul_left_cancel₀ (by positivity : (2:ℝ)^m ≠ 0) v
  have g := mul_le_of_le_one_left (position_nn (turn^[k] x)) (discount_le x k)
  linarith only [z,g,mul_le_mul_of_nonneg_left (position_ge a) (sub_nonneg.mpr q.le)]

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## Each sufficiently long string contains a crossing
-/

lemma stays_high (a : High x) (t : ℕ) : High (turn^[t] x) := by
  rcases Nat.eq_zero_or_pos t with rfl|u
  · exact a
  exact late_high (high_pos a) u

theorem phase_cross (a : High x) (q : 1 < (3:ℝ)^k/2^m)
    (b : 1 < L*(((3:ℝ)^k/2^m - 1)/2)) :
    ∃ j < L, m < duration (turn^[k*j] x) k := by
  by_contra! h
  have g : ∀ i ≤ L, position x + i*(((3:ℝ)^k/2^m - 1)/2) ≤ position (turn^[k*i] x) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have u := phase_grow (stays_high a (k*i)) q (h i hi)
      rw [Nat.mul_succ,Nat.add_comm (k*i),Function.iterate_add_apply,Nat.cast_succ]
      linarith only [u,ih (by omega)]
  linarith only [position_nn x,position_lt (turn^[k*L] x),g L le_rfl,b]

theorem phase_length (q : 1 < (3:ℝ)^k/2^m) :
    ∃ L : ℕ, 0 < L ∧ 1 < L*(((3:ℝ)^k/2^m - 1)/2) := by
  have l := half_pos (sub_pos.mpr q)
  obtain ⟨L,u⟩ := exists_nat_gt (1/(((3:ℝ)^k/2^m - 1)/2))
  exact ⟨L,by exact_mod_cast (div_pos zero_lt_one l).trans u, (div_lt_iff₀ l).mp u⟩

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## Weighted upper bounds for the transported variation
-/

lemma weight_series (a : ∀ x, 0 ≤ F x) (b : ∀ x, F x ≤ 1) (g : Summable G) :
    Summable (fun x => F x * ‖G x‖) := by
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (a x) (norm_nonneg _)) ?_ g.norm
  exact fun x => mul_le_of_le_one_left (norm_nonneg _) (b x)

lemma weigh_after (U : ℕ → ℕ) (F G : ℕ → ℝ) (y : ℕ) :
    pushed U (fun x => F (U x) * G x) y = F y * pushed U G y := by
  unfold pushed
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases e : U x = y <;> simp [delivered,e]

lemma weight_push (U : ℕ → ℕ) (a : ∀ x, 0 ≤ F x) (b : ∀ x, F x ≤ 1) (g : Summable G) :
    (∑' y, F y * ‖pushed U G y‖) ≤ ∑' x, F (U x) * ‖G x‖ := by
  have t := weight_series (F:=fun x => F (U x)) (fun _ => a _) (fun _ => b _) g
  refine ((weight_series a b (pushed_series U g)).tsum_le_tsum ?_
    (pushed_series U t)).trans_eq (pushed_total U t)
  intro y
  change _ ≤ pushed U (fun x => F (U x) * ‖G x‖) y
  rw [weigh_after U F (fun x => ‖G x‖)]
  exact mul_le_mul_of_nonneg_left (abs_pushed U g y) (a y)

noncomputable def afterCost (F : ℕ → ℝ) (n k x : ℕ) :=
  discount x k * F (turn^[k] x) * ‖newTrit n x‖

lemma weighed_cost_eq (F : ℕ → ℝ) (n k x : ℕ) :
    afterCost F n k x = F (turn^[k] x) * ‖discount x k * newTrit n x‖ := by
  rw [afterCost,norm_mul,Real.norm_eq_abs (discount x k),abs_of_pos (discount_pos ..)]
  ring

lemma after_series (a : ∀ x, 0 ≤ F x) (b : ∀ x, F x ≤ 1) (n k : ℕ) :
    Summable (afterCost F n k) := by
  rw [funext (weighed_cost_eq F n k)]
  exact weight_series (F:=fun x => F (turn^[k] x)) (fun _ => a _) (fun _ => b _)
    (trit_discount_sum n k)

theorem weight_trit (a : ∀ x, 0 ≤ F x) (b : ∀ x, F x ≤ 1) (n k : ℕ) :
    (∑' y, F y * ‖newTrit (n+k) y‖) ≤ ∑' x, afterCost F n k x := by
  rw [trit_transport]
  exact (weight_push (turn^[k]) a b (trit_discount_sum n k)).trans_eq
    (tsum_congr fun x => (weighed_cost_eq F n k x).symm)

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## A lower bound on the loss from a single column

A moderate amount of loss anywhere cannot be hidden by
moving the other columns into more costly positions.
-/

noncomputable def phaseSum (n : ℕ) := ∑' x, position x * ‖newTrit n x‖

lemma position_le (x : ℕ) : position x ≤ 1 := (position_lt x).le

lemma phase_series (n : ℕ) : Summable (fun x => position x * ‖newTrit n x‖) :=
  weight_series position_nn position_le (trit_summable n)

lemma phase_nonneg (n : ℕ) : 0 ≤ phaseSum n :=
  tsum_nonneg fun _ => mul_nonneg (position_nn _) (norm_nonneg _)

lemma phase_small (n : ℕ) : phaseSum n ≤ variation n :=
  (phase_series n).tsum_le_tsum (fun _ => mul_le_of_le_one_left (norm_nonneg _) (position_le _))
    (trit_summable n).norm

lemma phase_bound (n : ℕ) : phaseSum n ≤ variation 0 :=
  (phase_small n).trans (variation_anti (Nat.zero_le n))

lemma phase_charge (q : 1 < (3:ℝ)^k/2^m) (y n : ℕ) :
    afterCost position n k y ≤ (3:ℝ)^k/2^m*(position y * ‖newTrit n y‖) := by
  by_cases a : High y
  · rw [afterCost,← mul_assoc ((3:ℝ)^k/2^m)]
    exact mul_le_mul_of_nonneg_right (phase_base a q) (norm_nonneg _)
  simp [afterCost,newTrit,onHalf,a]

theorem phase_drop (a : High x) (q : 1 < (3:ℝ)^k/2^m) (l : m < duration x k)
    (n : ℕ) :
    phaseSum (n+k) + ‖newTrit n x‖/4 ≤ (3:ℝ)^k/2^m * phaseSum n := by
  have g := (phase_series n).mul_left ((3:ℝ)^k/2^m)
  have f := after_series position_nn position_le n k
  have e : ‖newTrit n x‖/4 ≤
      (3:ℝ)^k/2^m*(position x * ‖newTrit n x‖) - afterCost position n k x := by
    unfold afterCost
    linarith only [mul_le_mul_of_nonneg_right (phase_extra a q l) (norm_nonneg (newTrit n x))]
  have z := e.trans ((g.sub f).le_tsum x fun y _ => sub_nonneg.mpr (phase_charge q y n))
  rw [g.tsum_sub f,tsum_mul_left] at z
  have w : phaseSum (n+k) ≤ ∑' y, afterCost position n k y :=
    weight_trit position_nn position_le n k
  exact (add_le_add_left w _).trans (by rw [add_comm]; exact le_sub_iff_add_le.mp z)

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## The window y < 2^n has vanishing omission
-/

noncomputable def pastEdge (n x : ℕ) := if x < 2^n then 0 else position x

lemma edge_nn (n x : ℕ) : 0 ≤ pastEdge n x := by
  unfold pastEdge
  split
  · exact le_rfl
  exact position_nn _

lemma edge_le (n x : ℕ) : pastEdge n x ≤ 1 := by
  unfold pastEdge
  split
  · norm_num
  exact (position_lt _).le

noncomputable def beyond (n : ℕ) := ∑' x, pastEdge n x * ‖newTrit n x‖

lemma beyond_nn (n : ℕ) : 0 ≤ beyond n :=
  tsum_nonneg fun _ => mul_nonneg (edge_nn ..) (norm_nonneg _)

lemma edge_charge (n x : ℕ) : ‖afterCost (pastEdge n) 0 n x‖ ≤ ‖newTrit 0 x‖ := by
  have t := mul_nonneg (discount_pos x n).le (edge_nn n (turn^[n] x))
  rw [afterCost,Real.norm_of_nonneg (mul_nonneg t (norm_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (edge_nn ..) (discount_le ..)).trans (edge_le ..))

theorem edge_limit : Tendsto beyond atTop (𝓝 0) := by
  suffices Tendsto (fun n => ∑' x, afterCost (pastEdge n) 0 n x) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) by
    rw [tsum_zero] at this
    refine squeeze_zero beyond_nn ?_ this
    intro n
    simpa only [zero_add,beyond] using weight_trit (edge_nn n) (edge_le n) 0 n
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [inside_late x] with n u
    simp [afterCost,pastEdge,u]
  exact Eventually.of_forall edge_charge

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## A finite statistic at each precision

The only operation on the trit tables is an absolute
difference of adjacent normalized entries.
-/

noncomputable def phaseCell (n x : ℕ) :=
  if 3^kk x ≤ 2*x then |h (kk x+n+1) x - h (kk x+n) x| / (3:ℝ)^kk x else 0

noncomputable def finitePhase (n : ℕ) := ∑ x ∈ range (2^n), phaseCell n x

lemma phase_cell (n x : ℕ) : phaseCell n x = position x * ‖newTrit n x‖ := by
  by_cases a : High x
  · have p : 0 < (x:ℝ) := by exact_mod_cast high_pos a
    rw [phaseCell,ite_eq_left (show 3^kk x ≤ 2*x from a),read_entry a,
      Real.norm_eq_abs,abs_div,abs_of_pos p,position]
    field_simp
  have b : ¬3^kk x ≤ 2*x := a
  simp [phaseCell,b,newTrit,onHalf,a]

lemma finite_nn (n : ℕ) : 0 ≤ finitePhase n := by
  apply sum_nonneg
  intro x _
  rw [phase_cell]
  exact mul_nonneg (position_nn _) (norm_nonneg _)

theorem phase_split (n : ℕ) : finitePhase n + beyond n = phaseSum n := by
  have t := weight_series (edge_nn n) (edge_le n) (trit_summable n)
  have f : Summable (fun x => if x < 2^n then phaseCell n x else 0) :=
    summable_of_ne_finset_zero (s:=range (2^n)) fun _ v => ite_eq_right (mt mem_range.mpr v)
  have l : finitePhase n = ∑' x, if x < 2^n then phaseCell n x else 0 := by
    rw [tsum_eq_sum (s:=range (2^n)) fun _ v => ite_eq_right (mt mem_range.mpr v)]
    exact sum_congr rfl fun _ v => (ite_eq_left (mem_range.mp v)).symm
  rw [l,beyond,← f.tsum_add t]
  refine tsum_congr fun x => ?_
  by_cases v : x < 2^n <;> simp [v,pastEdge,phase_cell]

lemma finite_le (n : ℕ) : finitePhase n ≤ phaseSum n :=
  (le_add_of_nonneg_right (beyond_nn n)).trans_eq (phase_split n)

theorem finite_zero (q : NoDivergentOrbit) : Tendsto finitePhase atTop (𝓝 0) :=
  squeeze_zero finite_nn (fun n => (finite_le n).trans (phase_small n)) (variation_zero q)

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## A lower bound in every long interval, including early starts
-/

noncomputable def downward (F : ℕ → ℝ) (i : ℕ) := max (F i - F (i+1)) 0

lemma downward_nn (F : ℕ → ℝ) (i : ℕ) : 0 ≤ downward F i := le_max_right .. 

lemma drop_block (t : ∃ b, n ≤ b ∧ b < n+L ∧ ε ≤ F b - F (b+1)) :
    ε ≤ ∑ j ∈ range L, downward F (n+j) := by
  obtain ⟨b,h,g,v⟩ := t
  refine le_trans ?_ (single_le_sum (f:=fun i => downward F (n+i))
    (fun _ _ => downward_nn ..) (mem_range.mpr (show b-n < L by omega)))
  rw [Nat.add_sub_of_le h]
  exact v.trans (le_max_left ..)

lemma drop_blocks (t : ∀ i ≥ n, ∃ b, i ≤ b ∧ b < i+L ∧ ε ≤ F b - F (b+1))
    (q : ℕ) : q*ε ≤ ∑ j ∈ range (L*q), downward F (n+j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,sum_range_add,Nat.cast_succ,add_mul,one_mul]
    refine add_le_add ih ?_
    simp_rw [← Nat.add_assoc]
    exact drop_block (t _ (by omega))

theorem all_blocks (p : 0 < ε) (u : 0 < L)
    (t : ∀ᶠ i in atTop, ∃ b, i ≤ b ∧ b < i+L ∧ ε ≤ F b - F (b+1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ,
      δ*m ≤ ∑ j ∈ range m, downward F (n+j) := by
  obtain ⟨N,r⟩ := eventually_atTop.1 t
  let W := N+L
  have v : 0 < W := by unfold W;omega
  have e (i : ℕ) : ∃ b, i ≤ b ∧ b < i+W ∧ ε ≤ F b - F (b+1) := by
    obtain ⟨b,g,j,s⟩ := r (i+N) (by omega)
    exact ⟨b,by omega,by unfold W;omega,s⟩
  refine ⟨ε/(2*W),by positivity,2*W,fun m h n => ?_⟩
  let q := m/W
  have g : W*q ≤ m := Nat.mul_div_le .. 
  have j : m < W*(q+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div m W
    have := Nat.mod_lt m v
    unfold q
    omega
  rw [Nat.mul_succ] at j
  have d : (m:ℝ) ≤ 2*(W:ℝ)*q := by
    exact_mod_cast (show m ≤ 2*W*q by rw [mul_assoc];omega)
  refine le_trans ?_ ((drop_blocks (n:=n) (L:=W) (fun i _ => e i) q).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono g) (fun _ _ _ => downward_nn ..)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left d p.le]

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## A persistent column forces uniformly recurrent downward jumps
-/

theorem narrow_phase (h : 0 < c) : ∃ k m : ℕ, 0 < k ∧ 1 < (3:ℝ)^k/2^m ∧
    ((3:ℝ)^k/2^m-1)*variation 0 ≤ c/16 := by
  have v := variation_nonneg 0
  have e : 0 < variation 0 + 1 := by linarith
  obtain ⟨k,m,u,g,t⟩ := phase_ratio (div_pos (show 0 < c/16 by positivity) e)
  refine ⟨k,m,u,g,?_⟩
  have l := (lt_div_iff₀ e).mp (show (3:ℝ)^k/2^m - 1 < (c/16)/(variation 0+1) by linarith)
  linarith

lemma tagged_drop (a : High x) (q : 1 < (3:ℝ)^k/2^m)
    (t : ((3:ℝ)^k/2^m-1)*variation 0 ≤ c/16) (g : c/2 ≤ newTrit n x)
    (l : m < duration x k) (s : beyond n ≤ c/32) :
    c/32 ≤ finitePhase n - finitePhase (n+k) := by
  have p := mul_le_mul_of_nonneg_left (phase_bound n) (sub_nonneg.mpr q.le)
  have f : c/2 ≤ ‖newTrit n x‖ := by rw [Real.norm_eq_abs]; exact g.trans (le_abs_self _)
  linarith only [f,p,t,phase_drop a q l n,phase_split n,s,finite_le (n+k)]

lemma one_drop (F : ℕ → ℝ) (u : 0 < k) (l : ε ≤ F n - F (n+k)) :
    ∃ b, n ≤ b ∧ b < n+k ∧ ε / k ≤ F b - F (b+1) := by
  by_contra! h
  have p : ∀ i < k, F n - F (n+i+1) < ((i:ℝ)+1)*(ε/k) := by
    intro i hi
    induction i with
    | zero => simpa using h n le_rfl (by omega)
    | succ i ih =>
      have w := h (n+i.succ) (by omega) (by omega)
      rw [Nat.cast_succ]
      simp only [Nat.succ_eq_add_one,← Nat.add_assoc] at w ⊢
      linarith only [w,ih (by omega)]
  have w := p (k-1) (by omega)
  rw [Nat.add_assoc,Nat.sub_add_cancel u,show (↑(k-1):ℝ)+1 = k by
    exact_mod_cast Nat.sub_add_cancel u,mul_div_cancel₀ _ (by positivity)] at w
  exact w.not_ge l

theorem phase_jumps (p : ¬Bounded x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop,
      ∃ b, n ≤ b ∧ b < n+L ∧ ε ≤ finitePhase b - finitePhase (b+1) := by
  obtain ⟨y,_,w,c,h,g⟩ := fixed_wave p
  obtain ⟨k,m,u,q,t⟩ := narrow_phase h
  obtain ⟨L,v,B⟩ := phase_length q
  refine ⟨(c/32)/k,by positivity,k*L,by positivity,?_⟩
  have e : ∀ᶠ i in atTop, 0 < i ∧ c/2 ≤ newTrit i (turn^[i] y) ∧ beyond i ≤ c/32 := by
    filter_upwards [eventually_gt_atTop 0,g.eventually (lt_mem_nhds (half_lt_self h)),
      edge_limit.eventually (gt_mem_nhds (show 0 < c/32 by positivity))] with i a b d
    exact ⟨a,b.le,d.le⟩
  obtain ⟨M,z⟩ := eventually_atTop.1 e
  filter_upwards [eventually_ge_atTop M] with n a
  obtain ⟨j,l,d⟩ := phase_cross (late_high (escaping_pos w) (z n a).1) q B
  rw [← Function.iterate_add_apply] at d
  obtain ⟨s,r,f⟩ := z (k*j+n) (by omega)
  obtain ⟨b,t₁,t₂,t₃⟩ := one_drop finitePhase u
    (tagged_drop (late_high (escaping_pos w) s) q t r d f)
  have o := Nat.mul_le_mul_left k (show j+1 ≤ L from l)
  rw [Nat.mul_succ] at o
  exact ⟨b,by omega,by omega,t₃⟩

end CollatzConjecture.Ceiling.PhaseVariation

namespace CollatzConjecture.Ceiling.PhaseVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

/-!
## A weak scalar regularity test for boundedness

One may select the beginning and the length of the interval.
Only positive drops are charged. No assumed limit value.
-/

theorem persistent_loss (p : ¬Bounded x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ,
      δ*m ≤ ∑ j ∈ range m, downward finitePhase (n+j) := by
  obtain ⟨ε,d,L,u,t⟩ := phase_jumps p
  exact all_blocks d u t

def SmallDrops (F : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m ≥ M, ∃ n : ℕ,
    (∑ j ∈ range m, downward F (n+j)) < ε*m

lemma small_slope (t : Tendsto (fun n => F n - F (n+1)) atTop (𝓝 0)) :
    SmallDrops F := by
  intro ε p M
  obtain ⟨N,h⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds p))
  refine ⟨M+1,by omega,N,?_⟩
  have v : (range (M+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  calc
    _ < ∑ _j ∈ range (M+1), ε := sum_lt_sum_of_nonempty v fun j _ =>
      max_lt (h (N+j) (by omega)) p
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

lemma flat_if_limit (q : Tendsto F atTop (𝓝 c)) :
    Tendsto (fun n => F n - F (n+1)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,sub_self] using q.sub (q.comp (tendsto_add_atTop_nat 1))

theorem small_drops_iff : SmallDrops finitePhase ↔ NoDivergentOrbit := by
  constructor
  · intro test x _
    by_contra v
    obtain ⟨δ,p,M,g⟩ := persistent_loss v
    obtain ⟨m,l,n,h⟩ := test δ p M
    exact h.not_ge (g m l n)
  exact fun q => small_slope (flat_if_limit (finite_zero q))

theorem phase_regular_iff :
    Tendsto (fun n => finitePhase n - finitePhase (n+1)) atTop (𝓝 0) ↔ NoDivergentOrbit :=
  ⟨fun t => small_drops_iff.mp (small_slope t),fun q => flat_if_limit (finite_zero q)⟩

theorem phase_converges_iff :
    (∃ c : ℝ, Tendsto finitePhase atTop (𝓝 c)) ↔ NoDivergentOrbit :=
  ⟨fun ⟨_,t⟩ => phase_regular_iff.mp (flat_if_limit t),fun q => ⟨0,finite_zero q⟩⟩

theorem phase_complete :
    NoNontrivialCycle ∧ SmallDrops finitePhase ↔
      ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatzStep^[t] n = 1 := by
  rw [small_drops_iff,← screen_test_iff,screen_complete]

end CollatzConjecture.Ceiling.PhaseVariation
