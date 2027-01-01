import Collatz.Community.Ledger.HarmonicResidues
import Collatz.Ledger.PhysicalOddCountCriterion
import Collatz.Community.Ledger.NeighbourSlopeWalk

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
# The harmonic parity sum, pointwise and in Cesaro mean

For Anton Shakov n-fe070cfb23 and Jack Richardson n-a380d79ad8.
Uses the project's trit oscillation and invariant-density proof
by jtsonis based on work of Lech Mazur, FourthLevelFlux and the
endpoint comparison of ProgressionErasure and HarmonicResidues.

Write chi=1 on odds, -1 on evens, P_r = sum over 1 <= x <= 2^r
of chi(T^r x)/x. The accumulated imbalance g_r starts at date 0
and stops before r. The supply is incoming minus present H mass.

* pond_signal. There is one constant C for all dates r such that
    |P_r - sum_x g_r(x) supply(x)| <= C.
  The sum is absolutely convergent at each fixed r. The proof
  compares h_{kk(x)}(x)/x with 1/x on every ternary interval.
  At early dates use the parity flip. Later dates are tests of a
  fixed prefix endpoint, so progression erasure applies.
* pond_band, pond_mean_band. With d the density of misses and
  lambda = log(4/3)/2, the cluster values of P_r/r lie between
  (9/35) lambda d and lambda d. Those of sum_{1..n} P_r/n^2 lie
  between half these endpoints. Flux is used only on a limiting
  invariant test, as the supply has both signs.
* harmonic_parity_test, harmonic_parity_cesaro. Each of the two
  liminf tests and each limit-zero statement is equivalent to
  the full conjecture. The required upper bounds remain open.

No ATG error comparison or additional stopping-time hypothesis
is needed here. This file does not establish a sublinear bound.
-/

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

/-- The shortcut parity sign, positive on odd arguments. -/
noncomputable def pondSign (x : ℕ) : ℝ := if Odd x then 1 else -1

noncomputable def pondBit (j x : ℕ) : ℝ := pondSign (T^[j] x)

noncomputable def pondChange (r x : ℕ) := ∑ j ∈ range r, pondBit j x

/-- The test in Anton Shakov n-fe070cfb23. -/
noncomputable def pondP (r : ℕ) := ∑ x ∈ Icc 1 (2^r), pondBit r x/(x:ℝ)

lemma pond_bit_bound (j x : ℕ) : |pondBit j x| ≤ 1 := by
  unfold pondBit pondSign
  split <;> norm_num

lemma pond_change_bound (r x : ℕ) : |pondChange r x| ≤ r :=
  track_bounded _ _ (fun j => pond_bit_bound j x)

lemma pond_odd (x : ℕ) (u : Odd y) : pondSign (x+y) = -pondSign x := by
  simp only [pondSign,Nat.odd_iff] at *
  split_ifs <;> first | omega | norm_num

lemma pond_step (j x : ℕ) : pondBit j (T x) = pondBit (j+1) x := by
  rw [pondBit,pondBit,Function.iterate_succ_apply]

def PondFlip (r : ℕ) (f : ℕ → ℝ) :=
  ∀ x q, Odd q → f (x+2^r*q) = -f x

lemma pond_flip (r : ℕ) : PondFlip r (pondBit r) := by
  intro x q u
  change pondSign (shortcutStep^[r] (x+2^r*q)) = -pondSign (shortcutStep^[r] x)
  rw [shortcutIterate_add_two_pow_mul]
  exact pond_odd _ (((by decide : Odd (3:ℕ)).pow).mul u)

lemma pond_after (u : t ≤ r) : ∃ g : ℕ → ℕ → ℝ, (∀ j y, |g j y| ≤ 1) ∧
    pondBit r = elmRead t g := by
  refine ⟨fun _ => pondBit (r-t),fun _ => pond_bit_bound _,?_⟩
  ext x
  change pondSign (T^[r] x) = pondSign (T^[r-t] (T^[t] x))
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel u]

lemma pond_prefix (b : ∀ i, |f i| ≤ 1) (g : ∀ x, f (x+q) = -f x) (N : ℕ) :
    |∑ i ∈ range N, f i| ≤ q := by
  have v := track_shift N q f b
  simp only [Nat.add_comm q _,g,sum_neg_distrib] at v
  rw [abs_le] at v ⊢
  constructor <;> linarith only [v.1,v.2]

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

noncomputable def pondMask (p b : ℕ) (f : ℕ → ℝ) (N : ℕ) :=
  ∑ x ∈ range N, elmMask (3^p) b x * f x

def PondRead (t : ℕ) (f : ℕ → ℝ) :=
  (∃ i ≤ t, PondFlip i f) ∨ ∃ g, (∀ j y, |g j y| ≤ 1) ∧ f = elmRead t g

lemma pond_read (t r : ℕ) : PondRead t (pondBit r) := by
  rcases le_total r t with u|u
  · exact Or.inl ⟨r,u,pond_flip r⟩
  exact Or.inr (pond_after u)

lemma pond_simple (h : ∀ i, |f i| ≤ 1) (v : PondFlip i f) (p b N : ℕ) :
    |pondMask p b f N| ≤ 2^i*(3:ℝ)^p := by
  rw [← show (↑(2^i*3^p:ℕ):ℝ)=2^i*3^p by norm_cast]
  refine pond_prefix (fun x => ?_) (fun x => ?_) N
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (elm_mask_bound (by positivity) b x)).trans (h x)
  rw [v x _ (by exact (by decide : Odd (3:ℕ)).pow),elmMask,elmMask,
    Nat.add_mul_mod_self_right,mul_neg]

lemma pond_early (h : ∀ i, |f i| ≤ 1) (u : i ≤ t) (v : PondFlip i f)
    (b : ℕ) (w : 2*p ≤ t) (l : 16^t ≤ N) (hc : 0 ≤ C) :
    (3:ℝ)^p*|pondMask p b f N| ≤ elmRate 6 C t * N := by
  have e : (3:ℝ)^p ≤ 2^t := by exact_mod_cast elm_mid w
  have f₁ : (2:ℝ)^i ≤ 2^t := pow_le_pow_right₀ (by norm_num) u
  have f₂ : 0 ≤ C/(t:ℝ)^6 := by positivity
  calc
    _ ≤ (2:ℝ)^t * (2^t * 2^t) :=
      mul_le_mul e ((pond_simple h v p b N).trans (mul_le_mul f₁ e (by positivity) (by positivity)))
        (abs_nonneg _) (by positivity)
    _ = (1/2:ℝ)^t*16^t := by rw [← mul_pow,← mul_pow,← mul_pow];norm_num
    _ ≤ elmRate 6 C t * N :=
      mul_le_mul (by unfold elmRate;linarith only [f₂,
        show 0 ≤ (1/2:ℝ)^t by positivity]) (by exact_mod_cast l)
        (by positivity) (elm_nn 6 hc _)

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

def PondEstimate (D : ℕ) (C : ℝ) :=
  ∀ (t p r N : ℕ), 0 < t → D*p ≤ t → r < 3^p → 16^t ≤ N →
  ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → PondRead t f →
    (3:ℝ)^p * |pondMask p r f N| ≤ elmRate 6 C t * N

theorem pond_estimate : ∃ D C, 2 ≤ D ∧ 0 < C ∧ PondEstimate D C := by
  obtain ⟨B,C,_,hc,h⟩ := track_erase 6
  refine ⟨max 2 B,C,le_max_left ..,hc,?_⟩
  intro t p r N v b g z f hf d
  rcases d with ⟨i,u,l⟩|⟨F,hg,rfl⟩
  · exact pond_early hf u l _ ((Nat.mul_le_mul_right _ (le_max_left ..)).trans b) z hc.le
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
    l le_rfl (by simpa using g.le) _ hg
  apply elm_budget 6 hc.le z u w h₁
  rw [← elm_track g]
  have e := elm_round (by positivity : 0 < 3^p) r hf u
  have a : (↑(N-3^p*(2^t*U)):ℝ) ≤ 4^t := by exact_mod_cast m
  unfold pondMask
  rw [abs_le] at e ⊢
  constructor <;> linarith only [e.1,e.2,a,show 0 ≤ (4:ℝ)^t by positivity,
    le_abs_self (∑ x ∈ range (3^p*(2^t*U)), elmMask (3^p) r x * elmRead t F x),
    neg_le_abs (∑ x ∈ range (3^p*(2^t*U)), elmMask (3^p) r x * elmRead t F x)]

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

lemma pond_mix (p x : ℕ) :
    ∑ r ∈ range (3^p), h p r * elmMask (3^p) r x = h p x - 1 := by
  simp only [elmMask,mul_sub,sum_sub_distrib,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]
  rw [← sum_div,h_sum,div_self (by positivity : (3:ℝ)^p ≠ 0)]
  congr 1
  rw [sum_eq_single_of_mem (x % 3^p) (mem_range.mpr (Nat.mod_lt _ (by positivity)))]
  · rw [ite_eq_left rfl,mul_one]
    exact h_congr ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _))
  intro i _ ne
  rw [ite_eq_right ne.symm,mul_zero]

noncomputable def pondBlend (p : ℕ) (f : ℕ → ℝ) (N : ℕ) :=
  ∑ x ∈ range N, (h p x - 1)*f x

lemma pond_blend (e : PondEstimate D C) (u : 0 < t) (v : D*p ≤ t)
    (w : 16^t ≤ N) (b : ∀ i, |f i| ≤ 1) (g : PondRead t f) :
    |pondBlend p f N| ≤ elmRate 6 C t * N := by
  have a : pondBlend p f N = ∑ r ∈ range (3^p), h p r * pondMask p r f N := by
    unfold pondMask pondBlend
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,pond_mix]
  rw [a]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have z (r : ℕ) (m : r ∈ range (3^p)) :
      |h p r * pondMask p r f N| ≤ h p r * (elmRate 6 C t * N / (3:ℝ)^p) := by
    rw [abs_mul,abs_of_nonneg (h_nonneg ..)]
    refine mul_le_mul_of_nonneg_left ?_ (h_nonneg ..)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact e _ _ _ _ u v (mem_range.mp m) w f b g
  refine (sum_le_sum z).trans_eq ?_
  rw [← sum_mul,h_sum,mul_div_cancel₀ _ (by positivity)]

lemma pond_abel (hc : 0 < C) (e : PondEstimate D C) (u : 0 < t) (v : D*p ≤ t)
    (w : 16^t ≤ L) (l : L ≤ N) (q : N ≤ 16*L)
    (b : ∀ i, |f i| ≤ 1) (g : PondRead t f) :
    |∑ x ∈ Ico L N, (h p x - 1)*f x/(x:ℝ)| ≤ 17*elmRate 6 C t := by
  have a := elm_abel_bound (elm_nn 6 hc.le t) (lt_of_lt_of_le (by positivity) w)
    l q (f:=pondBlend p f) (fun i m => pond_blend e u v (w.trans m) b g)
  have z (i : ℕ) : pondBlend p f (i+1)-pondBlend p f i = (h p i - 1)*f i := by
    rw [pondBlend,pondBlend,sum_range_succ,add_sub_cancel_left]
  simpa only [z] using a

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

noncomputable def pondErr (f : ℕ → ℝ) (x : ℕ) :=
  f x * TaoDensity.H x - f x / (x:ℝ)

def PondOsc (η : ℝ) :=
  ∀ p k : ℕ, 1 ≤ p → p ≤ k →
    ∑ x ∈ range (3^k), |h k x-h p x| ≤ 3^k*(η/(p:ℝ)^6)

lemma pond_local (o : PondOsc η) (v : 1 ≤ p) (e : p ≤ k)
    (u : 3^k ≤ L) (w : N ≤ 3^(k+1)) (b : ∀ i, |f i| ≤ 1) :
    |∑ x ∈ Ico L N, (pondErr f x - (h p x - 1)*f x/(x:ℝ))| ≤ 3*(η/(p:ℝ)^6) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have z (x : ℕ) (m : x ∈ Ico L N) :
      |pondErr f x - (h p x - 1)*f x/(x:ℝ)| ≤ |h (k+1) x-h p x|/(3:ℝ)^k := by
    obtain ⟨l,r⟩ := mem_Ico.mp m
    have d := u.trans l
    have c := r.trans_le w
    have a : pondErr f x - (h p x - 1)*f x/(x:ℝ) = f x*(h (k+1) x-h p x)/x := by
      rw [pondErr,TaoDensity.H,kk,shell_kk d c]
      ring
    rw [a,abs_div,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x),abs_mul]
    exact div_le_div₀ (abs_nonneg _) (mul_le_of_le_one_left (abs_nonneg _) (b x))
      (by positivity) (by exact_mod_cast d)
  refine (sum_le_sum z).trans ?_
  rw [← sum_div,div_le_iff₀ (by positivity)]
  have l : Ico L N ⊆ range (3^(k+1)) :=
    fun x m => mem_range.mpr ((mem_Ico.mp m).2.trans_le w)
  refine (sum_le_sum_of_subset_of_nonneg l (fun _ _ _ => abs_nonneg _)).trans
    ((o p (k+1) v (by omega)).trans_eq ?_)
  rw [pow_succ]
  ring

lemma pond_shell (o : PondOsc η) (hc : 0 < C) (a : PondEstimate D C)
    (h₁ : 1 ≤ p) (e : p ≤ k) (t₁ : 0 < t) (v : D*p ≤ t)
    (w : 16^t ≤ 3^k) (u : 3^k ≤ L) (q : L ≤ N) (d : N ≤ 3^(k+1))
    (b : ∀ i, |f i| ≤ 1) (g : PondRead t f) :
    |∑ x ∈ Ico L N, pondErr f x| ≤ 3*(η/(p:ℝ)^6)+17*elmRate 6 C t := by
  have z := pond_local o h₁ e u d b
  have l := pond_abel hc a t₁ v (w.trans u) q
    (by rw [pow_succ] at d;omega : N ≤ 16*L) b g
  rw [sum_sub_distrib] at z
  exact (abs_le.mpr (by rw [abs_le] at z l;constructor <;> linarith only [z.1,z.2,l.1,l.2]))

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

lemma pond_groups (h : Summable w) (g : ∀ i, 0 ≤ w i) (q₀ : 0 < q) :
    Summable (fun n => w (n/q)) := by
  apply summable_of_sum_le (c:=(q:ℝ)*∑' i, w i) (fun _ => g _)
  intro S
  let m := S.sup id+1
  have v : S ⊆ range (q*m) := by
    intro x h
    exact mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f:=id) h))
      (Nat.le_mul_of_pos_left _ q₀))
  refine (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => g _)).trans ?_
  have e := track_range 0 m q (fun x => w (x/q))
  simp only [mul_zero,zero_add,Nat.Ico_zero_eq_range,Nat.add_mul_div_left _ _ q₀] at e
  rw [e]
  refine (sum_le_sum (g:=fun _ => ∑' i, w i) fun x t => ?_).trans_eq ?_
  · rw [Nat.div_eq_of_lt (mem_range.mp t)]
    simpa only [zero_add] using h.sum_le_tsum (range m) (fun i _ => g i)
  rw [sum_const,card_range,nsmul_eq_mul]

noncomputable def pondRate (D : ℕ) (C η : ℝ) (p : ℕ) :=
  3*(η/(p:ℝ)^6)+17*elmRate 6 C (D*p)

lemma pond_rate (d : 2 ≤ D) (hc : 0 < C) (hη : 0 < η) :
    Summable (pondRate D C η) ∧ ∀ i, 0 ≤ pondRate D C η i := by
  constructor
  · have u := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 6)).mul_left η
    have v := (elm_rate_sum (by decide : 1 < 6) C).comp_injective
      (i:=fun i => D*i) (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) eq)
    simp only [mul_one_div] at u
    exact (u.mul_left 3).add (v.mul_left 17)
  intro i
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (elm_nn 6 hc.le _))

/-- The estimate is uniform over all reading dates. At late
shells it also applies to a fixed test with the sign flip. -/
def PondControl (R : ℕ) (w : ℕ → ℝ) :=
  ∀ k ≥ R, ∀ L N, 3^k ≤ L → L ≤ N → N ≤ 3^(k+1) →
    ∀ f, (∀ i, |f i| ≤ 1) → ((∃ r, f = pondBit r) ∨ ∃ r ≤ k/R, PondFlip r f) →
      |∑ x ∈ Ico L N, pondErr f x| ≤ w k

theorem pond_control : ∃ R w, 0 < R ∧ Summable w ∧ (∀ i, 0 ≤ w i) ∧ PondControl R w := by
  obtain ⟨D,C,d,hc,a⟩ := pond_estimate
  obtain ⟨η,hη,o⟩ := h_osc
  obtain ⟨s,v⟩ := pond_rate d hc hη
  have m : 0 < 4*D := by omega
  refine ⟨4*D,_,m,pond_groups s v m,fun _ => v _,?_⟩
  intro k y L N u q l f b g
  let p := k/(4*D)
  have e : 1 ≤ p := (Nat.le_div_iff_mul_le m).mpr (by simpa using y)
  have h : p ≤ k := Nat.div_le_self _ _
  have j : p ≤ D*p := Nat.le_mul_of_pos_left _ (by omega)
  have z : 16^(D*p) ≤ 3^k := by
    have c : 4*(D*p) ≤ k := by rw [← Nat.mul_assoc];exact Nat.mul_div_le .. 
    refine (Nat.pow_le_pow_left (by decide : 16 ≤ 3^4) (D*p)).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) c
  apply pond_shell (η:=η) o hc a e h (by omega : 0 < D*p) le_rfl z u q l b
  rcases g with ⟨r,rfl⟩|⟨r,i,f⟩
  · exact pond_read .. 
  exact Or.inl ⟨r,i.trans j,f⟩

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

lemma pond_plain (b : ∀ i, |f i| ≤ 1) (g : PondFlip r f) (N : ℕ) :
    |∑ i ∈ range N, f i| ≤ (2:ℝ)^r := by
  have v := pond_prefix b (q:=2^r)
    (fun x => by simpa using g x 1 (by decide)) N
  exact_mod_cast v

lemma pond_short (e : 0 < L) (u : L ≤ N) (b : ∀ i, |f i| ≤ 1) (g : PondFlip r f) :
    |∑ x ∈ Ico L N, f x/(x:ℝ)| ≤ 3*(2:ℝ)^r/L := by
  let G (j : ℕ) := ∑ x ∈ range j, f x
  let B (i : ℕ) := (2:ℝ)^r/i
  have j (i : ℕ) (h : L ≤ i) : |G i/i| ≤ B L := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    exact div_le_div₀ (by positivity) (pond_plain b g i) (by positivity) (by exact_mod_cast h)
  have z (x : ℕ) : G (x+1)-G x = f x := by rw [show G (x+1)=G x+f x from sum_range_succ ..,
    add_sub_cancel_left]
  have a := elm_abel G e u
  simp_rw [z] at a
  rw [a]
  refine (abs_add_le ..).trans ?_
  have p := (abs_sub _ _).trans (add_le_add (j N u) (j L le_rfl))
  refine (add_le_add p (abs_sum_le_sum_abs ..)).trans ?_
  have t : ∑ i ∈ Ico L N, |G (i+1)/(↑(i+1):ℝ)/i| ≤ B L := by
    have d (i : ℕ) (h : i ∈ Ico L N) :
        |G (i+1)/(↑(i+1):ℝ)/i| ≤ B i - B (i+1) := by
      have l := e.trans_le (mem_Ico.mp h).1
      rw [abs_div,abs_div,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i),
        abs_of_nonneg (Nat.cast_nonneg (i+1) : (0:ℝ) ≤ ↑(i+1))]
      refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (pond_plain b g _)
        (by positivity)) (by positivity : 0 ≤ (i:ℝ))).trans_eq ?_
      unfold B
      push_cast
      field_simp
      ring
    refine (sum_le_sum d).trans ?_
    have v := sum_Ico_sub B u
    rw [sum_sub_distrib] at v ⊢
    linarith only [v,show 0 ≤ B N by unfold B;positivity]
  unfold B at *
  rw [mul_div_assoc]
  linarith only [t]

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

noncomputable def pondTotal (f : ℕ → ℝ) (N : ℕ) :=
  ∑ x ∈ range N, pondErr f x

lemma pond_diff (f : ℕ → ℝ) (h : L ≤ N) :
    pondTotal f N - pondTotal f L = ∑ x ∈ Ico L N, pondErr f x := by
  rw [sum_Ico_eq_sub _ h]
  rfl

lemma pond_pack (v : ∀ i, 0 ≤ w i) (a : PondControl R w)
    (b : ∀ i, |f i| ≤ 1) (g : ∀ k ≥ R, (∃ r, f = pondBit r) ∨ ∃ r ≤ k/R, PondFlip r f)
    (N : ℕ) (u : R ≤ m) :
    |pondTotal f (min N (3^m))| ≤ |pondTotal f (min N (3^R))|+∑ k ∈ Ico R m, w k := by
  induction m, u using Nat.le_induction with
  | base => simp
  | succ m p ih =>
    rw [sum_Ico_succ_top p,← add_assoc]
    have h : |pondTotal f (min N (3^(m+1))) - pondTotal f (min N (3^m))| ≤ w m := by
      have l : 3^m ≤ (3:ℕ)^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rcases le_total N (3^m) with t|t
      · rw [min_eq_left t,min_eq_left (t.trans l),sub_self,abs_zero]
        exact v _
      rw [min_eq_right t,pond_diff _ (le_min t l)]
      exact a m p _ _ le_rfl (le_min t l) (min_le_right ..) f b (g _ p)
    exact (abs_le.mpr (by rw [abs_le] at h ih; constructor <;> linarith only [h.1,h.2,ih.1,ih.2]))

lemma pond_head (b : ∀ i, |f i| ≤ 1) (z : N ≤ L) :
    |pondTotal f N| ≤ ∑ x ∈ range L, (TaoDensity.H x + 1/(x:ℝ)) := by
  unfold pondTotal
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun x => TaoDensity.H x + 1/(x:ℝ))
    (range_mono z) fun _ _ _ => add_nonneg (H_nonneg _) (by positivity))
  refine sum_le_sum fun x _ => ?_
  rw [pondErr]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (H_nonneg _),abs_div,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  exact add_le_add (mul_le_of_le_one_left (H_nonneg _) (b x))
    (div_le_div_of_nonneg_right (b x) (by positivity))

theorem pond_uniform : ∃ C : ℝ, ∀ r N, |pondTotal (pondBit r) N| ≤ C := by
  obtain ⟨R,w,_,s,v,a⟩ := pond_control
  refine ⟨(∑ x ∈ range (3^R), (TaoDensity.H x + 1/(x:ℝ)))+∑' i, w i,fun r N => ?_⟩
  let m := max R (Nat.log 3 N + 1)
  have l := pond_pack v a (pond_bit_bound r) (fun _ _ => Or.inl ⟨r,rfl⟩) N (show R ≤ m from le_max_left ..)
  have z : N ≤ 3^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 3) N).le.trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  rw [min_eq_left z] at l
  exact l.trans (add_le_add (pond_head (pond_bit_bound _) (min_le_right ..))
    (s.sum_le_tsum _ (fun i _ => v i)))

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

/-- For a fixed number of steps both boundary windows in
the finite flux formula tend to zero. -/
lemma pond_near (b : ∀ i, |f i| ≤ 1) (g : PondFlip r f)
    (J L N : ℕ → ℕ) (u : Tendsto J atTop atTop)
    (q : ∀ j, 3^(J j) ≤ L j) (v : ∀ j, L j ≤ N j)
    (z : ∀ j, N j ≤ 3^(J j+1)) :
    Tendsto (fun j => ∑ x ∈ Ico (L j) (N j), f x*TaoDensity.H x) atTop (𝓝 0) := by
  obtain ⟨R,w,hR,s,_,a⟩ := pond_control
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<3)).comp u
  have l : Tendsto L atTop atTop := tendsto_atTop_mono q t
  have h : Tendsto (fun j => (3:ℝ)*2^r/L j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp l)
  have e := (s.tendsto_atTop_zero.comp u).add h
  rw [zero_add] at e
  refine squeeze_zero_norm' ?_ e
  filter_upwards [u.eventually (eventually_ge_atTop R),
    u.eventually (eventually_ge_atTop (r*R))] with i y m
  have h₁ := a (J i) y _ _ (q i) (v i) (z i) f b
    (Or.inr ⟨r,(Nat.le_div_iff_mul_le hR).mpr m,g⟩)
  have h₂ := pond_short (lt_of_lt_of_le (by positivity) (q i)) (v i) b g
  simp only [pondErr,sum_sub_distrib] at h₁
  rw [Real.norm_eq_abs]
  rw [abs_le] at h₁ h₂ ⊢
  dsimp only [Function.comp_apply]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

noncomputable def pondChoose (b j x : ℕ) :=
  if x%2=b then pondBit (j+1) x else 0

lemma pond_choose (b j : ℕ) : PondFlip (j+1) (pondChoose b j) := by
  intro x q u
  have e : (x+2^(j+1)*q)%2 = x%2 := by rw [pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
  rw [pondChoose,pondChoose,e,pond_flip _ _ _ u]
  split <;> simp

lemma pond_choose_bound (b j x : ℕ) : |pondChoose b j x| ≤ 1 := by
  rw [pondChoose]
  split
  · exact pond_bit_bound ..
  norm_num

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

noncomputable def pondAmount (r N : ℕ) :=
  ∑ x ∈ range N, pondBit r x * TaoDensity.H x

lemma pond_long (u : 2^r < N) :
    |(∑ x ∈ range N, pondBit r x/(x:ℝ)) - pondP r| ≤ 3 := by
  have v : Icc 1 (2^r) = Ico 1 (2^r+1) := by ext; simp
  have z : pondP r = ∑ x ∈ range (2^r+1), pondBit r x/(x:ℝ) := by
    rw [pondP,v,← sum_range_add_sum_Ico _ (Nat.succ_pos (2^r) : 1 ≤ 2^r+1)]
    simp
  rw [z,← sum_Ico_eq_sub _ (show 2^r+1 ≤ N from u)]
  refine (pond_short (Nat.succ_pos (2^r)) u (pond_bit_bound _) (pond_flip _)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith

theorem pond_amount : ∃ C : ℝ, ∀ r N, 2^r < N → |pondAmount r N - pondP r| ≤ C := by
  obtain ⟨B,h⟩ := pond_uniform
  refine ⟨B+3,fun r N u => ?_⟩
  have t := h r N
  simp only [pondTotal,pondErr,sum_sub_distrib] at t
  exact (abs_sub_le _ (∑ x ∈ range N, pondBit r x/(x:ℝ)) _).trans (add_le_add t (pond_long u))

lemma pond_delta (r x : ℕ) :
    pondChange r (T x) - pondChange r x = pondBit r x - pondBit 0 x := by
  unfold pondChange
  simp_rw [pond_step]
  rw [← sum_sub_distrib]
  exact sum_range_sub (fun i => pondBit i x) r

lemma pond_cut (f : ℕ → ℝ) (M : ℕ) :
    ∑ y ∈ range (6*M), f y * supply y =
      (∑ y ∈ range (6*M), f (T (2*y))*TaoDensity.H (2*y)) +
      (∑ y ∈ range (2*M), f (T (2*y+1))*TaoDensity.H (2*y+1)) -
      ∑ y ∈ range (6*M), f y * TaoDensity.H y := by
  have h : (∑ x ∈ range (6*M), if x%3=2 then f x*TaoDensity.H ((2*x-1)/3) else 0) =
      ∑ y ∈ range (2*M), f (T (2*y+1))*TaoDensity.H (2*y+1) := by
    rw [show 6*M=3*(2*M) by ring,sum_three_mul]
    refine sum_congr rfl fun y _ => ?_
    have e : T (2*y+1)=3*y+2 := by have := T_odd (odd_two_mul_add_one y);omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),e,
      show (2*(3*y+2)-1)/3=2*y+1 by omega]
    ring
  rw [← h,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [supply,InvariantDensity.D,T_even]
  split <;> ring

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

noncomputable def pondEnd (b j L N : ℕ) :=
  ∑ x ∈ Ico L N, pondChoose b j x * TaoDensity.H x

lemma pond_end_range (v : b ≤ 1) (j N : ℕ) :
    ∑ x ∈ range (2*N), pondChoose b j x * TaoDensity.H x =
      ∑ y ∈ range N, pondBit j (T (2*y+b))*TaoDensity.H (2*y+b) := by
  rw [sum_two_mul]
  refine sum_congr rfl fun y _ => ?_
  have l : (2*y+1)%2=1 := by omega
  have e : (2*y)%2=0 := by omega
  rw [pondChoose,pondChoose,e,l,pond_step]
  rcases (show b = 0 ∨ b=1 by omega) with rfl|rfl <;> simp

lemma pond_end (v : b ≤ 1) (j : ℕ) (u : L ≤ N) :
    pondEnd b j (2*L) (2*N) =
      ∑ y ∈ Ico L N, pondBit j (T (2*y+b))*TaoDensity.H (2*y+b) := by
  rw [pondEnd,sum_Ico_eq_sub _ (Nat.mul_le_mul_left 2 u),pond_end_range v,
    pond_end_range v,sum_Ico_eq_sub _ u]

lemma pond_ratio (b j : ℕ) (u : 3^i ≤ L) (v : L ≤ N) (z : N ≤ 3^(i+1)) :
    Tendsto (fun n => pondEnd b j (L*3^n) (N*3^n)) atTop (𝓝 0) := by
  refine pond_near (pond_choose_bound b j) (pond_choose b j) (fun n => i+n)
    (fun n => L*3^n) (fun n => N*3^n) (by simpa only [Nat.add_comm i] using tendsto_add_atTop_nat i)
    (fun n => ?_) (fun n => Nat.mul_le_mul_right _ v) (fun n => ?_)
  · rw [pow_add]
    exact Nat.mul_le_mul_right _ u
  rw [show i+n+1=i+1+n by omega,pow_add]
  exact Nat.mul_le_mul_right _ z

lemma pond_outer (j : ℕ) :
    Tendsto (fun n => pondEnd 1 j (2*(2*3^n)) (2*(3*3^n))) atTop (𝓝 0) := by
  simp_rw [← Nat.mul_assoc]
  exact pond_ratio 1 j (by decide : 3^1 ≤ 2*2) (by decide) (by decide)

lemma pond_inner (j : ℕ) :
    Tendsto (fun n => pondEnd 0 j (2*(3*3^n)) (2*(6*3^n))) atTop (𝓝 0) := by
  have a := (pond_ratio 0 j (by decide : 3^1 ≤ 6) (by decide : 6 ≤ 9) (by decide)).add
    (pond_ratio 0 j (by decide : 3^2 ≤ 9) (by decide : 9 ≤ 12) (by decide))
  rw [zero_add] at a
  refine a.congr fun n => ?_
  rw [pondEnd,pondEnd,pondEnd,← Nat.mul_assoc,← Nat.mul_assoc,
    sum_Ico_consecutive _ (by omega : 6*3^n ≤ 9*3^n) (by omega : 9*3^n ≤ 12*3^n)]

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

lemma pond_adjacent (j M : ℕ) :
    pondAmount (j+1) (6*M) - pondAmount j (6*M) =
      (∑ y ∈ range (6*M), pondBit j y * supply y) +
      (pondEnd 1 j (2*(2*M)) (2*(3*M)) - pondEnd 0 j (2*(3*M)) (2*(6*M))) := by
  rw [pond_end (by decide : 1 ≤ 1) j (by omega : 2*M ≤ 3*M),
    pond_end (by decide : 0 ≤ 1) j (by omega : 3*M ≤ 6*M),
    pond_cut,pondAmount,pondAmount,sum_Ico_eq_sub _ (by omega : 2*M ≤ 3*M),
    sum_Ico_eq_sub _ (by omega : 3*M ≤ 6*M)]
  have z : (∑ x ∈ range (6*M), pondBit (j+1) x * TaoDensity.H x) =
      (∑ x ∈ range (3*M), pondBit j (T (2*x)) * TaoDensity.H (2*x)) +
      (∑ x ∈ range (3*M), pondBit j (T (2*x+1)) * TaoDensity.H (2*x+1)) := by
    rw [show 6*M=2*(3*M) by ring,sum_two_mul,sum_add_distrib]
    simp_rw [pond_step]
  rw [z]
  simp only [Nat.add_zero]
  ring

noncomputable def pondEdges (r M : ℕ) := ∑ j ∈ range r,
  (pondEnd 1 j (2*(2*M)) (2*(3*M)) - pondEnd 0 j (2*(3*M)) (2*(6*M)))

theorem pond_balance (r M : ℕ) :
    pondAmount r (6*M) - pondAmount 0 (6*M) =
      (∑ x ∈ range (6*M), pondChange r x * supply x) + pondEdges r M := by
  have v := sum_range_sub (fun i => pondAmount i (6*M)) r
  simp only [pond_adjacent,sum_add_distrib] at v
  rw [← v,pondEdges]
  congr 1
  simp only [pondChange,sum_mul]
  rw [sum_comm]

lemma pond_edges (r : ℕ) :
    Tendsto (fun n => pondEdges r (3^n)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range r) (fun j _ => (pond_outer j).sub (pond_inner j))
  simpa only [pondEdges,sub_zero,sum_const_zero] using h

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

noncomputable def pondSignal (r : ℕ) := ∑' x, pondChange r x * supply x

lemma pond_summable (r : ℕ) : Summable (fun x => pondChange r x * supply x) := by
  refine Summable.of_norm_bounded (supply_summable.norm.mul_left (r:ℝ)) fun x => ?_
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pond_change_bound ..) (norm_nonneg _)

lemma pond_signal_limit (r : ℕ) :
    Tendsto (fun n => pondAmount r (6*3^n) - pondAmount 0 (6*3^n)) atTop (𝓝 (pondSignal r)) := by
  have a : Tendsto (fun n : ℕ => 6*3^n) atTop atTop :=
    tendsto_atTop_mono (f:=fun n => 3^n) (fun n => by omega)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  have v := ((pond_summable r).hasSum.tendsto_sum_nat.comp a).add (pond_edges r)
  rw [add_zero] at v
  exact v.congr fun n => (pond_balance r (3^n)).symm

/-- Bounded additive error, with one constant for every date.
The sum on the right is absolutely convergent at each date. -/
theorem pond_signal : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |pondP r - pondSignal r| ≤ C := by
  obtain ⟨B,h⟩ := pond_amount
  have v : 0 ≤ B := (abs_nonneg _).trans (h 0 2 (by decide))
  refine ⟨2*B + |pondP 0|,by positivity,fun r => ?_⟩
  have a := (tendsto_const_nhds (x:=pondP r) |>.sub (pond_signal_limit r)).abs
  refine le_of_tendsto a ?_
  have e := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<3)).eventually
    (eventually_gt_atTop (2^r))
  filter_upwards [e] with n l
  have u := h r (6*3^n) (lt_of_lt_of_le l (by omega))
  have z := h 0 (6*3^n) (by
    rw [pow_zero]
    have g : 0 < (3:ℕ)^n := by positivity
    omega)
  rw [abs_le] at u z ⊢
  constructor <;> linarith only [u.1,u.2,z.1,z.2,le_abs_self (pondP 0),neg_le_abs (pondP 0)]

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open NeighbourSlopeWalk

lemma miss_step_sharp (l : 0 < x) (p : ¬ReachesOne x) :
    (2 * T x)^22 ≤ 2^(35*(x%2)) * x^22 := by
  rcases Nat.even_or_odd x with e|o
  · have g : 2 * T x = x := by simp only [T,ite_eq_left e];rw [Nat.even_iff] at e;omega
    rw [g,Nat.even_iff.mp e]
    simp
  rw [T_odd o,Nat.odd_iff.mp o]
  have z := show 100 < x from lt_of_not_ge (fun v => p (reachesOne_of_pos_le_one_hundred l v))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (100:ℕ)^22)
  calc
    _ = (100 * (3*x+1))^22 := by rw [mul_pow]
    _ ≤ (301*x)^22 := Nat.pow_le_pow_left (by omega) _
    _ = 301^22*x^22 := mul_pow ..
    _ ≤ (100^22 * 2^(35*1))*x^22 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := mul_assoc ..

lemma miss_orbit_sharp (t : ℕ) (l : 0 < x) (p : ¬ReachesOne x) :
    (2^t * T^[t] x)^22 ≤ 2^(35 * odds t x) * x^22 := by
  induction t generalizing x with
  | zero => simp [show odds 0 x = 0 from rfl]
  | succ t ih =>
    have u : 0 < T x := shortcutIterate_pos l 1
    have d : ¬ReachesOne (T x) := mt (shortcut_one x 1).mpr p
    have q := ih u d
    have r := miss_step_sharp l p
    rw [odds_succ',Function.iterate_succ_apply T]
    change _ ≤ 2^(35 * (x%2 + odds t (T x))) * x^22
    calc
      _ = 2^22 * (2^t * T^[t] (T x))^22 := by rw [pow_succ' (2:ℕ) t,mul_assoc,mul_pow]
      _ ≤ 2^22 * (2^(35*odds t (T x)) * (T x)^22) := Nat.mul_le_mul_left _ q
      _ = 2^(35 * odds t (T x)) * (2 * T x)^22 := by rw [mul_pow]; ring
      _ ≤ 2^(35 * odds t (T x)) * (2^(35*(x%2)) * x^22) := Nat.mul_le_mul_left _ r
      _ = _ := by rw [Nat.mul_add,pow_add];ring

theorem miss_count_sharp (l : 0 < x) (r : x ≤ 2^H) (p : ¬ReachesOne x) (t : ℕ) :
    22*t ≤ 35*odds t x + 22*H := by
  have v := shortcutIterate_pos l t
  have g : (2:ℕ)^(22*t) ≤ 2^(35*odds t x + 22*H) := by
    calc
      _ = (2^t)^22 := by rw [← pow_mul,Nat.mul_comm]
      _ ≤ (2^t * T^[t] x)^22 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ v) _
      _ ≤ _ := miss_orbit_sharp t l p
      _ ≤ 2^(35*odds t x) * (2^H)^22 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r _)
      _ = _ := by rw [← pow_mul,pow_add,Nat.mul_comm H 22]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp g

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

open NeighbourSlopeWalk

lemma pond_append (r x : ℕ) :
    pondChange (r+1) x = pondBit 0 x + pondChange r (T x) := by
  rw [pondChange,sum_range_succ',add_comm,pondChange]
  simp_rw [pond_step]

lemma pond_loop (r : ℕ) : |pondChange r 1| ≤ 1 := by
  induction r using Nat.twoStepInduction with
  | zero => simp [pondChange]
  | one => simpa only [pondChange,sum_range_one] using pond_bit_bound 0 1
  | more r ih _ =>
    rw [pond_append,pond_append,show T 1 = 2 by decide,show T 2 = 1 by decide,
      show pondBit 0 1 = 1 by simp [pondBit,pondSign],
      show pondBit 0 2 = -1 by simp [pondBit,pondSign,show ¬Odd (2:ℕ) by decide],← add_assoc,add_neg_cancel,zero_add]
    exact ih

lemma pond_home (z : T^[i] x = 1) (r : ℕ) :
    |pondChange r x| ≤ (i:ℝ) + 1 := by
  induction i generalizing x r with
  | zero =>
    rw [Function.iterate_zero_apply] at z
    simpa only [z,Nat.cast_zero,zero_add] using pond_loop r
  | succ i ih =>
    rw [Function.iterate_succ_apply] at z
    cases r with
    | zero => simp [pondChange];positivity
    | succ r =>
      rw [pond_append]
      refine (abs_add_le ..).trans ((add_le_add (pond_bit_bound ..) (ih z r)).trans_eq ?_)
      push_cast
      ring

lemma pond_odds (r x : ℕ) : pondChange r x = 2*(odds r x:ℝ)-r := by
  induction r with
  | zero => simp [pondChange,odds]
  | succ r ih =>
    have e : pondBit r x = 2*(↑(shortcutStep^[r] x % 2):ℝ)-1 := by
      change pondSign (shortcutStep^[r] x) = _
      rw [pondSign]
      split
      · next t => rw [Nat.odd_iff.mp t];norm_num
      · next t =>
        rw [show shortcutStep^[r] x%2=0 by rw [Nat.odd_iff] at t;omega]
        norm_num
    rw [pondChange,sum_range_succ,e,odds]
    unfold pondChange at ih
    rw [ih]
    push_cast
    ring

lemma pond_miss (l : 0 < x) (q : ¬ReachesOne x) (r : ℕ) :
    9*(r:ℝ) - 44*x ≤ 35*pondChange r x := by
  have v : 22*(r:ℝ) ≤ 35*odds r x+22*x := by
    exact_mod_cast miss_count_sharp l (Nat.lt_two_pow_self (n:=x)).le q r
  rw [pond_odds]
  linarith only [v]

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {U : ℕ → ℕ} {ρ : ℝ}

noncomputable def pondRateAt (r x : ℕ) :=
  if x=0 then 1-flag (ReachesOne x) else pondChange r x/(r:ℝ)

lemma pond_rate_bound (r x : ℕ) : |pondRateAt r x| ≤ 1 := by
  rw [pondRateAt]
  split
  · have g := flag_bounds (ReachesOne x)
    rw [abs_le]
    constructor <;> linarith
  by_cases z : r = 0
  · simp [z]
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r),div_le_one (by positivity)]
  exact pond_change_bound ..

lemma pond_rate_move (r x : ℕ) :
    |pondRateAt r (T x) - pondRateAt r x| ≤ 2/(r:ℝ) := by
  by_cases z : x=0
  · rw [z,show T 0=0 by decide,sub_self,abs_zero]
    positivity
  have v : T x ≠ 0 := (shortcutStep_pos (Nat.pos_of_ne_zero z)).ne'
  rw [pondRateAt,pondRateAt,ite_eq_right z,ite_eq_right v,← sub_div,abs_div,pond_delta,
    abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add (pond_bit_bound ..) (pond_bit_bound ..)).trans (by norm_num))) (by positivity)

lemma pond_rate_signal (r : ℕ) :
    (∑' x, pondRateAt r x * supply x) = pondSignal r/r := by
  rw [pondSignal,← tsum_div_const]
  refine tsum_congr fun x => ?_
  by_cases z : x=0
  · simp [z,supply,InvariantDensity.D,TaoDensity.H]
  rw [pondRateAt,ite_eq_right z,div_mul_eq_mul_div]

noncomputable def pondScore (r : ℕ) := pondP r/(r:ℝ)

lemma pond_score_approx :
    Tendsto (fun r => pondScore r - pondSignal r/r) atTop (𝓝 0) := by
  obtain ⟨C,_,g⟩ := pond_signal
  have t : Tendsto (fun r : ℕ => C/(r:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm (fun r => ?_) t
  rw [pondScore,← sub_div,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  exact div_le_div_of_nonneg_right (g r) (by positivity)

def PondLimit (U : ℕ → ℕ) (f : ℕ → ℝ) :=
  ∀ x, Tendsto (fun n => pondRateAt (U n) x) atTop (𝓝 (f x))

lemma pond_subsequence (U : ℕ → ℕ) : ∃ f φ, StrictMono φ ∧ PondLimit (U ∘ φ) f := by
  let G (n x : ℕ) : Set.Icc (-1:ℝ) 1 :=
    ⟨pondRateAt (U n) x,abs_le.mp (pond_rate_bound ..)⟩
  obtain ⟨f,φ,g,t⟩ := CompactSpace.tendsto_subseq G
  exact ⟨fun x => f x,φ,g,fun x => (continuous_subtype_val.tendsto _).comp
    (tendsto_pi_nhds.mp t x)⟩

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {U : ℕ → ℕ} {ρ : ℝ}

lemma PondLimit.invariant (l : PondLimit U f) (u : Tendsto U atTop atTop) :
    ∀ x, f (T x) = f x := by
  intro x
  have a : Tendsto (fun n => (2:ℝ)/(U n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp u)
  have t := le_of_tendsto_of_tendsto' (((l (T x)).sub (l x)).abs) a
    (fun n => pond_rate_move (U n) x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp t)

lemma PondLimit.paid (l : PondLimit U f) (u : Tendsto U atTop atTop)
    (p : 0 < x) (q : ReachesOne x) : f x = 0 := by
  obtain ⟨i,z⟩ := (reachesOne_iff_shortcut x).mp q
  have t : Tendsto (fun n => ((i:ℝ)+1)/(U n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp u)
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto' (l x).abs t (fun n => ?_)
  rw [pondRateAt,ite_eq_right p.ne',abs_div,abs_of_nonneg (Nat.cast_nonneg (U n) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (pond_home z _) (by positivity)

lemma PondLimit.unpaid (l : PondLimit U f) (u : Tendsto U atTop atTop)
    (p : 0 < x) (q : ¬ReachesOne x) : 9/35 ≤ f x := by
  have t : Tendsto (fun n => (44:ℝ)*x/U n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp u)
  have h : (9:ℝ) - 0 ≤ 35*f x := by
    refine le_of_tendsto_of_tendsto (t.const_sub 9) ((l x).const_mul 35) ?_
    filter_upwards [u.eventually (eventually_gt_atTop 0)] with n e
    rw [pondRateAt,ite_eq_right p.ne',← mul_div_assoc,le_div_iff₀ (by positivity),
      sub_mul,div_mul_cancel₀ _ (by positivity)]
    exact pond_miss p q _
  linarith

lemma PondLimit.bounds (l : PondLimit U f) (u : Tendsto U atTop atTop) (x : ℕ) :
    9/35*(1-flag (ReachesOne x)) ≤ f x ∧ f x ≤ 1-flag (ReachesOne x) := by
  by_cases z : x=0
  · have c : f x = 1-flag (ReachesOne x) :=
      tendsto_nhds_unique (l x) (by simp [pondRateAt,z])
    rw [c]
    exact ⟨by linarith [(flag_bounds (ReachesOne x)).2],le_rfl⟩
  by_cases p : ReachesOne x
  · rw [flag_yes p,l.paid u (Nat.pos_of_ne_zero z) p]
    norm_num
  rw [flag_no p,sub_zero,mul_one]
  exact ⟨l.unpaid u (Nat.pos_of_ne_zero z) p,le_of_tendsto' (l x)
    (fun _ => (le_abs_self _).trans (pond_rate_bound ..))⟩

lemma PondLimit.score (l : PondLimit U f) (u : Tendsto U atTop atTop) :
    Tendsto (pondScore ∘ U) atTop (𝓝 (∑' x, f x * supply x)) := by
  have a : Tendsto (fun n => ∑' x, pondRateAt (U n) x * supply x) atTop
      (𝓝 (∑' x, f x * supply x)) := by
    refine tendsto_tsum_of_dominated_convergence supply_summable.norm
      (fun x => (l x).mul_const _) (Eventually.of_forall fun n x => ?_)
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (pond_rate_bound ..)
  simp_rw [pond_rate_signal] at a
  change Tendsto (fun n => pondScore (U n)) atTop _
  simpa only [Function.comp_apply,zero_add,sub_add_cancel] using (pond_score_approx.comp u).add a

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {U : ℕ → ℕ} {ρ : ℝ}

lemma pond_lost (p : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto badStartFraction atTop (𝓝 (1-ρ)) := by
  refine (p.const_sub 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n l
  exact sub_eq_of_eq_add (by rw [add_comm,basinOneFraction_add_badStartFraction l])

lemma pond_flag (x : ℕ) : flag (¬ReachesOne x) = 1-flag (ReachesOne x) := by
  unfold flag
  by_cases e : ReachesOne x <;> simp [e]

lemma pond_cash (p : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto (Av (fun x => flag (¬ReachesOne x))) atTop (𝓝 (1-ρ)) := by
  have t : ∀ x, ReachesOne (T x) ↔ ReachesOne x := fun x => (shortcut_one x 1).symm
  have z : ∀ x, ReachesOne (2*x) ↔ ReachesOne x := fun x =>
    (t (2*x)).symm.trans (by rw [T_even])
  exact flag_mean (fun x => not_congr (z x)) (R:=0) (fun x _ => not_congr (t x)) (pond_lost p)

lemma PondLimit.value (l : PondLimit U f) (u : Tendsto U atTop atTop)
    (p : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    9/35*scale*(1-ρ) ≤ ∑' x, f x * supply x ∧
    ∑' x, f x * supply x ≤ scale*(1-ρ) := by
  have t (x : ℕ) : 9/35*flag (¬ReachesOne x) ≤ f x ∧ f x ≤ flag (¬ReachesOne x) := by
    rw [pond_flag]
    exact l.bounds u x
  have b (x : ℕ) : 0 ≤ f x :=
    (mul_nonneg (by norm_num) (flag_bounds _).1).trans (t x).1
  have c (x : ℕ) : f x ≤ 1 := (t x).2.trans (flag_bounds _).2
  have d (x : ℕ) : f (2*x) = f x := (l.invariant u (2*x)).symm.trans (by rw [T_even])
  obtain ⟨r,h⟩ := eventual_mean b c d 0 (fun x _ => l.invariant u x)
  have e := flux_law b c d (R:=0) (fun x _ => l.invariant u x) h
  rw [range_zero,sum_empty,sub_zero] at e
  have v := pond_cash p
  have low : 9/35*(1-ρ) ≤ r := by
    refine le_of_tendsto_of_tendsto' (v.const_mul _) h (fun n => ?_)
    rw [Av,Av,← mul_div_assoc,mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => (t x).1) (by positivity)
  have hi : r ≤ 1-ρ := by
    refine le_of_tendsto_of_tendsto' h v (fun n => ?_)
    rw [Av,Av]
    exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => (t x).2) (by positivity)
  rw [e]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left low scale_pos.le],
    mul_le_mul_of_nonneg_left hi scale_pos.le⟩

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {U : ℕ → ℕ} {ρ : ℝ}

/-- Every cluster value of the parity score is between fixed
multiples of the density of misses. -/
theorem pond_band (p : Tendsto basinOneFraction atTop (𝓝 ρ)) (h : 0 < ε) :
    ∀ᶠ r in atTop, 9/35*scale*(1-ρ)-ε < pondScore r ∧ pondScore r < scale*(1-ρ)+ε := by
  by_contra v
  rw [eventually_atTop] at v
  push Not at v
  choose q m t using v
  have e : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [eventually_ge_atTop A] with i u
    exact u.trans (m i)
  obtain ⟨f,φ,g,l⟩ := pond_subsequence q
  have u := e.comp g.tendsto_atTop
  obtain ⟨a,b⟩ := l.value u p
  have d := l.score u
  obtain ⟨n,y,z⟩ := ((d.eventually (lt_mem_nhds ((sub_lt_self _ h).trans_le a))).and
    (d.eventually (gt_mem_nhds (b.trans_lt (lt_add_of_pos_right _ h))))).exists
  exact z.not_ge (t (φ n) y)

theorem pond_laws (p : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    ρ ≤ 1 ∧ (ρ = 1 ↔ ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  refine ⟨le_of_tendsto' p (fun n => prob_le n _),?_⟩
  rw [← harmonic_exact]
  have h := harmonic_home p
  constructor
  · intro l
    rwa [l,mul_one] at h
  intro u
  exact mul_left_cancel₀ scale_pos.ne' ((tendsto_nhds_unique h u).trans (mul_one _).symm)

theorem pond_alternative :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧ Tendsto pondScore atTop (𝓝 0) ∨
    ¬(∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop, δ < pondScore r := by
  obtain ⟨ρ,p,_⟩ := harmonic_law ash_one
  rw [ash_home] at p
  obtain ⟨u,v⟩ := pond_laws p
  rcases u.eq_or_lt with l|l
  · refine Or.inl ⟨v.mp l,Metric.tendsto_nhds.mpr fun ε e => ?_⟩
    filter_upwards [pond_band p e] with r a
    rw [Real.dist_eq,sub_zero,abs_lt]
    simpa only [l,sub_self,mul_zero,zero_sub,zero_add] using a
  let δ := 9/35*scale*(1-ρ)/2
  have e : 0 < δ := by have := scale_pos;unfold δ;positivity
  refine Or.inr ⟨mt v.mpr l.ne,δ,e,?_⟩
  filter_upwards [pond_band p e] with r a
  exact lt_of_eq_of_lt (by unfold δ;ring) a.1

theorem harmonic_parity_test :
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, pondScore r < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
    (Tendsto pondScore atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  have a : Tendsto pondScore atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, pondScore r < ε :=
    fun h _ e A => ((eventually_ge_atTop A).and (h.eventually (gt_mem_nhds e))).exists
  rcases pond_alternative with ⟨b,h⟩|⟨b,δ,e,q⟩
  · exact ⟨iff_of_true (a h) b,iff_of_true h b⟩
  obtain ⟨A,z⟩ := eventually_atTop.mp q
  have f : ¬(∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ r ≥ m, pondScore r < ε) := by
    intro g
    obtain ⟨r,l,u⟩ := g δ e A
    exact u.not_ge (z r l).le
  exact ⟨iff_of_false f b,iff_of_false (mt a f) b⟩

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {U : ℕ → ℕ} {ρ : ℝ}

noncomputable def pondMean (n : ℕ) :=
  (∑ i ∈ range n, pondP (i+1))/(n:ℝ)^2

lemma pond_triangle (n : ℕ) :
    (∑ i ∈ range n, (↑(i+1):ℝ)) = ((n:ℝ)^2+n)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

lemma pond_cesaro_cut (l : ∀ i ≥ K, η < pondScore (i+1) ∧ pondScore (i+1) < ε)
    (u : K ≤ n) :
    (∑ i ∈ range K, pondP (i+1)) + η*(((n:ℝ)^2+n)/2-((K:ℝ)^2+K)/2) ≤
      ∑ i ∈ range n, pondP (i+1) ∧
    (∑ i ∈ range n, pondP (i+1)) ≤
      (∑ i ∈ range K, pondP (i+1)) + ε*(((n:ℝ)^2+n)/2-((K:ℝ)^2+K)/2) := by
  rw [← pond_triangle n,← pond_triangle K,← sum_Ico_eq_sub _ u,
    ← sum_range_add_sum_Ico (fun i => pondP (i+1)) u,mul_sum,mul_sum]
  constructor
  · refine add_le_add le_rfl (sum_le_sum fun i m => ?_)
    exact ((lt_div_iff₀ (by positivity : 0 < (↑(i+1):ℝ))).mp (l i (mem_Ico.mp m).1).1).le
  refine add_le_add le_rfl (sum_le_sum fun i m => ?_)
  exact ((div_lt_iff₀ (by positivity : 0 < (↑(i+1):ℝ))).mp (l i (mem_Ico.mp m).1).2).le

lemma pond_cesaro_limit (c a b : ℝ) :
    Tendsto (fun n : ℕ => (c + a*(((n:ℝ)^2+n)/2-b))/(n:ℝ)^2) atTop (𝓝 (a/2)) := by
  have v := tendsto_natCast_atTop_atTop (R:=ℝ)
  have f : Tendsto (fun n : ℕ => (a/2)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop v
  have g : Tendsto (fun n : ℕ => (c-a*b)/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp v)
  have z := (f.add g).const_add (a/2)
  rw [zero_add,add_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  field_simp
  ring

lemma pond_cesaro_bound (l : ∀ᶠ i in atTop, a₁ < pondScore i ∧ pondScore i < a₂)
    (h : 0 < ε) :
    ∀ᶠ i in atTop, a₁/2-ε < pondMean i ∧ pondMean i < a₂/2+ε := by
  obtain ⟨K,g⟩ := eventually_atTop.mp l
  let c := ∑ i ∈ range K, pondP (i+1)
  let d := ((K:ℝ)^2+K)/2
  filter_upwards [eventually_ge_atTop K,
    (pond_cesaro_limit c a₁ d).eventually (lt_mem_nhds (sub_lt_self _ h)),
    (pond_cesaro_limit c a₂ d).eventually (gt_mem_nhds (lt_add_of_pos_right _ h))] with i u v w
  have t := pond_cesaro_cut (fun j e => g (j+1) (by omega)) u
  exact ⟨v.trans_le (div_le_div_of_nonneg_right t.1 (sq_nonneg _)),
    lt_of_le_of_lt (div_le_div_of_nonneg_right t.2 (sq_nonneg _)) w⟩

end CollatzConjecture.Ceiling.HarmonicParity

namespace CollatzConjecture.Ceiling.HarmonicParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {U : ℕ → ℕ} {ρ : ℝ}

theorem pond_mean_band (p : Tendsto basinOneFraction atTop (𝓝 ρ)) (h : 0 < ε) :
    ∀ᶠ i in atTop, 9/70*scale*(1-ρ)-ε < pondMean i ∧ pondMean i < scale*(1-ρ)/2+ε := by
  filter_upwards [pond_cesaro_bound (pond_band p h) (half_pos h)] with i v
  constructor <;> linarith only [v.1,v.2]

theorem pond_mean_alternative :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧ Tendsto pondMean atTop (𝓝 0) ∨
    ¬(∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop, δ < pondMean r := by
  obtain ⟨ρ,p,_⟩ := harmonic_law ash_one
  rw [ash_home] at p
  obtain ⟨u,v⟩ := pond_laws p
  rcases u.eq_or_lt with l|l
  · refine Or.inl ⟨v.mp l,Metric.tendsto_nhds.mpr fun ε e => ?_⟩
    filter_upwards [pond_mean_band p e] with r a
    rw [Real.dist_eq,sub_zero,abs_lt]
    simpa only [l,sub_self,mul_zero,zero_div,zero_sub,zero_add] using a
  let δ := 9/70*scale*(1-ρ)/2
  have e : 0 < δ := by have := scale_pos;unfold δ;positivity
  refine Or.inr ⟨mt v.mpr l.ne,δ,e,?_⟩
  filter_upwards [pond_mean_band p e] with r a
  exact lt_of_eq_of_lt (by unfold δ;ring) a.1

theorem harmonic_parity_cesaro :
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, pondMean r < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
    (Tendsto pondMean atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  have a : Tendsto pondMean atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, pondMean r < ε :=
    fun h _ e A => ((eventually_ge_atTop A).and (h.eventually (gt_mem_nhds e))).exists
  rcases pond_mean_alternative with ⟨b,h⟩|⟨b,δ,e,q⟩
  · exact ⟨iff_of_true (a h) b,iff_of_true h b⟩
  obtain ⟨A,z⟩ := eventually_atTop.mp q
  have f : ¬(∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ r ≥ m, pondMean r < ε) := by
    intro g
    obtain ⟨r,l,u⟩ := g δ e A
    exact u.not_ge (z r l).le
  exact ⟨iff_of_false f b,iff_of_false (mt a f) b⟩

end CollatzConjecture.Ceiling.HarmonicParity
