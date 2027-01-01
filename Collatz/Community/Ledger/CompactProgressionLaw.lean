import Collatz.Community.Ledger.CompactFluxSampler
import Collatz.Community.Ledger.SquareRootClock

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
# Compact sampling on individual binary words and trits

Take N=2^k L. Retain any nonempty set of residues modulo q=3*2^k,
even a single residue. Use the weights of CompactFluxSampler on
[N,3N] and a test f in [-1,1] with natural mean rho, invariant
under the shortcut on inputs >= H.

For every positive integer a there is D>=2 such that for
D*(k+1)<=t, L>=16^t and L>=2^t H,
* faille_word. On any one residue the unnormalized weighted
  sum times q is log(4/3)*rho + O_a(t^(-a)).
* faille_law. On any nonempty selection the normalized mean is
  rho + O_a(t^(-a)), independent of the size of the selection.
  The selected mass times q divided by the number of selected
  residues is at least log(4/3)/2.

Use the affine shortcut formula on each class and erasure of a
power of three via RareOctaveFlux.headland_rule. The compact
weights cost at most 18 times the relative prefix error by
summation by parts. The affine translation costs at most 81/L
in the estimate for one class after rescaling.

No estimate on the mean of an open Collatz event is asserted.
-/

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma faille_scale (q N x : ℕ) (u : 0 < q) :
    (q:ℝ) * hessianWeight (q*N) (q*x) = hessianWeight N x := by
  rw [hessianWeight,show 3*(q*N) = q*(3*N) by ring,← Nat.mul_sub,← Nat.mul_sub,
    Nat.mul_min_mul_left,hessianWeight]
  push_cast
  rcases Nat.eq_zero_or_pos x with rfl|a
  · simp
  field_simp

lemma faille_frac (ha : 0 < X) (hb : X ≤ Y) (hz : 0 ≤ Z) (hl : Z ≤ X) :
    |Z/Y^2 - Z/X^2| ≤ 2*(Y-X)/X^2 := by
  have h := ha.trans_le hb
  have p := div_le_div_of_nonneg_left hz (sq_pos_of_pos ha)
    (pow_le_pow_left₀ ha.le hb 2)
  rw [abs_of_nonpos (sub_nonpos.mpr p),neg_sub]
  field_simp
  have g : Z * (Y+X) ≤ 2*Y^2 := by
    refine (mul_le_mul (hl.trans hb) (show Y+X ≤ 2*Y by linarith)
      (by positivity) h.le).trans_eq ?_
    ring
  linarith only [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr hb)]

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma faille_lip (n : 0 < N) (v : x ≤ y) :
    |hessianWeight N y - hessianWeight N x| ≤ 3*((y:ℝ)-x)/N^2 := by
  let Z (z : ℕ) := ((min (z-N) (3*N-z):ℕ):ℝ)
  have w : (x:ℝ) ≤ y := by exact_mod_cast v
  have K : 0 ≤ ((y:ℝ)-x)/N^2 := div_nonneg (sub_nonneg.mpr w) (sq_nonneg _)
  by_cases u : N ≤ x
  · have a : (N:ℝ) ≤ x := by exact_mod_cast u
    have r : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) a
    have g : |Z y - Z x| ≤ (y:ℝ)-x := by
      have e : Z x+x ≤ Z y+y := by
        unfold Z
        exact_mod_cast (show min (x-N) (3*N-x)+x ≤ min (y-N) (3*N-y)+y by omega)
      have e' : Z y+x ≤ Z x+y := by
        unfold Z
        exact_mod_cast (show min (y-N) (3*N-y)+x ≤ min (x-N) (3*N-x)+y by omega)
      rw [abs_le]
      constructor <;> linarith only [e,e']
    have h := faille_frac r w (Z:=Z x) (by unfold Z;positivity)
      (by unfold Z;exact_mod_cast (show min (x-N) (3*N-x) ≤ x by omega))
    change |Z y/y^2 - Z x/x^2| ≤ _
    refine (abs_sub_le _ (Z x/y^2) _).trans ((add_le_add (show |Z y/y^2 - Z x/y^2| ≤ ((y:ℝ)-x)/x^2 from ?_) h).trans ?_)
    · rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (y:ℝ))]
      exact div_le_div₀ (sub_nonneg.mpr w) g (by positivity)
        (pow_le_pow_left₀ (by positivity) w 2)
    rw [← add_div,show (y:ℝ)-x+2*(y-x)=3*(y-x) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr w))
      (by positivity) (pow_le_pow_left₀ (by positivity) a 2)
  rw [hessian_off (x:=x) (N:=N) (by simp [u]),sub_zero,abs_of_nonneg (hessian_nn ..)]
  by_cases b : N ≤ y
  · have a : (N:ℝ) ≤ y := by exact_mod_cast b
    refine le_trans (b:=((y:ℝ)-x)/N^2) ?_ (by rw [mul_div_assoc];linarith)
    exact div_le_div₀ (sub_nonneg.mpr w) (by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show min (y-N) (3*N-y)+x ≤ y by omega))
      (by positivity) (pow_le_pow_left₀ (by positivity) a 2)
  rw [hessian_off (by simp [b]),mul_div_assoc]
  linarith

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma faille_abel (n : 0 < N) (c : 0 ≤ C)
    (w : ∀ i ≥ N, |f i| ≤ C*i) :
    |hessianMean (fun x => f (x+1)-f x) N| ≤ 18*C := by
  let W := hessianWeight N
  have e (x : ℕ) :
      W x * (f (x+1)-f x) =
        W (x+1)*f (x+1) - W x*f x + (W x-W (x+1))*f (x+1) := by ring
  change |∑ x ∈ Ico N (3*N), W x * (f (x+1)-f x)| ≤ _
  rw [sum_congr rfl (fun i _ => e i),sum_add_distrib,
    sum_Ico_sub (fun x => W x*f x) (show N ≤ 3*N by omega),
    show W (3*N)=0 by simp [W,hessianWeight],
    show W N=0 by simp [W,hessianWeight],zero_mul,zero_mul,sub_zero,zero_add]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 3/(N:ℝ)^2*(C*(3*N))) fun x m => ?_).trans_eq ?_
  · obtain ⟨l,u⟩ := mem_Ico.mp m
    rw [abs_mul,abs_sub_comm]
    have a : |W (x+1)-W x| ≤ 3/(N:ℝ)^2 := by
      simpa only [W,Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one] using
        faille_lip n (Nat.le_succ x)
    have b : ((x+1:ℕ):ℝ) ≤ 3*N := by exact_mod_cast u
    exact mul_le_mul a ((w _ (by omega)).trans (mul_le_mul_of_nonneg_left b c))
      (abs_nonneg _) (by positivity)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 3*N-N=2*N by omega]
  push_cast
  field_simp
  ring

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma faille_erase (hc : 0 < C) (h : HeadlandRule a D C)
    (u : 0 < t) (v : D*p ≤ t) (r₀ : r < 3^p)
    (l : 16^t ≤ N) (z : 2^t*H ≤ N) (b : ∀ i, |f i| ≤ 1) (g : HeadlandStable H f) :
    |(3:ℝ)^p * hessianMean (fun x => elmMask (3^p) r x * f x) N| ≤ 18*elmRate a C t := by
  let F := elmRead t (fun _ x => f x)
  let G := fun x => (3:ℝ)^p * pondMask p r F x
  have w (i : ℕ) (d : N ≤ i) : |G i| ≤ elmRate a C t * i := by
    unfold G
    rw [abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^p)]
    exact h _ _ _ _ u v r₀ (l.trans d) F (fun _ => b _)
      ⟨fun _ x => f x,fun _ _ => b _,rfl⟩
  have k := faille_abel (lt_of_lt_of_le (by positivity) l) (elm_nn a hc.le t) w
  refine le_trans (le_of_eq ?_) k
  congr 1
  unfold hessianMean
  rw [mul_sum]
  refine sum_congr rfl fun x m => ?_
  have e : F x = f x := headland_fixed g (z.trans (mem_Ico.mp m).1)
  change _ = _ * (G (x+1)-G x)
  unfold G pondMask
  rw [sum_range_succ,e]
  ring

lemma faille_range (N : ℕ) (f : ℕ → ℝ) :
    hessianMean f N = ∑ x ∈ range (3*N), hessianWeight N x * f x := by
  refine sum_subset (fun x m => mem_range.mpr (mem_Ico.mp m).2) fun x _ w => ?_
  rw [hessian_off w,zero_mul]

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def failleSum (f : ℕ → ℝ) (N q r L : ℕ) :=
  ∑ i ∈ range L, hessianWeight N (q*i+r) * f (q*i+r)

lemma faille_wrap (e : q*L=3*N) (z : q ≤ N) (v : r < 2*q) (f : ℕ → ℝ) :
    failleSum f N q r L = failleSum f N q (r%q) L := by
  by_cases a : r < q
  · rw [Nat.mod_eq_of_lt a]
  have u : r%q = r-q := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  let F (i : ℕ) := hessianWeight N (q*i+(r-q)) * f (q*i+(r-q))
  have b : F 0 = 0 := by
    unfold F
    rw [hessian_off (by rw [mem_Ico,mul_zero];omega),zero_mul]
  have d : F L = 0 := by
    unfold F
    rw [hessian_off (by rw [mem_Ico];omega),zero_mul]
  have t := sum_range_succ' F L
  rw [sum_range_succ,d,b,add_zero,add_zero] at t
  rw [u]
  refine Eq.trans ?_ t.symm
  exact sum_congr rfl fun i _ => by
    unfold F
    rw [show q*(i+1)+(r-q) = q*i+r by rw [mul_add,mul_one];omega]

lemma faille_group (e : q*L=3*N) (v : r < q) (f : ℕ → ℝ) :
    hessianMean (fun x => elmMask q r x * f x) N =
      failleSum f N q r L - hessianMean f N/q := by
  rw [faille_range,faille_range,← e]
  refine Eq.trans ?_ (elm_group v L (fun x => hessianWeight N x * f x))
  exact sum_congr rfl fun x _ => by ring

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma faille_progression (hc : 0 < C) (h : HeadlandRule a D C)
    (u : 0 < t) (v : D*p ≤ t) (r₀ : r < 2*3^p)
    (l : 16^t ≤ N) (z : 2^t*H ≤ N) (b : ∀ i, |f i| ≤ 1) (g : HeadlandStable H f)
    (e : 3^p * L = 3*N) (z₀ : 3^p ≤ N) :
    |(3:ℝ)^p * failleSum f N (3^p) r L - hessianMean f N| ≤ 18*elmRate a C t := by
  have v₀ := Nat.mod_lt r (show 0 < 3^p by positivity)
  have w := faille_erase hc h u v v₀ l z b g
  rw [faille_group e v₀,Nat.cast_pow,Nat.cast_ofNat,mul_sub,mul_div_cancel₀ _ (by positivity)] at w
  rw [faille_wrap e z₀ r₀]
  exact w

lemma faille_move (n : 0 < N) (a : 0 < q) (b : r ≤ d*q) (x : ℕ) :
    |(q:ℝ) * hessianWeight (q*N) (q*x+r) - hessianWeight N x| ≤ 3*d/N^2 := by
  rw [← faille_scale q N x a,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
  refine (mul_le_mul_of_nonneg_left (faille_lip (Nat.mul_pos a n) (Nat.le_add_right (q*x) r))
      (Nat.cast_nonneg q)).trans ?_
  push_cast
  rw [add_sub_cancel_left]
  field_simp
  have w : (r:ℝ) ≤ d*q := by exact_mod_cast b
  linarith only [w]

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open NeighbourSlopeWalk (odds)

lemma faille_start (v : r < 2^k * 3) : T^[k] r < 2*3^(odds k r+1) := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^k))
  refine (shortcut_affine_bounds r k).2.trans_lt ?_
  have h : r+2^k < 2^k*6 := by omega
  exact (Nat.mul_lt_mul_of_pos_left h (show 0<3^odds k r by positivity)).trans_eq (by
    rw [pow_succ]
    ring)

lemma faille_shift (k r i : ℕ) :
    T^[k] (2^k * 3 * i+r) = 3^(odds k r+1)*i+T^[k] r := by
  rw [add_comm _ r,mul_assoc]
  refine (NeighbourSlopeWalk.iterate_shift k r (3*i)).2.trans ?_
  rw [pow_succ,← mul_assoc,add_comm]
  rfl

lemma faille_push (b : ∀ i, |f i| ≤ 1) (g : HeadlandStable H f) (z : H ≤ L)
    (n : 0 < L) (v : r < 2^k*3) (i : ℕ) :
    let x := 2^k*3*i+r
    let y := 3^(odds k r+1)*i+T^[k] r
    |(2:ℝ)^k*(hessianWeight (2^k*L) x*f x) -
      (3:ℝ)^odds k r*(hessianWeight (3^odds k r*L) y*f y)| ≤ 27/(L:ℝ)^2 := by
  intro x y
  have a : hessianWeight (2^k*L) x*f x = hessianWeight (2^k*L) x*f y := by
    by_cases m : x ∈ Ico (2^k*L) (3*(2^k*L))
    · have h : y = T^[k] x := (faille_shift ..).symm
      rw [h,headland_fixed g ((Nat.mul_le_mul_left _ z).trans (mem_Ico.mp m).1)]
    rw [hessian_off m,zero_mul,zero_mul]
  rw [a,← mul_assoc,← mul_assoc,← sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (b y)).trans ?_
  have X₀ := faille_move n (show 0<2^k by positivity)
    (show r ≤ 3*2^k by omega) (3*i)
  have Y₀ := faille_move n (show 0<3^odds k r by positivity)
    (show T^[k] r ≤ 6*3^odds k r by have a₀ := faille_start v;rw [pow_succ] at a₀;omega) (3*i)
  rw [← mul_assoc (2^k) 3 i] at X₀
  rw [← mul_assoc (3^odds k r) 3 i,← pow_succ] at Y₀
  push_cast at X₀ Y₀
  refine (abs_sub_le _ (hessianWeight L (3*i)) _).trans ?_
  rw [abs_sub_comm (hessianWeight L (3*i))]
  exact (add_le_add X₀ Y₀).trans_eq (by ring)

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open NeighbourSlopeWalk (odds)

lemma faille_grid (b : ∀ i, |f i| ≤ 1) (g : HeadlandStable H f) (z : H ≤ L)
    (n : 0 < L) (v : r < 2^k*3) :
    |((2^k*3:ℕ):ℝ)*failleSum f (2^k*L) (2^k*3) r L -
      (3:ℝ)^(odds k r+1)*failleSum f (3^odds k r*L) (3^(odds k r+1)) (T^[k] r) L|
      ≤ 81/(L:ℝ) := by
  unfold failleSum
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 3*(27/(L:ℝ)^2)) fun i _ => ?_).trans_eq ?_
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,pow_succ (3:ℝ)]
    rw [mul_comm _ (3:ℝ),mul_comm _ (3:ℝ),mul_assoc,mul_assoc (3:ℝ),← mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (faille_push b g z n v i) (by norm_num)
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
  norm_num

lemma faille_one (hc : 0 < C) (h : HeadlandRule a D C)
    (u : 0 < t) (v : D*(k+1) ≤ t) (r₀ : r < 2^k*3)
    (l : 16^t ≤ L) (z : 2^t*H ≤ L) (b : ∀ i, |f i| ≤ 1) (g : HeadlandStable H f) :
    |((2^k*3:ℕ):ℝ)*failleSum f (2^k*L) (2^k*3) r L -
      hessianMean f (3^odds k r*L)| ≤ 81/(L:ℝ)+18*elmRate a C t := by
  have n : 0 < L := lt_of_lt_of_le (by positivity) l
  have z₁ : H ≤ L := (Nat.le_mul_of_pos_left H (by positivity)).trans z
  have j := faille_grid b g z₁ n r₀
  let o := odds k r
  have a₀ : 3 ≤ L := (show 3 ≤ 16^t from (show 3 ≤ 16^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) u)).trans l
  have a₁ : L ≤ 3^o*L := Nat.le_mul_of_pos_left L (by positivity)
  have a₂ : 3^(o+1) ≤ 3^o*L := by rw [pow_succ];exact Nat.mul_le_mul_left _ a₀
  have a₃ : D*(o+1) ≤ t := (Nat.mul_le_mul_left D (Nat.succ_le_succ (odds_le k r))).trans v
  have a₄ : 3^(o+1)*L=3*(3^o*L) := by ring
  have e := faille_progression hc h u a₃ (faille_start r₀) (l.trans a₁) (z.trans a₁) b g a₄ a₂
  exact (abs_sub_le _ _ _).trans (add_le_add j e)

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open NeighbourSlopeWalk (odds)

theorem faille_word (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L H k r : ℕ, D*(k+1) ≤ t → 16^t ≤ L → 2^t*H ≤ L → r < 2^k*3 →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    ∀ ρ, Tendsto (Av f) atTop (𝓝 ρ) →
    |((2^k*3:ℕ):ℝ)*failleSum f (2^k*L) (2^k*3) r L - 2*scale*ρ| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,C,d,h,w⟩ := headland_rule a
  obtain ⟨E,B,e,g,x⟩ := hessian_sample v
  obtain ⟨Y,y,z⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨max D E,81*Y+18*(C+15*Y)+B,le_trans d (le_max_left ..),by positivity,?_⟩
  intro t L H k r v l q r₀ f b s ρ m
  have v₀ := (Nat.mul_le_mul_right _ (le_max_left D E)).trans v
  have v₁ : E ≤ t := (le_max_right D E).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans v)
  have p : 0 < t := by omega
  have i : L ≤ 3^odds k r*L := Nat.le_mul_of_pos_left L (by positivity)
  have j := faille_one h w p v₀ r₀ l q b s
  have o := x _ _ _ v₁ (l.trans i) (q.trans i) _ b s _ m
  refine ((abs_sub_le _ _ _).trans (add_le_add j o)).trans ?_
  have z₁ := z t p
  have z₂ : 1/(L:ℝ) ≤ Y/(t:ℝ)^a := by
    refine le_trans ?_ z₁
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast ((Nat.pow_le_pow_left (by decide : 2 ≤ 16) t).trans l))
  rw [elmRate]
  simp only [add_div,mul_div_assoc]
  rw [show (81:ℝ)/L = 81*(1/L) by ring]
  linarith only [z₁,z₂]

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def failleMix (k L : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :=
  (((2^k*3:ℕ):ℝ) * ∑ r ∈ S, failleSum f (2^k*L) (2^k*3) r L) / S.card

noncomputable def failleProb (k L : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :=
  failleMix k L S f / failleMix k L S (fun _ => 1)

lemma faille_mix (s : S.Nonempty)
    (w : ∀ r ∈ S, |((2^k*3:ℕ):ℝ)*failleSum f (2^k*L) (2^k*3) r L - ρ| ≤ C) :
    |failleMix k L S f - ρ| ≤ C := by
  have a : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr s
  rw [failleMix,div_sub' a.ne',abs_div,abs_of_pos a,div_le_iff₀ a,mul_sum]
  have z : (∑ _r ∈ S, ρ) = S.card * ρ := by rw [sum_const,nsmul_eq_mul]
  rw [← z,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum w).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm]))

lemma faille_normalize (v : |ρ| ≤ 1) (w : C ≤ scale)
    (a : |X-2*scale*ρ| ≤ C) (b : |Y-2*scale| ≤ C) :
    scale ≤ Y ∧ |X/Y-ρ| ≤ 2*C/scale := by
  have h := scale_pos
  have p := (abs_nonneg _).trans b
  have d : scale ≤ Y := by linarith only [w,(abs_le.mp b).1]
  have r := h.trans_le d
  have z : |(Y-2*scale)*ρ| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) v).trans b
  refine ⟨d,?_⟩
  rw [div_sub' r.ne',abs_div,abs_of_pos r]
  apply div_le_div₀ (by positivity) _ h d
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp z).1,(abs_le.mp z).2,
    (abs_le.mp a).1,(abs_le.mp a).2]

end CollatzConjecture.Ceiling.CompactProgressionLaw

namespace CollatzConjecture.Ceiling.CompactProgressionLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicResidues HarmonicParity RareOctaveFlux CompactFluxSampler
open SquareRootClock (shortcut_affine_bounds)
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma faille_small (v : 0 < a) (_b : 0 < B) (h : 0 < ε) :
    ∃ D : ℕ, ∀ t : ℕ, 0 < t → D ≤ t → B/(t:ℝ)^a ≤ ε := by
  obtain ⟨D,d⟩ := exists_nat_gt (B/ε)
  refine ⟨D,fun t u w => ?_⟩
  have q : (1:ℝ) ≤ t := by exact_mod_cast u
  have r : (D:ℝ) ≤ t := by exact_mod_cast w
  rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ h]
  exact d.le.trans (r.trans (le_self_pow₀ q v.ne'))

/-- The selected set can be a single residue modulo 3 times 2^k.
The error estimate is uniform over all nonempty selections. -/
theorem faille_law (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L H k : ℕ, D*(k+1) ≤ t → 16^t ≤ L → 2^t*H ≤ L →
    ∀ S : Finset ℕ, S ⊆ range (2^k*3) → S.Nonempty →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    ∀ ρ, |ρ| ≤ 1 → Tendsto (Av f) atTop (𝓝 ρ) →
    scale ≤ failleMix k L S (fun _ => 1) ∧ |failleProb k L S f-ρ| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,B,d,h,w⟩ := faille_word v
  obtain ⟨E,e⟩ := faille_small v h scale_pos
  have := scale_pos
  refine ⟨max D E,2*B/scale,d.trans (le_max_left ..),by positivity,?_⟩
  intro t L H k u l q S s n f b g ρ x m
  have v₀ := (Nat.mul_le_mul_right _ (le_max_left D E)).trans u
  have v₁ : E ≤ t := (le_max_right D E).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans u)
  have p := d.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans v₀)
  have a₀ : Tendsto (Av (fun _ => (1:ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n p
    simp [Av,p.ne']
  have y := faille_mix n (fun r hr => w t L H k r v₀ l q (mem_range.mp (s hr))
    (fun _ => 1) (by simp) (fun _ _ => rfl) 1 a₀)
  rw [mul_one] at y
  have z := faille_mix n (fun r hr => w t L H k r v₀ l q (mem_range.mp (s hr)) f b g ρ m)
  rw [div_right_comm (2*B) scale,mul_div_assoc]
  exact faille_normalize x (e t (by omega) v₁) z y

end CollatzConjecture.Ceiling.CompactProgressionLaw
