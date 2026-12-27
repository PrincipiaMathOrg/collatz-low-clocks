import Collatz.Community.Ledger.OrdinarySurvivalLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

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
# Relative comparison for any event on the endpoint and the odd count

Take uniform shortcut starts x in [0,N) including zero. Let J_s count
odd departures before date s. Draw x' from [0,3^i N) in the same way.
For q large, 0 <= i <= q, s >= 2 q^5, N >= 2^(5 q^5), take any test
0 <= g <= 1 on pairs of naturals. Write p and p' for the means of

    g(J_s(x), T^s(x)),   g(i+J_s(x'), T^s(x')).

Then |p'-p| <= 4p/q + B_a/q^a for every fixed integer a>=0. This is
weir_many. The deadline is identical and the test may ignore J_s.
For one tripling we have a stronger symmetric bound weir_neighbour.

Use the trit erasure in RareOctaveFlux for the odd branch of a
uniform prefix, retaining the odd count in the test. This replaces
the first k steps by a binomial average with an error of every
inverse power when s>=2k and N>=2^(5k). A tripling shifts the
binomial readout by one column, including its odd count. Use
shore_diff of CentralParityBit, tilting at both signs of 1/q^2 to bound the
change on a rare nonnegative test relatively. Rounding the length
to full parity periods costs exponentially little.

Thanks to Eric Hou for the first-landing question, Sven Ullrich,
jtsonis, Lech Mazur and the trit and density groups. This does
not estimate the size of the surviving fraction.
-/

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_exp (k : ℕ) (u : ℝ) :
    shoreMean k (fun j => Real.exp (u * shoreZ k j)) = Real.cosh u ^ k := by
  induction k with
  | zero => simp [shoreMean,shoreZ,shoreProb]
  | succ k ih =>
    have g : (fun j => Real.exp (u * shoreZ (k+1) j)) =
        fun j => Real.exp (-u)*Real.exp (u*shoreZ k j) := by
      funext j
      rw [← Real.exp_add]
      congr 1
      unfold shoreZ
      push_cast
      ring
    have e : (fun j => Real.exp (u * shoreZ (k+1) (j+1))) =
        fun j => Real.exp u*Real.exp (u*shoreZ k j) := by
      funext j
      rw [← Real.exp_add]
      congr 1
      unfold shoreZ
      push_cast
      ring
    rw [shore_mean_step,g,e,shore_mean_mul,shore_mean_mul,ih,pow_succ,Real.cosh_eq]
    ring

lemma weir_hoeffding (k : ℕ) (u : ℝ) :
    shoreMean k (fun j => Real.exp (u * shoreZ k j)) ≤ Real.exp (k*(u^2/2)) := by
  rw [weir_exp,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _

lemma weir_point (b : 0 ≤ X) (v : X ≤ 1) (j w : ℝ) :
    (j-w)*X ≤ Real.exp (-w)*Real.exp j := by
  rw [← Real.exp_add,add_comm,← sub_eq_add_neg]
  rcases le_total (j-w) 0 with l|l
  · exact (mul_nonpos_of_nonpos_of_nonneg l b).trans (Real.exp_pos _).le
  exact (mul_le_of_le_one_right l v).trans
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (Real.add_one_le_exp _))

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_tilt (h : ∀ i, 0 ≤ f i) (v : ∀ i, f i ≤ 1) (k : ℕ) (u : ℝ) :
    u*((k:ℝ)+1)/2 *
      (shoreMean k (fun j => f (j+1)) - shoreMean k f) -
    ((k:ℝ)+1)*u^2 * ((shoreMean k f + shoreMean k (fun j => f (j+1)))/2)
      ≤ Real.exp (-(((k:ℝ)+1)*(u^2/2))) := by
  let w := ((k:ℝ)+1)*u^2
  have t : shoreMean (k+1) (fun j =>
      u * (shoreZ (k+1) j * f j) - w * f j) ≤
      shoreMean (k+1) (fun j => Real.exp (-w)*Real.exp (u * shoreZ (k+1) j)) := by
    refine shore_mean_le _ fun j _ => ?_
    rw [← mul_assoc,← sub_mul]
    exact weir_point (h j) (v j) .. 
  rw [shore_mean_sub,shore_mean_mul,shore_mean_mul,shore_mean_mul,shore_diff,
    shore_mean_sub,shore_mean_step k f] at t
  have g := t.trans (mul_le_mul_of_nonneg_left (weir_hoeffding (k+1) u) (Real.exp_pos _).le)
  rw [← Real.exp_add,Nat.cast_succ,show -w+((k:ℝ)+1)*(u^2/2) =
    -(((k:ℝ)+1)*(u^2/2)) by unfold w;ring] at g
  unfold w at g
  linarith only [g]

lemma weir_stein (h : ∀ i, 0 ≤ f i) (v : ∀ i, f i ≤ 1) (k : ℕ)
    (w : 2 ≤ X*((k:ℝ)+1)) :
    |shoreMean k (fun j => f (j+1)) - shoreMean k f| ≤
      X*(shoreMean k f + shoreMean k (fun j => f (j+1))) +
      Real.exp (-(((k:ℝ)+1)*(X^2/2))) := by
  have b := weir_tilt h v k X
  have t := weir_tilt h v k (-X)
  rw [neg_sq] at t
  have l := mul_le_mul_of_nonneg_right w (Real.exp_pos (-(((k:ℝ)+1)*(X^2/2)))).le
  have u : 0 < X*((k:ℝ)+1) := by linarith only [w]
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ u <;> linarith only [b,t,l]

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_scale (b : 2 ≤ q) (e : q^5 ≤ k) :
    2 ≤ (1/(q:ℝ)^2)*((k:ℝ)+1) ∧
    Real.exp (-(((k:ℝ)+1)*((1/(q:ℝ)^2)^2/2))) ≤ (2/3:ℝ)^q := by
  have g : 2 ≤ (q:ℝ) := by exact_mod_cast b
  have p : 0 < (q:ℝ) := by linarith only [g]
  have z : (q:ℝ)^5 ≤ k+1 := (show (q:ℝ)^5 ≤ k by exact_mod_cast e).trans
    (le_add_of_nonneg_right (by norm_num))
  constructor
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    have t : 2 ≤ (q:ℝ)^3 := g.trans
      (le_self_pow₀ (by linarith only [g]) (by decide : 3 ≠ 0))
    exact (mul_le_mul_of_nonneg_right t (sq_nonneg _)).trans (by rw [← pow_add];exact z)
  have f : (q:ℝ)*(1/2) ≤ ((k:ℝ)+1)*((1/(q:ℝ)^2)^2/2) := by
    refine le_trans (b:=(q:ℝ)^5*((1/(q:ℝ)^2)^2/2)) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right z (by positivity))
    field_simp
  refine (Real.exp_le_exp.mpr (neg_le_neg f)).trans ?_
  rw [← mul_neg,Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ q
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (1/2)]

theorem weir_row (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q k : ℕ, 2 ≤ q → q^5 ≤ k →
    ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
    |shoreMean k (fun j => f (j+1)) - shoreMean k f| ≤
      (1/(q:ℝ)^2)*(shoreMean k f + shoreMean k (fun j => f (j+1))) + B/(q:ℝ)^a := by
  obtain ⟨B,h,w⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  refine ⟨B,h,?_⟩
  intro q k b e f u v
  obtain ⟨m,n⟩ := weir_scale b e
  exact (weir_stein u v k m).trans (add_le_add le_rfl (n.trans (w q (by omega))))

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

noncomputable def weirRead (g : ℕ → ℕ → ℝ) (s b x : ℕ) :=
  g (b+shortcutOddCount s x) (shortcutStep^[s] x)

lemma weir_even (g : ℕ → ℕ → ℝ) (s b x : ℕ) :
    weirRead g (s+1) b (2*x) = weirRead g s b x := by
  simp only [weirRead,shortcutOddCount_succ_mod,Function.iterate_succ_apply,
    shortcutStep_two_mul,Nat.mul_mod_right,Nat.add_zero]

lemma weir_odd (g : ℕ → ℕ → ℝ) (s b x : ℕ) :
    weirRead g (s+1) b (2*x+1) = weirRead g s (b+1) (3*x+2) := by
  simp only [weirRead,shortcutOddCount_succ_mod,Function.iterate_succ_apply,
    shortcutStep_two_mul_add_one,show (2*x+1)%2=1 by omega]
  congr 1
  omega

lemma weir_split (g : ℕ → ℕ → ℝ) (s b N : ℕ) :
    (∑ x ∈ range (2*N), weirRead g (s+1) b x) =
     (∑ x ∈ range N, weirRead g s b x) + (∑ x ∈ range (3*N), weirRead g s (b+1) x)/3 +
      pondMask 1 2 (weirRead g s (b+1)) (3*N) := by
  have t : (∑ x ∈ range (2*N), weirRead g (s+1) b x) =
      (∑ x ∈ range N, weirRead g s b x) +
        (∑ x ∈ range N, weirRead g s (b+1) (3*x+2)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ,
        weir_even,weir_odd]
      ring
  rw [t,pondMask,pow_one,elm_group (by decide : 2 < 3)]
  push_cast
  ring

lemma weir_step (p : 0 < N)
    (l : 3*|pondMask 1 2 (weirRead g s (b+1)) (3*N)| ≤ C*((3*N:ℕ):ℝ)) :
    |Av (weirRead g (s+1) b) (2*N) -
      (Av (weirRead g s b) N + Av (weirRead g s (b+1)) (3*N))/2| ≤ C/2 := by
  have h : Av (weirRead g (s+1) b) (2*N) -
      (Av (weirRead g s b) N + Av (weirRead g s (b+1)) (3*N))/2 =
      pondMask 1 2 (weirRead g s (b+1)) (3*N) / (2*(N:ℝ)) := by
    simp only [Av,weir_split,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  push_cast at l
  rw [h,abs_div,abs_of_pos (by positivity : 0 < 2*(N:ℝ)),div_le_iff₀ (by positivity)]
  linarith only [l]

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_tail (u : k ≤ s) (b : ℕ) (g : ℕ → ℕ → ℝ)
    (p : ∀ i y, |g i y| ≤ 1) :
    ∃ G : ℕ → ℕ → ℝ, (∀ i y, |G i y| ≤ 1) ∧ weirRead g s b = elmRead k G := by
  refine ⟨fun i y => weirRead g (s-k) (b+i) y,fun _ _ => p ..,?_⟩
  funext x
  simp only [weirRead,elmRead,add_assoc,← shortcutOddCount_iterate_add,
    ← Function.iterate_add_apply, Nat.add_sub_of_le u,Nat.sub_add_cancel u]

def WeirOne (a D : ℕ) (C : ℝ) :=
  ∀ k s N b : ℕ, D ≤ k → k ≤ s → 16^k ≤ N →
  ∀ g : ℕ → ℕ → ℝ, (∀ i y, |g i y| ≤ 1) →
    |Av (weirRead g (s+1) b) (2*N) -
      (Av (weirRead g s b) N + Av (weirRead g s (b+1)) (3*N))/2| ≤ C/(k:ℝ)^a

lemma weir_one (a : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧ WeirOne a D C := by
  obtain ⟨D,C,d,h,z⟩ := headland_rule a
  obtain ⟨B,h₀,w⟩ := headland_pay h a
  refine ⟨D,B,d,h₀,?_⟩
  intro k s N b t u v g p
  have m : 0 < k := by omega
  have l : 0 < N := lt_of_lt_of_le (by positivity) v
  have r := z k 1 2 (3*N) m (by omega) (by decide) (by omega)
    (weirRead g s (b+1)) (fun _ => p ..) (weir_tail u (b+1) g p)
  rw [pow_one] at r
  have j : (0:ℝ) ≤ 2/N := by positivity
  exact (weir_step l r).trans (by linarith only [w k N m v,elm_nn a h.le k,j])

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

noncomputable def weirLine (g : ℕ → ℕ → ℝ) (s N b i : ℕ) :=
  Av (weirRead g s (b+i)) (3^i*N)

lemma weir_walk (h : WeirOne a D C) (t : D ≤ k) (v : k ≤ s) (w : 16^k ≤ N)
    (b i : ℕ) (g : ℕ → ℕ → ℝ) (p : ∀ j y, |g j y| ≤ 1) :
    |Av (weirRead g (s+i) b) (2^i*N) - shoreMean i (weirLine g s N b)| ≤
      i * (C/(k:ℝ)^a) := by
  induction i generalizing b N with
  | zero => simp [shoreMean,shoreProb,weirLine]
  | succ i ih =>
    have u := h k (s+i) (2^i*N) b t (by omega)
      (w.trans (Nat.le_mul_of_pos_left _ (by positivity))) g p
    have z := ih (N:=3*N) (by omega) (b+1)
    have l := ih w b
    rw [show 2^i*(3*N)=3*(2^i*N) by ring] at z
    have r : weirLine g s (3*N) (b+1) = fun j => weirLine g s N b (j+1) := by
      funext j
      simp only [weirLine,pow_succ,mul_assoc]
      rw [show b+1+j=b+(j+1) by omega]
    rw [r] at z
    rw [shore_mean_step,← Nat.add_assoc,pow_succ',mul_assoc,Nat.cast_succ]
    obtain ⟨u₁,u₂⟩ := abs_le.mp u
    obtain ⟨v₁,v₂⟩ := abs_le.mp l
    obtain ⟨w₁,w₂⟩ := abs_le.mp z
    exact abs_le.mpr ⟨by linarith only [u₁,v₁,w₁],by linarith only [u₂,v₂,w₂]⟩

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_bounds (h : ∀ i, 0 ≤ f i) (v : ∀ i, f i ≤ 1) (N : ℕ) :
    0 ≤ Av f N ∧ Av f N ≤ 1 := by
  obtain rfl|p := Nat.eq_zero_or_pos N
  · simp [Av]
  have z : (∑ x ∈ range N, f x) ≤ (N:ℝ) := by
    simpa using sum_le_sum (s:=range N) fun x _ => v x
  exact ⟨div_nonneg (sum_nonneg fun x _ => h x) (by positivity),
    (div_le_one (by positivity)).mpr z⟩

lemma weir_round (m : 0 < M) (l : M ≤ N) (h : ∀ i, 0 ≤ f i) (v : ∀ i, f i ≤ 1) :
    |Av f N - Av f M| ≤ ((N:ℝ)-M)/N := by
  have n := m.trans_le l
  obtain ⟨g,b⟩ := weir_bounds h v M
  have d : 0 ≤ (N:ℝ)-M := sub_nonneg.mpr (by exact_mod_cast l)
  have p := mul_nonneg d g
  have r := mul_le_of_le_one_right d b
  have j : (∑ i ∈ range M, f i) = (M:ℝ)*Av f M := by
    rw [Av,mul_div_cancel₀ _ (by positivity)]
  have t : (∑ i ∈ range N, f i) = (N:ℝ)*Av f N := by
    rw [Av,mul_div_cancel₀ _ (by positivity)]
  have u : (∑ i ∈ Ico M N, f i) ≤ (N:ℝ)-M := by
    simpa only [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one,Nat.cast_sub l] using
      sum_le_sum (s:=Ico M N) fun x _ => v x
  have x : 0 ≤ ∑ i ∈ Ico M N, f i := sum_nonneg fun _ _ => h _
  rw [sum_Ico_eq_sub _ l,t,j] at x u
  rw [le_div_iff₀ (by positivity),show |Av f N - Av f M| * (N:ℝ) = |(Av f N - Av f M)*N| by
    rw [abs_mul,abs_of_pos (show 0 < (N:ℝ) by positivity)],abs_le]
  constructor <;> linarith only [x,u,p,r]

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_grid (v : 2^(5*k) ≤ N) (d : 0 < K) (h : ∀ i, 0 ≤ f i) (u : ∀ i, f i ≤ 1) :
    16^k ≤ N/2^k ∧
    |Av f (K*N) - Av f (2^k*(K*(N/2^k)))| ≤ (1:ℝ)/2^k := by
  have b : 16^k ≤ N/2^k := by
    rw [Nat.le_div_iff_mul_le (by positivity),← mul_pow]
    rw [pow_mul] at v
    exact v
  have l : 0 < N/2^k := lt_of_lt_of_le (by positivity) b
  have n : 0 < N := lt_of_lt_of_le (by positivity) v
  have p : 2^k*(K*(N/2^k)) ≤ K*N := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le N _)
  have z : ((K:ℝ)*N - 2^k*(K*((N/2^k:ℕ):ℝ))) ≤ (K:ℝ)*2^k := by
    rw [sub_le_iff_le_add']
    exact_mod_cast (show K*N ≤ 2^k*(K*(N/2^k))+K*2^k by
      rw [mul_left_comm,← mul_add]
      have j := Nat.mod_lt N (show 0 < 2^k by positivity)
      have i := Nat.mod_add_div N (2^k)
      exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨b,(weir_round (by positivity) p h u).trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
  rw [mul_assoc,← pow_add]
  exact_mod_cast Nat.mul_le_mul_left K
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+k ≤ 5*k)).trans v)

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_approx (a : ℕ) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ q k s N K b : ℕ, D ≤ q → q ≤ k → 2*k ≤ s → 2^(5*k) ≤ N → 0 < K →
    ∀ g : ℕ → ℕ → ℝ, (∀ i y, 0 ≤ g i y) → (∀ i y, g i y ≤ 1) →
    |Av (weirRead g s b) (K*N) -
      shoreMean k (weirLine g (s-k) (K*(N/2^k)) b)| ≤ B/(q:ℝ)^a := by
  obtain ⟨D,C,d,h,v⟩ := weir_one (a+1)
  obtain ⟨A,p,w⟩ := gulf_exp a 1 (by decide)
  refine ⟨D,A+C,d,by positivity,?_⟩
  intro q k s N K b j u l e t g r z
  have b₀ : 0 < q := by omega
  have k₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨f,y⟩ := weir_grid e t (f:=weirRead g s b) (fun _ => r ..) (fun _ => z ..)
  have x := weir_walk v (j.trans u) (by omega : k ≤ s-k)
    (f.trans (Nat.le_mul_of_pos_left _ t)) b k g
    (fun i y => by rw [abs_of_nonneg (r ..)];exact z ..)
  rw [Nat.sub_add_cancel (by omega : k ≤ s)] at x
  have f₀ := (gulf_one b₀ k).trans (w q k b₀ (by omega))
  have g₀ : k * (C/(k:ℝ)^(a+1)) ≤ C/(q:ℝ)^a := by
    rw [pow_succ,← div_div,mul_div_cancel₀ _ (by positivity)]
    exact div_le_div_of_nonneg_left h.le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_left u _)
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add (y.trans f₀) (x.trans g₀))

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_glue (j : |X-U₀| ≤ W) (l : |Y-L₀| ≤ W) (a : 0 ≤ α) (b : α ≤ 1)
    (h : |U₀-L₀| ≤ α*(L₀+U₀) + B) :
    |X-Y| ≤ α*(X+Y) + (4*W+B) := by
  obtain ⟨j₁,j₂⟩ := abs_le.mp j
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  have t := mul_le_mul_of_nonneg_left (show L₀+U₀ ≤ X+Y + 2*W by
    linarith only [j₁,l₁]) a
  have v := mul_le_of_le_one_left ((abs_nonneg _).trans j) b
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [h₁,t,v,j₁,l₂],by linarith only [h₂,t,v,j₂,l₁]⟩

theorem weir_neighbour (a : ℕ) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ q k s N b : ℕ, D ≤ q → q^5 ≤ k → 2*k ≤ s → 2^(5*k) ≤ N →
    ∀ g : ℕ → ℕ → ℝ, (∀ i y, 0 ≤ g i y) → (∀ i y, g i y ≤ 1) →
    |Av (weirRead g s (b+1)) (3*N) - Av (weirRead g s b) N| ≤
      (1/(q:ℝ)^2)*(Av (weirRead g s (b+1)) (3*N) + Av (weirRead g s b) N) +
      B/(q:ℝ)^a := by
  obtain ⟨D,C,d,h,v⟩ := weir_approx a
  obtain ⟨A,p,w⟩ := weir_row a
  refine ⟨D,4*C+A,d,by positivity,?_⟩
  intro q k s N b j u l e g r z
  have q₀ : 0 < q := by omega
  have t : q ≤ k := (Nat.le_self_pow (by decide : 5 ≠ 0) q).trans u
  have y := v q k s N 1 b j t l e (by decide) g r z
  have x := v q k s N 3 (b+1) j t l e (by decide) g r z
  rw [one_mul,one_mul] at y
  let f := weirLine g (s-k) (N/2^k) b
  have m : weirLine g (s-k) (3*(N/2^k)) (b+1) = fun i => f (i+1) := by
    funext i
    simp only [f,weirLine,pow_succ,mul_assoc]
    rw [show b+1+i=b+(i+1) by omega]
  rw [m] at x
  have f₀ (i : ℕ) : 0 ≤ f i ∧ f i ≤ 1 :=
    weir_bounds (f:=weirRead g (s-k) (b+i)) (fun _ => r ..) (fun _ => z ..) _
  rw [add_div,mul_div_assoc (4:ℝ)]
  exact weir_glue x y (by positivity) (div_le_one_of_le₀
    (one_le_pow₀ (by exact_mod_cast q₀)) (by positivity))
    (w q k (by omega) u f (fun i => (f₀ i).1) (fun i => (f₀ i).2))

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

lemma weir_chain_bound (b : 0 < q) (p : 0 ≤ α) (m : 4*α*q ≤ 1)
    (g : ∀ i < q, |f (i+1)-f i| ≤ α*(f (i+1)+f i)+B) :
    ∀ i ≤ q, |f i - f 0| ≤ i*(4*α*f 0+2*B) := by
  obtain ⟨j,u,z⟩ := Finset.exists_max_image (range (q+1)) (fun i => |f i - f 0|)
    ⟨0,mem_range.mpr (by omega)⟩
  have n : j ≤ q := by exact Nat.le_of_lt_succ (mem_range.mp u)
  let W := |f j - f 0|
  have y (i : ℕ) (l : i ≤ q) : f i ≤ f 0 + W := by
    have d := z i (mem_range.mpr (Nat.lt_succ_iff.mpr l))
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) d)
  have w (i : ℕ) (l : i < q) :
      |f (i+1) - f i| ≤ α*(2*f 0 + 2*W)+B :=
    (g i l).trans (add_le_add (mul_le_mul_of_nonneg_left
      (by linarith only [y (i+1) l,y i l.le]) p) le_rfl)
  have r (i : ℕ) (l : i ≤ q) : |f i - f 0| ≤ i*(α*(2*f 0 + 2*W)+B) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ)*_)]
      exact (abs_sub_le _ (f i) _).trans (add_le_add (w i l) (ih (by omega)))
  have V : W ≤ j*(α*(2*f 0 + 2*W)+B) := r j n
  have E : 4*α*j ≤ 1 := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast n : (j:ℝ) ≤ q) (by positivity : 0 ≤ 4*α)).trans m
  have f₁ : α*(2*f 0 + 2*W)+B ≤ 4*α*f 0+2*B := by
    have t : 0 ≤ α*(2*f 0 + 2*W)+B := by
      exact (abs_nonneg _).trans (w 0 b)
    linarith only [mul_le_mul_of_nonneg_left V p,
      mul_le_mul_of_nonneg_right E t]
  exact fun i l => (r i l).trans (mul_le_mul_of_nonneg_left f₁ (by positivity))

end CollatzConjecture.Ceiling.RelativeEndpointTripling

namespace CollatzConjecture.Ceiling.RelativeEndpointTripling
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux OrdinarySurvivalLimit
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

/-- Relative precision under many triplings of the original sample.
    Count one extra odd departure on the larger arm for each tripling.
    This also works for tests ignoring the odd count. -/
theorem weir_many (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ k s N i : ℕ,
    q^5 ≤ k → 2*k ≤ s → 2^(5*k) ≤ N → i ≤ q →
    ∀ g : ℕ → ℕ → ℝ, (∀ j y, 0 ≤ g j y) → (∀ j y, g j y ≤ 1) →
    |Av (weirRead g s i) (3^i*N) - Av (weirRead g s 0) N| ≤
      4/(q:ℝ)*Av (weirRead g s 0) N + B/(q:ℝ)^a := by
  obtain ⟨D,C,d,h,v⟩ := weir_neighbour (a+1)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 4] with q j l
  intro k s N i u b e r g p z
  let f := fun t => Av (weirRead g s t) (3^t*N)
  have f₀ : 0 ≤ f 0 := (weir_bounds (f:=weirRead g s 0) (fun _ => p ..) (fun _ => z ..) _).1
  have t : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have m : 4*(1/(q:ℝ)^2)*q ≤ 1 := by
    field_simp
    exact_mod_cast l
  have w (t : ℕ) (_ : t < q) :
      |f (t+1) - f t| ≤ (1/(q:ℝ)^2)*(f (t+1)+f t) + C/(q:ℝ)^(a+1) := by
    unfold f
    rw [pow_succ',mul_assoc]
    exact v q k s (3^t*N) t j u b (e.trans (Nat.le_mul_of_pos_left _ (by positivity))) g p z
  have x := weir_chain_bound (by omega : 0 < q) (by positivity) m w i r
  have o := x.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast r : (i:ℝ) ≤ q) (by positivity))
  have E : f 0 = Av (weirRead g s 0) N := by simp [f]
  rw [← E]
  refine o.trans (le_of_eq ?_)
  simp only [f,pow_zero,one_mul,pow_succ]
  field_simp

end CollatzConjecture.Ceiling.RelativeEndpointTripling
