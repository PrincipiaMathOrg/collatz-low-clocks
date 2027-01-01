import Collatz.Community.Ledger.RareOctaveFlux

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
# A compact positive sampler with arbitrary inverse log precision

From the signed comparison of Sven Ullrich n-ec5c699490 as formalized
in RareOctaveFlux. Compared with PositiveFluxSampler the support
ratio is now fixed. This is a discrete proof using the first
difference of the sampling weights in the scale.

At L>0 sample x with weight min(x-L,3L-x)/x^2 on L through 3L,
zero outside. Let W(L) be the unnormalized sum against f.
* hessian_mass, hessian_total. Total mass at least 1/9 and the
  normalized law has mass one.
* hessian_flux, hessian_step. For |f| <= 1, (L+1)W(L)-L W(L+1)
  agrees with the difference of reciprocal sums on [L,2L) and
  [2L,3L) up to at most 4/L. Only the endpoints can differ.
* hessian_sample, hessian_stable. For fixed a>0, L >= 16^t,
  L >= 2^t H, tests in [-1,1] invariant under the shortcut at
  inputs >= H and with natural mean rho, W(L) equals
  log(4/3)*rho up to O_a(t^(-a)). The normalized average equals
  rho up to the same order. Uniform in every choice of test.

No estimate on the mean of an open Collatz event is asserted.
-/

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

/-- Tent weight. Divide by twice scale for the asymptotic probability law. -/
noncomputable def hessianWeight (N x : ℕ) :=
  ((min (x-N) (3*N-x):ℕ):ℝ)/(x:ℝ)^2

noncomputable def hessianMean (f : ℕ → ℝ) (N : ℕ) :=
  ∑ x ∈ Ico N (3*N), hessianWeight N x * f x

lemma hessian_nn (N x : ℕ) : 0 ≤ hessianWeight N x := by unfold hessianWeight; positivity

lemma hessian_off (h : x ∉ Ico N (3*N)) : hessianWeight N x = 0 := by
  rw [mem_Ico] at h
  have t : min (x-N) (3*N-x) = 0 := by omega
  simp [hessianWeight,t]

lemma hessian_top (N x : ℕ) : hessianWeight N x ≤ 1/(N:ℝ) := by
  by_cases a : x ∈ Ico N (3*N)
  case neg => rw [hessian_off a]; positivity
  obtain ⟨l,r⟩ := mem_Ico.mp a
  have u : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have v : (N:ℝ) ≤ x := by exact_mod_cast l
  have b : ((min (x-N) (3*N-x):ℕ):ℝ) ≤ N := by
    exact_mod_cast (show min (x-N) (3*N-x) ≤ N by omega)
  rw [hessianWeight,div_le_div_iff₀ (pow_pos (u.trans_le v) 2) u, one_mul]
  simpa only [sq] using mul_le_mul (b.trans v) v u.le (u.trans_le v).le

lemma hessian_size (b : ∀ i, |f i| ≤ 1) (u : 0 < N) : |hessianMean f N| ≤ 2 := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 1/(N:ℝ)) fun x _ => ?_).trans_eq ?_
  · rw [abs_mul,abs_of_nonneg (hessian_nn ..)]
    exact (mul_le_of_le_one_right (hessian_nn ..) (b x)).trans (hessian_top ..)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 3*N-N=2*N by omega]
  push_cast
  field_simp

end CollatzConjecture.Ceiling.CompactFluxSampler

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

noncomputable def hessianHinge (d N x : ℕ) :=
  ((x-d*N:ℕ):ℝ)/(x:ℝ)^2

lemma hessian_hat (N x : ℕ) :
    hessianWeight N x = hessianHinge 1 N x - 2*hessianHinge 2 N x + hessianHinge 3 N x := by
  have t : min (x-N) (3*N-x)+2*(x-2*N) = x-1*N+(x-3*N) := by omega
  have r : ((min (x-N) (3*N-x):ℕ):ℝ) + 2*((x-2*N:ℕ):ℝ) =
      ((x-1*N:ℕ):ℝ) + ((x-3*N:ℕ):ℝ) := by exact_mod_cast t
  unfold hessianWeight hessianHinge
  rw [← mul_div_assoc,← sub_div,← add_div]
  congr 1
  linarith only [r]

noncomputable def hessianGap (d N x : ℕ) :=
  (if d*N ≤ x then 1/(x:ℝ) else 0) -
    (((N:ℝ)+1)*hessianHinge d N x - (N:ℝ)*hessianHinge d (N+1) x)

lemma hessian_zero (h : x ∉ Ico (d*N) (d*(N+1))) : hessianGap d N x = 0 := by
  rw [mem_Ico] at h
  have z : d*N ≤ d*(N+1) := Nat.mul_le_mul_left _ (Nat.le_succ N)
  unfold hessianGap hessianHinge
  by_cases a : d*N ≤ x
  · have g : d*(N+1) ≤ x := by omega
    rw [ite_eq_left a,Nat.cast_sub a,Nat.cast_sub g]
    push_cast
    rcases Nat.eq_zero_or_pos x with rfl|u
    · simp
    field_simp
    ring
  simp [a,show x-d*N=0 by omega,show x-d*(N+1)=0 by omega]

end CollatzConjecture.Ceiling.CompactFluxSampler

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

lemma hessian_gap (v : 0 < d) (u : 0 < N) (t : x ∈ Ico (d*N) (d*(N+1))) :
    |hessianGap d N x| ≤ 1/((d:ℝ)*N) := by
  obtain ⟨l,r⟩ := mem_Ico.mp t
  have a : (d:ℝ)*N ≤ x := by exact_mod_cast l
  have b : (x:ℝ) ≤ d*((N:ℝ)+1) := by exact_mod_cast r.le
  have y := (Nat.mul_pos v u).trans_le l
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) a)
  unfold hessianGap hessianHinge
  rw [ite_eq_left l,show x-d*(N+1)=0 by omega,Nat.cast_zero,zero_div,mul_zero,
    sub_zero,Nat.cast_sub l,Nat.cast_mul]
  have g : ((N:ℝ)+1)*(((x:ℝ)-d*N)/(x:ℝ)^2) ≤ 1/(x:ℝ) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg N)]
  rw [abs_of_nonneg (sub_nonneg.mpr g)]
  exact sub_le_self _ (mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr a) (sq_nonneg _)))

noncomputable def hessianEdge (f : ℕ → ℝ) (N d : ℕ) :=
  ∑ x ∈ Ico (d*N) (d*(N+1)), hessianGap d N x * f x

lemma hessian_edge (v : 0 < d) (u : 0 < N) (b : ∀ i, |f i| ≤ 1) :
    |hessianEdge f N d| ≤ 1/(N:ℝ) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 1/((d:ℝ)*N)) fun x m => ?_).trans_eq ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b x)).trans (hessian_gap v u m)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.mul_succ,Nat.add_sub_cancel_left]
  field_simp

end CollatzConjecture.Ceiling.CompactFluxSampler

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

lemma hessian_range (f : ℕ → ℝ) (u : 3*N ≤ L) :
    hessianMean f N = ∑ x ∈ range L, hessianWeight N x * f x := by
  apply sum_subset (fun x m => mem_range.mpr ((mem_Ico.mp m).2.trans_le u))
  intro x _ n
  rw [hessian_off n,zero_mul]

lemma hessian_edge_range (f : ℕ → ℝ) (u : d*(N+1) ≤ L) :
    hessianEdge f N d = ∑ x ∈ range L, hessianGap d N x * f x := by
  apply sum_subset (fun x m => mem_range.mpr ((mem_Ico.mp m).2.trans_le u))
  intro x _ n
  rw [hessian_zero n,zero_mul]

lemma hessian_band (f : ℕ → ℝ) (u : K ≤ L) (N : ℕ) :
    shoalBand f N K =
      ∑ x ∈ range L, if x ∈ Ico N K then f x/(x:ℝ) else 0 := by
  rw [shoalBand,← sum_filter]
  congr 1
  ext x
  simp only [mem_filter,mem_range,mem_Ico]
  omega

lemma hessian_point (N x : ℕ) (y : ℝ) :
    (if x ∈ Ico N (2*N) then y/(x:ℝ) else 0) -
    (if x ∈ Ico (2*N) (3*N) then y/(x:ℝ) else 0) =
    ((N:ℝ)+1)*(hessianWeight N x*y)-N*(hessianWeight (N+1) x*y) +
    hessianGap 1 N x*y - 2*(hessianGap 2 N x*y) + hessianGap 3 N x*y := by
  rw [hessian_hat,hessian_hat]
  unfold hessianGap
  simp only [mem_Ico,one_mul]
  split_ifs <;> first | omega | ring

end CollatzConjecture.Ceiling.CompactFluxSampler

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

lemma hessian_flux (N : ℕ) (f : ℕ → ℝ) :
    headlandFlux f N =
    ((N:ℝ)+1)*hessianMean f N-N*hessianMean f (N+1) +
      hessianEdge f N 1 - 2*hessianEdge f N 2 + hessianEdge f N 3 := by
  let L := 3*(N+1)
  have a : 3*N ≤ L := by unfold L; omega
  have b : 2*N ≤ L := by omega
  have c : 2*(N+1) ≤ L := by unfold L; omega
  have d : 1*(N+1) ≤ L := by omega
  rw [headlandFlux,hessian_band f b,hessian_band f a,
    hessian_range f a,hessian_range (N:=N+1) f le_rfl,hessian_edge_range f d,
    hessian_edge_range f c,hessian_edge_range (d:=3) (N:=N) f le_rfl]
  simp only [L,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun x _ => hessian_point N x (f x)

lemma hessian_step (u : 0 < N) (b : ∀ i, |f i| ≤ 1) :
    |((N:ℝ)+1)*hessianMean f N-N*hessianMean f (N+1) - headlandFlux f N| ≤
      4/(N:ℝ) := by
  rw [hessian_flux]
  have r := abs_le.mp (hessian_edge (d:=1) (by decide) u b)
  have s := abs_le.mp (hessian_edge (d:=2) (by decide) u b)
  have t := abs_le.mp (hessian_edge (d:=3) (by decide) u b)
  rw [abs_le,show 4/(N:ℝ)=4*(1/(N:ℝ)) by ring]
  constructor <;> linarith

end CollatzConjecture.Ceiling.CompactFluxSampler

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

lemma hessian_barrier (u : 0 < N) (b : ∀ i ≥ N, F i ≤ B)
    (v : ∀ i ≥ N, ((i:ℝ)+1)*F i-i*F (i+1) ≤ C) :
    F N ≤ C := by
  by_contra! h
  have a : ∀ i ≥ N, (i:ℝ)*(F N-C) ≤ N*(F i-C) := by
    intro i p
    induction i, p using Nat.le_induction with
    | base => exact le_rfl
    | succ i p ih =>
      have t : 0 < (i:ℝ) := by exact_mod_cast u.trans_le p
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_left _ t
      linarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ (i:ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_left (v i p) (Nat.cast_nonneg N)]
  obtain ⟨i,hi⟩ := exists_nat_gt ((N:ℝ)*(B-C)/(F N-C))
  have g : (i:ℝ) ≤ ↑(i+N) := by exact_mod_cast Nat.le_add_right i N
  have z := (div_lt_iff₀ (sub_pos.mpr h)).mp (hi.trans_le g)
  exact (not_le_of_gt z) ((a _ (Nat.le_add_left N i)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub (b _ (Nat.le_add_left N i)) (le_refl C)) (by positivity)))

lemma hessian_bound (u : 0 < N) (b : ∀ i ≥ N, |F i| ≤ B)
    (v : ∀ i ≥ N, |((i:ℝ)+1)*F i-i*F (i+1)| ≤ C) :
    |F N| ≤ C := by
  rw [abs_le]
  constructor
  · rw [neg_le]
    refine hessian_barrier (F:=fun i => -F i) (B:=B) u
      (fun i a => (neg_le_abs _).trans (b i a)) ?_
    intro i a
    simpa only [mul_neg,neg_sub_neg,neg_sub] using (neg_le_abs _).trans (v i a)
  exact hessian_barrier u (fun i a => (le_abs_self _).trans (b i a))
    (fun i a => (le_abs_self _).trans (v i a))

end CollatzConjecture.Ceiling.CompactFluxSampler

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

lemma hessian_transfer (u : 0 < N) (b : ∀ i, |f i| ≤ 1)
    (w : ∀ L ≥ N, |headlandFlux f L - ρ| ≤ C) :
    |hessianMean f N - ρ| ≤ C + 4/(N:ℝ) := by
  refine hessian_bound (F:=fun i => hessianMean f i - ρ) (B:=2+|ρ|) u
    (fun i a => (abs_sub _ _).trans (add_le_add (hessian_size b (u.trans_le a)) le_rfl)) ?_
  intro i a
  rw [show ((i:ℝ)+1)*(hessianMean f i-ρ)-i*(hessianMean f (i+1)-ρ) =
    (headlandFlux f i-ρ)+(((i:ℝ)+1)*hessianMean f i-i*hessianMean f (i+1)-headlandFlux f i)
    by ring]
  exact (abs_add_le ..).trans (add_le_add (w i a) ((hessian_step (u.trans_le a) b).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast a))))

/-- One compact positive sample for every stable test, with no
growth of the ratio of the two ends of the sampling interval. -/
theorem hessian_sample (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L H : ℕ, D ≤ t → 16^t ≤ L → 2^t*H ≤ L →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    ∀ ρ, Tendsto (Av f) atTop (𝓝 ρ) →
    |hessianMean f L - 2*scale*ρ| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,B,d,h,w⟩ := headland_flux v
  obtain ⟨E,p,z⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  refine ⟨D,B+4*E,d,by positivity,?_⟩
  intro t L H u l q f b g ρ m
  have i : 0 < L := lt_of_lt_of_le (by positivity) l
  have r : 1/(L:ℝ) ≤ E/(t:ℝ)^a := by
    refine le_trans ?_ (z t (by omega))
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l)
  have s := hessian_transfer (C:=B/(t:ℝ)^a) (ρ:=2*scale*ρ) i b
    (fun M a => w t M H u (l.trans a) (q.trans a) f b g ρ m)
  have j := mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 4)
  rw [← mul_div_assoc,mul_one,← mul_div_assoc] at j
  rw [add_div]
  exact s.trans (add_le_add le_rfl j)

end CollatzConjecture.Ceiling.CompactFluxSampler

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

noncomputable def hessianMass (N : ℕ) := ∑ x ∈ Ico N (3*N), hessianWeight N x

noncomputable def hessianProb (N : ℕ) (f : ℕ → ℝ) :=
  hessianMean f N / hessianMass N

lemma hessian_base (u : 0 < N) (t : x ∈ Ico N (3*N)) :
    ((min (x-N) (3*N-x):ℕ):ℝ)/(3*(N:ℝ))^2 ≤ hessianWeight N x := by
  obtain ⟨l,r⟩ := mem_Ico.mp t
  have a : (x:ℝ) ≤ 3*N := by exact_mod_cast r.le
  have b := u.trans_le l
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) a 2)

lemma hessian_pair (u : 0 < N) (t : x ∈ Ico N (2*N)) :
    (N:ℝ)/(3*(N:ℝ))^2 ≤ hessianWeight N x + hessianWeight N (x+N) := by
  obtain ⟨l,r⟩ := mem_Ico.mp t
  refine le_trans ?_ (add_le_add (hessian_base (x:=x) u (mem_Ico.mpr ⟨l,by omega⟩))
    (hessian_base (x:=x+N) u (mem_Ico.mpr ⟨by omega,by omega⟩)))
  rw [← add_div,← Nat.cast_add]
  exact le_of_eq (by rw [show min (x-N) (3*N-x)+min (x+N-N) (3*N-(x+N))=N by omega])

lemma hessian_mass (u : 0 < N) : 1/9 ≤ hessianMass N := by
  have t := sum_Ico_add' (hessianWeight N) N (2*N) N
  rw [show N+N=2*N by omega,show 2*N+N=3*N by omega] at t
  rw [hessianMass,← sum_Ico_consecutive _ (show N≤2*N by omega) (show 2*N≤3*N by omega),
    ← t,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum (fun x v => hessian_pair u v))
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*N-N=N by omega]
  exact le_of_eq (by field_simp; ring)

lemma hessian_total (u : 0 < N) : hessianProb N (fun _ => 1) = 1 := by
  have p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/9) (hessian_mass u)
  rw [hessianProb,hessianMean]
  simp only [mul_one]
  exact div_self p.ne'

end CollatzConjecture.Ceiling.CompactFluxSampler

namespace CollatzConjecture.Ceiling.CompactFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand)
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

lemma hessian_normalize (u : 0 < N) (v : |ρ| ≤ 1) (p : 0 ≤ C)
    (a : |hessianMean f N-2*scale*ρ| ≤ C) (b : |hessianMass N-2*scale| ≤ C) :
    |hessianProb N f-ρ| ≤ 18*C := by
  have t := hessian_mass u
  have r : 0 < hessianMass N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/9) t
  have d := mul_le_mul_of_nonneg_left t p
  have h : |(hessianMass N-2*scale)*ρ| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) v).trans b
  rw [hessianProb,div_sub' r.ne',abs_div,abs_of_pos r,div_le_iff₀ r]
  rw [abs_le]
  constructor <;> linarith only [d,(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp a).1,(abs_le.mp a).2]

theorem hessian_stable (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L H : ℕ, D ≤ t → 16^t ≤ L → 2^t*H ≤ L →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    ∀ ρ, |ρ| ≤ 1 → Tendsto (Av f) atTop (𝓝 ρ) →
    |hessianProb L f - ρ| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,B,d,h,w⟩ := hessian_sample v
  refine ⟨D,18*B,d,by positivity,?_⟩
  intro t L H u l q f b g ρ x m
  have i : 0 < L := lt_of_lt_of_le (by positivity) l
  have a₀ : Tendsto (Av (fun _ => (1:ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n p
    simp [Av,p.ne']
  have s := w t L H u l q (fun _ => 1) (by simp) (fun _ _ => rfl) 1 a₀
  simp only [hessianMean,mul_one] at s
  rw [mul_div_assoc]
  exact hessian_normalize i x (by positivity) (w t L H u l q f b g ρ m) s

end CollatzConjecture.Ceiling.CompactFluxSampler
