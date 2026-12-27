import Collatz.Community.Ledger.EndpointVariation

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
# Rare moving labels on every sufficiently high sharp octave

For Sven Ullrich n-ec5c699490. Lean proof of his signed dyadic
comparison (4) and a discrete argument for a two-sided constant
factor bound with a uniform additive saving of any log order.
Uses the progression method of Eric Hou, the community trit and
density work by jtsonis based on work by Lech Mazur, and the
earlier proofs in HarmonicParity and EndpointVariation. The mask
and one-step calculations adapt those files to arbitrary powers.

Let 0 <= f <= 1 satisfy f(T x) = f(x) at x >= H, and have
natural mean p. For fixed positive a take t sufficiently large
and L >= max(16^t,2^t H). Write G = log(4/3), and B(U,V) for
the unnormalized reciprocal sum of f on [U,V).
* headland_flux. B(L,2L)-B(2L,3L) = G p + O_a(t^(-a)).
* headland_interval. Cut at successive integer parts of 5L/4.
  A positive combination of four intervals with coefficients
  10,19,27,14 contracts by 9/10 after paying ten signed fluxes.
* headland_octave. For the unweighted mean m on [L,2L),
  G p - C_a/t^a <= m <= 20 (G p + C_a/t^a).
  The constants are independent of p, H and the test.

This compares rare marks by positivity. No estimate for the
density of starts that miss 1 is assumed or proved here.
-/

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

def HeadlandRule (a D : ℕ) (C : ℝ) :=
  ∀ (t p r N : ℕ), 0 < t → D*p ≤ t → r < 3^p → 16^t ≤ N →
  ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → (∃ g : ℕ → ℕ → ℝ, (∀ j y, |g j y| ≤ 1) ∧ f = elmRead t g) →
    (3:ℝ)^p * |pondMask p r f N| ≤ elmRate a C t * N

theorem headland_rule (a : ℕ) : ∃ D C, 2 ≤ D ∧ 0 < C ∧ HeadlandRule a D C := by
  obtain ⟨B,C,_,hc,h⟩ := track_erase a
  refine ⟨max 2 B,C,le_max_left ..,hc,?_⟩
  intro t p r N v b g z f hf d
  obtain ⟨F,hg,rfl⟩ := d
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
  apply elm_budget a hc.le z u w h₁
  rw [← elm_track g]
  have e := elm_round (by positivity : 0 < 3^p) r hf u
  have a₀ : (↑(N-3^p*(2^t*U)):ℝ) ≤ 4^t := by exact_mod_cast m
  unfold pondMask
  rw [abs_le] at e ⊢
  constructor <;> linarith only [e.1,e.2,a₀,show 0 ≤ (4:ℝ)^t by positivity,
    le_abs_self (∑ x ∈ range (3^p*(2^t*U)), elmMask (3^p) r x * elmRead t F x),
    neg_le_abs (∑ x ∈ range (3^p*(2^t*U)), elmMask (3^p) r x * elmRead t F x)]

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

lemma headland_abel (hc : 0 < C) (a : HeadlandRule K D C)
    (u : 0 < t) (v : D ≤ t) (w : 16^t ≤ L) (l : L ≤ N) (z : N ≤ 16*L) (hf : ∀ i, |f i| ≤ 1) (hg : (∃ g : ℕ → ℕ → ℝ, (∀ j y, |g j y| ≤ 1) ∧ f = elmRead t g)) :
    |3/2 * ∑ x ∈ Ico L N, elmMask (3^1) 2 x * f x/(x:ℝ)| ≤ 9 * elmRate K C t := by
  have b (x : ℕ) (g : L ≤ x) :
      |pondMask 1 2 f x| ≤ elmRate K C t/3*x := by
    have d := a _ 1 2 x u (by simpa using v) (by decide) (w.trans g) _ hf hg
    rw [pow_one] at d
    linarith only [d]
  have k := elm_abel_bound (div_nonneg (elm_nn K hc.le t) (by norm_num : (0:ℝ) ≤ 3))
    (lt_of_lt_of_le (by positivity) w) l z b
  have q (x : ℕ) : pondMask 1 2 f (x+1)-pondMask 1 2 f x =
      elmMask (3^1) 2 x * f x := by rw [pondMask,pondMask,sum_range_succ,add_sub_cancel_left]
  simp_rw [q] at k
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  linarith only [k,elm_nn K hc.le t]

theorem headland_even (hc : 0 < C) (a : HeadlandRule K D C)
    (u : 0 < t) (v : D ≤ t) (w : 16^t ≤ L) (l : L ≤ N) (z : N ≤ 3*L) (hf : ∀ i, |f i| ≤ 1) (g : (∃ g : ℕ → ℕ → ℝ, (∀ j y, |g j y| ≤ 1) ∧ f = elmRead t g)) :
    |shoalBand (f ∘ T) (2*L) (2*N) - (shoalBand f L N + shoalBand f (3*L) (3*N))/2| ≤
      2/L + 9 * elmRate K C t := by
  have h := headland_abel hc a u v (by omega : 16^t ≤ 3*L) (by omega : 3*L ≤ 3*N) (by omega) hf g
  rw [← shoal_paid f l] at h
  have b := shoal_fee hf (lt_of_lt_of_le (by positivity) w) l z
  rw [shoal_split f l,abs_le]
  rw [abs_le] at h b
  constructor <;> linarith only [h.1,h.2,b.1,b.2]

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

def HeadlandStable (H : ℕ) (f : ℕ → ℝ) :=
  ∀ x ≥ H, f (T x) = f x

lemma headland_fixed (h : HeadlandStable H f) (p : 2^t*H ≤ x) :
    f (T^[t] x) = f x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have u := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ t))).trans p
    have v := Nat.le_of_mul_le_mul_left (u.trans (lower_clock x t)) (by positivity)
    rw [Function.iterate_succ_apply',h _ v,ih u]

lemma headland_band (h : HeadlandStable H f) (p : 2^t*H ≤ L) (N : ℕ) :
    shoalBand (shoalRead f t) L N = shoalBand f L N := by
  refine sum_congr rfl fun x m => ?_
  rw [shoalRead,headland_fixed h (p.trans (mem_Ico.mp m).1)]

noncomputable def headlandFlux (f : ℕ → ℝ) (L : ℕ) :=
  shoalBand f L (2*L) - shoalBand f (2*L) (3*L)

lemma headland_sum (f : ℕ → ℝ) (u : L ≤ N) (v : N ≤ M) :
    shoalBand f L N + shoalBand f N M = shoalBand f L M :=
  sum_Ico_consecutive _ u v

lemma headland_balance (f : ℕ → ℝ) (L : ℕ) :
    headlandFlux f (2*L) - headlandFlux f L =
    2*(shoalBand f (2*L) (2*(2*L)) -
    (shoalBand f L (2*L) + shoalBand f (3*L) (3*(2*L)))/2) := by
  have a := headland_sum f (show 2*L ≤ 3*L by omega) (show 3*L ≤ 3*(2*L) by omega)
  have b := headland_sum f (show 2*L ≤ 2*(2*L) by omega) (show 2*(2*L) ≤ 3*(2*L) by omega)
  unfold headlandFlux
  linarith only [a,b]

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

lemma headland_step (hc : 0 < C) (a : HeadlandRule K D C)
    (u : 0 < t) (v : D ≤ t) (w : 16^t ≤ L) (q : 2^t*H ≤ L)
    (b : ∀ i, |f i| ≤ 1) (h : HeadlandStable H f) :
    |headlandFlux f (2*L) - headlandFlux f L| ≤ 2*(2/(L:ℝ) + 9 * elmRate K C t) := by
  have p := headland_even hc a u v w (N:=2*L) (by omega) (by omega)
    (f:=shoalRead f t) (fun _ => b _) ⟨fun _ => f,fun _ _ => b _,rfl⟩
  have l : 2^(t+1)*H ≤ 2*L := by
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left 2 q
  rw [← shoal_shift,headland_band h l,headland_band h q,
      headland_band h (q.trans (by omega : L ≤ 3*L))] at p
  rw [headland_balance,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left p (by norm_num)

lemma headland_limit (h : Tendsto (Av f) atTop (𝓝 ρ)) :
    Tendsto (headlandFlux f) atTop (𝓝 (2*scale*ρ)) := by
  have p := (abs_window h (a:=1) (b:=2) (by decide) (by decide) (by decide)).sub
    (abs_window h (a:=2) (b:=3) (by decide) (by decide) (by decide))
  simp only [one_mul,Nat.cast_ofNat,Nat.cast_one,Real.log_one,sub_zero] at p
  have e : 2*scale*ρ=ρ*Real.log 2 - ρ*(Real.log 3 - Real.log 2) := by
    rw [scale,Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    ring
  exact e.symm ▸ p

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

lemma headland_exp (a : ℕ) {z : ℝ} (u : 0 ≤ z) (v : z < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → z^n ≤ B/(n:ℝ)^a := by
  have s := summable_pow_mul_geometric_of_norm_lt_one a
    (show ‖z‖ < 1 by rw [Real.norm_eq_abs,abs_of_nonneg u];exact v)
  obtain ⟨B,h⟩ := s.tendsto_atTop_zero.bddAbove_range
  refine ⟨max 1 B,by positivity,fun n p => (le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact (h (Set.mem_range_self n)).trans (le_max_right ..)

lemma headland_pay (hc : 0 < C) (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t L : ℕ, 0 < t → 16^t ≤ L →
      2*(2/(L:ℝ) + 9 * elmRate a C t) ≤ B/(t:ℝ)^a := by
  obtain ⟨A,hA,h⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨2*(2*A+9*(C+15*A)),by positivity,?_⟩
  intro t L v w
  have u := h t v
  have z : 1/(L:ℝ) ≤ (1/2:ℝ)^t := by
    rw [div_pow,one_pow]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 16) t).trans w)
  rw [elmRate]
  simp only [div_eq_mul_inv] at u z ⊢
  linarith only [u,z]

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

lemma headland_drop (u : 0 < t) (v : 0 < a) {B : ℝ} (s : 0 < B) :
    B/(t:ℝ)^(a+1) ≤ 2*B/(t:ℝ)^a - 2*B/((t:ℝ)+1)^a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  have w : (1:ℝ) ≤ t := by exact_mod_cast u
  have b : 2*B/((t:ℝ)+1)^(r+1) ≤ 2*B/((t:ℝ)^r*(t+1)) := by
    rw [pow_succ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) r)
        (by positivity))
  refine le_trans ?_ (sub_le_sub_left b _)
  rw [pow_succ (t:ℝ) (r+1),pow_succ (t:ℝ) r]
  field_simp
  linarith only [w]

lemma headland_four (f : ℕ → ℝ) (c : ℝ) (w : ∀ M, L ≤ M →
    |headlandFlux f (2*M)-headlandFlux f M| ≤ c) :
    |headlandFlux f (16*L)-headlandFlux f L| ≤ 4*c := by
  have p := abs_le.mp (w L le_rfl)
  have q := abs_le.mp (w (2*L) (by omega))
  have r := abs_le.mp (w (4*L) (by omega))
  have s := abs_le.mp (w (8*L) (by omega))
  norm_num only [← mul_assoc, Nat.reduceMul] at q r s
  rw [abs_le]
  constructor <;> linarith only [p.1,p.2,q.1,q.2,r.1,r.2,s.1,s.2]

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

def HeadlandJump (a D : ℕ) (B : ℝ) :=
  ∀ t L H : ℕ, D ≤ t → 16^t ≤ L → 2^t*H ≤ L →
  ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    |headlandFlux f (16*L)-headlandFlux f L| ≤ B/(t:ℝ)^a- B/((t:ℝ)+1)^a

lemma headland_jump (v : 0 < a) :
    ∃ D B, 2 ≤ D ∧ 0 < B ∧ HeadlandJump a D B := by
  obtain ⟨D,C,d,hc,w⟩ := headland_rule (a+1)
  obtain ⟨B,hB,g⟩ := headland_pay hc (a+1)
  refine ⟨D,8*B,d,by positivity,?_⟩
  intro t L H ht hL hH f b p
  have t₀ : 0 < t := by omega
  have q (M : ℕ) (m : L ≤ M) :
      |headlandFlux f (2*M)-headlandFlux f M| ≤ B/(t:ℝ)^(a+1) :=
    (headland_step hc w t₀ ht (hL.trans m) (hH.trans m) b p).trans (g t M t₀ (hL.trans m))
  refine (headland_four f _ q).trans ?_
  have h := headland_drop t₀ v hB
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

lemma headland_range (v : HeadlandJump a D B) (d : D ≤ t)
    (w : 16^t ≤ L) (q : 2^t*H ≤ L) (b : ∀ i, |f i| ≤ 1)
    (h : HeadlandStable H f) (n : ℕ) :
    |headlandFlux f (16^n*L)-headlandFlux f L| ≤
      B/(t:ℝ)^a-B/((t:ℝ)+n)^a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u : 16^(t+n) ≤ 16^n*L := by
      rw [add_comm,pow_add]
      exact Nat.mul_le_mul_left _ w
    have r : 2^(t+n)*H ≤ 16^n*L := by
      rw [add_comm,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) q
    have e := v (t+n) _ H (by omega) u r f b h
    rw [pow_succ',mul_assoc, Nat.cast_succ,← add_assoc]
    rw [Nat.cast_add] at e
    exact (abs_sub_le _ _ _).trans ((add_le_add e ih).trans_eq (by ring))

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

/-- Dyadic signed flux to any inverse log order, uniformly in the
defect height, the test and its limiting mass. -/
theorem headland_flux (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L H : ℕ, D ≤ t → 16^t ≤ L → 2^t*H ≤ L →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    ∀ ρ, Tendsto (Av f) atTop (𝓝 ρ) →
    |headlandFlux f L - 2*scale*ρ| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,B,d,hB,w⟩ := headland_jump v
  refine ⟨D,B,d,hB,?_⟩
  intro t L H u l q f b h ρ m
  have p : 0 < L := lt_of_lt_of_le (by positivity) l
  have i : Tendsto (fun n : ℕ => 16^n*L) atTop atTop := by
    refine tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ p)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 16))
  rw [abs_sub_comm]
  refine le_of_tendsto (((headland_limit m).comp i).sub_const (headlandFlux f L)).abs ?_
  exact Eventually.of_forall fun n => (headland_range w u l q b h n).trans
    (sub_le_self _ (by positivity))

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

/-- Four moving intervals. Use integer endpoints throughout. -/
def headlandNext (L : ℕ) := 5*L/4

lemma headland_grow (L : ℕ) : L ≤ headlandNext L := by
  unfold headlandNext
  omega

lemma headland_grid (p : 256 ≤ L) :
    headlandNext^[3] L ≤ 2*L ∧ 2*L ≤ headlandNext^[4] L ∧ 3*L ≤ headlandNext^[5] L := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,headlandNext]
  omega

lemma headland_mono (v : ∀ i, 0 ≤ f i) (l : L ≤ N) (r : M ≤ K) :
    shoalBand f N M ≤ shoalBand f L K := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => div_nonneg (v _) (Nat.cast_nonneg _))
  intro i m
  simp only [mem_Ico] at m ⊢
  omega

lemma headland_pos (v : ∀ i, 0 ≤ f i) (L N : ℕ) : 0 ≤ shoalBand f L N :=
  sum_nonneg fun _ _ => div_nonneg (v _) (Nat.cast_nonneg _)

noncomputable def headlandPiece (f : ℕ → ℝ) (L : ℕ) := shoalBand f L (headlandNext L)

noncomputable def headlandWeight (f : ℕ → ℝ) (L : ℕ) :=
  10*headlandPiece f L + 19*headlandPiece f (headlandNext L) +
  27*headlandPiece f (headlandNext^[2] L) + 14*headlandPiece f (headlandNext^[3] L)

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

lemma headland_interval (v : ∀ i, 0 ≤ f i) (p : 256 ≤ L) :
    10*shoalBand f L (2*L) ≤ headlandWeight f L ∧
    headlandWeight f L ≤ 10*headlandFlux f L + 9/10*headlandWeight f (headlandNext L) := by
  let h := headlandNext
  have b : L ≤ h L := headland_grow _
  have c : h L ≤ h (h L) := headland_grow _
  have d : h (h L) ≤ h (h (h L)) := headland_grow _
  have e : h (h (h L)) ≤ h (h (h (h L))) := headland_grow _
  have g : h (h (h (h L))) ≤ h (h (h (h (h L)))) := headland_grow _
  have t := headland_grid p
  have r := headland_sum f b c
  have s := headland_sum f (b.trans c) d
  have i := headland_sum f ((b.trans c).trans d) e
  have j := headland_sum f e g
  have w : shoalBand f L (h (h (h L))) ≤ shoalBand f L (2*L) := headland_mono v le_rfl t.1
  have y : shoalBand f L (2*L) ≤ shoalBand f L (h (h (h (h L)))) :=
    headland_mono v le_rfl t.2.1
  have z : shoalBand f (2*L) (3*L) ≤ shoalBand f (h (h (h L))) (h (h (h (h (h L))))) :=
    headland_mono v t.1 t.2.2
  have n₁ := headland_pos v (h L) (h (h L))
  have n₂ := headland_pos v (h (h L)) (h (h (h L)))
  have n₃ := headland_pos v (h (h (h L))) (h (h (h (h L))))
  have n₄ := headland_pos v (h (h (h (h L)))) (h (h (h (h (h L)))))
  simp only [headlandWeight, headlandPiece, headlandFlux, Function.iterate_succ_apply,
    Function.iterate_zero_apply]
  constructor
  · linarith only [r,s,i,y,n₁,n₂,n₃]
  · linarith only [r,s,j,w,z,n₂,n₃,n₄]

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

lemma headland_piece (b : ∀ i, |f i| ≤ 1) (p : 0 < L) :
    headlandPiece f L ≤ 2 :=
  (le_abs_self _).trans (shoal_cap b p (headland_grow L) (by unfold headlandNext;omega))

lemma headland_bound (b : ∀ i, |f i| ≤ 1) (p : 0 < L) :
    headlandWeight f L ≤ 140 := by
  have a := p.trans_le (headland_grow L)
  have c := a.trans_le (headland_grow _)
  have d := c.trans_le (headland_grow _)
  simp only [headlandWeight,Function.iterate_succ_apply,Function.iterate_zero_apply]
  linarith only [headland_piece b p, headland_piece b a, headland_piece b c, headland_piece b d]

lemma headland_iteration (v : ∀ i, 0 ≤ f i) (b : ∀ i, |f i| ≤ 1)
    (p : 256 ≤ L) (h : ∀ M, L ≤ M → headlandFlux f M ≤ C) (c : 0 ≤ C) :
    headlandWeight f L ≤ 100*C := by
  have w (n : ℕ) (M : ℕ) (u : L ≤ M) :
      headlandWeight f M ≤ 100*C + 140*(9/10:ℝ)^n := by
    induction n generalizing M with
    | zero =>
      rw [pow_zero,mul_one]
      linarith only [c,headland_bound b (by omega : 0 < M)]
    | succ n ih =>
      rw [pow_succ]
      linarith only [(headland_interval v (p.trans u)).2,h M u,ih _ (u.trans (headland_grow _))]
  have r := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)).const_mul 140
  have e := r.const_add (100*C)
  rw [mul_zero,add_zero] at e
  exact ge_of_tendsto e (Eventually.of_forall fun n => w n L le_rfl)

end CollatzConjecture.Ceiling.RareOctaveFlux

namespace CollatzConjecture.Ceiling.RareOctaveFlux
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
open Fork FirstExitPredecessors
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

lemma headland_cut (v : ∀ i, 0 ≤ f i) (p : 0 < L) :
    (∑ x ∈ Ico L (2*L), f x)/(2*(L:ℝ)) ≤ shoalBand f L (2*L) ∧
    shoalBand f L (2*L) ≤ (∑ x ∈ Ico L (2*L), f x)/(L:ℝ) := by
  rw [shoalBand,sum_div,sum_div]
  constructor
  · refine sum_le_sum fun i m => ?_
    have q := mem_Ico.mp m
    exact div_le_div_of_nonneg_left (v _) (by exact_mod_cast p.trans_le q.1)
      (by exact_mod_cast q.2.le)
  · refine sum_le_sum fun i m => ?_
    exact div_le_div_of_nonneg_left (v _) (by positivity) (by exact_mod_cast (mem_Ico.mp m).1)

/-- A multiplicative comparison on the sharp octave with a uniform
additive error of any inverse log order. No lower bound on ρ. -/
theorem headland_octave (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L H : ℕ, D ≤ t → 16^t ≤ L → 2^t*H ≤ L →
    ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) → (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    ∀ ρ, 0 ≤ ρ → Tendsto (Av f) atTop (𝓝 ρ) →
    2*scale*ρ-B/(t:ℝ)^a ≤ (∑ x ∈ Ico L (2*L), f x)/(L:ℝ) ∧
    (∑ x ∈ Ico L (2*L), f x)/(L:ℝ) ≤ 20*(2*scale*ρ+B/(t:ℝ)^a) := by
  obtain ⟨D,B,d,hB,w⟩ := headland_flux v
  refine ⟨D,B,d,hB,?_⟩
  intro t L H u l q f i b h ρ j m
  have p : 256 ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 16) (d.trans u)).trans l
  obtain ⟨g,z⟩ := headland_cut i (by omega : 0 < L)
  constructor
  · have y := (abs_le.mp (w t L H u l q f b h ρ m)).1
    unfold headlandFlux at y
    linarith only [y,z,headland_pos i (2*L) (3*L)]
  have w' (M : ℕ) (r : L ≤ M) : headlandFlux f M ≤ 2*scale*ρ+B/(t:ℝ)^a := by
    exact sub_le_iff_le_add'.mp (abs_le.mp (w _ _ _ u (l.trans r) (q.trans r) f b h ρ m)).2
  have k := headland_iteration i b p w' (by have := scale_pos;positivity)
  rw [mul_comm (2:ℝ),← div_div] at g
  linarith only [g,(headland_interval i p).1,k]

end CollatzConjecture.Ceiling.RareOctaveFlux
