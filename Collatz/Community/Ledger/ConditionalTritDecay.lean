import Collatz.Community.Ledger.ConditionalTritBudget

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
# Decay of the conditional Fourier bias at and beyond the last trit

This is the iteration in n-8009d3af61. In this file and both inputs
k is the number of lower digits. Thus k = n means the digit numbered
n+1 in the paper. Keep the total of the n gaps in the conditioning.

* dornix_rate gives exponent 7/6 throughout 1/2 <= p <= 21/40.
  The constants are explicit and chosen for simplicity.
* dornix_band adds the estimate over consecutive extra trits.
* dornix_fair allows d iterations at the fair law. It implies all
  fixed inverse powers with a sufficiently small linear offset
  depending on the power, see dornix_power.

The argument selects one digit above the diagonal, splits off its
first block, and repeats at a shorter length and the same offset.
No exponential decay estimate or bound on late marks is assumed.
-/

namespace CollatzConjecture.Ceiling.ConditionalTritDecay
open Finset Filter Topology InvariantDensity TaoDensity ConditionalTritProduct ConditionalTritBudget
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

/-- One digit selected from the interval above the diagonal. -/
lemma dornix_pick (h : 0 < p) (e : p < 1) {Q : ℝ} (b : 10 ≤ n)
    (u : ∑ k ∈ range (n+2*(n/10)), moquetteF ζ p n k ≤ (↑(n/10:ℕ):ℝ)*Q) :
    ∃ r : ℕ, n/10 ≤ r ∧ r < 2*(n/10) ∧ moquetteF ζ p n (n+r) ≤ Q := by
  let W := range (n/10)
  let f := fun i : ℕ => n+(n/10+i)
  have z : W.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  have v : W.image f ⊆ range (n+2*(n/10)) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have := mem_range.mp hi
    exact mem_range.mpr (by unfold f; omega)
  have l := sum_le_sum_of_subset_of_nonneg (f:=moquetteF ζ p n) v
    (fun k _ _ => moquette_nonneg h e _ _ _)
  rw [sum_image (by intro i _ j _ ij; unfold f at ij; omega)] at l
  by_contra! a
  have t : ∑ _i ∈ W, Q < ∑ i ∈ W, moquetteF ζ p n (f i) := by
    refine sum_lt_sum_of_nonempty z fun i hi => ?_
    have := mem_range.mp hi
    exact a (n/10+i) (by omega) (by omega)
  rw [sum_const,nsmul_eq_mul,show W.card=n/10 from card_range _] at t
  exact (not_lt_of_ge (l.trans u)) t

lemma dornix_size (b : 10000000000 ≤ n) :
    100000 ≤ Real.sqrt n ∧ (n:ℝ) ≤ 10*(↑(n/10:ℕ):ℝ)+10 := by
  have a : (10000000000:ℝ) ≤ n := by exact_mod_cast b
  constructor
  · nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),
      Real.sqrt_nonneg n,a]
  · exact_mod_cast (show n ≤ 10*(n/10)+10 by omega)

end CollatzConjecture.Ceiling.ConditionalTritDecay

namespace CollatzConjecture.Ceiling.ConditionalTritDecay
open Finset Filter Topology InvariantDensity TaoDensity ConditionalTritProduct ConditionalTritBudget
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

lemma dornix_biased_digit (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 10000000000 ≤ n) :
    ∃ r : ℕ, n/10 ≤ r ∧ r < 2*(n/10) ∧ moquetteF ζ p n (n+r) ≤ 51/1000 := by
  refine dornix_pick (by linarith) (by linarith) (by omega)
    ((batik_biased c a h e (by omega) (by omega)).trans ?_)
  have ⟨l,u⟩ := dornix_size b
  have v := batik_sqrt_log (show (0:ℝ) ≤ n by positivity)
  rw [add_comm 1] at v
  have d : 100000*Real.sqrt n ≤ n := by
    simpa [← sq,Real.sq_sqrt] using mul_le_mul_of_nonneg_right l (Real.sqrt_nonneg n)
  linarith only [v,l,u,d]

lemma dornix_fair_digit (c : ζ^3=1) (a : ζ ≠ 1) (b : 10000000000 ≤ n) :
    ∃ r : ℕ, n/10 ≤ r ∧ r < 2*(n/10) ∧
        moquetteF ζ (1/2) n (n+r) ≤ 64/Real.sqrt n := by
  refine dornix_pick (by norm_num) (by norm_num) (by omega)
    ((batik_budget c a le_rfl (by norm_num) (by omega) (by omega)).trans ?_)
  have ⟨l,u⟩ := dornix_size b
  have v := batik_sqrt_log (show (0:ℝ) ≤ n by positivity)
  rw [add_comm 1] at v
  rw [batik_fair,mul_zero,zero_add,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < Real.sqrt n)]
  have g := Real.sqrt_nonneg n
  have s := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  linarith only [l,u,s,mul_le_mul_of_nonneg_right l g,mul_le_mul_of_nonneg_right v g]

end CollatzConjecture.Ceiling.ConditionalTritDecay

namespace CollatzConjecture.Ceiling.ConditionalTritDecay
open Finset Filter Topology InvariantDensity TaoDensity ConditionalTritProduct ConditionalTritBudget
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

/-- For the digit at offset s a selected digit on n gaps leaves a new
block of m gaps at the very same offset. -/
lemma dornix_scale (c : ζ^3=1) (h : 0 < p) (e : p < 1)
    (b : 100000000000 ≤ N) (d : 2000*s ≤ N)
    (f : n = 4*N/5) (g : n/10 ≤ r) (t : r < 2*(n/10)) :
    ∃ m : ℕ, 79*N ≤ 1000*m ∧ m < N ∧
      moquetteF ζ p N (N+s) ≤ moquetteF ζ p n (n+r) * moquetteF ζ p m (m+s) := by
  let m := r-s
  have v : n+m ≤ N := by unfold m; omega
  have u : m+s = r := by unfold m; omega
  refine ⟨m,by unfold m; omega,by unfold m; omega,?_⟩
  have a : moquetteF ζ p N (N+s) ≤ moquetteF ζ p (n+m) (n+m+s) :=
    moquette_mono c h e s v
  apply a.trans
  rw [add_assoc,← u]
  exact moquette_geometric c h e _ _ _

lemma dornix_biased_step (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 100000000000 ≤ N) (d : 2000*s ≤ N) :
    ∃ m : ℕ, 79*N ≤ 1000*m ∧ m < N ∧
      moquetteF ζ p N (N+s) ≤ 51/1000 * moquetteF ζ p m (m+s) := by
  have g : 0 < p := by linarith
  have f : p < 1 := by linarith
  obtain ⟨r,l,u,v⟩ := dornix_biased_digit (n:=4*N/5) c a h e (by omega)
  obtain ⟨m,j,k,w⟩ := dornix_scale c g f b d rfl l u
  exact ⟨m,j,k,w.trans (mul_le_mul_of_nonneg_right v (moquette_nonneg g f _ _ _))⟩

lemma dornix_fair_step (c : ζ^3=1) (a : ζ ≠ 1)
    (b : 100000000000 ≤ N) (d : 2000*s ≤ N) :
    ∃ m : ℕ, 79*N ≤ 1000*m ∧ m < N ∧
      Real.sqrt N * moquetteF ζ (1/2) N (N+s) ≤ 128 * moquetteF ζ (1/2) m (m+s) := by
  let n := 4*N/5
  have g : 0 < (1:ℝ)/2 := by norm_num
  have f : (1:ℝ)/2 < 1 := by norm_num
  have j : 10000000000 ≤ n := by unfold n; omega
  obtain ⟨r,l,u,v⟩ := dornix_fair_digit c a j
  obtain ⟨m,x,y,w⟩ := dornix_scale c g f b d (show n = 4*N/5 from rfl) l u
  have t : Real.sqrt N ≤ 2*Real.sqrt n := by
    have e : (N:ℝ) ≤ 4*n := by exact_mod_cast (show N ≤ 4*n by unfold n; omega)
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ N by positivity),
      Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),Real.sqrt_nonneg n,e]
  have z : 0 < Real.sqrt n := by linarith only [(dornix_size j).1]
  rw [le_div_iff₀ z] at v
  refine ⟨m,x,y,?_⟩
  have p := mul_le_mul t w (moquette_nonneg g f _ _ _) (by positivity)
  rw [← mul_assoc] at p
  exact p.trans (mul_le_mul_of_nonneg_right (by linarith only [v]) (moquette_nonneg g f _ _ _))

end CollatzConjecture.Ceiling.ConditionalTritDecay

namespace CollatzConjecture.Ceiling.ConditionalTritDecay
open Finset Filter Topology InvariantDensity TaoDensity ConditionalTritProduct ConditionalTritBudget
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

lemma dornix_shrink {x y : ℝ} (u : 0 ≤ x)
    (b : 79*N ≤ 1000*m) (e : x ≤ 51/1000*y) :
    (N:ℝ)^7 * x^6 ≤ (m:ℝ)^7 * y^6 := by
  have a : (79/1000:ℝ)*N ≤ m := by
    have d : 79*(N:ℝ) ≤ 1000*m := by exact_mod_cast b
    linarith
  calc
    _ ≤ (N:ℝ)^7 * (51/1000*y)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u e _) (by positivity)
    _ = (51/1000:ℝ)^6 * N^7 * y^6 := by ring
    _ ≤ (79/1000:ℝ)^7 * N^7 * y^6 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    _ = ((79/1000:ℝ)*N)^7 * y^6 := by rw [mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a _) (by positivity)

/-- Uniform exponent 7/6. Powers are cleared, all constants are
explicit, and the zero-th offset means the first extra digit. -/
theorem dornix_rate (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (N s : ℕ) :
    (N:ℝ)^7 * moquetteF ζ p N (N+s)^6 ≤ (100000000000+2000*(s:ℝ))^7 := by
  have u : 0 < p := by linarith
  have v : p < 1 := by linarith
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases b : 100000000000 ≤ N ∧ 2000*s ≤ N
    · obtain ⟨m,l,r,t⟩ := dornix_biased_step c a h e b.1 b.2
      exact (dornix_shrink (moquette_nonneg u v _ _ _) l t).trans
        (ih m r)
    · have l : (N:ℝ) ≤ 100000000000+2000*(s:ℝ) := by
        exact_mod_cast (show N ≤ 100000000000 + 2000*s by omega)
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀
        (moquette_nonneg u v _ _ _) (moquette_upper c u v _ _))).trans
          (pow_le_pow_left₀ (by positivity) l _)

end CollatzConjecture.Ceiling.ConditionalTritDecay

namespace CollatzConjecture.Ceiling.ConditionalTritDecay
open Finset Filter Topology InvariantDensity TaoDensity ConditionalTritProduct ConditionalTritBudget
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {ζ : ℂ}

lemma dornix_root (b : 79*N ≤ 1000*m) :
    Real.sqrt N ≤ 4 * Real.sqrt m := by
  have t : (N:ℝ) ≤ 16*m := by exact_mod_cast (show N ≤ 16*m by omega)
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ N by positivity),
    Real.sq_sqrt (show (0:ℝ) ≤ m by positivity),Real.sqrt_nonneg m,t]

lemma dornix_constant (d : ℕ) :
    (4:ℝ)^d * 128 * 2^(d*(d+6)) = 2^((d+1)*(d+1+6)) := by
  rw [show (4:ℝ) = 2^2 by norm_num,show (128:ℝ)=2^7 by norm_num,← pow_mul,
    ← pow_add,← pow_add,show 2*d+7+d*(d+6) = (d+1)*(d+1+6) by ring]

/-- At the fair law the number of iterations may grow with the size.
In particular d proportional to log N is admissible at every fixed
sublinear power offset. -/
theorem dornix_fair (c : ζ^3=1) (a : ζ ≠ 1) (d : ℕ)
    (b : 13^d*(100000000000+2000*s) ≤ N) :
    (Real.sqrt N)^d * moquetteF ζ (1/2) N (N+s) ≤ 2^(d*(d+6)) := by
  have g : 0 < (1:ℝ)/2 := by norm_num
  have f : (1:ℝ)/2 < 1 := by norm_num
  induction d generalizing N with
  | zero =>
    simpa using moquette_upper c g f N (N+s)
  | succ d ih =>
    rw [pow_succ, mul_comm (13^d), mul_assoc] at b
    have l : 100000000000 + 2000*s ≤ N := by
      have u : 0 < (13:ℕ)^d := pow_pos (by decide) _
      have v := Nat.le_mul_of_pos_left (100000000000 + 2000*s) u
      omega
    obtain ⟨m,j,_,v⟩ := dornix_fair_step c a (by omega) (show 2000*s ≤ N by omega)
    have k : 13^d*(100000000000+2000*s) ≤ m := by omega
    rw [pow_succ,mul_assoc]
    have w := mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg N) (dornix_root j) d) v
      (mul_nonneg (Real.sqrt_nonneg N) (moquette_nonneg g f _ _ _)) (by positivity)
    apply w.trans
    rw [mul_pow,mul_mul_mul_comm,← dornix_constant]
    exact mul_le_mul_of_nonneg_left (ih k) (by positivity)

theorem dornix_power (c : ζ^3=1) (a : ζ ≠ 1) (A : ℕ)
    (b : 13^(2*A)*(100000000000+2000*s) ≤ N) :
    (N:ℝ)^A * moquetteF ζ (1/2) N (N+s) ≤ 2^(2*A*(2*A+6)) := by
  have u := dornix_fair c a (2*A) b
  rwa [pow_mul,Real.sq_sqrt (by positivity)] at u

end CollatzConjecture.Ceiling.ConditionalTritDecay

namespace CollatzConjecture.Ceiling.ConditionalTritDecay
open Finset Filter Topology InvariantDensity TaoDensity ConditionalTritProduct ConditionalTritBudget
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

/-- Lower trits take the diagonal bound at the earlier length.
The zero-based index k reveals k digits and tests the next one. -/
theorem dornix_low (c : ζ^3=1) (h : 0 < p) (e : p < 1) (b : k ≤ n) :
    moquetteF ζ p n k ≤ moquetteF ζ p k k := by
  have v := moquette_geometric c h e k (n-k) 0
  rw [Nat.add_sub_of_le b,add_zero] at v
  exact v.trans (mul_le_of_le_one_right (moquette_nonneg h e _ _ _) (moquette_upper c h e _ _))

theorem dornix_low_rate (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40) (b : k ≤ n) :
    (k:ℝ)^7 * moquetteF ζ p n k^6 ≤ (100000000000:ℝ)^7 := by
  have u := dornix_rate c a h e k 0
  simp only [add_zero,Nat.cast_zero,mul_zero] at u
  have g : 0 < p := by linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (moquette_nonneg g (by linarith) _ _ _)
    (dornix_low c g (by linarith) b) 6) (by positivity)).trans u

/-- Total energy in a window of L additional trits. -/
theorem dornix_band (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40) (n L : ℕ) :
    (n:ℝ)^7 * (∑ s ∈ range L, moquetteF ζ p n (n+s))^6 ≤
      (L:ℝ)^6 * (100000000000+2000*(L:ℝ))^7 := by
  rcases Nat.eq_zero_or_pos L with l|l
  · simp [l]
  obtain ⟨j,b,v⟩ := exists_max_image (range L) (fun s => moquetteF ζ p n (n+s))
    (nonempty_range_iff.mpr l.ne')
  have u := sum_le_sum v
  rw [sum_const,card_range,nsmul_eq_mul] at u
  have x := (mem_range.mp b).le
  have y : (j:ℝ) ≤ L := by exact_mod_cast x
  have w : 0 ≤ ∑ s ∈ range L, moquetteF ζ p n (n+s) :=
    sum_nonneg fun _ _ => moquette_nonneg (by linarith) (by linarith) _ _ _
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w u 6) (by positivity : 0 ≤ (n:ℝ)^7)).trans
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((dornix_rate c a h e n j).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)) (by positivity)

end CollatzConjecture.Ceiling.ConditionalTritDecay
