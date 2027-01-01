import Collatz.Community.Ledger.RareOctaveFlux
import Collatz.Community.Ledger.PrefixLandingLaw
import Collatz.Community.Ledger.PositiveStopLaw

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
# Rare moving labels after selection. Uniform transfer from one stop law

For Anton Shakov n-a9bd8a5d1a and Matthew Hart n-9443a4ec93. The
argument uses the signed comparison of Sven Ullrich n-ec5c699490,
RareOctaveFlux, PositiveStopLaw, the prefix calculation in
PrefixLandingLaw and the progression method of Eric Hou. The
project trit and density modules are by jtsonis based on work
of Lech Mazur.

* skerry_prefix. For any positive integer a and L=L(a), let
  L(s+p) <= k. On any union of complete s-bit words of the
  octave, read 3^p x+c with 0<=c<3^p. Every predicate invariant
  above H <= 2^(k/2) with natural density d occurs with fraction
  between 2 scale d and 40 scale d up to O_a(k^(-a)).
* skerry_select. For any further selection with unequal first
  entries of x,3x+2 below K <= 2^(k/2), the upper bound holds
  with denominator 2^k/sqrt(k) and a changed constant. No joint
  independence, first-entry deadline or sign guard required.
* estuary_nest. For P contained in Q the P law is exactly the
  Q law followed by first entry in P. Both gates may be infinite.
* estuary_reduce, estuary_select. With R >= 2, observe any arm n
  steps plus 300 kk(R) after its first entry at or below R. The
  density of being outside {1,2}, times scale, is at most the
  original delay tail D_n of PositiveStopLaw. Missing entries
  count as survivors. The selected upper bound transfers to D_n.

The estimate for the actual delay tail itself is open.
-/

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

lemma skerry_stable (h : facetStable H P) :
    HeadlandStable H (fun x => flag (P x)) :=
  fun x p => if_congr (h x p) rfl rfl

lemma skerry_mean (q : facetMean P ρ) :
    Tendsto (Av (fun x => flag (P x))) atTop (𝓝 ρ) := by
  let f := fun x => flag (P x)
  have h : Tendsto (positiveStartsFraction P) atTop (𝓝 ρ) := q
  have v : Tendsto (fun n => positiveStartsFraction P n - Av f n) atTop (𝓝 0) := by
    have d : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ d
    filter_upwards with n
    have e : positiveStartsFraction P n = (∑ x ∈ range n, f (x+1))/n := by
      simp only [positiveStartsFraction,f,flag,sum_boole]
    have w : (∑ x ∈ range n, f (x+1)) - ∑ x ∈ range n, f x = f n - f 0 := by
      have l := sum_range_succ f n
      rw [sum_range_succ'] at l
      linarith
    rw [e,Av,← sub_div,w,Real.norm_eq_abs,abs_div,show |(n:ℝ)|=(n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have i : 0 ≤ f n ∧ f n ≤ 1 := flag_bounds _
    have j : 0 ≤ f 0 ∧ f 0 ≤ 1 := flag_bounds _
    rw [abs_le]
    constructor <;> linarith
  simpa only [sub_sub_cancel,sub_zero] using h.sub v

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

/-- The factor 21 is the midpoint between 2 and 40. -/
theorem skerry_full (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t U H q : ℕ, D ≤ t → 0 < U → H ≤ U →
    ∀ P ρ, facetStable H P → facetMean P ρ →
    let V := 2^(4*t)*U
    |facetOct (3^q*V) P / (3:ℝ)^q - (V:ℝ)*(21*scale*ρ)| ≤
      (V:ℝ)*(19*scale*ρ+20*(B/(t:ℝ)^a)) := by
  obtain ⟨D,B,d,hB,w⟩ := headland_octave v
  refine ⟨D,B,d,hB,?_⟩
  intro t U H q ht hU l P ρ h m V
  have g : 16^t ≤ V := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ hU)
    rw [pow_mul]
    norm_num
  have i : 2^t*H ≤ V :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) l
  have j : V ≤ 3^q*V := Nat.le_mul_of_pos_left _ (by positivity)
  have f₀ := fun x => (flag_bounds (P x)).1
  have f₁ := fun x => (abs_of_nonneg (f₀ x)).trans_le (flag_bounds _).2
  obtain ⟨r,s⟩ := w _ _ _ ht (g.trans j) (i.trans j) _ f₀ f₁
    (skerry_stable h) _ m.nn (skerry_mean m)
  have vp : 0 < V := by unfold V;positivity
  have e : facetOct (3^q*V) P / (3:ℝ)^q =
      (V:ℝ)*(facetOct (3^q*V) P / (↑(3^q*V:ℕ):ℝ)) := by
    push_cast
    field_simp
  rw [e,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (V:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [abs_le,facetOct]
  simp only [MovingLanding.flag,flag] at r s ⊢
  have z : 0 ≤ B/(t:ℝ)^a := by positivity
  constructor <;> linarith only [r,s,z]

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

lemma skerry_fee (a : ℕ) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ t U : ℕ, 0 < t → 2^t ≤ U →
      ferryError C a (4*t) U ≤ B/(t:ℝ)^a := by
  obtain ⟨A,hA,h⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨C+20*A,by positivity,?_⟩
  intro t U ht hU
  have v : 1/(U:ℝ) ≤ (1/2:ℝ)^t := by
    rw [div_pow,one_pow]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hU)
  have z : C/((↑(4*t:ℕ):ℝ)^a) ≤ C/(t:ℝ)^a := by
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show t ≤ 4*t by omega)) a)
  have m := v.trans (h t ht)
  rw [ferryError]
  simp only [div_eq_mul_inv] at m z ⊢
  linarith only [m,z]

lemma skerry_clock (hB : 0 < L) (hp : 16*L*(s+p) ≤ k) (hk : 16*D+16 ≤ k) :
    ∃ t v : ℕ, s+(4*t+v) = k ∧ D ≤ t ∧ k ≤ 32*t ∧
      t ≤ v ∧ L*(s+p) ≤ 4*t ∧ k/2 ≤ v := by
  let t := k/16
  have ht : L*(s+p) ≤ t := by unfold t; rw [mul_assoc] at hp;omega
  have hs : s+p ≤ t := (Nat.le_mul_of_pos_left _ hB).trans ht
  exact ⟨t,k-(s+4*t),by unfold t at *;omega,by unfold t;omega,by unfold t;omega,
    by unfold t at *;omega,by omega,by unfold t at *;omega⟩

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

lemma skerry_word (v : 0 < a) :
    ∃ (L D : ℕ) (B : ℝ), 0 < L ∧ 2 ≤ D ∧ 0 < B ∧
    ∀ t U s p c u H : ℕ, D ≤ t → 2^t ≤ U → L*(s+p) ≤ 4*t →
      c < 3^p → u < 2^s → H ≤ U →
    ∀ P ρ, facetStable H P → facetMean P ρ →
    let V := 2^(4*t)*U
    |facetWord V s p c u P - (V:ℝ)*(21*scale*ρ)| <
      (V:ℝ)*(19*scale*ρ+B/(t:ℝ)^a) := by
  obtain ⟨L,C,hL,hC,h⟩ := facet_transfer a
  obtain ⟨D,B,d,hB,w⟩ := skerry_full v
  obtain ⟨A,hA,z⟩ := skerry_fee a hC
  refine ⟨L,D,A+20*B+1,hL,d,by positivity,?_⟩
  intro t U s p c u H ht hU l hc hu hh P ρ hf hm V
  have t₀ : 0 < t := by omega
  have u₀ : 0 < U := lt_of_lt_of_le (by positivity) hU
  have g := (h _ _ _ _ _ _ _ (by omega) u₀ l hc hu hh _ hf).trans
    (mul_le_mul_of_nonneg_left (z t U t₀ hU) (by positivity))
  have p := w t U H (ferryDepth s p c u) ht u₀ hh _ _ hf hm
  refine (abs_sub_le _ _ _).trans_lt ((add_le_add g p).trans_lt ?_)
  rw [← mul_add]
  have r : 0 < V := by unfold V;positivity
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast r)
  have x : 0 < 1/(t:ℝ)^a := by positivity
  simp only [div_eq_mul_inv] at x ⊢
  linarith only [x]

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

lemma skerry_grow (v : 0 < t) (u : k ≤ 32*t) (e : 0 < k)
    (w : 0 < C) (a : ℕ) :
    C/(t:ℝ)^a ≤ C*32^a/(k:ℝ)^a := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast u) a) w.le

/-- Two-sided comparison for any union of complete prefix classes.
Constants are independent of the test, its mean and the words. -/
theorem skerry_prefix (v : 0 < a) :
    ∃ (L D : ℕ) (B : ℝ), 0 < L ∧ 0 < B ∧
    ∀ k s p c H : ℕ, D ≤ k → L*(s+p) ≤ k → c < 3^p → H ≤ 2^(k/2) →
    ∀ G, G ⊆ range (2^s) → ∀ P ρ, facetStable H P → facetMean P ρ →
    let S := facetRows (2^k) s G
    |facetCount S p c P - S.card*(21*scale*ρ)| ≤
      (S.card:ℝ)*(19*scale*ρ+B/(k:ℝ)^a) := by
  obtain ⟨L,D,B,hL,d,hB,w⟩ := skerry_word v
  refine ⟨16*L,16*D+16,B*32^a,by positivity,by positivity,?_⟩
  intro k s p c H hk hl hc hH G hG P ρ h m
  obtain ⟨t,z,e,u,g,y,l,r⟩ := skerry_clock hL hl hk
  have i := Nat.pow_le_pow_right (by decide : 0 < 2) y
  have j := hH.trans (Nat.pow_le_pow_right (by decide) r)
  have f := facet_combine (d:=21*scale*ρ) (ε:=19*scale*ρ+B/(t:ℝ)^a)
    _ p c hG (F:=P) (fun u₀ hu => w t _ s p c u₀ H u i l hc hu j _ _ h m)
  dsimp only
  rw [show (2:ℕ)^k = 2^s*(2^(4*t)*2^z) by rw [← e,pow_add,pow_add]]
  exact f.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (skerry_grow (by omega) g (by omega) hB a)) (Nat.cast_nonneg _))

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

/-- The selected upper comparison needs only unequal first landings
and one extra bit of space for the given affine arm. Preserve the
ordinary-start denominator 2^k/sqrt(k) even after all further cuts. -/
theorem skerry_select (v : 0 < a) :
    ∃ (L D : ℕ) (B : ℝ), 0 < L ∧ 0 < B ∧
    ∀ k H K p c : ℕ, D ≤ k → L*p ≤ k → H ≤ 2^(k/2) → K ≤ 2^(k/2) → c < 3^p →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart K x) →
    ∀ P ρ, facetStable H P → facetMean P ρ →
      Real.sqrt k * facetCount S p c P ≤ B*2^k*(scale*ρ+1/(k:ℝ)^a) := by
  obtain ⟨L,D,B,hL,hB,w⟩ := skerry_prefix v
  obtain ⟨J,hJ,h⟩ := facet_gate_bound (show 0 < 2*L by positivity)
  refine ⟨2*L,max D (1024+8*(2*L)),J*(40+B),by positivity,by positivity,?_⟩
  intro k H K p c hk hp hh hK hc S hs ha P ρ hf hm
  obtain ⟨d,u⟩ := max_le_iff.mp hk
  obtain ⟨s,t,b,g⟩ := h k u
  have i : L*(s+p) ≤ k := by
    rw [mul_add]
    rw [mul_assoc] at t hp
    rw [mul_add] at t
    omega
  have r := (abs_le.mp (w k s p c H d i hc hh _ (ferry_gate_sub s) P ρ hf hm)).2
  let G := facetRows (2^k) s (ferryGate s)
  have z : facetCount S p c P ≤ (G.card:ℝ)*(40*scale*ρ+B/(k:ℝ)^a) := by
    refine (facet_monotone (g _ hK _ hs ha) p c P).trans ?_
    dsimp only [G]
    linarith only [r]
  have q : 0 ≤ scale*ρ := mul_nonneg scale_pos.le hm.nn
  have e : 40*scale*ρ+B/(k:ℝ)^a ≤ (40+B)*(scale*ρ+1/(k:ℝ)^a) := by
    have m := mul_nonneg hB.le q
    have n : 0 ≤ 40/(k:ℝ)^a := by positivity
    simp only [div_eq_mul_inv] at n ⊢
    linarith only [m,n]
  refine (mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg _)).trans ?_
  rw [← mul_assoc]
  have j : 0 ≤ 40*scale*ρ+B/(k:ℝ)^a := by have := hm.nn;have := scale_pos;positivity
  exact (mul_le_mul b e j (by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

variable {Q : ℕ → Prop}

/-- Stopping on the larger set, then continuing to the smaller one,
has the original law. No finiteness of the set difference is needed. -/
theorem estuary_nest (c : DeltaGate P) (d : DeltaGate Q) (h : ∀ x, P x → Q x) (f : ℕ → ℝ) :
    deltaMass d (f ∘ deltaSite c) = deltaMass c f := by
  have v (x : ℕ) : deltaSite c (deltaSite d x) = deltaSite c x := by
    refine (delta_agree d (Q:=fun y => deltaSite c y = deltaSite c x) ?_ x).mpr rfl
    intro y a
    rw [delta_inherit c (mt (h y) a)]
  unfold deltaMass deltaFlux
  refine tsum_congr fun x => ?_
  simp only [deltaEntry,Function.comp_apply,v]
  by_cases a : P x
  · rw [deltaMark,deltaMark,flag_yes a,flag_yes (h x a)]
  rw [delta_inherit c a,sub_self,zero_mul,zero_mul]

lemma estuary_retest (c : DeltaGate P) {g : ℕ → ℝ}
    (h : ∀ x, P x → f x = g x) :
    deltaMass c f = deltaMass c g := by
  have w : f ∘ deltaSite c = g ∘ deltaSite c := funext fun _ => h _ (delta_hit c _)
  rw [deltaMass,deltaMass,w]

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

open MovingLanding (entry entry_above immediate)

lemma estuary_future (p : Settled n x) (q : n ≤ m) : Settled m x := by
  induction m, q using Nat.le_induction with
  | base => exact p
  | succ _ _ ih => exact settled_next ih

lemma estuary_shorten (p : Settled n x) (i : ℕ) : Settled n (T^[i] x) := by
  have v := estuary_future p (Nat.le_add_right n i)
  simpa only [Settled,Function.iterate_add_apply] using v

lemma estuary_landed (p : Settled n x) (u : 2 ≤ R) : Settled n (entry R x) := by
  have g : ∃ t, T^[t] x ≤ R := by
    refine ⟨n,?_⟩
    unfold Settled at p
    omega
  rw [entry,dite_eq_left g]
  exact estuary_shorten p _

/-- An observation after the fixed stop transfers to any first entry,
including a blank if there is no entry. -/
lemma estuary_calendar (p : Settled n (deltaSite delta_gate x))
    (v : DeltaRegion R x) (r : 2 ≤ R) (u : n + 300*kk R ≤ t) :
    Settled t (entry R x) := by
  rcases v with v|v
  · rw [immediate v]
    have e : kk x ≤ kk R := Nat.succ_le_succ (Nat.log_mono_right v)
    have a : Settled (n+deltaDate delta_gate x) x := by
      simpa only [Settled,Function.iterate_add_apply,deltaSite] using p
    exact estuary_future a (by have := delta_short delta_gate x;omega)
  rw [delta_fix delta_gate v] at p
  exact estuary_future (estuary_landed p r) (by omega)

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

open MovingLanding (entry entry_above immediate)

/-- At time t after first entry, include the missing entry as a survivor. -/
def EstuaryLate (R t x : ℕ) := ¬Settled t (entry R x)

lemma estuary_above (u : R < x) (t : ℕ) :
    EstuaryLate R t (T x) ↔ EstuaryLate R t x := by
  rw [EstuaryLate,EstuaryLate,entry_above u]

lemma estuary_complement (c : DeltaGate P) (n : ℕ) :
    deltaMass c (fun x => flag (¬ Settled n x)) = deltaDelay c n := by
  rw [delta_delay_sum]
  exact delta_discrete c (delta_flag _)

theorem estuary_reduce (r : 2 ≤ R) (u : n + 300*kk R ≤ t)
    (m : Tendsto (positiveStartsFraction (EstuaryLate R t)) atTop (𝓝 ρ)) :
    scale*ρ ≤ deltaDelay delta_gate n := by
  let c := delta_region R
  let f := fun x => flag (EstuaryLate R t x)
  let g := fun x => flag (¬Settled n x)
  have e : deltaMass c f = scale*ρ :=
    delta_density c (R:=R) (Q:=EstuaryLate R t)
      (fun _ a => estuary_above (lt_of_not_ge (fun v => a (Or.inl v))) _)
      (fun _ a => estuary_above a _) m
  rw [← e,← estuary_complement,← estuary_nest delta_gate c (fun _ v => Or.inr v)]
  rw [estuary_retest c (g:=f ∘ deltaSite c)
    (fun x h => by simp only [Function.comp_apply,delta_fix c h]),
    estuary_retest c (f:=g ∘ deltaSite delta_gate)
      (g:=(g ∘ deltaSite delta_gate) ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h])]
  refine delta_mono c (fun _ => (flag_bounds _).1) (fun x => ?_) (fun _ => (flag_bounds _).2)
  change f (deltaSite c x) ≤ g (deltaSite delta_gate (deltaSite c x))
  unfold f g
  by_cases a : EstuaryLate R t (deltaSite c x)
  · have v : ¬ Settled n (deltaSite delta_gate (deltaSite c x)) :=
      fun z => a (estuary_calendar z (delta_hit c x) r u)
    rw [flag_yes a,flag_yes v]
  rw [flag_no a]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.SelectedLandingRates

namespace CollatzConjecture.Ceiling.SelectedLandingRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux PrefixLandingLaw ApartLandingSquare PositiveStopLaw
open FirstExitPredecessors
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

/-- For any first-entry scale and target date. The time allowance
is logarithmic in the first-entry cutoff. No deadline on finding
the entry and no loss from earlier high stops. -/
theorem estuary_select (v : 0 < a) :
    ∃ (L D : ℕ) (B : ℝ), 0 < L ∧ 0 < B ∧
    ∀ k R K p c t n : ℕ, D ≤ k → L*p ≤ k → 2 ≤ R → R+1 ≤ 2^(k/2) →
      K ≤ 2^(k/2) → c < 3^p → n + 300*kk R ≤ t →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart K x) →
      Real.sqrt k * facetCount S p c (EstuaryLate R t) ≤
        B*2^k*(deltaDelay delta_gate n + 1/(k:ℝ)^a) := by
  obtain ⟨L,D,B,hL,hB,w⟩ := skerry_select v
  refine ⟨L,D,B,hL,hB,?_⟩
  intro k R K p c t n d l r u g b e S h s
  have j : facetStable (R+1) (EstuaryLate R t) := fun _ p => estuary_above p _
  obtain ⟨ρ,m⟩ := facet_mean j
  exact (w k _ K p c d l u g b S h s _ ρ j m).trans
    (mul_le_mul_of_nonneg_left (add_le_add (estuary_reduce r e m) le_rfl) (by positivity))

end CollatzConjecture.Ceiling.SelectedLandingRates
