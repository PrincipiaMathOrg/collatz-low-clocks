import Collatz.Community.Ledger.PrefixScoreComparison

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
# Unweighted survival to selected survival, with no power loss

For Ryan Sandford n-070bb2b0c9, Anton Shakov n-a9bd8a5d1a and
Matthew Hart n-9443a4ec93. Uses RareOctaveFlux based on Sven
Ullrich n-ec5c699490, the prefix calculation, Eric Hou's
progression argument, and the density and trit modules by
jtsonis based on work by Lech Mazur.

Let A_j count selected original rows with more than j complete
blocks from the B restart, Q=2^k/sqrt(k). Write U(K,j) for the
fraction of ALL integers in [16,K^100] whose shortcut paths stay
above 15 through date 64j inclusive. No restart or second arm in U.

* bank_larger_layer. Uniformly for K=2^l >= k^2, every j and each
  positive integer a, A_j/Q <= C_a (U(K,j) + l^(-a) + k^(-a)).
  The upper uses only unequal first entries below 2^U on the selected
  starts and k^100+1 <= 2^U <= 2^(k/2).
* bank_ray. For any one fixed positive integer b, the OPEN condition
  U(2^l,b*l) <= C/l eventually would give A_j <= C' Q/(j+1) for
  C'' kk(k) <= j < k, by changing the raw size at each layer.
* bank_score. Under the same open condition the selected signed
  upper follows for all M <= k. Both orders and all extra cuts are
  allowed. The score uses the actual complete-block alignment and
  B restart, with zero blocks on deadline failures.

No estimate on the required diagonal is asserted.
-/

namespace CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison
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

/-- Raw survival from the original start through date n, including
the date itself. This tests each date, with no candidate conditions. -/
def BankSafe (n x : ℕ) := ∀ i ≤ n, 15 < T^[i] x

noncomputable def bankOctave (L n : ℕ) :=
  (((Ico L (2*L)).filter (BankSafe n)).card:ℝ)/L

noncomputable def bankRaw (H n : ℕ) :=
  (((Icc 16 H).filter (BankSafe n)).card:ℝ)/(H-15:ℝ)

noncomputable def bankLayer (k U M j : ℕ) (S : Finset ℕ) :=
  S.filter (fun x => j < blockNumber k U M (3*x+2))

lemma bank_octave_nn (L n : ℕ) : 0 ≤ bankOctave L n := by
  unfold bankOctave;positivity

lemma bank_safe (u : 0 < x) (h : 2 ≤ R) (v : EstuaryLate R (n+32) x) :
    BankSafe n x := by
  intro i r
  by_contra! a
  have b : Settled 32 (T^[i] x) :=
    pilot_bottom (shortcutIterate_pos u i) (by omega)
  have z : Settled (32+i) x := by
    simpa only [Settled,Function.iterate_add_apply] using b
  exact v (estuary_landed (estuary_future z (by omega)) h)

lemma bank_compare (g : 16 ≤ L) (a : 2*L ≤ H) (b : H ≤ 3*L) (n : ℕ) :
    bankOctave L n ≤ 3*bankRaw H n := by
  have d : (Ico L (2*L)).filter (BankSafe n) ⊆ (Icc 16 H).filter (BankSafe n) := by
    intro x p
    obtain ⟨e,f⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨g.trans (mem_Ico.mp e).1,
      (mem_Ico.mp e).2.le.trans a⟩,f⟩
  have t : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have u : (15:ℝ) < H := by exact_mod_cast (show 15 < H by omega)
  have v : (H:ℝ) ≤ 3*L := by exact_mod_cast b
  rw [bankOctave,bankRaw,← mul_div_assoc,div_le_div_iff₀ t (sub_pos.mpr u)]
  refine (mul_le_mul (Nat.cast_le.mpr (card_le_card d))
    (show (H:ℝ)-15 ≤ 3*L by linarith only [v]) (by linarith only [u]) (by positivity)).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.UnweightedSurvivalTransfer

namespace CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison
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

noncomputable def bankFirst (L R n : ℕ) :=
  (((Ico L (2*L)).filter (EstuaryLate R n)).card:ℝ)/L

lemma bank_mass (g : 0 < L) (h : 2 ≤ R) (n : ℕ) :
    bankFirst L R (n+32) ≤ bankOctave L n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card fun x m => ?_)
  obtain ⟨p,q⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨p,bank_safe (g.trans_le (mem_Ico.mp p).1) h q⟩

theorem bank_flux (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L R n : ℕ, D ≤ t → 16^t ≤ L → 2^t*(R+1) ≤ L →
    ∀ ρ, facetMean (EstuaryLate R n) ρ →
    2*scale*ρ-B/(t:ℝ)^a ≤ bankFirst L R n ∧
    bankFirst L R n ≤ 20*(2*scale*ρ+B/(t:ℝ)^a) := by
  obtain ⟨D,B,d,p,w⟩ := headland_octave v
  refine ⟨D,B,d,p,?_⟩
  intro t L R n u h r ρ m
  have g : facetStable (R+1) (EstuaryLate R n) := fun _ q => estuary_above q _
  have f := w t L _ u h r _ (fun _ => (flag_bounds _).1) (delta_flag (EstuaryLate R n))
    (skerry_stable g) ρ m.nn (skerry_mean m)
  simpa only [flag,sum_boole,bankFirst] using f

lemma bank_layer (p : k^100+1 ≤ 2^U) (w : n+32 < 64*(j+1)) (S : Finset ℕ) :
    ((bankLayer k U M j S).card:ℝ) ≤ facetCount S 1 2 (EstuaryLate (k^100) (n+32)) := by
  have e : bankLayer k U M j S ⊆ S.filter (fun x => EstuaryLate (k^100) (n+32) (3*x+2)) := by
    intro x g
    obtain ⟨a,b⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨a,channel_restart (M:=M) p (by omega)⟩
  simp only [facetCount,ferryArm,pow_one,MovingLanding.flag,sum_boole]
  exact_mod_cast card_le_card e

end CollatzConjecture.Ceiling.UnweightedSurvivalTransfer

namespace CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison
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

/-- Change the starting octave instead of estimating a ratio of two
rare probabilities. This bound is simultaneous over all layers and
all extra cuts. Both arms have distinct first entries below 2^U. -/
theorem bank_layer_bound (v : 0 < a) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M j n t L : ℕ, D ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    n+32 < 64*(j+1) → D ≤ t → 16^t ≤ L → 2^t*(k^100+1) ≤ L →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
    Real.sqrt k * (bankLayer k U M j S).card ≤
      C*2^k*(bankOctave L n + 1/(t:ℝ)^a + 1/(k:ℝ)^a) := by
  obtain ⟨D,B,_,b,f⟩ := bank_flux v
  obtain ⟨L₀,D₀,A,_,p,g⟩ := skerry_select v
  refine ⟨D+L₀+D₀+2,A*(1+B),by positivity,?_⟩
  intro k U M j n t L h r u w q l e S s d
  have y := Nat.pow_le_pow_right (by decide : 0 < 2) u
  have i : facetStable (k^100+1) (EstuaryLate (k^100) (n+32)) := fun _ h => estuary_above h _
  obtain ⟨ρ,m⟩ := facet_mean i
  have z := g k _ _ 1 2 (by omega) (by omega) (r.trans y) y (by decide) S s d _ ρ i m
  have x := (f t L _ _ (by omega) l e _ m).1.trans (bank_mass (lt_of_lt_of_le (by positivity) l)
    ((show 2 ≤ k by omega).trans (Nat.le_self_pow (by decide : 100 ≠ 0) k)) n)
  have c : scale*ρ+1/(k:ℝ)^a ≤
      (1+B)*(bankOctave L n + 1/(t:ℝ)^a + 1/(k:ℝ)^a) := by
    have d := bank_octave_nn L n
    have j₁ := mul_nonneg scale_pos.le m.nn
    simp only [div_eq_mul_inv] at x ⊢
    linarith only [x,j₁,show (0:ℝ) ≤ B*bankOctave L n by positivity,
      show (0:ℝ) ≤ ((t:ℝ)^a)⁻¹ by positivity,show (0:ℝ) ≤ B*((k:ℝ)^a)⁻¹ by positivity]
  refine ((mul_le_mul_of_nonneg_left (bank_layer (M:=M) r w S) (Real.sqrt_nonneg _)).trans z).trans ?_
  exact (mul_le_mul_of_nonneg_left c (show 0 ≤ A*2^k by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.UnweightedSurvivalTransfer

namespace CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison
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

lemma bank_larger (v : 1 ≤ l) (q : k^2 ≤ 2^l) :
    16^(20*l) ≤ 2^(100*l-1) ∧ 2^(20*l)*(k^100+1) ≤ 2^(100*l-1) ∧
    16 ≤ 2^(100*l-1) ∧ 2*2^(100*l-1) = ((2:ℕ)^l)^100 := by
  have b : k^100 ≤ 2^(50*l) := by
    rw [show (100:ℕ) = 2*50 by decide,pow_mul,mul_comm 50,pow_mul]
    exact Nat.pow_le_pow_left q _
  have g : k^100+1 ≤ 2^(50*l+1) := by
    have := show 0 < (2:ℕ)^(50*l) by positivity
    rw [pow_succ 2 (50*l)]
    omega
  rw [show (16:ℕ)=2^4 by decide,← pow_mul]
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),?_,
    Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  · refine (Nat.mul_le_mul_left _ g).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← pow_succ',← pow_mul,show 100*l-1+1=l*100 by omega]

/-- At each layer j one may use a different unweighted sample through
K^100, K = 2^l, anywhere with K >= k^2. The survival rate here uses
every positive start from 16 through K^100, with denominator K^100-15. -/
theorem bank_larger_layer (v : 0 < a) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M j l : ℕ, D ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    D ≤ l → k^2 ≤ 2^l →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
    Real.sqrt k * (bankLayer k U M j S).card ≤
      C*2^k*(bankRaw ((2^l)^100) (64*j) + 1/(l:ℝ)^a + 1/(k:ℝ)^a) := by
  obtain ⟨D,C,p,f⟩ := bank_layer_bound v
  refine ⟨D+1,C*3,by positivity,?_⟩
  intro k U M j l h r u t q S s d
  obtain ⟨b,c,g,w⟩ := bank_larger (by omega : 1 ≤ l) q
  have i := f k U M j (64*j) (20*l) _ (by omega) r u (by omega) (by omega) b c S s d
  refine i.trans ?_
  have e := bank_compare g w.le (w.ge.trans (show 2*2^(100*l-1) ≤ 3*2^(100*l-1) by omega)) (64*j)
  have z : 1/(↑(20*l:ℕ):ℝ)^a ≤ 1/(l:ℝ)^a := by
    have : 0 < l := by omega
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show l ≤ 20*l by omega)) _)
  rw [show C*3*(2:ℝ)^k = C*2^k*3 by ring,mul_assoc (C*2^k) (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ C*2^k by positivity)
  linarith only [e,z,show (0:ℝ) ≤ 1/(l:ℝ)^a by positivity,
    show (0:ℝ) ≤ 1/(k:ℝ)^a by positivity]

end CollatzConjecture.Ceiling.UnweightedSurvivalTransfer

namespace CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison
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

lemma bank_square (k : ℕ) : k^2 ≤ 2^(4*kk k) := by
  have v : k < 2^(2*kk k) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _).trans_le
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  rw [show 4*kk k = 2*kk k*2 by omega,pow_mul]
  exact Nat.pow_le_pow_left v.le _

lemma bank_index (p : 0 < a) (g : a*(D+1+4*kk k) ≤ j) (u : j < k) :
    let l := j/a
    D ≤ l ∧ 0 < l ∧ l ≤ k ∧ k^2 ≤ 2^l ∧ a*l ≤ j ∧ j+1 ≤ 2*a*l := by
  let l := j/a
  have v : D+1+4*kk k ≤ l := (Nat.le_div_iff_mul_le p).mpr (by rw [mul_comm];exact g)
  have e : a*l ≤ j := Nat.mul_div_le j a
  have b : 0 < l := by omega
  have h : j < (l+1)*a := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have c := Nat.le_mul_of_pos_right a b
  rw [mul_comm, mul_add,mul_one] at h
  have t := Nat.div_le_self j a
  exact ⟨by omega,b,t.trans u.le,(bank_square k).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 4*kk k ≤ l)),e,
    by change j+1 ≤ 2*a*l;rw [mul_assoc];omega⟩

lemma bank_payment (u : 0 < l) (v : l ≤ k) (p : (l:ℝ)*X ≤ B) (b : 0 ≤ B)
    (w : j+1 ≤ 2*a*l) :
    ((j:ℝ)+1)*(X+1/l+1/k) ≤ (2*a:ℝ)*(B+2) := by
  have h : (0:ℝ) < l := by exact_mod_cast u
  have t : 1/(k:ℝ) ≤ 1/l := one_div_le_one_div_of_le h (Nat.cast_le.mpr v)
  have q : X+1/l+1/k ≤ (B+2)/l := by
    have g : X ≤ B/l := (le_div_iff₀ h).mpr (by linarith only [p])
    rw [add_div,show (2:ℝ)/l=1/l+1/l by ring]
    linarith only [g,t]
  refine (mul_le_mul_of_nonneg_left q (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ h]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast w : (j:ℝ)+1 ≤ 2*a*l)
    (show (0:ℝ) ≤ B+2 by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.UnweightedSurvivalTransfer

namespace CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison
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

/-- Only one diagonal in the unweighted table is needed. A power-one
bound on that diagonal buys a power-one upper on EVERY selected layer
beyond a constant times log k. -/
theorem bank_ray (p : 0 < a) (b : 0 ≤ B)
    (u : ∀ l ≥ H, (l:ℝ)*bankRaw ((2^l)^100) (64*(a*l)) ≤ B) :
    ∃ (D G₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M j : ℕ, D ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    G₀*kk k ≤ j → j < k →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
    (j+1:ℝ)*(Real.sqrt k * (bankLayer k U M j S).card) ≤ C*2^k := by
  obtain ⟨D,C,c,w⟩ := bank_larger_layer (by decide : 0 < 1)
  let d := max D H
  refine ⟨D,a*(d+5),C*(2*a)*(B+2),by positivity,?_⟩
  intro k U M j v h q r g S s f
  have y : a*(d+1+4*kk k) ≤ j := by
    refine le_trans ?_ r
    rw [mul_assoc]
    have i : 1 ≤ kk k := Nat.succ_pos _
    have := Nat.le_mul_of_pos_right d i
    exact Nat.mul_le_mul_left _ (by rw [add_mul];omega)
  let l := j/a
  obtain ⟨d₁,z,t,e,m,x⟩ := bank_index p y g
  have b₁ := w k U M (a*l) l v h q ((le_max_left ..).trans d₁) e S s f
  rw [pow_one,pow_one] at b₁
  have j₁ := bank_payment z t (u l ((le_max_right ..).trans d₁)) b x
  have c₁ : bankLayer k U M j S ⊆ bankLayer k U M (a*l) S := by
    intro x h'
    obtain ⟨g',w'⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨g',m.trans_lt w'⟩
  have c₂ := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card c₁))
    (Real.sqrt_nonneg _)).trans b₁
  refine (mul_le_mul_of_nonneg_left c₂ (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left j₁ (show 0 ≤ C*2^k by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.UnweightedSurvivalTransfer

namespace CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison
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

lemma bank_octaves (l : ℕ) :
    ∑ i ∈ range (2^l), (1:ℝ)/(i+1) ≤ l+1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    let N := 2^l
    have v : 0 < (N:ℝ) := by unfold N;positivity
    have b : ∑ i ∈ range N, (1:ℝ)/((↑(N+i:ℕ):ℝ)+1) ≤ 1 := by
      refine (sum_le_sum (g:=fun _ => 1/(N:ℝ)) (fun i _ =>
        one_div_le_one_div_of_le v ?_)).trans_eq ?_
      · rw [Nat.cast_add];linarith only [Nat.cast_nonneg (α:=ℝ) i]
      rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self v.ne']
    rw [pow_succ, Nat.mul_two, sum_range_add,Nat.cast_succ]
    exact add_le_add ih b

lemma bank_harmonic (v : n ≤ k) :
    ∑ i ∈ range n, (1:ℝ)/(i+1) ≤ 3*kk k := by
  have g : k < 2^(2*kk k) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _).trans_le
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  have f := (sum_le_sum_of_subset_of_nonneg (range_mono (v.trans g.le))
    (fun _ _ _ => by positivity)).trans (bank_octaves (2*kk k))
  push_cast at f
  linarith only [f,delta_digit k]

lemma bank_total (v : n ≤ k) (p : 0 ≤ X) (q : 0 ≤ Y) (f : ℕ → ℝ)
    (u : ∀ i < n, f i ≤ X) (b : ∀ i < n, L ≤ i → ((i:ℝ)+1)*f i ≤ Y) :
    ∑ i ∈ range n, f i ≤ L*X + Y*(3*kk k) := by
  let g := fun i : ℕ => if i < L then X else 0
  have h (i) (w : i ∈ range n) : f i ≤ g i + Y*(1/((i:ℝ)+1)) := by
    unfold g
    split
    · exact (u _ (mem_range.mp w)).trans (le_add_of_nonneg_right (by positivity))
    rw [zero_add,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
    exact b _ (mem_range.mp w) (by omega)
  have e : ∑ i ∈ range n, g i ≤ (L:ℝ)*X := by
    have l : (range n).filter (fun i => i < L) ⊆ range L :=
      fun i m => mem_range.mpr (mem_filter.mp m).2
    rw [show (∑ i ∈ range n, g i) = ∑ _ ∈ (range n).filter (fun i => i < L), X by
      rw [sum_filter],sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card l).trans_eq (card_range _))) p
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add e (mul_le_mul_of_nonneg_left (bank_harmonic v) q)

end CollatzConjecture.Ceiling.UnweightedSurvivalTransfer

namespace CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison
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

/-- The arithmetic hypothesis uses only ordinary original starts 16
through 2^(100 l), and the first 64 a l steps on each. It is open. -/
theorem bank_score (p : 0 < a) (b : 0 ≤ B)
    (u : ∀ l ≥ H, (l:ℝ)*bankRaw ((2^l)^100) (64*(a*l)) ≤ B) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M : ℕ, D ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 → M ≤ k →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
    Real.sqrt k * tideScore k U M S ≤ C*2^k*kk k := by
  obtain ⟨D,l,C,t,g⟩ := bank_ray p b u
  obtain ⟨A,r,f⟩ := tide_rows
  refine ⟨D+1032,3968*((l:ℝ)*A+3*C),by positivity,?_⟩
  intro k U M d h z m S s e
  have v : M/64 ≤ k := (Nat.div_le_self _ _).trans m
  have w (i : ℕ) (_ : i < M/64) :
      Real.sqrt k * (channelRows k U M S i).card ≤ A*2^k :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ S)))
      (Real.sqrt_nonneg _)).trans (f _ _ (by omega) z S s e)
  have q := bank_total v (show 0 ≤ A*2^k by positivity) (show 0 ≤ C*2^k by positivity)
    (fun i => Real.sqrt k * (channelRows k U M S i).card) w (L:=l*kk k)
    (fun i a r => g k U M i (by omega) h z r (a.trans_le v) S s e)
  rw [← mul_sum] at q
  push_cast at q
  have y := mul_le_mul_of_nonneg_left (channel_area k U M S).2 (Real.sqrt_nonneg k)
  rw [mul_left_comm,channelArea] at y
  refine y.trans ((mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 3968)).trans_eq ?_)
  ring

end CollatzConjecture.Ceiling.UnweightedSurvivalTransfer
