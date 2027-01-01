import Collatz.Community.Ledger.OrdinarySurvivalArea
import Collatz.Community.Ledger.FutureReciprocalLevels
import Collatz.Community.Ledger.PositiveStopTail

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
# Ordinary samples in either size order and the deficit at 4

For Ryan Sandford n-070bb2b0c9, Anton Shakov n-a9bd8a5d1a and
Matthew Hart n-9443a4ec93. Uses RareOctaveFlux based on Sven
Ullrich n-ec5c699490, Eric Hou's slow-site estimates, and the
trit and density modules by jtsonis based on work by Lech Mazur.

V(m,t) is the fraction in [16,2^(100m)] remaining above 15
through shortcut date t, including date zero. For any positive
integer a the constants below are uniform in all dates.

* cliff_lower. D_(t+32) <= 2 V(m,t) + O_a(m^(-a)).
* cliff_bridge. If n >= 510 l + t + 32, V(l,n) <= 320 V(m,t)
  + O_a(l^(-a) + m^(-a)). Either sample may be the larger.
* cliff_future. For n >= t+32+k the reciprocal level deficit
  lambda-H_n is at most 2 V(m,t) + O_a(m^(-a)+k^(-4)).
* cliff_sign. A sufficient one-sample sign criterion for any
  fixed target list, with existential constants.
* cliff_iff, cliff_window_iff. For any integer b >= 8,
  V(m,64 b m)=O(1/m) iff lambda-H_n <= C/n iff the signed
  deficit has bounded sums from above on [m,2m).

The rate and uniform signs remain open.
-/

namespace CollatzConjecture.Ceiling.ReciprocalSurvivalRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit OrdinarySurvivalArea PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors
open Frontier (DensityList targetExcess)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (jetty_miss certified_by_density)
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

open MovingLanding (entry)

def MoorLate (m t : ℕ) := EstuaryLate (gulfFloor m) (t+300*kk (gulfFloor m))

lemma moor_clock (c : 64 ≤ m) (q : 510*m + t ≤ n) (w : BankSafe n x)
    (u : ¬ GulfSlow (m/32) (100*m+1) x) :
    EstuaryLate (gulfFloor m) (t+300*kk (gulfFloor m)) x := by
  obtain ⟨_,e,g⟩ := gulf_floor c
  unfold GulfSlow at u
  push Not at u
  obtain ⟨i,p,b⟩ := u
  have h : ∃ t, T^[t] x ≤ gulfFloor m := ⟨i,by omega⟩
  have a : Nat.find h ≤ i := Nat.find_min' h (by omega)
  intro z
  rw [Settled,entry,dite_eq_left h,← Function.iterate_add_apply] at z
  have f := w (t+300*kk (gulfFloor m)+Nat.find h) (by omega)
  omega

lemma moor_window (c : 64 ≤ m) (q : 510*m + t ≤ n) :
    gulfRaw m n ≤ positiveStartsFraction (MoorLate m t) (2^(100*m)) +
      positiveStartsFraction (GulfSlow (m/32) (100*m+1)) (2^(100*m)) := by
  let X := (2:ℕ)^(100*m)
  have f : population (BankSafe n) X ⊆
      population (MoorLate m t) X ∪ population (GulfSlow (m/32) (100*m+1)) X := by
    intro x h
    obtain ⟨e,z⟩ := mem_filter.mp h
    by_cases v : GulfSlow (m/32) (100*m+1) x
    · exact mem_union_right _ (mem_filter.mpr ⟨e,v⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨e,moor_clock c q z v⟩)
  rw [gulfRaw,← population_rate,← population_rate,← population_rate,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card f).trans (card_union_le ..)) (by positivity)

lemma moor_mean (m t : ℕ) : ∃ ρ : ℝ, facetMean (MoorLate m t) ρ := by
  have v : facetStable (gulfFloor m+1) (MoorLate m t) := fun _ h => estuary_above h _
  exact facet_mean v

lemma moor_control (a : 64 ≤ m) (q : facetMean (MoorLate m t) ρ) :
    ρ ≤ deltaDelay delta_gate t / scale := by
  rw [le_div_iff₀ scale_pos,mul_comm]
  exact estuary_reduce (gulf_floor a).1 le_rfl q

end CollatzConjecture.Ceiling.ReciprocalSurvivalRate

namespace CollatzConjecture.Ceiling.ReciprocalSurvivalRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit OrdinarySurvivalArea PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors
open Frontier (DensityList targetExcess)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (jetty_miss certified_by_density)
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

lemma moor_octave (h : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 0 < B ∧ ∀ m n : ℕ, D ≤ m →
      positiveStartsFraction (MoorLate m n) (2^(100*m)) ≤
        80*deltaDelay delta_gate n+B/(m:ℝ)^a := by
  obtain ⟨D,A,_,p,g⟩ := bank_flux h
  obtain ⟨B,r,f⟩ := gulf_exp a 1 (by decide)
  refine ⟨D+64,40*A+B,by positivity,?_⟩
  intro m n l
  obtain ⟨w,u⟩ := moor_mean m n
  have v : 64 ≤ m := by omega
  have t : 0 < m := by omega
  have e := delta_tail_nn delta_gate n
  have z : ∀ i ≥ 4*m, (((Ico (2^i) (2*2^i)).filter (MoorLate m n)).card:ℝ) ≤
      2^i*(40*deltaDelay delta_gate n + 20*(A/(m:ℝ)^a)) := by
    intro i q
    obtain ⟨b,c⟩ := helm_size v q
    have d := (g m _ _ _ (by omega) b c _ u).2
    rw [bankFirst,div_le_iff₀ (by positivity)] at d
    have y := (le_div_iff₀ scale_pos).mp (moor_control v u)
    refine d.trans ?_
    push_cast
    rw [mul_comm (2^i:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [y]) (by positivity)
  have a₀ := helm_boundary (by positivity) z
  have a₁ := (gulf_one t (96*m)).trans (f _ _ t (by omega))
  rw [add_div,mul_div_assoc]
  linarith only [a₀,a₁]

theorem moor_upper (h : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 0 < B ∧ ∀ m t n : ℕ, D ≤ m → 510*m + t ≤ n →
      bankRaw ((2^m)^100) n ≤ 160*deltaDelay delta_gate t+B/(m:ℝ)^a := by
  obtain ⟨D,A,p,f⟩ := moor_octave h
  obtain ⟨B,r,g⟩ := gulf_rate a
  refine ⟨D+439040000,2*A+2*B,by positivity,?_⟩
  intro m t n v q
  have d := g m (by omega)
  dsimp only at d
  rw [mul_comm _ (B/(m:ℝ)^a)] at d
  have z := (div_le_iff₀ (by positivity)).mpr d
  rw [population_rate] at z
  have i := (moor_window (by omega) q).trans (add_le_add (f m t (by omega)) z)
  rw [add_div,mul_div_assoc,mul_div_assoc]
  linarith only [i,helm_ratio (by omega : 1 ≤ m) n]

end CollatzConjecture.Ceiling.ReciprocalSurvivalRate

namespace CollatzConjecture.Ceiling.ReciprocalSurvivalRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit OrdinarySurvivalArea PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors
open Frontier (DensityList targetExcess)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (jetty_miss certified_by_density)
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

/-- The positive law on stops can be observed up to 32 further dates,
with an error smaller than any inverse power of the logarithmic size. -/
theorem cliff_lower (h : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 0 < B ∧ ∀ m n : ℕ, D ≤ m →
      deltaDelay delta_gate (n+32) ≤ 2*bankRaw ((2^m)^100) n+B/(m:ℝ)^a := by
  obtain ⟨D,A,_,p,g⟩ := bank_flux h
  obtain ⟨B,r,f⟩ := gulf_exp a 128000 (by decide)
  obtain ⟨C,c,w⟩ := bluff_delay
  refine ⟨D+128000,A+C*B,by positivity,?_⟩
  intro m n v
  have t : 0 < m := by omega
  have z : 64 ≤ m := by omega
  let L := (2:ℕ)^(100*m-1)
  have l : 16 ≤ L := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 4 ≤ 100*m-1)
  have e : 2*L = (2^m)^100 := by
    unfold L
    rw [← pow_succ',← pow_mul,show 100*m-1+1=m*100 by omega]
  have s : facetStable (gulfFloor m+1) (EstuaryLate (gulfFloor m) (n+32)) :=
    fun _ e => estuary_above e _
  obtain ⟨d,u⟩ := facet_mean s
  obtain ⟨i,j⟩ := helm_size z (by omega : 4*m ≤ 100*m-1)
  have k := (g m _ _ _ (by omega) i j _ u).1.trans
    ((bank_mass (by omega : 0 < L) (gulf_floor z).1 n).trans
      (bank_compare l e.le (e.ge.trans (by omega)) _))
  have l₀ : 2^(2000*(m/64000)) ≤ gulfFloor m + 1 := by
    rw [← (gulf_floor z).2.1]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b := w _ _ _ (by omega) l₀ _ u
  have y := (gulf_one t (23*(m/64000))).trans (f _ _ t (by omega))
  have q := mul_le_mul_of_nonneg_left y c.le
  have x : 0 ≤ bankRaw ((2^m)^100) n := by
    have := (bank_octave_nn L n).trans (bank_compare l e.le (e.ge.trans (by omega)) _)
    linarith only [this]
  have z₁ : 0 ≤ A/(m:ℝ)^a := by positivity
  rw [← mul_div_assoc,mul_one] at q
  rw [add_div,mul_div_assoc]
  linarith only [x,b,k,z₁,q]

end CollatzConjecture.Ceiling.ReciprocalSurvivalRate

namespace CollatzConjecture.Ceiling.ReciprocalSurvivalRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit OrdinarySurvivalArea PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors
open Frontier (DensityList targetExcess)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (jetty_miss certified_by_density)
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

/-- Compare two unweighted samples in either size order, preserving
the entire original delay. -/
theorem cliff_bridge (u : 0 < a) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ m l t n : ℕ, R ≤ m → R ≤ l →
      510*l + (t+32) ≤ n →
      bankRaw ((2^l)^100) n ≤ 320*bankRaw ((2^m)^100) t +
        C/(m:ℝ)^a + C/(l:ℝ)^a := by
  obtain ⟨R,A,v,f⟩ := cliff_lower u
  obtain ⟨D,B,s,g⟩ := moor_upper u
  refine ⟨R+D,max (160*A) B,by positivity,?_⟩
  intro m l t n p q z
  have b := f m t (by omega)
  have e := g l _ n (by omega) z
  have h := div_le_div_of_nonneg_right (le_max_left (160*A) B) (show 0 ≤ (m:ℝ)^a by positivity)
  have k := div_le_div_of_nonneg_right (le_max_right (160*A) B) (show 0 ≤ (l:ℝ)^a by positivity)
  rw [mul_div_assoc] at h
  linarith only [b,e,h,k]

/-- Each sufficiently large finite sample supplies an upper on the limiting
missing mass, including when a trajectory never enters a low region. -/
theorem cliff_limit (u : 0 < a) (p : DensityList f) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ m t : ℕ, R ≤ m →
      scale*(1-f 1) ≤ 2*bankRaw ((2^m)^100) t + C/(m:ℝ)^a := by
  obtain ⟨R,C,h,u⟩ := cliff_lower u
  exact ⟨R,C,h,fun m t l => (delta_missing delta_gate p _).trans (u m t l)⟩

end CollatzConjecture.Ceiling.ReciprocalSurvivalRate

namespace CollatzConjecture.Ceiling.ReciprocalSurvivalRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit OrdinarySurvivalArea PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors
open Frontier (DensityList targetExcess)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (jetty_miss certified_by_density)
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

/-- The sample length and the slack of the future observation
are independent. -/
theorem cliff_future (u : 0 < a) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ m t n k : ℕ, R ≤ m → R ≤ k → t+32+k ≤ n →
      scale-lakeLevel n ≤ 2*bankRaw ((2^m)^100) t + C/(m:ℝ)^a + C/(k:ℝ)^4 := by
  obtain ⟨R,A,v,f⟩ := cliff_lower u
  obtain ⟨D,B,_,h,w⟩ := wharf_slack
  refine ⟨R+D,max A B,by positivity,?_⟩
  intro m t n k p e q
  exact (w n (t+32) k (by omega) (by omega)).trans (add_le_add
    ((f m t (by omega)).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))))
    (div_le_div_of_nonneg_right (le_max_right ..) (by positivity)))

/-- One sufficiently large ordinary sample can certify any fixed list
with an allowance smaller than an arbitrary inverse power. -/
theorem cliff_sign (u : 0 < a) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ m t K : ℕ, R ≤ m → 16 ≤ K →
      2 * branches K * (2*bankRaw ((2^m)^100) t + C/(m:ℝ)^a)^2 ≤ scale^2 →
      ∀ f, DensityList f → targetExcess K f ≤ 0 := by
  obtain ⟨R,C,h,u⟩ := cliff_lower u
  refine ⟨R,C,h,?_⟩
  intro m t K y k e f p
  have b := pow_le_pow_left₀ (mul_nonneg scale_pos.le (jetty_miss p))
    ((delta_missing delta_gate p _).trans (u m t y)) 2
  have v := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(branches K:ℝ))).trans e
  apply certified_by_density p k
  apply le_of_mul_le_mul_left _ (pow_pos scale_pos 2)
  calc
    _ = 2 * (branches K:ℝ) * (scale * (1-f 1))^2 := by ring
    _ ≤ _ := by rwa [mul_one]

end CollatzConjecture.Ceiling.ReciprocalSurvivalRate

namespace CollatzConjecture.Ceiling.ReciprocalSurvivalRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit OrdinarySurvivalArea PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors
open Frontier (DensityList targetExcess)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (jetty_miss certified_by_density)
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

lemma cliff_stride (p : 0 < d)
    (u : WharfRate (fun m => deltaDelay delta_gate (d*m))) :
    WharfRate (deltaDelay delta_gate) := by
  obtain ⟨L,B,v,b⟩ := u
  refine ⟨d*(L+1),2*d*B,by positivity,?_⟩
  intro n g
  let m := n/d
  have t : L+1 ≤ m := (Nat.le_div_iff_mul_le p).mpr (by rwa [mul_comm])
  have e : d*m ≤ n := Nat.mul_div_le ..
  have r : n < (m+1)*d := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self m)
  have f : (n:ℝ) ≤ 2*d*m := by
    exact_mod_cast (show n ≤ 2*d*m by
      have := Nat.mul_le_mul_right d (by omega : m+1 ≤ 2*m)
      rw [mul_right_comm] at this
      omega)
  have y := mul_le_mul_of_nonneg_right f (delta_tail_nn delta_gate n)
  have a := (mul_le_mul_of_nonneg_left (delta_decreasing delta_gate e)
    (Nat.cast_nonneg (α:=ℝ) m)).trans (b m (by omega))
  rw [mul_assoc (2*(d:ℝ))] at y
  exact y.trans (mul_le_mul_of_nonneg_left a (by positivity))

noncomputable def cliffRay (b m : ℕ) := bankRaw ((2^m)^100) (64*(b*m))

theorem cliff_reverse (b : ℕ) (u : WharfRate (cliffRay b)) :
    WharfRate (deltaDelay delta_gate) := by
  obtain ⟨L,B,v,g⟩ := u
  obtain ⟨R,C,h,f⟩ := cliff_lower (by decide : 0 < 5)
  apply cliff_stride (d:=64*b+1) (by omega)
  refine ⟨L+R+32,2*B+C,by positivity,?_⟩
  intro m p
  have d : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have q : 64*(b*m)+32 ≤ (64*b+1)*m := by rw [add_mul,mul_assoc,one_mul];omega
  have a := (delta_decreasing delta_gate q).trans (f m _ (by omega))
  have z : C/(m:ℝ)^5 ≤ C/m :=
    div_le_div_of_nonneg_left h.le d (le_self_pow₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by decide))
  have y := mul_le_mul_of_nonneg_left (a.trans (add_le_add le_rfl z)) d.le
  have e := g m (by omega)
  unfold cliffRay at e
  rw [mul_add,mul_div_cancel₀ _ d.ne'] at y
  linarith only [e,y]

end CollatzConjecture.Ceiling.ReciprocalSurvivalRate

namespace CollatzConjecture.Ceiling.ReciprocalSurvivalRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit OrdinarySurvivalArea PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors
open Frontier (DensityList targetExcess)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (jetty_miss certified_by_density)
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

lemma cliff_rate (p : 8 ≤ b) (u : WharfRate (deltaDelay delta_gate)) :
    WharfRate (cliffRay b) := by
  obtain ⟨L,B,v,g⟩ := u
  obtain ⟨R,C,h,f⟩ := helm_upper (by decide : 0 < 1)
  refine ⟨L+R+1,160*B+C,by positivity,?_⟩
  intro m t
  have x : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have a : 512*m ≤ 64*(b*m) := by have := Nat.mul_le_mul_right m p;omega
  have y := mul_le_mul_of_nonneg_left (f m _ (by omega) a) x.le
  rw [pow_one,mul_add,mul_div_cancel₀ _ x.ne'] at y
  unfold cliffRay
  linarith only [g m (by omega),y]

/-- At every integer slope b at least 8, the one-sided pointwise
reciprocal deficit and the ordinary survival bound are equivalent. -/
theorem cliff_iff (p : 8 ≤ b) :
    WharfRate (cliffRay b) ↔ WharfRate (fun n => scale-lakeLevel n) :=
  ⟨fun h => wharf_delay_iff.mpr (cliff_reverse b h),
   fun h => cliff_rate p (wharf_delay_iff.mp h)⟩

theorem cliff_window_iff (p : 8 ≤ b) :
    WharfRate (cliffRay b) ↔ WharfWindow := (cliff_iff p).trans wharf_equivalence

end CollatzConjecture.Ceiling.ReciprocalSurvivalRate
