import Collatz.Community.Ledger.UnweightedSurvivalTransfer
import Collatz.Community.Ledger.StoppingDateMargin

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
# Average weighted odd share on an unbounded sequence of octaves

For Ryan Sandford n-fcbedf314f. Uses the killed fractional moment
proposed there, the exact shortcut floor, and the community visit
densities. Uses the density and trit modules by jtsonis based on
work by Lech Mazur, and the matrix criterion LocalVisitTests.

* rudder_next. Kill at the first state at most 15, with the
  starting date tested. Use the eighth root of the current
  value. On odd departures the exact factor before taking the
  root is at most 26/17. An empty date has share zero.
* rudder_sample and rudder_octave. If the time average of the
  weighted odd shares for dates 0 <= t < 64h is <= 29/50, the
  fraction surviving THROUGH 64h is at most rudderRate^h.
  Alternatively use the dated signed sum rudderTime <= 0.
  rudder_decay proves this rate is <= 2^(-0.17 h) by raising
  both sides to an integer power.
* rudder_full, rudder_sign, rudder_collatz. Either test on
  (2^(h-1),2^h] for arbitrarily large h would suffice for
  full density, all target inequalities and both open steps.

The share and signed tests are hypotheses. No such input is proved.
-/

namespace CollatzConjecture.Ceiling.MeanOddSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux UnweightedSurvivalTransfer PrefixScoreComparison FirstExitPredecessors ComponentContrast
open CertifiedTargetMargin (Miss miss_sample total_norm excess_mono_list)
open Frontier (DensityList targetExcess density_list target_test)
open StoppingDateMargin (certified_by_density)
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

/-- The eighth-root moment, so both odd and even growth can be
enclosed using only rational eighth powers. -/
noncomputable def rudderRoot (x : ℕ) := (x:ℝ)^((8:ℝ)⁻¹)

lemma rudder_nn (x : ℕ) : 0 ≤ rudderRoot x := by unfold rudderRoot;positivity

lemma rudder_pow (x : ℕ) : rudderRoot x ^ 8 = x := by
  simpa only [rudderRoot,Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x:=(x:ℝ)) (by positivity) (n:=8) (by decide)

lemma rudder_mono (h : x ≤ y) : rudderRoot x ≤ rudderRoot y :=
  Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by norm_num)

lemma rudder_ge (h : 15 < x) : 1 ≤ rudderRoot x := by
  simpa [rudderRoot] using rudder_mono (show 1 ≤ x by omega)

noncomputable def rudderLetter (x : ℕ) : ℝ := if Even x then 0 else 1

lemma rudder_step (h : 15 < x) :
    rudderRoot (T x) ≤
      (917005/1000000+137545/1000000 * rudderLetter x)*rudderRoot x := by
  by_cases e : Even x
  · have d : 2 * T x ≤ x := by rw [T,ite_eq_left e];omega
    have d' : (2:ℝ)*T x ≤ x := by exact_mod_cast d
    rw [rudderLetter,ite_eq_left e,mul_zero,add_zero]
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (mul_nonneg (by norm_num) (rudder_nn x))
    rw [mul_pow,rudder_pow,rudder_pow]
    linarith only [d',Nat.cast_nonneg (α:=ℝ) x]
  have z : 17 ≤ x := by rw [Nat.even_iff] at e;omega
  have d : 17 * T x ≤ 26*x := by rw [T,ite_eq_right e];omega
  have d' : (17:ℝ)*T x ≤ 26*x := by exact_mod_cast d
  rw [rudderLetter,ite_eq_right e,mul_one]
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (mul_nonneg (by norm_num) (rudder_nn x))
  rw [mul_pow,rudder_pow,rudder_pow]
  linarith only [d',Nat.cast_nonneg (α:=ℝ) x]

end CollatzConjecture.Ceiling.MeanOddSurvival

namespace CollatzConjecture.Ceiling.MeanOddSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux UnweightedSurvivalTransfer PrefixScoreComparison FirstExitPredecessors ComponentContrast
open CertifiedTargetMargin (Miss miss_sample total_norm excess_mono_list)
open Frontier (DensityList targetExcess density_list target_test)
open StoppingDateMargin (certified_by_density)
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

noncomputable def rudderMass (S : Finset ℕ) (n : ℕ) :=
  ∑ x ∈ S.filter (BankSafe n), rudderRoot (T^[n] x)

noncomputable def rudderOdd (S : Finset ℕ) (n : ℕ) :=
  ∑ x ∈ S.filter (BankSafe n), rudderLetter (T^[n] x)*rudderRoot (T^[n] x)

noncomputable def rudderShare (S : Finset ℕ) (n : ℕ) :=
  rudderOdd S n / rudderMass S n

lemma rudder_mass (S : Finset ℕ) (n : ℕ) : 0 ≤ rudderMass S n :=
  sum_nonneg fun _ _ => rudder_nn _

lemma rudder_odd (S : Finset ℕ) (n : ℕ) :
    0 ≤ rudderOdd S n ∧ rudderOdd S n ≤ rudderMass S n := by
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (by unfold rudderLetter;split <;> norm_num) (rudder_nn _)
  exact sum_le_sum fun x _ => mul_le_of_le_one_left (rudder_nn _) (by
    unfold rudderLetter;split <;> norm_num)

lemma rudder_count (S : Finset ℕ) (n : ℕ) :
    ((S.filter (BankSafe n)).card:ℝ) ≤ rudderMass S n := by
  simpa only [rudderMass,sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s:=S.filter (BankSafe n))
      (f:=fun _ => (1:ℝ)) (g:=fun x => rudderRoot (T^[n] x))
      (fun x p => rudder_ge ((mem_filter.mp p).2 _ le_rfl))

lemma rudder_start (h : ∀ x ∈ S, x ≤ H) :
    rudderMass S 0 ≤ S.card*rudderRoot H := by
  have g : rudderMass S 0 ≤ ∑ _x ∈ S.filter (BankSafe 0), rudderRoot H :=
    sum_le_sum fun x u => rudder_mono (h x (mem_filter.mp u).1)
  rw [sum_const,nsmul_eq_mul] at g
  exact g.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (rudder_nn _))

theorem rudder_next (S : Finset ℕ) (n : ℕ) :
    rudderMass S (n+1) ≤ 917005/1000000 * rudderMass S n + 137545/1000000 * rudderOdd S n := by
  have r : S.filter (BankSafe (n+1)) ⊆ S.filter (BankSafe n) := by
    intro x h
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨u,fun i w => v i (by omega)⟩
  rw [rudderMass,rudderMass,rudderOdd,mul_sum,mul_sum,← sum_add_distrib]
  refine (sum_le_sum_of_subset_of_nonneg r (fun x _ _ => rudder_nn _)).trans ?_
  apply sum_le_sum
  intro x p
  rw [Function.iterate_succ_apply']
  have v := rudder_step ((mem_filter.mp p).2 n le_rfl)
  rwa [add_mul,mul_assoc] at v

end CollatzConjecture.Ceiling.MeanOddSurvival

namespace CollatzConjecture.Ceiling.MeanOddSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux UnweightedSurvivalTransfer PrefixScoreComparison FirstExitPredecessors ComponentContrast
open CertifiedTargetMargin (Miss miss_sample total_norm excess_mono_list)
open Frontier (DensityList targetExcess density_list target_test)
open StoppingDateMargin (certified_by_density)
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

lemma rudder_product (S : Finset ℕ) (n : ℕ) :
    rudderShare S n * rudderMass S n = rudderOdd S n := by
  by_cases a : rudderMass S n = 0
  · have u := rudder_odd S n
    rw [a,mul_zero]
    exact le_antisymm u.1 (u.2.trans_eq a)
  exact div_mul_cancel₀ _ a

lemma rudder_exp (S : Finset ℕ) (n : ℕ) :
    rudderMass S (n+1) ≤ 623/625 *
      Real.exp (137545/996800 * (rudderShare S n - 29/50))*rudderMass S n := by
  have p := Real.add_one_le_exp (137545/996800 * (rudderShare S n - 29/50))
  have g : 917005/1000000+137545/1000000 * rudderShare S n ≤
      623/625 * Real.exp (137545/996800 * (rudderShare S n - 29/50)) := by
    linarith only [p]
  refine (rudder_next S n).trans ?_
  have e := mul_le_mul_of_nonneg_right g (rudder_mass S n)
  rwa [add_mul,mul_assoc,rudder_product] at e

theorem rudder_exp_total (S : Finset ℕ) (n : ℕ) :
    rudderMass S n ≤ (623/625)^n * Real.exp (137545/996800 *
        ((∑ i ∈ range n, rudderShare S i) - n*(29/50))) * rudderMass S 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (rudder_exp S n).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    rw [sum_range_succ,Nat.cast_succ,pow_succ]
    rw [show (137545:ℝ)/996800 * ((∑ i ∈ range n, rudderShare S i) +
        rudderShare S n - (n+1)*(29/50)) =
        137545/996800 * (rudderShare S n - 29/50) +
        137545/996800 * ((∑ i ∈ range n, rudderShare S i) - n*(29/50)) by ring,Real.exp_add]
    ring

end CollatzConjecture.Ceiling.MeanOddSurvival

namespace CollatzConjecture.Ceiling.MeanOddSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux UnweightedSurvivalTransfer PrefixScoreComparison FirstExitPredecessors ComponentContrast
open CertifiedTargetMargin (Miss miss_sample total_norm excess_mono_list)
open Frontier (DensityList targetExcess density_list target_test)
open StoppingDateMargin (certified_by_density)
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

/-- A single signed sum. Dates with no surviving starts have zero
mass, and contribute zero either here or in the share test. -/
noncomputable def rudderTime (S : Finset ℕ) (n : ℕ) :=
  ∑ i ∈ range n, (625/623:ℝ)^i * (50*rudderOdd S i-29*rudderMass S i)

theorem rudder_telescoping (S : Finset ℕ) (n : ℕ) :
    (625/623)^n * rudderMass S n ≤
      rudderMass S 0 + 137545/(996800*50) * rudderTime S n := by
  induction n with
  | zero => simp [rudderTime]
  | succ n ih =>
    have p : 625/623 * rudderMass S (n+1) ≤ rudderMass S n +
        137545/(996800*50) * (50*rudderOdd S n - 29*rudderMass S n) := by
      linarith only [rudder_next S n,rudder_mass S n]
    have v := mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ (625/623)^n by positivity)
    rw [rudderTime,sum_range_succ,← rudderTime,pow_succ,mul_assoc]
    refine v.trans ?_
    rw [mul_add,mul_add,← add_assoc]
    exact add_le_add ih (le_of_eq (mul_left_comm _ _ _))

theorem rudder_by_share (p : (∑ i ∈ range n, rudderShare S i) ≤ n*(29/50)) :
    rudderMass S n ≤ (623/625)^n * rudderMass S 0 := by
  have g : Real.exp (137545/996800 *
        ((∑ i ∈ range n, rudderShare S i) - n*(29/50))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr p))
  exact (rudder_exp_total S n).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) g) (rudder_mass S 0))

theorem rudder_by_sign (p : rudderTime S n ≤ 0) :
    rudderMass S n ≤ (623/625)^n * rudderMass S 0 := by
  have g := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 137545/(996800*50) by norm_num) p
  have v := (rudder_telescoping S n).trans (add_le_of_nonpos_right g)
  rw [show (625:ℝ)/623 = (623/625)⁻¹ by norm_num,inv_pow,inv_mul_le_iff₀ (by positivity)] at v
  exact v

end CollatzConjecture.Ceiling.MeanOddSurvival

namespace CollatzConjecture.Ceiling.MeanOddSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux UnweightedSurvivalTransfer PrefixScoreComparison FirstExitPredecessors ComponentContrast
open CertifiedTargetMargin (Miss miss_sample total_norm excess_mono_list)
open Frontier (DensityList targetExcess density_list target_test)
open StoppingDateMargin (certified_by_density)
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

noncomputable def rudderRate := (623/625:ℝ)^64 * rudderRoot 2

lemma rudder_pos : 0 < rudderRate := by
  unfold rudderRate rudderRoot;positivity

/-- After H=2^h is substituted, the rate per bit beats 2^(-17/100). -/
theorem rudder_power : rudderRate^200 * 2^34 ≤ 1 := by
  have a : ((623:ℝ)/625)^64 ≤ 815/1000 := by norm_num
  have b : ((815:ℝ)/1000)^200*2^59 ≤ 1 := by norm_num
  have g : rudderRoot 2 ^ 200 = (2:ℝ)^25 := by
    rw [show 200=8*25 by decide,pow_mul,rudder_pow,Nat.cast_ofNat]
  rw [rudderRate,mul_pow,g,mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 200)
    (by positivity)).trans b

theorem rudder_lt : rudderRate < 1 := by
  by_contra! h
  have g := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=200) h) (by norm_num : (0:ℝ) ≤ 2^34)
  exact (show ¬ (1:ℝ)*2^34 ≤ 1 by norm_num) (g.trans rudder_power)

lemma rudder_rate (m : ℕ) :
    (623/625:ℝ)^(64*m)*rudderRoot (2^m) = rudderRate^m := by
  have d : rudderRoot (2^m) = rudderRoot 2 ^ m := by
    have e : rudderRoot (2^m)^8 = (rudderRoot 2^m)^8 := by
      rw [rudder_pow,← pow_mul,mul_comm m,pow_mul,rudder_pow,Nat.cast_pow]
    exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0)
      (pow_nonneg (rudder_nn _) _) e.le) (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (rudder_nn _) e.ge)
  rw [d,pow_mul,rudderRate,mul_pow]

end CollatzConjecture.Ceiling.MeanOddSurvival

namespace CollatzConjecture.Ceiling.MeanOddSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux UnweightedSurvivalTransfer PrefixScoreComparison FirstExitPredecessors ComponentContrast
open CertifiedTargetMargin (Miss miss_sample total_norm excess_mono_list)
open Frontier (DensityList targetExcess density_list target_test)
open StoppingDateMargin (certified_by_density)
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

/-- The arithmetic mean test and the total signed test are alternative
hypotheses. Both allow bad individual dates. -/
def RudderTest (S : Finset ℕ) (h : ℕ) :=
  ((∑ t ∈ range (64*h), rudderShare S t) ≤ ((64*h:ℕ):ℝ)*(29/50)) ∨
    rudderTime S (64*h) ≤ 0

theorem rudder_sample (s : ∀ x ∈ S, x ≤ 2^k) (p : RudderTest S k) :
    ((S.filter (BankSafe (64*k))).card:ℝ) ≤ S.card*rudderRate^k := by
  have t := p.elim rudder_by_share rudder_by_sign
  have v := (rudder_count _ _).trans (t.trans
      (mul_le_mul_of_nonneg_left (rudder_start s) (by positivity)))
  rw [← rudder_rate]
  exact v.trans_eq (mul_left_comm _ _ _)

def rudderOctave (k : ℕ) := Ioc (2^k) (2^(k+1))

lemma rudder_size (k : ℕ) : (rudderOctave k).card = 2^k := by
  rw [rudderOctave,Nat.card_Ioc,pow_succ]
  omega

theorem rudder_octave (p : RudderTest (rudderOctave k) (k+1)) :
    (((rudderOctave k).filter (BankSafe (64*(k+1)))).card:ℝ)/2^k ≤ rudderRate^(k+1) := by
  have v := rudder_sample (S:=rudderOctave k) (fun _ q => (mem_Ioc.mp q).2) p
  rw [rudder_size,Nat.cast_pow,Nat.cast_ofNat] at v
  rwa [div_le_iff₀ (by positivity),mul_comm (rudderRate^(k+1))]

theorem rudder_decay (k : ℕ) : (rudderRate^k)^200*2^(34*k) ≤ 1 := by
  have g := pow_le_one₀ (n:=k) (mul_nonneg (pow_nonneg rudder_pos.le 200) (by norm_num)) rudder_power
  rw [mul_pow,← pow_mul,mul_comm 200,← pow_mul (2:ℝ)] at g
  rw [← pow_mul]
  exact g

end CollatzConjecture.Ceiling.MeanOddSurvival

namespace CollatzConjecture.Ceiling.MeanOddSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux UnweightedSurvivalTransfer PrefixScoreComparison FirstExitPredecessors ComponentContrast
open CertifiedTargetMargin (Miss miss_sample total_norm excess_mono_list)
open Frontier (DensityList targetExcess density_list target_test)
open StoppingDateMargin (certified_by_density)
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

noncomputable def rudderMiss (k : ℕ) :=
  (((rudderOctave k).filter Miss).card:ℝ)/2^k

lemma rudder_gap (k : ℕ) :
    rudderMiss k = 2*positiveStartsFraction Miss (2^(k+1)) - positiveStartsFraction Miss (2^k) := by
  have g : population Miss (2^(k+1)) =
      population Miss (2^k) ∪ (rudderOctave k).filter Miss := by
    ext x
    have d : 2^k ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [population,rudderOctave,mem_union,mem_filter,mem_Icc,mem_Ioc]
    by_cases v : Miss x <;> simp only [v,and_true,and_false,or_self]
    omega
  have e : Disjoint (population Miss (2^k)) ((rudderOctave k).filter Miss) := by
    rw [disjoint_left]
    exact fun _ a b => ((mem_Ioc.mp (mem_filter.mp b).1).1).not_ge (mem_Icc.mp (mem_filter.mp a).1).2
  rw [rudderMiss,← population_rate,← population_rate,g,card_union_of_disjoint e]
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma rudder_limit (p : DensityList f) :
    Tendsto rudderMiss atTop (𝓝 (1 - f 1)) := by
  have h : Tendsto (positiveStartsFraction Miss) atTop (𝓝 (1 - f 1)) := by
    apply ((p 1).const_sub 1).congr'
    filter_upwards [eventually_gt_atTop 0] with N n
    exact (miss_sample n).symm.trans (total_norm N Miss)
  have q := h.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have g := ((q.comp (tendsto_add_atTop_nat 1)).const_mul 2).sub q
  rw [show 2*(1-f 1)-(1-f 1) = 1-f 1 by ring] at g
  exact g.congr fun k => (rudder_gap k).symm

lemma rudder_permanent (k n : ℕ) :
    rudderMiss k ≤ (((rudderOctave k).filter (BankSafe n)).card:ℝ)/2^k := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x p
  obtain ⟨e,z⟩ := mem_filter.mp p
  have v := Nat.zero_lt_of_lt (mem_Ioc.mp e).1
  refine mem_filter.mpr ⟨e,?_⟩
  intro i _
  by_contra! h
  exact z ((shortcut_one x i).mpr (settled_one (pilot_bottom (shortcutIterate_pos v i) (by omega))))

end CollatzConjecture.Ceiling.MeanOddSurvival

namespace CollatzConjecture.Ceiling.MeanOddSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux UnweightedSurvivalTransfer PrefixScoreComparison FirstExitPredecessors ComponentContrast
open CertifiedTargetMargin (Miss miss_sample total_norm excess_mono_list)
open Frontier (DensityList targetExcess density_list target_test)
open StoppingDateMargin (certified_by_density)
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

lemma rudder_zero {r : ℝ} (a : 0 ≤ r) (b : r < 1) :
    Tendsto (fun k : ℕ => r^(k+1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one a b).comp (tendsto_add_atTop_nat 1)

set_option maxRecDepth 4096 in
/-- Permanent misses have a limit on the octave. It is enough to
make the weighted test pass on arbitrarily large octaves. -/
theorem rudder_full (p : DensityList f)
    (u : ∀ L : ℕ, ∃ k ≥ L, RudderTest (rudderOctave k) (k+1)) :
    1-f 1 = 0 := by
  have g : 0 ≤ 1 - f 1 := ge_of_tendsto (rudder_limit p)
    (Eventually.of_forall fun k => by unfold rudderMiss;positivity)
  by_contra v
  have a : 0 < (1-f 1)/2 := half_pos (lt_of_le_of_ne g (Ne.symm v))
  have b := (rudder_limit p).eventually (lt_mem_nhds (show (1-f 1)/2 < 1-f 1 by linarith only [a]))
  have c := (rudder_zero (r:=rudderRate) (le_of_lt rudder_pos) rudder_lt).eventually (gt_mem_nhds a)
  obtain ⟨L,h⟩ := eventually_atTop.1 (b.and c)
  obtain ⟨k,q,w⟩ := u L
  exact ((h k q).1.trans_le ((rudder_permanent _ _).trans (rudder_octave w))).not_ge (h k q).2.le

theorem rudder_sign (p : DensityList f)
    (u : ∀ L : ℕ, ∃ k ≥ L, RudderTest (rudderOctave k) (k+1)) (K : ℕ) :
    targetExcess K f ≤ 0 := by
  refine (excess_mono_list f (le_max_left K 16)).trans
    (certified_by_density p (le_max_right K 16) ?_)
  rw [rudder_full p u]
  norm_num

theorem rudder_collatz
    (u : ∀ L : ℕ, ∃ k ≥ L, RudderTest (rudderOctave k) (k+1)) :
    ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  exact (target_test p).mp fun K => sub_nonpos.mp (rudder_sign p u K)

end CollatzConjecture.Ceiling.MeanOddSurvival
