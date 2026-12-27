import Collatz.Community.Ledger.HarmonicResidues
import Collatz.Community.Ledger.UniformPassagePower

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
# A linear budget of starting trits at each exact odd generation

Let B_n(S) be the reciprocal sum of all odd x first reaching the
finite odd set S at odd step n. B_n(r) restricts x to r modulo 3^p.
Let rho be the natural density of visiting S, lambda = log(4/3)/2.

* harmonic_diagonal_limit. There is an absolute E > 0 such that
    sum_{r<3^p} |B_n(r) - lambda*rho/3^p| tends to zero
  as n-Ep tends to infinity at fixed S. No cutoff on x.
* harmonic_sieve. The selected set of residue classes can vary
  arbitrarily. The error is absolute. No relative error on one
  thin class is claimed.
* birch_late. For every tolerance there is a B(S,tolerance) such
  that n > 150L+B forces the contribution of x < 2^L to B_n(S)
  below that tolerance. No assumption on slow finite tails.
* birch_uniform. An upper bound for the mass in every generation
  restricted to a predicate invariant under doubling globally
  and under shortcut steps above a given height.

Push all earlier dates at once using HarmonicLevels. The signed
change is a difference of two progression tests on trits. The
endpoint and odd count of a shortcut prefix determine the
earlier-date test above a cutoff. Use ProgressionErasure via
HarmonicResidues. On the first crossing of each octave keep only
odd slow sites. UniformPassagePower bounds their initial price.
Restart at the odd part of each new record, summing these prices.
This gives birch_late, so a moving physical cutoff can be removed.

The required density at 1 remains unknown. Compare the project
discussion n-a942161e81, n-1ec045a3e0 and n-a8a4989b01.
-/

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

/-!
## A label on a whole first-arrival generation

At one odd step the trit density is 0,1,2. The signed change before
the boundary terms is the difference of two progression readings.
-/

lemma birch_first (x : ℕ) :
    h 1 x = 1 + (elmMask 3 2 x - elmMask 3 0 x) := by
  have p := trit_step 0 1
  have q := trit_step 0 2
  have v := h_reduce 1 4
  have z := h_three 0 0 (dvd_zero _)
  rw [trit_zeroth] at q
  norm_num at p q v z
  have a : h 1 1 = 1 := by linarith
  have b : h 1 2 = 2 := by linarith
  rw [← h_reduce 1 x,pow_one,elmMask,elmMask]
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with g|g|g <;> norm_num [g,z,a,b]

def BirchMark (S : Finset ℕ) (P : ℕ → Prop) (n x : ℕ) := AshHit S n x ∧ P x

lemma birch_even (S : Finset ℕ) (e : AshEven P) (n : ℕ) :
    AshEven (BirchMark S P n) :=
  fun x => and_congr (ash_even S n x) (e x)

lemma birch_light (S : Finset ℕ) (P : ℕ → Prop) (n : ℕ) : AshLight (BirchMark S P n) :=
  ash_sub (ash_light S n) fun _ _ g => g.1

noncomputable def birchMass (S : Finset ℕ) (P : ℕ → Prop) (n : ℕ) :=
  ∑' x, ashOdd 0 (BirchMark S P n) x

noncomputable def birchPiece (S : Finset ℕ) (P : ℕ → Prop) (n x : ℕ) :=
  ashOdd 1 (BirchMark S P n) x - ashOdd 0 (BirchMark S P n) x

lemma birch_mass_nn (S : Finset ℕ) (P : ℕ → Prop) (n : ℕ) : 0 ≤ birchMass S P n :=
  tsum_nonneg fun _ => (ash_odd_range ..).1

lemma birch_value (S : Finset ℕ) (P : ℕ → Prop) (n x : ℕ) :
    ashOdd 0 (BirchMark S P n) x = flag (P x) * ashWeight S n x := by
  rw [ash_equal,ashOdd,ashOdd,BirchMark]
  by_cases u : P x
  · rw [flag_yes u,one_mul,and_iff_left u]
  rw [flag_no u,flag_no (fun p => u p.2),zero_mul,zero_mul]

lemma birch_piece_eq (S : Finset ℕ) (P : ℕ → Prop) (n x : ℕ) :
    birchPiece S P n x = (elmMask 3 2 x - elmMask 3 0 x) *
      (flag (P x) * ashWeight S n x) := by
  rw [birchPiece,← birch_value,ashOdd,ashOdd,rowOdd,rowOdd]
  by_cases o : Odd x
  · rw [ite_eq_left o,ite_eq_left o,hRow,hRow,trit_zeroth,birch_first]
    ring
  rw [ite_eq_right o,ite_eq_right o]
  ring

lemma birch_piece_sum (S : Finset ℕ) (e : AshEven P) (n : ℕ) :
    Summable (birchPiece S P n) :=
  (ash_odds (birch_even S e n) (birch_light S P n) 1).sub (birch_light S P n)

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

/-- Stop the first-hit clock strictly before n and keep the label P. -/
def BirchCut (S : Finset ℕ) (P : ℕ → Prop) (n x : ℕ) :=
  ∃ i < n, BirchMark S P i x

lemma birch_cut_even (S : Finset ℕ) (e : AshEven P) (n : ℕ) :
    AshEven (BirchCut S P n) := by
  intro x
  simp only [BirchCut,fun i => birch_even S e i x]

lemma birch_cut_light (S : Finset ℕ) (P : ℕ → Prop) (n : ℕ) :
    AshLight (BirchCut S P n) := by
  induction n with
  | zero =>
    have g (x : ℕ) : ashOdd 0 (BirchCut S P 0) x = 0 := by
      rw [ashOdd,flag_no (fun p => by obtain ⟨i,u,_⟩ := p;omega),zero_mul]
    exact summable_zero.congr fun x => (g x).symm
  | succ n ih =>
    refine Summable.of_nonneg_of_le (fun _ => (ash_odd_range ..).1) ?_
      ((show Summable (ashOdd 0 (BirchCut S P n)) from ih).add
        (show Summable (ashOdd 0 (BirchMark S P n)) from birch_light ..))
    intro x
    have q := (ash_odd_range 0 (BirchCut S P n) x).1
    have r := (ash_odd_range 0 (BirchMark S P n) x).1
    by_cases v : BirchCut S P (n+1) x
    · obtain ⟨i,l,u⟩ := v
      rw [ashOdd,flag_yes (show BirchCut S P (n+1) x from ⟨i,l,u⟩)]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with h|h
      · refine le_add_of_le_of_nonneg ?_ r
        rw [ashOdd,flag_yes (show BirchCut S P n x from ⟨i,h,u⟩)]
      subst i
      refine le_add_of_nonneg_of_le q ?_
      rw [ashOdd,flag_yes u]
    rw [ashOdd,flag_no v,zero_mul]
    exact add_nonneg q r

lemma birch_disjoint (s : AshSet S) (a : BirchMark S P n x) : ¬ BirchCut S P n x := by
  rintro ⟨i,r,b⟩
  exact r.ne ((((ash_date s ..).mp b.1).2).symm.trans ((ash_date s ..).mp a.1).2)

lemma birch_union (s : AshSet S) (P : ℕ → Prop) (n x : ℕ) :
    ashOdd 0 (BirchMark S P n) x + ashOdd 0 (BirchCut S P n) x =
      ashOdd 0 (BirchCut S P (n+1)) x := by
  by_cases a : BirchMark S P n x
  · rw [ashOdd,ashOdd,ashOdd,flag_no (birch_disjoint s a),zero_mul,add_zero,flag_yes a,
      flag_yes (show BirchCut S P (n+1) x from ⟨n,by omega,a⟩)]
  have g : BirchCut S P (n+1) x ↔ BirchCut S P n x := by
    constructor
    · rintro ⟨i,h,v⟩
      exact ⟨i,by have : i ≠ n := fun e => a (e ▸ v);omega,v⟩
    rintro ⟨i,h,v⟩
    exact ⟨i,by omega,v⟩
  rw [ashOdd,ashOdd,ashOdd,flag_no a,zero_mul,zero_add,g]

lemma birch_sub (o : Odd x) (q : x ∉ S) (g : P (T x) ↔ P x) :
    BirchCut S P (n+1) x → BirchCut S P n (T x) := by
  rintro ⟨_|i,l,h,b⟩
  · exact (q ((ash_base o).mp h)).elim
  exact ⟨i,by omega,((ash_step o i).mp h).2,g.mpr b⟩

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

noncomputable def birchLow (P : ℕ → Prop) (L : ℕ) :=
  ∑ x ∈ range L, flag (P x) / x

lemma birch_small (s : AshSet S) (P : ℕ → Prop) (n x : ℕ) :
    (ashOdd 0 (BirchMark S P n) x + ashOdd 0 (BirchCut S P n) x) ≤ flag (P x) / x := by
  rw [birch_union s,ashOdd]
  by_cases u : BirchCut S P (n+1) x
  · obtain ⟨i,l,q,v⟩ := u
    rw [flag_yes (show BirchCut S P (n+1) x from ⟨i,l,q,v⟩),flag_yes v,one_mul,rowOdd]
    split
    · rw [hRow,trit_zeroth]
    positivity
  rw [flag_no u,zero_mul]
  exact div_nonneg (flag_bounds _).1 (Nat.cast_nonneg _)

lemma birch_large (s : AshSet S) (v : x ∉ S) (g : P (T x) ↔ P x) (n : ℕ) :
    (ashOdd 0 (BirchMark S P n) x + ashOdd 0 (BirchCut S P n) x) ≤
      ashPaid 0 (BirchCut S P n ∘ T) x + tableCost 0 x := by
  rw [birch_union s]
  by_cases o : Odd x
  · by_cases z : BirchCut S P (n+1) x
    · have h : (BirchCut S P n ∘ T) x := birch_sub o v g z
      rw [ash_diff,ashOdd,ashOdd,ashFee,flag_yes z,flag_yes h,one_mul,one_mul,sub_add_cancel]
    rw [ashOdd,flag_no z,zero_mul]
    exact add_nonneg (ash_paid_nn ..) (table_nonneg ..)
  rw [ashOdd,rowOdd,ite_eq_right o,mul_zero]
  exact add_nonneg (ash_paid_nn ..) (table_nonneg ..)

lemma birch_tiny (h : 0 < L) (u : L ≤ N) :
    (∑ x ∈ Ico L N, tableCost 0 x) ≤ 1/(L:ℝ) := by
  have g (x : ℕ) (e : x ∈ Ico L N) :
      tableCost 0 x ≤ 1/(x:ℝ) - 1/((x+1:ℕ):ℝ) := by
    have := h.trans_le (mem_Ico.mp e).1
    have d : 1/(x:ℝ) - 1/((x+1:ℕ):ℝ) = 1 / ((x:ℝ)*(x+1)) := by
      push_cast
      field_simp
      ring
    rw [d,tableCost,trit_zeroth]
    split
    · exact div_le_div₀ (by norm_num) le_rfl (by positivity) (by nlinarith)
    positivity
  refine (sum_le_sum g).trans ?_
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub (fun x : ℕ => 1/(x:ℝ)) u,neg_sub]
  exact sub_le_self _ (by positivity)

lemma birch_below (s : AshSet S) (l : 0 < L) (u : L ≤ N)
    (v : S ⊆ range L) (g : AboveRule L P) (n : ℕ) :
    (∑ x ∈ range N, (ashOdd 0 (BirchMark S P n) x + ashOdd 0 (BirchCut S P n) x)) ≤
      (∑ x ∈ range N, ashPaid 0 (BirchCut S P n ∘ T) x) + (birchLow P L + 1/L) := by
  rw [← sum_range_add_sum_Ico _ u,add_comm (birchLow P L)]
  have a : ∑ x ∈ range L, (ashOdd 0 (BirchMark S P n) x + ashOdd 0 (BirchCut S P n) x) ≤
      birchLow P L := sum_le_sum fun x _ => birch_small s P n x
  have b := sum_le_sum (s:=Ico L N) fun x e =>
    birch_large s (fun h => (mem_range.mp (v h)).not_ge (mem_Ico.mp e).1)
      (g x (mem_Ico.mp e).1) n
  simp only [sum_add_distrib] at b a ⊢
  have q : ∑ x ∈ Ico L N, ashPaid 0 (BirchCut S P n ∘ T) x ≤
      ∑ x ∈ range N, ashPaid 0 (BirchCut S P n ∘ T) x :=
    sum_le_sum_of_subset_of_nonneg (fun _ m => mem_range.mpr (mem_Ico.mp m).2)
      (fun _ _ _ => ash_paid_nn ..)
  linarith only [a,b,q,birch_tiny l u]

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

/-!
## A bounded readout at the end of the shortcut prefix

Fix the modulus 3. The readout may mark any subset of the
endpoint/count pairs, without a regularity requirement.
-/

def BirchEstimate (a D : ℕ) (C : ℝ) :=
  ∀ (t r N : ℕ), D ≤ t → r < 3 → 16^t ≤ N →
  ∀ g : ℕ → ℕ → ℝ, (∀ i x, |g i x| ≤ 1) →
    |∑ x ∈ range N, elmMask 3 r x * elmRead t g x| ≤ elmRate a C t * N

theorem birch_estimate (a : ℕ) : ∃ D C, 2 ≤ D ∧ 0 < C ∧ BirchEstimate a D C := by
  obtain ⟨B,C,_,hc,h⟩ := track_erase a
  refine ⟨max 2 B,C,le_max_left ..,hc,?_⟩
  intro t r N v b z g hg
  let Q : ℕ := 3 * 2^t
  let U := N/Q
  have w : 2*1 ≤ t := by omega
  have x : Q ≤ 4^t := by
    have d := elm_mid w
    rw [pow_one] at d
    exact (Nat.mul_le_mul_right (2^t) d).trans_eq (by rw [← mul_pow];norm_num)
  have j : Q ≤ N := x.trans ((Nat.pow_le_pow_left (by decide) t).trans z)
  have k : 0 < Q := by unfold Q;positivity
  have l : 0 < U := Nat.div_pos j k
  have u : 3^1*(2^t*U) ≤ N := by rw [pow_one,← mul_assoc];exact Nat.mul_div_le N Q
  have m : N-3^1*(2^t*U) ≤ 4^t := by
    rw [pow_one,← mul_assoc,← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt N k).le.trans x
  have h₁ := h t 1 r 0 U 1 (by omega) (by omega) l le_rfl (by simpa using b.le) g hg
  rw [← elm_track (p:=1) (by simpa using b)] at h₁
  have h₂ := elm_round (f:=elmRead t g) (by positivity : 0 < (3:ℕ)^1) r (fun x => hg _ _) u
  have y : ((N-3^1*(2^t*U):ℕ):ℝ) ≤ 4^t := by exact_mod_cast m
  rw [pow_one] at h₁ h₂ y
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 3^1)) ?_
  apply elm_budget a hc.le z u w h₁
  have e := abs_sub_abs_le_abs_sub
    (∑ x ∈ range N, elmMask 3 r x * elmRead t g x)
    (∑ x ∈ range (3 * (2^t*U)), elmMask 3 r x * elmRead t g x)
  linarith only [e,h₂,y,show (0:ℝ) ≤ 4^t by positivity]

lemma birch_shell (hc : 0 < C) (h : BirchEstimate a D C) (u : D ≤ t)
    (z : r < 3) (d₀ : 16^t ≤ L) (hf : ∀ i x, |g i x| ≤ 1) :
    |∑ x ∈ Ico L (16*L), elmMask 3 r x * elmRead t g x / (x:ℝ)| ≤ 17 * elmRate a C t := by
  let G (i : ℕ) := ∑ x ∈ range i, elmMask 3 r x * elmRead t g x
  have P₁ : 0 < L := lt_of_lt_of_le (by positivity) d₀
  have w (i : ℕ) (e : i ≥ L) := h t r i u z (d₀.trans e) g hf
  have m := elm_abel_bound (f:=G) (elm_nn a hc.le t) P₁ (by omega : L ≤ 16*L) le_rfl w
  have q (i : ℕ) : G (i+1) - G i = elmMask 3 r i * elmRead t g i := by
    unfold G
    rw [sum_range_succ,add_sub_cancel_left]
  simpa only [q] using m

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

lemma birch_high (g : AboveRule R P) (v : 2^t*R ≤ x) :
    P (shortcutStep^[t] x) ↔ P x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have u : 2^t*R ≤ x :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_succ t))) v
    have e : R ≤ T^[t] x :=
      Nat.le_of_mul_le_mul_left (u.trans (lower_clock x t)) (by positivity)
    rw [Function.iterate_succ_apply']
    exact (g _ e).trans (ih u)

noncomputable def birchRead (S : Finset ℕ) (P : ℕ → Prop) (n i x : ℕ) :=
  flag (P x) * elmTake S (elmCut (fun _ => 1) n) i x

lemma birch_norm (S : Finset ℕ) (P : ℕ → Prop) (n i x : ℕ) :
    |birchRead S P n i x| ≤ 1 := by
  rw [birchRead,abs_mul,abs_of_nonneg (flag_bounds _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (flag_bounds _).2).trans
    (elm_bounded S (elm_cut (fun _ => by norm_num) n) i x)

lemma birch_read (s : AshSet S) (P : ℕ → Prop) (n x : ℕ) :
    flag (BirchCut S P n x) = birchRead S P n 0 x := by
  have v : BirchCut S P n x ↔ P x ∧ AshReach S x ∧ ashDepth S x < n := by
    constructor
    · rintro ⟨i,l,q,w⟩
      obtain ⟨a,b⟩ := (ash_date s ..).mp q
      exact ⟨w,a,b.trans_lt l⟩
    rintro ⟨q,a,b⟩
    exact ⟨_,b,(ash_date s ..).mpr ⟨a,rfl⟩,q⟩
  rw [v,birchRead,elmTake,zero_add,elmCut]
  by_cases e : P x
  · rw [flag_yes e,one_mul,and_iff_right e]
    by_cases h : AshReach S x
    · rw [ite_eq_left h,and_iff_right h]
      by_cases d : ashDepth S x < n
      · rw [flag_yes d,ite_eq_left d]
      rw [flag_no d,ite_eq_right d]
    rw [flag_no (fun p => h p.1),ite_eq_right h]
  rw [flag_no (fun p => e p.1),flag_no e,zero_mul]

lemma birch_access (s : AshSet S) (v : S ⊆ range (2^t)) (q : AboveRule (2^t) P)
    (n : ℕ) (h : 16^t ≤ x) :
    flag (BirchCut S P n x) = elmRead t (birchRead S P n) x := by
  have w : 2^t*2^t ≤ x := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (by decide) t).trans h
  rw [birch_read s,elmRead,birchRead,birchRead,birch_high q w,elm_clock s v w]

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

noncomputable def birchProg (Q : ℕ → Prop) (r x : ℕ) :=
  elmMask 3 r x * flag (Q x) / (x:ℝ)

lemma birch_single (hc : 0 < C) (h : BirchEstimate a D C) (u : D ≤ t)
    (s : AshSet S) (v : S ⊆ range (2^t)) (q : AboveRule (2^t) P)
    (z : r < 3) (d₀ : 16^t ≤ L) (n : ℕ) :
    |∑ x ∈ Ico L (16*L), birchProg (BirchCut S P n) r x| ≤ 17 * elmRate a C t := by
  refine le_trans (le_of_eq ?_) (birch_shell hc h u z d₀ (birch_norm S P n))
  exact congrArg abs (sum_congr rfl fun x m => by
    rw [birchProg,birch_access s v q n (d₀.trans (mem_Ico.mp m).1)])

lemma birch_step_size (hc : 0 < C) (h : BirchEstimate a D C) (u : D ≤ t)
    (s : AshSet S) (v : S ⊆ range (2^t)) (q : AboveRule (2^t) P)
    (e : AshEven P) (z : r < 3) (d₀ : 16^t ≤ L) (n : ℕ) :
    |∑ x ∈ Ico (2*L) (2*(16*L)), elmOdd (birchProg (BirchCut S P n) r) x| ≤
      26 * elmRate a C t := by
  obtain ⟨i,w,g⟩ := elm_inverse (p:=1) (r:=r) (by simpa using z)
  rw [pow_one] at w
  simp only [pow_one] at g
  let Q := BirchCut S P n
  have y (x : ℕ) : birchProg Q r (2*x) = birchProg Q i x / 2 := by
    unfold birchProg Q
    rw [g,birch_cut_even S e n x]
    push_cast
    ring
  rw [elm_odd _ (by omega : L ≤ 16*L)]
  unfold Q at y
  simp_rw [y,← sum_div]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),show 2*(16*L)=16*(2*L) by ring]
  have z₁ := birch_single hc h u s v q z (by omega : 16^t ≤ 2*L) n
  have z₂ := birch_single hc h u s v q w d₀ n
  linarith only [z₁,z₂,elm_nn a hc.le t]

lemma birch_delta (Q : ℕ → Prop) (x : ℕ) :
    ashOdd 1 Q x - ashOdd 0 Q x =
      elmOdd (birchProg Q 2) x - elmOdd (birchProg Q 0) x := by
  rw [ashOdd,ashOdd,rowOdd,rowOdd,elmOdd,elmOdd]
  by_cases o : Odd x
  · rw [ite_eq_left o,ite_eq_left o,ite_eq_left o,ite_eq_left o,
      hRow,hRow,birch_first,trit_zeroth,birchProg,birchProg]
    ring
  simp [o]

lemma birch_change (hc : 0 < C) (h : BirchEstimate a D C) (u : D ≤ t)
    (s : AshSet S) (v : S ⊆ range (2^t)) (q : AboveRule (2^t) P)
    (e : AshEven P) (d₀ : 16^t ≤ L) (n : ℕ) :
    (∑ x ∈ Ico (2*L) (2*(16*L)), (ashOdd 1 (BirchCut S P n) x - ashOdd 0 (BirchCut S P n) x))
      ≤ 52 * elmRate a C t := by
  simp_rw [birch_delta,sum_sub_distrib]
  have f := abs_le.mp (birch_step_size hc h u s v q e (by decide : 2 < 3) d₀ n)
  have g := abs_le.mp (birch_step_size hc h u s v q e (by decide : 0 < 3) d₀ n)
  linarith only [f.2,g.1]

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

/-- Use one push of the whole family of earlier dates. The reciprocal
cost of the exceptional low starts is paid only once. -/
theorem birch_push (s : AshSet S) (e : AshEven P) (l : 0 < L)
    (v : S ⊆ range L) (g : AboveRule L P) (n : ℕ) :
    birchMass S P n ≤
      (∑' x, (ashOdd 1 (BirchCut S P n) x - ashOdd 0 (BirchCut S P n) x))
      + (birchLow P L + 1/L) := by
  have c := birch_cut_even S e n
  have a : Summable (ashOdd 0 (BirchCut S P n)) := birch_cut_light ..
  have b : Summable (ashOdd 0 (BirchMark S P n)) := birch_light ..
  have t := (b.hasSum.tendsto_sum_nat.add a.hasSum.tendsto_sum_nat)
  have f := (ash_payable c a 0).hasSum.tendsto_sum_nat.add_const (birchLow P L + 1/L)
  have z := le_of_tendsto_of_tendsto t f ((eventually_ge_atTop L).mono fun N p => by
    have := birch_below s l p v g n
    rwa [sum_add_distrib] at this)
  rw [ash_push c a] at z
  rw [birchMass,(ash_odds c a 1).tsum_sub a]
  linarith only [z]

lemma birch_small_delta (S : Finset ℕ) (P : ℕ → Prop) (n x : ℕ) :
    ashOdd 1 (BirchCut S P n) x - ashOdd 0 (BirchCut S P n) x ≤ flag (P x) / x := by
  by_cases z : BirchCut S P n x
  · have v : P x := by obtain ⟨_,_,_,r⟩ := z;exact r
    rw [ashOdd,ashOdd,flag_yes z,flag_yes v,one_mul,one_mul,rowOdd,rowOdd]
    by_cases o : Odd x
    · rw [ite_eq_left o,ite_eq_left o,hRow,hRow,trit_zeroth,← sub_div]
      exact div_le_div_of_nonneg_right (by have := RayAccounting.peak 1 x;rw [pow_one] at this;linarith)
        (Nat.cast_nonneg _)
    rw [ite_eq_right o,ite_eq_right o,sub_zero]
    positivity
  rw [ashOdd,ashOdd,flag_no z,zero_mul,zero_mul,sub_zero]
  exact div_nonneg (flag_bounds _).1 (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

lemma birch_high_sum (hc : 0 < C) (h : BirchEstimate a D C) (u : D ≤ t)
    (s : AshSet S) (v : S ⊆ range (2^t)) (q : AboveRule (2^t) P)
    (e : AshEven P) (n k : ℕ) :
    (∑ x ∈ range (2*16^(t+k)), (ashOdd 1 (BirchCut S P n) x - ashOdd 0 (BirchCut S P n) x))
      ≤ birchLow P (2*16^t) + 52 * ∑ j ∈ range k, elmRate a C (t+j) := by
  induction k with
  | zero =>
    rw [add_zero,sum_range_zero,mul_zero,add_zero]
    exact sum_le_sum fun x _ => birch_small_delta S P n x
  | succ k ih =>
    have j : 2^t ≤ (2:ℕ)^(t+k) := Nat.pow_le_pow_right (by decide) (by omega)
    have g := birch_change hc h (show D ≤ t+k by omega) s (v.trans (range_mono j))
      (HighComponentPower.AboveRule.stronger q j) e le_rfl n
    have d : 2*16^(t+k) ≤ 2*(16*16^(t+k)) := by omega
    rw [← Nat.add_assoc,pow_succ',← sum_range_add_sum_Ico _ d,sum_range_succ,mul_add,← add_assoc]
    exact add_le_add ih g

/-- Uniform over all odd-step dates, test labels and finite targets
with the indicated boundary. No deadline on a future arrival. -/
theorem birch_uniform (hc : 0 < C) (h : BirchEstimate a D C) (u : D ≤ t) (ha : 1 < a)
    (s : AshSet S) (v : S ⊆ range (2^t)) (q : AboveRule (2^t) P)
    (e : AshEven P) (n : ℕ) :
    birchMass S P n ≤ 2*birchLow P (2*16^t) + 2*elmTail a C t + 1/(2*(16:ℝ)^t) := by
  have c := birch_cut_even S e n
  have g : Summable (ashOdd 0 (BirchCut S P n)) := birch_cut_light ..
  have r := ((ash_odds c g 1).sub g).hasSum.tendsto_sum_nat
  have m : Tendsto (fun k : ℕ => 2*16^(t+k)) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun k : ℕ => 16^k) (fun k => ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    exact (Nat.pow_le_pow_right (by decide : 0 < 16) (by omega : k ≤ t+k)).trans (by omega)
  have f : (∑' x, (ashOdd 1 (BirchCut S P n) x - ashOdd 0 (BirchCut S P n) x))
      ≤ birchLow P (2*16^t) + 2*elmTail a C t := by
    refine le_of_tendsto' (r.comp m) fun k => ?_
    exact (birch_high_sum hc h u s v q e n k).trans (add_le_add le_rfl
      (by linarith only [elm_tail ha hc t k]))
  have y : (2:ℕ)^t ≤ 2*16^t := (Nat.pow_le_pow_left (by decide : 2 ≤ 16) t).trans (by omega)
  have l := birch_push s e (by positivity : 0 < 2*16^t) (v.trans (range_mono y)) (HighComponentPower.AboveRule.stronger q y) n
  push_cast at l
  linarith only [l,f]

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

lemma birch_weighted (C : ℝ) :
    Summable (fun n : ℕ => (n:ℝ) * elmRate 4 C n) := by
  have g : Summable (fun n : ℕ => (n:ℝ) * (1/2:ℝ)^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have f := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).mul_left C
  refine (f.add (g.mul_left 15)).congr fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl|u
  · simp [elmRate]
  unfold elmRate
  field_simp

lemma birch_tails (hf : ∀ i, 0 ≤ f i) 
    (ht : Summable (fun i : ℕ => (i:ℝ) * f i)) :
    Summable (fun j => ∑' i : ℕ, f (j+1+i)) := by
  let G (p : ℕ × ℕ) := if p.2 < p.1 then f p.1 else 0
  have u (i : ℕ) : ∀ j ∉ range i, G (i,j) = 0 := by
    intro j h
    exact ite_eq_right (fun g => h (mem_range.mpr g))
  have g : Summable G := by
    apply (summable_prod_of_nonneg (f:=G) (fun x => ite_nonneg (hf _) le_rfl)).mpr
    refine ⟨fun i => summable_of_ne_finset_zero (u i),ht.congr fun i => ?_⟩
    rw [tsum_eq_sum (u i)]
    have r : ∑ j ∈ range i, G (i,j) = ∑ _j ∈ range i, f i :=
      sum_congr rfl fun j l => ite_eq_left (mem_range.mp l)
    rw [r,sum_const,card_range,nsmul_eq_mul]
  refine g.prod_symm.prod.congr fun j => ?_
  have e : Summable (fun i => G (i,j)) := g.prod_symm.prod_factor j
  change (∑' i, G (i,j)) = _
  rw [← e.sum_add_tsum_nat_add (j+1)]
  have r : ∑ i ∈ range (j+1), G (i,j) = 0 :=
    sum_eq_zero fun i v => ite_eq_right (by have := mem_range.mp v;omega)
  rw [r,zero_add]
  exact tsum_congr fun i => by simp [G,Nat.add_comm i,show j < j+1+i by omega]

lemma birch_price_tail (hc : 0 ≤ C) :
    Summable (fun j => elmTail 4 C (j+1)) :=
  (birch_tails (elm_nn 4 hc) (birch_weighted C)).mul_left 26

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

/-- Record the first crossing under the upper edge of octave j only
when the endpoint itself is odd and slow. The convention for a
missing crossing agrees with UniformPassagePower. -/
def BirchSlow (j : ℕ) := SelectedBelow (2^(j+1)) ((slowSites j).filter Odd)

lemma birch_slow_rule (j : ℕ) : AboveRule (2^(j+1)) (BirchSlow j) :=
  selected_rule _ _

lemma birch_slow_now (l : x < 2^(j+1)) :
    BirchSlow j x ↔ x ∈ slowSites j ∧ Odd x :=
  (selected_immediate l).trans mem_filter

lemma birch_slow_min (v : BirchSlow j x) : 2^j ≤ x := by
  by_cases u : x < 2^(j+1)
  · exact (mem_Ico.mp (mem_filter.mp ((birch_slow_now u).mp v).1).1).1
  rw [pow_succ] at u
  omega

lemma birch_slow_incl (v : BirchSlow j x) : SlowAt j x := by
  have := birch_slow_min v
  exact ⟨by rw [pow_succ];omega,fun i y a => (mem_filter.mp (v i y a)).1⟩

lemma birch_slow_double (j : ℕ) : AshEven (BirchSlow j) := by
  intro x
  rcases le_or_gt (2^(j+1)) (2*x) with u|u
  · have g := birch_slow_rule j (2*x) u
    rw [T_even] at g
    exact g.symm
  have f : ¬ Odd (2*x) := Nat.not_odd_iff_even.mpr ⟨x,two_mul _⟩
  have k : ¬ BirchSlow j x := by
    intro v
    have := birch_slow_min v
    rw [pow_succ] at u
    omega
  rw [birch_slow_now u]
  exact ⟨fun p => (f p.2).elim,fun p => (k p).elim⟩

lemma birch_slow_count (b : SlowUniform C) (h : 1050 ≤ j) (N : ℕ) :
    (((range N).filter (BirchSlow j)).card:ℝ) * 2^(5*(j/350)) ≤ C*N := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (b j h N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x m
  obtain ⟨v,u⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨lt_of_lt_of_le (by positivity) (birch_slow_min u),(mem_range.mp v).le⟩,birch_slow_incl u⟩

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

lemma birch_filter (P : ℕ → Prop) (i : ℕ) :
    (∑ x ∈ Ico (2^i) (2^(i+1)), flag (P x) / x) ≤
      (((range (2^(i+1))).filter P).card:ℝ) / 2^i := by
  have g : (∑ x ∈ Ico (2^i) (2^(i+1)), flag (P x)) ≤
      (((range (2^(i+1))).filter P).card:ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (t:=range (2^(i+1))) (fun _ m => mem_range.mpr (mem_Ico.mp m).2)
      (fun _ _ _ => (flag_bounds _).1)) ?_
    have e (x : ℕ) : flag (P x) = if P x then 1 else 0 := rfl
    simp_rw [e,← sum_filter]
    simp
  refine le_trans ?_ (div_le_div_of_nonneg_right g (by positivity))
  rw [sum_div]
  refine sum_le_sum fun x u => ?_
  exact div_le_div_of_nonneg_left (flag_bounds _).1 (by positivity)
    (by exact_mod_cast (mem_Ico.mp u).1)

lemma birch_low_price (b : SlowUniform C) (h : 1050 ≤ j) (i : ℕ) :
    birchLow (BirchSlow j) (2^i) * 2^(5*(j/350)) ≤ 2*C*i := by
  induction i with
  | zero =>
    simp [birchLow]
  | succ i ih =>
    have u := birch_filter (BirchSlow j) i
    have d := birch_slow_count b h (2^(i+1))
    push_cast at d
    rw [pow_succ] at d
    have g : ((((range (2^(i+1))).filter (BirchSlow j)).card:ℝ) / 2^i) * 2^(5*(j/350))
        ≤ 2*C := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact d.trans_eq (by ring)
    rw [birchLow,← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ i)),add_mul,Nat.cast_succ,mul_add,mul_one]
    exact add_le_add ih ((mul_le_mul_of_nonneg_right u (by positivity)).trans g)

lemma birch_low_one (b : SlowUniform C) (h : 1050 ≤ j) :
    birchLow (BirchSlow j) (2*16^(j+1)) ≤ 2*C*(4*((j:ℝ)+1)+1) / 2^(5*(j/350)) := by
  rw [le_div_iff₀ (by positivity)]
  have g := birch_low_price b h (4*(j+1)+1)
  rw [pow_succ',pow_mul,show (2:ℕ)^4 = 16 by decide] at g
  push_cast at g
  exact g

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

lemma birch_geo :
    Summable (fun j : ℕ => (1/2:ℝ)^(j/350)) := by
  let G (p : ℕ × ℕ) := if p.2 < 350 then (1/2:ℝ)^p.1 else 0
  have u (i : ℕ) : ∀ j ∉ range 350, G (i,j) = 0 := by
    intro j h
    exact ite_eq_right (fun g => h (mem_range.mpr g))
  have g : Summable G := by
    apply (summable_prod_of_nonneg (f:=G) (fun x => ite_nonneg (by positivity) le_rfl)).mpr
    refine ⟨fun i => summable_of_ne_finset_zero (u i),?_⟩
    refine ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left 350).congr fun i => ?_
    rw [tsum_eq_sum (u i)]
    have r : ∑ j ∈ range 350, G (i,j) = ∑ _j ∈ range 350, (1/2:ℝ)^i :=
      sum_congr rfl fun j l => ite_eq_left (mem_range.mp l)
    rw [r,sum_const,card_range,nsmul_eq_mul]
    norm_num
  have e : Function.Injective (fun j : ℕ => (j/350,j%350)) := by
    intro i j h
    simp only [Prod.mk.injEq] at h
    omega
  exact (g.comp_injective e).congr fun j => ite_eq_left (Nat.mod_lt j (by decide))

lemma birch_slow_cost (b : SlowUniform c) (hc : 0 < c) (h : 1050 ≤ j) :
    birchLow (BirchSlow j) (2*16^(j+1)) ≤ 3500*c*(1/2:ℝ)^(j/350) := by
  refine (birch_low_one b h).trans ?_
  let k := j/350
  have g : 4*((j:ℝ)+1)+1 ≤ 1750*(2:ℝ)^k := by
    have l : 4*(j+1)+1 ≤ 1750 * 2^k := by
      have := Nat.lt_two_pow_self (n:=k)
      unfold k at *
      omega
    exact_mod_cast l
  have e : 2*k ≤ 5*(j/350) := by unfold k;omega
  refine le_trans (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 2*c))
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e)) ?_
  rw [Nat.mul_comm 2 k,pow_mul,one_div,inv_pow]
  change _ ≤ 3500*c*((2:ℝ)^k)⁻¹
  exact le_of_eq (by field_simp;ring)

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

noncomputable def birchPrice (C c : ℝ) (j : ℕ) :=
  7000*c*(1/2:ℝ)^(j/350) + 2*elmTail 4 C (j+1) + 1/(2*(16:ℝ)^(j+1))

lemma birch_price_sum (hc : 0 < C) (c : ℝ) : Summable (birchPrice C c) := by
  have v := ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num)).mul_left (1/32))
  refine (((birch_geo.mul_left (7000*c)).add ((birch_price_tail hc.le).mul_left 2)).add v).congr
    fun i => ?_
  rw [birchPrice,pow_succ,one_div (16:ℝ),inv_pow]
  congr 1
  field_simp
  ring

lemma birch_price_nn (hc : 0 < C) (z : 0 < c) (j : ℕ) : 0 ≤ birchPrice C c j := by
  have v : 0 ≤ elmTail 4 C (j+1) :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => elm_nn _ hc.le _)
  unfold birchPrice
  positivity

theorem birch_slow (hc : 0 < C) (h : BirchEstimate 4 D C) (z : 0 < c) (g : SlowUniform c)
    (s : AshSet S) (v : S ⊆ range (2^(j+1))) (u : D ≤ j+1) (l : 1050 ≤ j) (n : ℕ) :
    birchMass S (BirchSlow j) n ≤ birchPrice C c j := by
  refine (birch_uniform hc h u (by decide) s v (birch_slow_rule j) (birch_slow_double j) n).trans ?_
  rw [birchPrice]
  linarith only [birch_slow_cost g z l]

theorem birch_prices (s : AshSet S) :
    ∃ (F : ℕ → ℝ) (D : ℕ), Summable F ∧ (∀ j, 0 ≤ F j) ∧
      ∀ j ≥ D, ∀ n : ℕ, birchMass S (BirchSlow j) n ≤ F j := by
  obtain ⟨D,C,_,hc,h⟩ := birch_estimate 4
  obtain ⟨c,z,g⟩ := slow_uniform
  obtain ⟨R,t⟩ := exists_nat_subset_range S
  refine ⟨birchPrice C c,1050+D+R,birch_price_sum hc c,birch_price_nn hc z,fun j l n => ?_⟩
  have v : S ⊆ range (2^(j+1)) :=
    t.trans (range_mono (by have := Nat.lt_two_pow_self (n:=j+1);omega))
  exact birch_slow hc h z g s v (by omega) (by omega) n

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}


lemma birch_stem (e : AshEven P) (x : ℕ) : P (oddStem x) ↔ P x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|u
    · simp [oddStem]
    rcases Nat.even_or_odd x with ⟨y,h⟩|o
    · rw [← two_mul] at h
      subst x
      have m := stem_even (show Even (2*y) from ⟨y,two_mul _⟩)
      rw [T_even] at m
      rw [← m,ih y (by omega),e]
    rw [stem_odd o]

lemma birch_later (w : AshHit S n x) (q : t < n) :
    ∃ m, n ≤ t+m ∧ AshHit S m (T^[t] x) := by
  induction t generalizing x n with
  | zero => exact ⟨n,by omega,w⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    rcases Nat.even_or_odd x with ⟨y,g⟩|o
    · rw [← two_mul] at g
      subst x
      rw [ash_even] at w
      rw [T_even]
      obtain ⟨m,u,v⟩ := ih w (by omega)
      exact ⟨m,by omega,v⟩
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨m,u,v⟩ := ih ((ash_step o n).mp w).2 (by omega)
      exact ⟨m,by omega,v⟩

noncomputable def birchDelay (S : Finset ℕ) (h₀ : ℕ) :=
  (range (2^h₀)).sup (ashDepth S)

lemma birch_before (s : AshSet S) (w : AshHit S n x) (q : birchDelay S h₀ < n) :
    2^h₀ ≤ x := by
  by_contra! p
  have g : ashDepth S x ≤ birchDelay S h₀ :=
    le_sup (f:=ashDepth S) (mem_range.mpr p)
  rw [((ash_date s ..).mp w).2] at g
  exact q.not_ge g

lemma birch_follow (w : DropsBelow (2^R) t x y) (l : j < R)
    (u : BirchSlow j (oddStem y)) : BirchSlow j x :=
  (UniformPassagePower.DropsBelow.carries w (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt l))
    (birch_slow_rule j)).mp ((birch_stem (birch_slow_double j) y).mp u)

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

/-- Adapt UniformPassagePower.slow_crossing by restarting at the
odd part of each new record. The time budget counts odd departures. -/
theorem birch_witness (s : AshSet S) (u : 150 ≤ h₀) (o : Odd x)
    (q : x < 2^L) (w : AshHit S n x) (late : 150*L+birchDelay S h₀ < n) :
    ∃ j ∈ Ico h₀ L, BirchSlow j x := by
  induction L using Nat.strong_induction_on generalizing x n with
  | ind L ih =>
    have e : 2^h₀ ≤ x := birch_before s w (by omega)
    have v := Nat.lt_of_not_ge (fun a : L ≤ h₀ => q.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) a).trans e))
    let j := L-1
    have d : j+1=L := by unfold j;omega
    by_cases c : x < 2^j
    · obtain ⟨i,r,b⟩ := ih j (by omega) o c w (by omega)
      obtain ⟨a,t⟩ := mem_Ico.mp r
      exact ⟨i,mem_Ico.mpr ⟨a,by omega⟩,b⟩
    let m := j/150
    have a : 1 ≤ m := by unfold m;omega
    have b : m ≤ j := by unfold m;omega
    rcases lt_or_ge (93*m) (shortcutOddCount (150*m) x) with f|f
    · have l : x < 2^(j+1) := by rwa [d]
      exact ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,
        (birch_slow_now l).mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨not_lt.mp c,l⟩,f⟩,o⟩⟩
    let R := max h₀ (L-m)
    have r : R ≤ j := by unfold R;omega
    obtain ⟨i,g,z,p,_⟩ := drops_first ((Nat.pow_le_pow_right (by decide) r).trans (not_lt.mp c))
      (good_crossing q (by unfold R;omega : L ≤ R+m) (by unfold R;omega) f)
    obtain ⟨k,y,t⟩ := birch_later w (by omega : i < n)
    rw [p.1] at t
    have z₀ : 2^h₀ ≤ z := birch_before s t (by omega)
    have l : R = L-m := by
      have : h₀ < R := Nat.lt_of_not_ge (fun a : R ≤ h₀ =>
        p.2.1.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) a).trans z₀))
      unfold R at *;omega
    have z₁ := visits_odd_stem (show 0 < z from lt_of_lt_of_le (by positivity) z₀)
    obtain ⟨t',r',A⟩ := ih R (by omega) z₁ ((stem_drop _).trans_lt p.2.1)
      ((birch_stem (ash_even S k) z).mpr t) (by omega)
    obtain ⟨p',a'⟩ := mem_Ico.mp r'
    exact ⟨t',mem_Ico.mpr ⟨p',by omega⟩,birch_follow p a' A⟩

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

/-- Reciprocal mass from odd starts below the indicated dyadic height. -/
noncomputable def birchSmall (S : Finset ℕ) (L n : ℕ) : ℝ :=
  ∑ x ∈ range (2^L), ashWeight S n x

lemma birch_nonneg (S : Finset ℕ) (n x : ℕ) : 0 ≤ ashWeight S n x := by
  rw [ash_equal]
  exact (ash_odd_range ..).1

lemma birch_small_nn (S : Finset ℕ) (L n : ℕ) : 0 ≤ birchSmall S L n :=
  sum_nonneg fun _ _ => birch_nonneg ..

lemma birch_cover (s : AshSet S) (u : 150 ≤ h₀) (late : 150*L+birchDelay S h₀ < n) :
    birchSmall S L n ≤ ∑ j ∈ Ico h₀ L, birchMass S (BirchSlow j) n := by
  have v (x : ℕ) (m : x ∈ range (2^L)) :
      ashWeight S n x ≤ ∑ j ∈ Ico h₀ L, ashOdd 0 (BirchMark S (BirchSlow j) n) x := by
    by_cases q : Odd x ∧ AshHit S n x
    · obtain ⟨j,h,g⟩ := birch_witness s u q.1 (mem_range.mp m) q.2 late
      refine le_trans ?_ (single_le_sum (f:=fun i => ashOdd 0 (BirchMark S (BirchSlow i) n) x)
        (fun i _ => (ash_odd_range ..).1) h)
      rw [birch_value,flag_yes g,one_mul]
    rw [ashWeight,ite_eq_right q]
    exact sum_nonneg fun _ _ => (ash_odd_range ..).1
  refine (sum_le_sum v).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have h : Summable (ashOdd 0 (BirchMark S (BirchSlow j) n)) := birch_light ..
  exact h.sum_le_tsum _ (fun _ _ => (ash_odd_range ..).1)

theorem birch_late (s : AshSet S) {ε : ℝ} (e : 0 < ε) :
    ∃ B : ℕ, ∀ L n, 150*L + B < n → birchSmall S L n < ε := by
  obtain ⟨F,D,h,z,g⟩ := birch_prices s
  obtain ⟨d,u,l,v⟩ := ((eventually_ge_atTop D).and ((eventually_ge_atTop 150).and
    ((tendsto_sum_nat_add F).eventually (gt_mem_nhds e)))).exists
  refine ⟨birchDelay S d,fun L n a => (birch_cover s l a).trans_lt
    ((sum_le_sum (fun j m => g j (u.trans (mem_Ico.mp m).1) n)).trans_lt ?_)⟩
  rw [sum_Ico_eq_sum_range]
  have b := (summable_nat_add_iff d).mpr h
  refine lt_of_le_of_lt ?_ v
  simp_rw [Nat.add_comm d]
  exact b.sum_le_tsum _ (fun _ _ => z _)

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

lemma birch_mask (b : 0 < q) (x : ℕ) : ∑ r ∈ range q, |elmMask q r x| ≤ 2 := by
  have v (r : ℕ) (u : r ∈ range q) :
      |elmMask q r x| ≤ (if x%q = r then 1 else 0 : ℝ) + 1/q := by
    rw [elmMask]
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (by split <;> norm_num),abs_of_nonneg (by positivity)]
  refine (sum_le_sum v).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one_div,
    div_self (by positivity : (q:ℝ) ≠ 0)]
  simp [Nat.mod_lt x b]
  norm_num

lemma birch_restore (S : Finset ℕ) (p r L n : ℕ) :
    elmError S p r 0 n - elmError S p r L n =
      ∑ x ∈ range L, elmMask (3^p) r x * ashWeight S n x := by
  rw [elmError,elmError,← (elm_piece_sum ..).tsum_sub (elm_piece_sum ..),
    tsum_eq_sum (s:=range L)]
  · refine sum_congr rfl fun x u => ?_
    rw [elmPiece,elmPiece,ite_eq_left (Nat.zero_le _),ite_eq_right (not_le.mpr (mem_range.mp u)),
      sub_zero]
  intro x u
  rw [elmPiece,elmPiece,ite_eq_left (Nat.zero_le _),ite_eq_left (not_lt.mp (mt mem_range.mpr u)),
    sub_self]

lemma birch_restore_sum (S : Finset ℕ) (p L n : ℕ) :
    ∑ r ∈ range (3^p), |elmError S p r 0 n - elmError S p r (2^L) n| ≤
      2 * birchSmall S L n := by
  simp_rw [birch_restore]
  refine (sum_le_sum (fun r _ => abs_sum_le_sum_abs ..)).trans ?_
  rw [sum_comm,birchSmall,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp_rw [abs_mul,abs_of_nonneg (birch_nonneg S n x),← sum_mul]
  exact mul_le_mul_of_nonneg_right (birch_mask (by positivity) x) (birch_nonneg ..)

lemma birch_height (t : ℕ) : 2^(4*t+1) = 2*16^t := by
  rw [pow_succ,pow_mul,Nat.mul_comm]
  rfl

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

/-- Starting residues, with no restriction on the sizes of the starts. -/
noncomputable def harmonicDeviation (S : Finset ℕ) (p n : ℕ) :=
  ∑ r ∈ range (3^p), |harmonicClass S p r n - harmonicLevel S n / (3:ℝ)^p|

lemma birch_high_one (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (n : ℕ) :
    ∑ r ∈ range (3^p), |elmError S p r (2*16^t) n| ≤ elmTail a C t := by
  refine le_trans ?_ (elm_joint e hc h s v u b le_rfl)
  refine sum_le_sum fun r m => ?_
  exact (elm_coordinate e hc h s v u b (mem_range.mp m) le_rfl).1.le_tsum n
    (fun _ _ => abs_nonneg _)

lemma birch_deviation (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (n : ℕ) :
    harmonicDeviation S p n ≤ 2*birchSmall S (4*t+1) n + elmTail a C t := by
  have g := birch_restore_sum S p (4*t+1) n
  rw [birch_height] at g
  refine le_trans ?_ (add_le_add g (birch_high_one e hc h s v u b n))
  rw [← sum_add_distrib,harmonicDeviation]
  refine sum_le_sum fun i _ => ?_
  rw [← elm_class]
  exact (le_of_eq (congrArg abs (sub_add_cancel _ _).symm)).trans (abs_add_le ..)

/-- An absolute linear budget for the number of observable trits.
The intercept may depend on the target set and the tolerance. -/
theorem harmonic_diagonal :
    ∃ E : ℕ, 0 < E ∧ ∀ S : Finset ℕ, AshSet S → ∀ ε : ℝ, 0 < ε →
      ∃ B : ℕ, ∀ p n : ℕ, E*p+B < n → harmonicDeviation S p n < ε := by
  obtain ⟨D,C,d,hc,h⟩ := elm_estimate 2
  refine ⟨600*D,by omega,fun S s ε e => ?_⟩
  obtain ⟨B,m⟩ := birch_late s (show 0 < ε/4 by positivity)
  obtain ⟨R,j⟩ := exists_nat_subset_range S
  obtain ⟨T,g⟩ := eventually_atTop.1 ((elm_tail_zero 2 C).eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity)))
  refine ⟨600*(R+T+1)+150+B,fun p n q => ?_⟩
  let t := D*p+(R+T+1)
  have f : S ⊆ range (2^t) := j.trans (range_mono (by
    have := Nat.lt_two_pow_self (n:=t)
    unfold t at *
    omega))
  refine (birch_deviation (by decide) hc h s f (by unfold t;omega) (by unfold t;omega) n).trans_lt ?_
  have l := m (4*t+1) n (by rw [Nat.mul_assoc] at q;unfold t;omega)
  have v := g t (by unfold t;omega)
  linarith

end CollatzConjecture.Ceiling.HarmonicClock

namespace CollatzConjecture.Ceiling.HarmonicClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

lemma birch_bias (S : Finset ℕ) (p n : ℕ) (c : ℝ) :
    ∑ r ∈ range (3^p), |harmonicClass S p r n - c/(3:ℝ)^p| ≤
      harmonicDeviation S p n + |harmonicLevel S n - c| := by
  have v : |harmonicLevel S n - c| =
      ∑ _r ∈ range (3^p), |harmonicLevel S n/(3:ℝ)^p - c/(3:ℝ)^p| := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^p),sum_const,
      card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
  rw [v,harmonicDeviation,← sum_add_distrib]
  exact sum_le_sum fun r _ => abs_sub_le .. 

theorem harmonic_diagonal_limit :
    ∃ E : ℕ, 0 < E ∧ ∀ S : Finset ℕ, AshSet S → ∀ ρ : ℝ,
      Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ) →
      ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ p n : ℕ, E*p+B < n →
        ∑ r ∈ range (3^p), |harmonicClass S p r n - scale*ρ/(3:ℝ)^p| < ε := by
  obtain ⟨E,v,h⟩ := harmonic_diagonal
  refine ⟨E,v,fun S s ρ d ε e => ?_⟩
  obtain ⟨B,u⟩ := h S s (ε/2) (by positivity)
  obtain ⟨N,l⟩ := Metric.tendsto_atTop.mp (harmonic_limit s d) (ε/2) (by positivity)
  refine ⟨B+N,fun p n m => (birch_bias S p n _).trans_lt ?_⟩
  have j := l n (by omega)
  rw [Real.dist_eq] at j
  linarith only [u p n (by omega),j]

/-- At each exact generation, a sieve may be chosen after seeing all
the reciprocal masses in its classes. The error is absolute. -/
theorem harmonic_sieve :
    ∃ E : ℕ, 0 < E ∧ ∀ S : Finset ℕ, AshSet S → ∀ ρ : ℝ,
      Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ) →
      ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ p n : ℕ, E*p+B < n →
        ∀ A ⊆ range (3^p),
        |(∑ r ∈ A, harmonicClass S p r n) - A.card*(scale*ρ/(3:ℝ)^p)| < ε := by
  obtain ⟨E,v,h⟩ := harmonic_diagonal_limit
  refine ⟨E,v,fun S s ρ d ε e => ?_⟩
  obtain ⟨B,u⟩ := h S s ρ d ε e
  refine ⟨B,fun p n m A z => lt_of_le_of_lt ?_ (u p n m)⟩
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg z fun _ _ _ => abs_nonneg _)

end CollatzConjecture.Ceiling.HarmonicClock
