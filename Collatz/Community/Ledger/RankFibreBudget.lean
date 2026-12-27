
import Mathlib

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
# The two code lengths in the four-rank estimate

A Lean formalization of the finite cost argument in alfredrossi,
Principia n-264e40ffd5 sections 4 and 5, with a tighter scalar input
for the eight- and nine-trit calculations. See also n-f035ae7c65 on the large
period cutoff and mali's n-f9823718e5 on the choice of four ranks.

* rib_recent, rib_older and rib_identity turn a single nonlinear
  weight inequality into two subprobabilities and their exact joint
  logarithmic cost. Weights can be zero on incompatible branches.
* rib_lap, rib_windows and rib_count bound the two-window code
  on a retained set of ranks via costs on the complete lap. No
  independence, pointwise overhead or disjoint-window assumption.
* rib_eight checks the per-date bound from the two scalar log bounds.
  rib_obstruction shows the resulting incompatibility at an explicit
  cutoff, given the listed hypotheses on the code and the weights.
* rib_blocks and rib_reprice allow other products and a different
  split between the two lengths, with the same operator arrays.
* rib_nine, rib_nine_reprice and rib_nine_split give the scalar
  implication for p=78/23 and the split 50/21.

Scope: this file does not enumerate the large arrays, construct the
rank code from an actual two-level cycle, or rule out any cycle on
its own. In the last theorem X is the base-three log of the number
of ranks, h the ratio of older to recent dates, and the code lengths
are measured in nats. The input coefficient is 99996/100000.
-/

namespace CollatzConjecture.Ceiling.RankFibreBudget
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C D G X A B h p w : ℝ}
variable {ι κ : Type*} [Fintype κ]

/-- For one unit a cell y of the terminal residue may have several
compatible difference letters v. Put zero on incompatible branches. -/
noncomputable def ribTotal (f : ι → κ → ℝ) (y : ι) := ∑ v, f y v

noncomputable def ribOlder (f : ι → κ → ℝ) (y : ι) (v : κ) :=
  f y v / ribTotal f y

noncomputable def ribRecent (f : ι → κ → ℝ) (h D G : ℝ) (y : ι) (v : κ) :=
  f y v * ribTotal f y ^ h / (D*G)^(1+h)

variable {f : ι → κ → ℝ}

lemma rib_total_nn (q : ∀ y v, 0 ≤ f y v) (y : ι) : 0 ≤ ribTotal f y :=
  sum_nonneg fun _ _ => q _ _

lemma rib_total_pos (q : ∀ y v, 0 ≤ f y v) {y : ι} {v : κ} (l : 0 < f y v) :
    0 < ribTotal f y :=
  l.trans_le (single_le_sum (f:=f y) (fun _ _ => q _ _) (mem_univ v))

theorem rib_older (q : ∀ y v, 0 ≤ f y v) (y : ι) :
    (∀ v, 0 ≤ ribOlder f y v) ∧ ∑ v, ribOlder f y v ≤ 1 := by
  refine ⟨fun v => div_nonneg (q _ _) (rib_total_nn q _),?_⟩
  simp only [ribOlder,← sum_div]
  change ribTotal f y / ribTotal f y ≤ 1
  rcases (rib_total_nn q y).eq_or_lt with g|g
  · rw [← g,zero_div];norm_num
  rw [div_self g.ne']

variable [Fintype ι]

theorem rib_recent (q : ∀ y v, 0 ≤ f y v) (b : 0 < h) (d : 0 < D) (g : 0 < G)
    (u : ∑ y, ribTotal f y ^ (1+h) ≤ (D*G)^(1+h)) :
    (∀ y v, 0 ≤ ribRecent f h D G y v) ∧ ∑ y, ∑ v, ribRecent f h D G y v ≤ 1 := by
  refine ⟨fun y v => div_nonneg (mul_nonneg (q y v)
    (Real.rpow_nonneg (rib_total_nn q y) _)) (by positivity),?_⟩
  simp only [ribRecent,← sum_div,← sum_mul]
  rw [div_le_iff₀ (by positivity : 0 < (D*G)^(1+h)),one_mul]
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) u
  change ribTotal f y * ribTotal f y ^ h = ribTotal f y ^ (1+h)
  rcases (rib_total_nn q y).eq_or_lt with a|a
  · rw [← a,zero_mul,Real.zero_rpow (by positivity : 1+h ≠ 0)]
  rw [Real.rpow_add a,Real.rpow_one]

omit [Fintype ι] in
/-- At every positive branch the weighted sum of the two code lengths
is precisely the logarithmic price change. -/
theorem rib_identity (q : ∀ y v, 0 ≤ f y v) (d : 0 < D) (g : 0 < G)
    {y : ι} {v : κ} (l : 0 < f y v) (h : ℝ) :
    -Real.log (ribRecent f h D G y v) + h * (-Real.log (ribOlder f y v)) =
      (1+h)*(Real.log D + Real.log G - Real.log (f y v)) := by
  have t := rib_total_pos q l
  have a := Real.rpow_pos_of_pos t h
  have z := mul_pos d g
  rw [ribRecent,ribOlder,Real.log_div (mul_pos l a).ne' (Real.rpow_pos_of_pos z _).ne',
    Real.log_mul l.ne' a.ne',Real.log_rpow t,Real.log_rpow z,Real.log_mul d.ne' g.ne',
    Real.log_div l.ne' t.ne']
  ring

end CollatzConjecture.Ceiling.RankFibreBudget

namespace CollatzConjecture.Ceiling.RankFibreBudget
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C D G X A B h p w : ℝ}
variable {ι κ : Type*}

variable {S : Finset ι} {k : ℕ} {C₁ C₂ : ι → ℝ}

/-- The elementary finite coding inequality, allowing a subprobability
on any set of retained ranks. No independence is assumed. -/
theorem rib_coding {q : ι → ℝ} (a : S.Nonempty) (b : ∀ i ∈ S, 0 < q i)
    (u : ∑ i ∈ S, q i ≤ 1) :
    (S.card:ℝ) * Real.log (S.card:ℝ) ≤ ∑ i ∈ S, -Real.log (q i) := by
  have n : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr a
  have e := sum_le_sum (s:=S) fun i m => Real.log_le_sub_one_of_pos (mul_pos n (b i m))
  have g : ∑ i ∈ S, Real.log ((S.card:ℝ)*q i) =
      (S.card:ℝ)*Real.log (S.card:ℝ) + ∑ i ∈ S, Real.log (q i) := by
    rw [show (S.card:ℝ)*Real.log (S.card:ℝ) = ∑ _i ∈ S, Real.log (S.card:ℝ) by rw [sum_const,nsmul_eq_mul],← sum_add_distrib]
    exact sum_congr rfl fun i m => Real.log_mul n.ne' (b i m).ne'
  rw [g,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at e
  rw [sum_neg_distrib]
  linarith only [e,mul_le_mul_of_nonneg_left u n.le]

variable [Fintype ι]

/-- Every date is a permutation of the original ranks. Restrict only
after charging nonnegative costs. -/
theorem rib_window (a : ∀ i, 0 ≤ C₁ i) (S : Finset ι) (σ : ℕ → Equiv.Perm ι) (k : ℕ) :
    ∑ i ∈ S, ∑ j ∈ range k, C₁ (σ j i) ≤ (k:ℝ) * ∑ i, C₁ i := by
  rw [sum_comm]
  have e : (k:ℝ)*(∑ i, C₁ i) = ∑ _j ∈ range k, ∑ i, C₁ i := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [e]
  refine sum_le_sum fun j _ => ?_
  rw [← Equiv.sum_comp (σ j) C₁]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => a _

/-- The state terms telescope only on the complete lap. -/
theorem rib_lap (σ : Equiv.Perm ι) (D₁ L₁ : ι → ℝ)
    (c : ∀ i, C₁ i + h * C₂ i ≤ (1+h)*(D₁ i + L₁ (σ i) - L₁ i)) :
    (∑ i, C₁ i) + h*(∑ i, C₂ i) ≤ (1+h)*∑ i, D₁ i := by
  have t := sum_le_sum (s:=univ) (fun i _ => c i)
  rwa [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,
    Equiv.sum_comp σ L₁,add_sub_cancel_right] at t

end CollatzConjecture.Ceiling.RankFibreBudget

namespace CollatzConjecture.Ceiling.RankFibreBudget
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C D G X A B h p w : ℝ}
variable {ι : Type*} [Fintype ι]

variable {S : Finset ι} {C₁ C₂ : ι → ℝ} {k : ℕ}

/-- The two windows may use unrelated permutations. The available
budget is computed only once on the full cycle. -/
theorem rib_windows (S : Finset ι) (σ τ : ℕ → Equiv.Perm ι)
    (a : ∀ i, 0 ≤ C₁ i) (b : ∀ i, 0 ≤ C₂ i) (e : (n:ℝ) ≤ k*h)
    (z : (∑ i, C₁ i) + h*(∑ i, C₂ i) ≤ D) :
    ∑ i ∈ S, ((∑ j ∈ range k, C₁ (σ j i)) + ∑ j ∈ range n, C₂ (τ j i)) ≤
      (k:ℝ) * D := by
  rw [sum_add_distrib]
  refine (add_le_add (rib_window a S σ k) (rib_window b S τ n)).trans ?_
  have t := mul_le_mul_of_nonneg_right e (sum_nonneg (s:=univ) fun i _ => b i)
  have g := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg k)
  linarith only [t,g]

/-- Endpoints are retained after observing the lap. This form allows
an average additional cost (clocks, quotients, and partial units). -/
theorem rib_count (σ τ : ℕ → Equiv.Perm ι) (a : ∀ i, 0 ≤ C₁ i) (b : ∀ i, 0 ≤ C₂ i)
    (e : (n:ℝ) ≤ k*h) (z : (∑ i, C₁ i) + h*(∑ i, C₂ i) ≤ D)
    {q extra : ι → ℝ} (l : S.Nonempty) (o : ∀ i ∈ S, 0 < q i)
    (u : ∑ i ∈ S, q i ≤ 1) (c : ∑ i ∈ S, extra i ≤ S.card*X)
    (f : ∀ i ∈ S, -Real.log (q i) ≤ extra i +
      ((∑ j ∈ range k, C₁ (σ j i)) + ∑ j ∈ range n, C₂ (τ j i))) :
    (S.card:ℝ) * (Real.log S.card - X) ≤ k*D := by
  have g := (rib_coding l o u).trans (sum_le_sum f)
  rw [sum_add_distrib] at g
  have v := g.trans (add_le_add c (rib_windows S σ τ a b e z))
  linarith only [v]

end CollatzConjecture.Ceiling.RankFibreBudget

namespace CollatzConjecture.Ceiling.RankFibreBudget
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C D G X A B h p w : ℝ}

/-- Convert the two logarithmic products to a per-date bound.
A and B are already multiplied by (1+h)/h and measured in trits. -/
theorem rib_eight (lo : (158496:ℝ)/100000 ≤ w) (hi : w ≤ 158497/100000)
    (a : A ≤ 11978/1000) (b : B ≤ 17057/1000) :
    (27-17*w)*A + (12*w-19)*B < 9999/10000 := by
  have c := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 27-17*w)
  have d := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 12*w-19)
  linarith only [c,d,hi]

lemma rib_log_lower : (2:ℝ)/3 ≤ Real.log 3 := by
  have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/3)
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at u
  linarith

lemma rib_log_upper (x : 2000000 ≤ X) :
    Real.log (2*X) ≤ (14+X/1000000) * Real.log 3 := by
  have l : 0 < X := by linarith
  have z := Real.log_le_sub_one_of_pos (by positivity : 0 < X/2000000)
  rw [Real.log_div l.ne' (by norm_num)] at z
  have t := Real.log_le_log (by norm_num : (0:ℝ) < 2*2000000)
    (by norm_num : (2:ℝ)*2000000 ≤ 3^14)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at t
  push_cast at t
  rw [Real.log_mul (by norm_num) l.ne']
  linarith only [z,t,mul_le_mul_of_nonneg_left rib_log_lower l.le,l]

/-- At the explicit cutoff the logarithmic overhead, the two block
edges and rounding the window all fit in the strict margin. -/
theorem rib_gate {k : ℕ} (a : 2000000 ≤ X) (b : 0 < G)
    (o : Real.log G ≥ (X-1)*Real.log 3)
    (u : C ≤ Real.log (2*X) + 50*Real.log 3)
    (v : (k:ℝ)*h ≤ X+7)
    (d : D ≤ G*h*(999961/1000000)*Real.log 3) :
    (k:ℝ)*D < G*(Real.log G - C) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have t : (X+7)*(999961/1000000) < (X-1)-(14+X/1000000)-50 := by linarith only [a]
  have z := mul_lt_mul_of_pos_right t p
  have r : (X+7)*(999961/1000000)*Real.log 3 < Real.log G - C := by
    linarith only [z,rib_log_upper a,o,u]
  calc
    _ ≤ (k:ℝ)*(G*h*(999961/1000000)*Real.log 3) :=
      mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)
    _ = G*(k*h*(999961/1000000)*Real.log 3) := by ring
    _ ≤ G*((X+7)*(999961/1000000)*Real.log 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right v (by norm_num)) p.le) b.le
    _ < _ := mul_lt_mul_of_pos_left r b

end CollatzConjecture.Ceiling.RankFibreBudget

namespace CollatzConjecture.Ceiling.RankFibreBudget
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C D G X A B h p w : ℝ}
variable {ι : Type*} [Fintype ι]

variable {S : Finset ι} {C₁ C₂ : ι → ℝ} {k : ℕ}

lemma rib_retention (S : Finset ι) (g : 0 ≤ h)
    (u : (Fintype.card ι:ℝ) ≤ S.card*(1000001/1000000)) :
    (Fintype.card ι:ℝ)*h*(99996/100000)*Real.log 3 ≤
      S.card*h*(999961/1000000)*Real.log 3 := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 3)
  refine mul_le_mul_of_nonneg_right ?_ p.le
  have v := mul_le_mul_of_nonneg_right u g
  linarith only [v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) g]

/-- At the explicit cutoff, a proposed rank code cannot meet all the
listed inequalities. q is the weight of the entire description, in
natural logarithms for the costs. n counts just the older dates.
The combinatorial construction and the numerical arrays are inputs. -/
theorem rib_obstruction (σ τ : ℕ → Equiv.Perm ι) (π : Equiv.Perm ι) (D₁ L₁ : ι → ℝ)
    (a : ∀ i, 0 ≤ C₁ i) (b : ∀ i, 0 ≤ C₂ i)
    (g : 0 ≤ h) (e : (n:ℝ) ≤ k*h) (v : (k:ℝ)*h ≤ X+7)
    (cost : ∀ i, C₁ i + h * C₂ i ≤ (1+h)*(D₁ i + L₁ (π i) - L₁ i))
    (rate : (1+h)*(∑ i, D₁ i) ≤ (Fintype.card ι:ℝ)*h*(99996/100000)*Real.log 3)
    {q extra : ι → ℝ} (l : S.Nonempty) (o : ∀ i ∈ S, 0 < q i)
    (u : ∑ i ∈ S, q i ≤ 1) (c : ∑ i ∈ S, extra i ≤ S.card*(Real.log (2*X) + 50*Real.log 3))
    (f : ∀ i ∈ S, -Real.log (q i) ≤ extra i +
      ((∑ j ∈ range k, C₁ (σ j i)) + ∑ j ∈ range n, C₂ (τ j i)))
    (r : (Fintype.card ι:ℝ) ≤ S.card*(1000001/1000000))
    (cut : 2000000 ≤ X) (low : (X-1)*Real.log 3 ≤ Real.log S.card) : False := by
  have t := rib_lap π D₁ L₁ cost
  have z := rib_count σ τ a b e t l o u c f
  have p : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr l
  exact (rib_gate cut p low le_rfl v (rate.trans (rib_retention S g r))).not_ge z

end CollatzConjecture.Ceiling.RankFibreBudget

namespace CollatzConjecture.Ceiling.RankFibreBudget
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C D G X A B h p w : ℝ}

/-- The parameter used for the array norm need not equal the actual
ratio of the two window lengths. A little extra margin in that norm
can be spent on a longer recent window. -/
theorem rib_reprice (b : 0 ≤ B) (g : 0 ≤ h) (le : h ≤ p)
    (l : A + p*B ≤ (1+p)*(C+D-G)) :
    A + h*B ≤ (1+h)*((1+p)/(1+h)*C + (1+p)/(1+h)*D - (1+p)/(1+h)*G) := by
  refine (add_le_add (le_refl A) (mul_le_mul_of_nonneg_right le b)).trans (l.trans_eq ?_)
  have t : 0 < 1+h := by positivity
  field_simp

theorem rib_rescale {ι : Type*} [Fintype ι] (f : ι → ℝ) (g : 0 ≤ h) :
    (1+h)*(∑ i, (1+p)/(1+h)*f i) = (1+p)*∑ i, f i := by
  rw [← mul_sum,← mul_assoc,mul_div_cancel₀ _ (by positivity : 1+h ≠ 0)]

/-- Use a general bound on each string and prove only the two
endpoints of the slope interval. -/
theorem rib_blocks (lo : (158496:ℝ)/100000 ≤ w) (hi : w ≤ 158497/100000)
    (a : A ≤ C) (b : B ≤ D)
    (u : (27-17*(158496/100000:ℝ))*C + (12*(158496/100000:ℝ)-19)*D < G)
    (v : (27-17*(158497/100000:ℝ))*C + (12*(158497/100000:ℝ)-19)*D < G) :
    (27-17*w)*A + (12*w-19)*B < G := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 27-17*w))
    (mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 12*w-19))).trans_lt ?_
  rcases le_total (12*D) (17*C) with e|e
  · linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr lo),u]
  linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hi),v]

end CollatzConjecture.Ceiling.RankFibreBudget

namespace CollatzConjecture.Ceiling.RankFibreBudget
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C D G X A B h p w : ℝ}

/-- For the nine-trit price, use p=78/23 in the operator but spend
the budget at the smaller ratio h=50/21 between the two lengths. -/
theorem rib_nine (lo : (158496:ℝ)/100000 ≤ w) (hi : w ≤ 158497/100000)
    (a : A ≤ 918/77) (b : B ≤ 6969/410) :
    (55/23)*((27-17*w)*A + (12*w-19)*B) < (50/21)*(99996/100000) := by
  have t := rib_blocks (G:=995627/1000000) lo hi a b (by norm_num) (by norm_num)
  linarith only [t]

theorem rib_nine_reprice (b : 0 ≤ B)
    (l : A + (55/23)*B ≤ (78/23)*(C+D-G)) :
    A + (50/21)*B ≤ (1+50/21)*((78/23)/(1+50/21)*C +
      (78/23)/(1+50/21)*D - (78/23)/(1+50/21)*G) := by
  have q : (78/23:ℝ) = 1+55/23 := by norm_num
  rw [q] at l ⊢
  exact rib_reprice b (by norm_num) (by norm_num) l

theorem rib_nine_split {k n : ℕ}
    (l : (21/50:ℝ)*X+1 ≤ k) (u : (k:ℝ) ≤ (21/50:ℝ)*X+2)
    (g : (n:ℝ) ≤ (71/50:ℝ)*X+2) :
    ((n-k:ℕ):ℝ) ≤ (k:ℝ)*(50/21) ∧ (k:ℝ)*(50/21) ≤ X+7 := by
  refine ⟨?_,by linarith only [u]⟩
  rcases le_total k n with h|h
  · rw [Nat.cast_sub h]
    linarith only [l,g]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  positivity

end CollatzConjecture.Ceiling.RankFibreBudget
