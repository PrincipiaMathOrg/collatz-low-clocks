import Collatz.Community.Ledger.MinimumTraceInflow
import Collatz.Community.Ledger.FiniteTritFloor
import Collatz.Community.Ledger.TritTableDrawdown
import Collatz.Community.Ledger.TritMixingPowers
import Collatz.Community.Ledger.FeeAgreementBounds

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
# One finite trit table for every sufficiently late eligible cut

For opening L and closing j, take any cut 2^L <= N <= 2^j.
Write I_k for the sum of h_k(x)/x over N <= x < 2N entering
a vertex below N whose free label is one of the eligible paid
minima. Choose 2N <= 3^t. For s,m >= 1 we have, simultaneously,

  c C_{L,j} <= I_{s+m} + B/m + D_p t/(s^p m).

Use the project's mixing estimate of order p, the trit law of
jtsonis, the positive integer floor, and the component induction.
Average across m consecutive trit depths before discarding signed
terms. Each odd input can cost its positive drawdown only once.
On the old period use TritTableDrawdown. On each later shell
compare to the first-fit depth plus a summable envelope.
The conditional floor in FiniteTritFloor concentrates the final
inflow on the single last table.

With p any fixed positive integer take m=s and 2N <= 3^(s^p).
If the agreement obstruction eta is positive, every sufficiently
late opening L and trit parameter s give I_{2s} >= c_p eta^10
uniformly in j and N (tangelo_all_gap). Conversely an arbitrarily
small value at arbitrarily late choices suffices for both open
steps (tangelo_all). Obtaining this upper estimate remains open.

Thanks to Matthew Hart for a separate count via L14134, to Sonata
for the +5 control, and to Fugue for checking the limiting cut.
-/

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


/-- Weight of an input before the trit spent at an odd step. -/
noncomputable def guavaInput (k x : ℕ) :=
  if Odd x then hRow k x else hRow (k+1) x

lemma guava_inputs (k : ℕ) (l : 2*y < N) :
    pushAt T factor (guavaInput k) N y = hRow (k+1) y := by
  have v : ¬Odd (2*y) := Nat.not_odd_iff_even.mpr (even_two_mul _)
  have f := finite_recursion k y
  rw [rowNet] at f
  rw [shift_inputs _ l,guavaInput,ite_eq_right v]
  by_cases q : y%3=2
  · rw [ite_eq_left q,guavaInput,ite_eq_left (input_relation q).2]
    rw [ite_eq_left q] at f
    linarith only [f]
  rw [ite_eq_right q] at f ⊢
  linarith only [f]

lemma guava_read (g : ∀ x ≥ N, F x = 0) (k : ℕ) :
    ∑ y ∈ range (2*N), F y * hRow (k+1) y =
      ∑ x ∈ range (2*N), F (T x) * (factor x * guavaInput k x) := by
  rw [← push_pair F T factor (guavaInput k) (2*N) N g]
  rw [finite_defect (g:=fun x => F x*hRow (k+1) x)
    (fun x u => by rw [g x u,zero_mul]) (by omega : N ≤ 2*N)]
  exact sum_congr rfl fun y m => by rw [guava_inputs k (by have := mem_range.mp m;omega : 2*y<2*N)]

lemma guava_pay (g : ∀ x ≥ N, F x = 0) (d : ∀ x, 0 ≤ F x) (k : ℕ) :
    (∑ x ∈ range (2*N), (F x - F (T x)) * hRow (k+1) x) ≤
      ∑ x ∈ range (2*N), F (T x) * (rowOdd k x - rowOdd (k+1) x) := by
  simp only [sub_mul,sum_sub_distrib,guava_read g]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (d _)
  have t : factor x * guavaInput k x ≤ guavaInput k x :=
    mul_le_of_le_one_left (by unfold guavaInput;split <;> exact h_row_nn ..) (factor_le _)
  unfold guavaInput rowOdd at *
  by_cases o : Odd x <;> simp only [o,ite_true,ite_false] at t ⊢ <;> linarith only [t]

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


/-- Average m consecutive finite weights. -/
noncomputable def guavaWeight (s m x : ℕ) :=
  ∑ i ∈ range m, hRow (s+i+1) x

lemma guava_nn (s m x : ℕ) : 0 ≤ guavaWeight s m x :=
  sum_nonneg fun _ _ => h_row_nn ..

lemma guava_raw (s m x : ℕ) :
    rowOdd s x - rowOdd (s+m) x ≤ ebbRaw s (fun _ => m) x := by
  by_cases o : Odd x
  · rw [rowOdd,rowOdd,ite_eq_left o,ite_eq_left o,hRow,hRow,← sub_div,
      ebbRaw,ite_eq_left o]
    exact le_max_left ..
  simp [rowOdd,o,ebbRaw]

lemma guava_raw_nn (s m x : ℕ) : 0 ≤ ebbRaw s (fun _ => m) x := by
  unfold ebbRaw
  split
  · exact le_max_right ..
  exact le_rfl

theorem guava_flow (g : ∀ x ≥ N, F x = 0) (d : ∀ x, 0 ≤ F x) (s m : ℕ) :
    (∑ x ∈ range (2*N), (F x - F (T x)) * guavaWeight s m x) ≤
      ∑ x ∈ range (2*N), F (T x) * ebbRaw s (fun _ => m) x := by
  have t := sum_le_sum (s:=range m) (fun i _ => guava_pay g d (s+i))
  rw [sum_comm] at t
  simp only [← mul_sum] at t
  refine t.trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (d _)
  have f := sum_range_sub' (fun i => rowOdd (s+i) x) m
  simp only [← add_assoc,add_zero] at f
  rw [f]
  exact guava_raw s m x

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


/-- The selected incoming edges, plus the loss in the odd trit row
charged to a single destination label. -/
noncomputable def guavaCharge (N j s m a : ℕ) :=
  ∑ x ∈ range (2*N), (flag (PomeloIn N j x a) * guavaWeight s m x +
    flag (cardamomRoot j (T x) = a) * ebbRaw s (fun _ => m) x)

theorem guava_cone (v : N ≤ 2^j) (l : 0 < j) (b : p < 2*N) (h : T p < N)
    (u : cardamomRoot j (T p) = a) (e : ¬ShortcutSparsity.Returns p) (s m : ℕ) :
    guavaWeight s m p ≤ guavaCharge N j s m a := by
  let F := fun x => flag (PomeloCone N j a (T p) x)
  have f : ∀ x ≥ N, F x = 0 := fun _ g => flag_no (fun d => d.1.not_ge g)
  have t := guava_flow f (fun _ => (flag_bounds _).1) s m
  have q : ∑ x ∈ range (2*N), flag (x=p) * guavaWeight s m x = guavaWeight s m p := by
    rw [sum_eq_single_of_mem p (mem_range.mpr b) (fun x _ m => by rw [flag_no m,zero_mul]),
      flag_yes rfl,one_mul]
  have r : ∑ x ∈ range (2*N), flag (x=p)*guavaWeight s m x ≤
      ∑ x ∈ range (2*N), (flag (PomeloIn N j x a)*guavaWeight s m x +
        (F x - F (T x))*guavaWeight s m x) := by
    refine sum_le_sum fun x _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (guava_nn ..)
    have k : flag (x=p) + (F (T x) - F x) ≤ flag (PomeloIn N j x a) :=
      pomelo_point v l h u e x
    linarith only [k]
  rw [q,sum_add_distrib] at r
  rw [guavaCharge,sum_add_distrib]
  refine r.trans (add_le_add le_rfl (t.trans (sum_le_sum fun x _ => ?_)))
  apply mul_le_mul_of_nonneg_right _ (guava_raw_nn ..)
  by_cases a₀ : PomeloCone N j a (T p) (T x)
  · rw [flag_yes a₀.2.1]
    exact (flag_bounds _).2
  rw [show F (T x) = 0 from flag_no a₀]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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

lemma guava_twin (i r : ℕ) (v : N ≤ 2^j) (l : 0 < j) (b : 0 < n)
    (h : 9*n ≤ N) (u : cardamomRoot j (9*n-1) = a) :
    ∃ p, ¬3 ∣ p ∧ p < 18*n ∧ guavaWeight i r p ≤ guavaCharge N j i r a := by
  have g : T (6*n-1) = 9*n-1 := by
    have := T_odd (show Odd (6*n-1) by rw [Nat.odd_iff];omega)
    omega
  have e : T (2*(9*n-1)) = 9*n-1 := T_even _
  by_cases w : ShortcutSparsity.Returns (6*n-1)
  · have f : ¬ShortcutSparsity.Returns (2*(9*n-1)) := by
      intro r
      have := ShortcutSparsity.returns_inj w r (g.trans e.symm)
      omega
    exact ⟨_,by omega,by omega,guava_cone v l (by omega) (by omega)
      (by rw [e];exact u) f i r⟩
  exact ⟨_,by omega,by omega,guava_cone v l (by omega) (by omega)
    (by rw [g];exact u) w i r⟩

lemma guava_one (i r : ℕ) (s : L ≤ j) (h : 2^L ≤ N) (v : N ≤ 2^j)
    (c : ∀ y : ℕ, ¬3 ∣ y → C ≤ guavaWeight i r y * y)
    (m : a ∈ cardamomClasses L j) :
    C/18 * cardamomFee a ≤ guavaCharge N j i r a := by
  obtain ⟨l,w,f⟩ := (cardamom_spec s).mp m
  let n := (a+1)/4
  have q : 4*n = a+1 := (cardamom_first s l w f).2
  have b : 0 < n := by omega
  have r₁ : 9*n ≤ 2^L := by omega
  have g := cardamom_nine s b r₁
  rw [q,Nat.add_sub_cancel,w] at g
  have t : 0 < j := by
    by_contra! e
    rw [show j=0 by omega,pow_zero] at v
    omega
  obtain ⟨p,o,k,z⟩ := guava_twin i r v t b (r₁.trans h) g.symm
  have d₀ : (p:ℝ) ≤ 18*n := by exact_mod_cast k.le
  have e : 4*(n:ℝ) = (a:ℝ)+1 := by exact_mod_cast q
  have d := (c p o).trans (mul_le_mul_of_nonneg_left d₀ (guava_nn ..))
  refine le_trans ?_ z
  rw [cardamomFee,← e]
  have bn : (0:ℝ) < n := by exact_mod_cast b
  field_simp
  linarith only [d]

lemma guava_floor (d : 0 < C) (f : ∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y)
    (s m y : ℕ) (u : ¬3 ∣ y) :
    (m:ℝ)*C ≤ guavaWeight s m y * y := by
  have t : 0 < y := by omega
  rw [guavaWeight,sum_mul]
  have z : (m:ℝ)*C = ∑ _i ∈ range m, C := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [z]
  apply sum_le_sum
  intro i _
  rw [hRow,div_mul_cancel₀ _ (by positivity)]
  exact (quince_floor d).mp f _ _ (by omega) u

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


def GuavaEligible (N j x : ℕ) (S : Finset ℕ) :=
  N ≤ x ∧ T x < N ∧ cardamomRoot j (T x) ∈ S

noncomputable def guavaCut (N j k : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ range (2*N), flag (GuavaEligible N j x S) * hRow k x

lemma guava_collect (N j x : ℕ) (S : Finset ℕ) :
    ∑ a ∈ S, flag (PomeloIn N j x a) = flag (GuavaEligible N j x S) := by
  by_cases b : GuavaEligible N j x S
  · rw [sum_eq_single_of_mem _ b.2.2,flag_yes b,
      flag_yes (show PomeloIn N j x (cardamomRoot j (T x)) from ⟨b.1,b.2.1,rfl⟩)]
    intro a _ h
    exact flag_no (fun g => h g.2.2.symm)
  rw [flag_no b]
  exact sum_eq_zero fun a ha =>
    flag_no (fun g => b ⟨g.1,g.2.1,g.2.2.symm ▸ ha⟩)

lemma guava_labels (z : ℕ) (S : Finset ℕ) :
    ∑ a ∈ S, flag (z = a) ≤ 1 := by
  by_cases v : z ∈ S
  · rw [sum_eq_single_of_mem _ v (fun a _ g => flag_no g.symm),flag_yes rfl]
  rw [sum_eq_zero (fun a ha => flag_no (show z ≠ a from fun g => v (g.symm ▸ ha)))]
  exact zero_le_one

lemma guava_collapse (p : 0 < C) (f : ∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y)
    (s m x : ℕ) :
    C * guavaWeight s m x ≤ (m:ℝ) * hRow (s+m) x := by
  rw [guavaWeight,mul_sum,show (m:ℝ) * hRow (s+m) x = ∑ _i ∈ range m, hRow (s+m) x by
    rw [sum_const,card_range,nsmul_eq_mul]]
  apply sum_le_sum
  intro i e
  have t := mem_range.mp e
  rw [hRow,hRow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((lychee_refine p).mp f _ _ _ (by omega) (by omega))
    (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


theorem guava_part (p : 0 < C) (f : ∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y)
    (s m N j : ℕ) (S : Finset ℕ) :
    C * (∑ a ∈ S, guavaCharge N j s m a) ≤
      (m:ℝ) * guavaCut N j (s+m) S +
      C * (∑ x ∈ range (2*N), ebbRaw s (fun _ => m) x) := by
  unfold guavaCharge guavaCut
  rw [sum_comm,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [sum_add_distrib,← sum_mul,← sum_mul,guava_collect,mul_add]
  apply add_le_add
  · rw [mul_left_comm C,mul_left_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_left (guava_collapse p f s m x) (flag_bounds _).1
  apply mul_le_mul_of_nonneg_left _ p.le
  exact mul_le_of_le_one_left (guava_raw_nn ..) (guava_labels ..)

theorem guava_cut (p : 0 < C) (f : ∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y)
    (u : L ≤ j) (l : 2^L ≤ N) (t : N ≤ 2^j) (s m : ℕ) :
    C * ((m:ℝ)*C/18 * cardamomC L j) ≤
      (m:ℝ) * guavaCut N j (s+m) (cardamomClasses L j) +
      C * (∑ x ∈ range (2*N), ebbRaw s (fun _ => m) x) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ p.le) (guava_part p f s m N j _)
  rw [cardamom_sum u,mul_sum]
  exact sum_le_sum fun _ b => guava_one s m u l t (guava_floor p f s m) b

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


def PapayaMix (p : ℕ) (C : ℝ) :=
  ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    ∑ y ∈ range (3^n), |h n y - h m y| ≤ (3:ℝ)^n * (C / (m:ℝ)^p)

def PapayaBill (w : ℕ → ℝ) :=
  (∀ y, 0 ≤ w y) ∧ ∀ y i, TaoDensity.H y - shiftedH i y ≤ w y

lemma papaya_mix (d : 0 < C) (g : PapayaMix p C) (l : 1 ≤ s)
    (u : s ≤ r) (v : r ≤ t+1) :
    ∑ y ∈ Ico (3^t) (3^(t+1)), |hRow (t+1) y - hRow r y| ≤
      3 * (C / (s:ℝ)^p) := by
  let f (y : ℕ) := |h (t+1) y - h r y|
  have e : ∑ y ∈ Ico (3^t) (3^(t+1)), f y ≤
      (3:ℝ)^(t+1) * (C / (r:ℝ)^p) :=
    (sum_le_sum_of_subset_of_nonneg (show Ico (3^t) (3^(t+1)) ⊆ range (3^(t+1)) from fun _ h => mem_range.mpr (mem_Ico.mp h).2)
      (fun y _ _ => show 0 ≤ f y from abs_nonneg _)).trans (g r _ (l.trans u) v)
  have a : ∑ y ∈ Ico (3^t) (3^(t+1)), |hRow (t+1) y - hRow r y| ≤
      (∑ y ∈ Ico (3^t) (3^(t+1)), f y) / (3:ℝ)^t := by
    rw [sum_div]
    refine sum_le_sum fun y h₁ => ?_
    have b : (3:ℝ)^t ≤ y := by exact_mod_cast (mem_Ico.mp h₁).1
    rw [hRow,hRow,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ y from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) b
  refine a.trans ((div_le_div_of_nonneg_right e (by positivity)).trans ?_)
  rw [pow_succ, mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  gcongr

lemma papaya_base (b : PapayaBill w) (g : 3^t ≤ y) (a : y < 3^(t+1)) (k : ℕ) :
    hRow (min k (t+1)) y - hRow k y ≤ w y := by
  rcases le_total k (t+1) with u|u
  · rw [min_eq_left u,sub_self]
    exact b.1 _
  have f : kk y = t+1 := by rw [kk,shell_kk g a]
  have c := b.2 y (k-(t+1))
  rw [TaoDensity.H,shiftedH,f,Nat.add_sub_of_le u] at c
  rw [min_eq_right u]
  exact c

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


lemma papaya_local (b : PapayaBill w) (g : 3^t ≤ y) (a : y < 3^(t+1)) (s m : ℕ) :
    ebbRaw s (fun _ => m) y ≤ (|hRow (t+1) y - hRow s y| +
      |hRow (t+1) y - hRow (min (s+m) (t+1)) y|) + w y := by
  have n := b.1 y
  have c := papaya_base b g a (s+m)
  rw [ebbRaw]
  split
  · rw [sub_div]
    refine max_le ?_ (by positivity)
    change hRow s y - hRow (s+m) y ≤ _
    linarith only [c,neg_le_abs (hRow (t+1) y - hRow s y),
      le_abs_self (hRow (t+1) y - hRow (min (s+m) (t+1)) y)]
  positivity

lemma papaya_band (d : 0 < C) (g : PapayaMix p C) (b : PapayaBill w)
    (l : 1 ≤ s) (a : s ≤ t) (m : ℕ) :
    ∑ y ∈ Ico (3^t) (3^(t+1)), ebbRaw s (fun _ => m) y ≤
      6 * (C/(s:ℝ)^p) + ∑ y ∈ Ico (3^t) (3^(t+1)), w y := by
  refine (sum_le_sum fun y h₁ => papaya_local b (mem_Ico.mp h₁).1 (mem_Ico.mp h₁).2 s m).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add ((add_le_add (papaya_mix d g l (le_refl s) (by omega))
    (papaya_mix d g l (le_min (Nat.le_add_right s m) (by omega)) (min_le_right ..))).trans_eq
      (by ring)) le_rfl

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


lemma papaya_sum (d : 0 < C) (g : PapayaMix p C) (b : PapayaBill w)
    (l : 1 ≤ s) (m t : ℕ) :
    ∑ y ∈ range (3^t), ebbRaw s (fun _ => m) y ≤
      ebbCap + t * (6 * (C/(s:ℝ)^p)) + ∑ y ∈ range (3^t), w y := by
  induction t with
  | zero =>
    have h := (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.pow_le_pow_right (n:=3) (by decide) (Nat.zero_le s)))
      (fun y _ _ => guava_raw_nn s m y)).trans (ebb_raw s (fun _ => m))
    simpa only [Nat.cast_zero,zero_mul,add_zero] using
      h.trans (le_add_of_nonneg_right (sum_nonneg
        (fun y (_ : y ∈ range (3^0)) => b.1 y)))
  | succ t ih =>
    by_cases v : s ≤ t
    · have a := Nat.pow_le_pow_right (n:=3) (by decide) (Nat.le_succ t)
      rw [← sum_range_add_sum_Ico _ a,← sum_range_add_sum_Ico w a,Nat.cast_succ]
      exact (add_le_add ih (papaya_band d g b l v m)).trans_eq (by ring)
    have h := (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.pow_le_pow_right (n:=3) (by decide) (show t+1 ≤ s by omega)))
      (fun y _ _ => guava_raw_nn s m y)).trans (ebb_raw s (fun _ => m))
    exact h.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (sum_nonneg fun y _ => b.1 y)))

theorem papaya_total (d : 0 < C) (g : PapayaMix p C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s m N t : ℕ}, 1 ≤ s → N ≤ 3^t →
      ∑ y ∈ range N, ebbRaw s (fun _ => m) y ≤ B + 6*C*t/(s:ℝ)^p := by
  obtain ⟨w,z,a,q⟩ := reef_uniform
  have b : PapayaBill w := ⟨a,fun y i => (q y i).1⟩
  refine ⟨ebbCap + ∑' y, w y,add_nonneg ebb_cap_nn (tsum_nonneg a),?_⟩
  intro s m N t l v
  refine (sum_le_sum_of_subset_of_nonneg (range_mono v)
    (fun y _ _ => guava_raw_nn s m y)).trans ?_
  refine (papaya_sum d g b l m t).trans ?_
  exact (add_le_add le_rfl (z.sum_le_tsum _ (fun y _ => a y))).trans_eq (by ring)

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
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


/-- A single finite trit table pays for the full old demand, apart
from an absolute charge divided by the averaging length and a mixing
cost linear in the number of ternary shells. -/
theorem papaya_bound (d : 0 < C) (g : PapayaMix p C) :
    ∃ c B D : ℝ, 0 < c ∧ 0 ≤ B ∧ 0 < D ∧
      ∀ {L j N t s m : ℕ}, L ≤ j → 2^L ≤ N → N ≤ 2^j → 2*N ≤ 3^t →
        1 ≤ s → 1 ≤ m →
      c * cardamomC L j ≤ guavaCut N j (s+m) (cardamomClasses L j) +
        B/m + D*t/((s:ℝ)^p*m) := by
  obtain ⟨c,l,f⟩ := unit_trace_floor
  obtain ⟨B,b,e⟩ := papaya_total d g
  refine ⟨c*c/18,c*B,c*6*C,by positivity,by positivity,by positivity,?_⟩
  intro L j N t s m u a v q h k
  have n : (0:ℝ) < m := by exact_mod_cast k
  have o : (0:ℝ) < s := by exact_mod_cast h
  have w := (guava_cut l f u a v s m).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (e (m:=m) h q) l.le))
  apply le_of_mul_le_mul_left _ n
  refine le_trans (le_trans (le_of_eq ?_) w) (le_of_eq ?_)
  · ring
  field_simp
  ring

theorem papaya_six :
    ∃ c B D : ℝ, 0 < c ∧ 0 ≤ B ∧ 0 < D ∧
      ∀ {L j N t s : ℕ}, L ≤ j → 2^L ≤ N → N ≤ 2^j → 2*N ≤ 3^t →
        1 ≤ s →
      c * cardamomC L j ≤ guavaCut N j (2*s) (cardamomClasses L j) +
        B/s + D*t/(s:ℝ)^7 := by
  obtain ⟨C,d,g⟩ := h_osc
  obtain ⟨c,B,D,l,b,t,z⟩ := papaya_bound d (show PapayaMix 6 C from g)
  refine ⟨c,B,D,l,b,t,?_⟩
  intro L j N t s u a v q h
  rw [two_mul,pow_succ]
  exact z u a v q h h

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open CommonOrbitPower BulkComponentLaw PermanentComponentFees FeeAgreementBounds
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- Only the number of complete ternary shells matters. At a given
depth s, even a cutoff as large as 3^(s^p)/2 is permitted. -/
theorem tangelo_window (d : 0 < C) (g : PapayaMix p C) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ {L j N s : ℕ},
      L ≤ j → 2^L ≤ N → N ≤ 2^j → 2*N ≤ 3^(s^p) → 1 ≤ s →
      c * caperPartial L ≤ guavaCut N j (2*s) (cardamomClasses L j) + B/s := by
  obtain ⟨c,B,D,l,b,t,z⟩ := papaya_bound d g
  refine ⟨c,B+D,l,by positivity,?_⟩
  intro L j N s u a v q h
  have n : (0:ℝ) < s := by exact_mod_cast h
  rw [two_mul,add_div,← add_assoc]
  refine (mul_le_mul_of_nonneg_left (caper_keep u) l.le).trans
    ((z u a v q h h).trans_eq ?_)
  rw [Nat.cast_pow]
  field_simp

lemma tangelo_zero (q : ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1)
    (L : ℕ) :
    ∀ᶠ j in atTop, cardamomClasses L j = ∅ := by
  have t : ∀ᶠ j in atTop, ∀ a ∈ range (2^L), cardamomRoot j a = ridgeRoot a :=
    (eventually_all_finset _).mpr fun a _ => caper_stable a
  filter_upwards [t,eventually_ge_atTop L] with j v s
  apply eq_empty_of_forall_notMem
  intro a e
  obtain ⟨l,r,h⟩ := (cardamom_spec s).mp e
  have f := (chicory_central a).mpr (q a (by omega))
  have := v a (mem_range.mpr (by omega))
  omega

lemma tangelo_empty (N j k : ℕ) : guavaCut N j k ∅ = 0 := by
  exact sum_eq_zero fun x _ => by
    rw [FourthLevelFlux.flag_no (show ¬GuavaEligible N j x ∅ from fun e => notMem_empty _ e.2.2),zero_mul]

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open CommonOrbitPower BulkComponentLaw PermanentComponentFees FeeAgreementBounds
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- If the agreement obstruction is positive, every sufficiently late
cut sees at least a constant times its tenth power. -/
theorem tangelo_gap (d : 0 < C) (g : PapayaMix p C) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : (Set ℕ → Prop) → ℝ, CommonLaw μ → 0 < obstruction μ →
      ∃ R : ℕ, ∀ {L j N s : ℕ}, R ≤ L → R ≤ s → L ≤ j →
        2^L ≤ N → N ≤ 2^j → 2*N ≤ 3^(s^p) →
        c * obstruction μ ^ 10 ≤ guavaCut N j (2*s) (cardamomClasses L j) := by
  obtain ⟨c,B,l,b,z⟩ := tangelo_window d g
  obtain ⟨A,t,v⟩ := chicory_right
  refine ⟨c/(4*A),by positivity,?_⟩
  intro μ u o
  have a := v μ u
  have h : 0 < caperLimit := pos_of_mul_pos_right ((pow_pos o 10).trans_le a) t.le
  obtain ⟨R,e⟩ := eventually_atTop.mp
    (caper_limit.eventually (lt_mem_nhds (half_lt_self h)))
  have f : Tendsto (fun s : ℕ => B/(s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,w⟩ := eventually_atTop.mp (f.eventually
    (gt_mem_nhds (by positivity : 0 < c*caperLimit/4)))
  refine ⟨R+M+1,?_⟩
  intro L j N s i k r q y x
  have m := mul_le_mul_of_nonneg_left (e L (by omega)).le l.le
  have n := w s (by omega)
  have f := z r q y x (by omega)
  refine le_trans (b:=c*caperLimit/4) ?_ (by linarith only [m,n,f])
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a l.le]

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open CommonOrbitPower BulkComponentLaw PermanentComponentFees FeeAgreementBounds
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


def TangeloSmall (p : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
    ∃ L j N s : ℕ, R ≤ L ∧ R ≤ s ∧ L ≤ j ∧ 2^L ≤ N ∧ N ≤ 2^j ∧
      2*N ≤ 3^(s^p) ∧ guavaCut N j (2*s) (cardamomClasses L j) < ε

theorem tangelo_test (l : 0 < p) (d : 0 < C) (g : PapayaMix p C) :
    TangeloSmall p ↔ ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · intro h
    obtain ⟨μ,u⟩ := common_law
    rw [← obstruction_zero_iff u]
    by_contra v
    have o := lt_of_le_of_ne (obstruction_nonneg u) (Ne.symm v)
    obtain ⟨c,b,t⟩ := tangelo_gap d g
    obtain ⟨R,e⟩ := t μ u o
    obtain ⟨L,j,N,s,i,k,r,q,y,x,a⟩ := h _ (show 0 < c * obstruction μ ^ 10 by positivity) R
    exact a.not_ge (e i k r q y x)
  intro h ε z R
  obtain ⟨j,w,u⟩ := ((tangelo_zero h R).and (eventually_ge_atTop R)).exists
  refine ⟨R,j,2^R,R+1,le_rfl,by omega,u,le_rfl,Nat.pow_le_pow_right (by decide) u,?_,?_⟩
  · rw [← pow_succ']
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow l.ne' _))
  rwa [w,tangelo_empty]

end CollatzConjecture.Ceiling.OneTableInflow

namespace CollatzConjecture.Ceiling.OneTableInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor RayAccounting CallerMinimumCharge MinimumTraceInflow FiniteTritFloor TritTableDrawdown SparseTritDeficit TritMixingPowers
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open CommonOrbitPower BulkComponentLaw PermanentComponentFees FeeAgreementBounds
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

theorem tangelo_all (p : ℕ) (l : 0 < p) :
    TangeloSmall p ↔ ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨C,d,g⟩ := h_all p l
  exact tangelo_test l d g

theorem tangelo_all_gap (p : ℕ) (l : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : (Set ℕ → Prop) → ℝ, CommonLaw μ → 0 < obstruction μ →
      ∃ R : ℕ, ∀ {L j N s : ℕ}, R ≤ L → R ≤ s → L ≤ j →
        2^L ≤ N → N ≤ 2^j → 2*N ≤ 3^(s^p) →
        c * obstruction μ ^ 10 ≤ guavaCut N j (2*s) (cardamomClasses L j) := by
  obtain ⟨C,d,g⟩ := h_all p l
  exact tangelo_gap d (show PapayaMix p C from g)

end CollatzConjecture.Ceiling.OneTableInflow
