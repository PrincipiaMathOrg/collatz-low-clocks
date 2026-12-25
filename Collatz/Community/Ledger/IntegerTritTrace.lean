import Collatz.Community.Ledger.FourthLevelFlux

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
# Convergence and harmonicity of the trit tables at every positive integer

Compare the integer trace in Matthew Hart's n-d9bdcaa9fd, item (11),
the return argument of Anton Shakov (n-1ec045a3e0, n-5ab4c5c09d),
and uimspeedrun's n-bb2d6c87b3. We use the community shortcut map,
the normalization of jtsonis's TaoNaturalDensity and InvariantDensity
and a discounted first return to the upper half of each trit interval.

* integer_variation: the absolute differences at each return coordinate
  are summable over all extra trit depths.
* positive_integer_trace: at every positive integer y, h n y converges
  to rootValue y times y, denoted traceValue y.
* root_harmonic: rootValue is harmonic for transport by the actual
  shortcut parent map with factor x = 3x/(3x+1) on odd sources.
* envelope_summable: even the supremum over all extra depths has a
  summable majorant after multiplication by 1-factor.
* trace_total: sum of traceCost plus the surviving signed term equals
  (1/2) log(4/3). This identity alone makes no claim on its sign.

The countable rearrangements are on summable *differences* or losses.
No absolute summability of the original potential is used.
-/

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Bound the added-one term shell by shell, using odd input x

If 2y=3x+1, the contribution is H(x)/(3x+1).
-/

def eligible (P : ℕ → Prop) (x : ℕ) := x%2 = 1 ∧ ¬ 3 ∣ x ∧ P x

noncomputable def packet (P : ℕ → Prop) (L : ℕ) :=
  (Ico (3^L) (3^(L+1))).filter (eligible P)

noncomputable def payment (x : ℕ) : ℝ := TaoDensity.H x / (3*(x:ℝ)+1)

lemma payment_nonneg (x : ℕ) : 0 ≤ payment x := div_nonneg (H_nonneg x) (by positivity)

variable {P : ℕ → Prop} {L : ℕ}

lemma packet_bound (x : ℕ) (m : x ∈ packet P L) :
    payment x ≤ h (L+1) x / (3 * ((3:ℝ)^L)^2) := by
  have r := mem_Ico.mp (mem_filter.mp m).1
  have a : (3:ℝ)^L ≤ x := by exact_mod_cast r.1
  rw [payment,TaoDensity.H,kk,shell_kk r.1 r.2,div_div]
  refine div_le_div_of_nonneg_left (h_nonneg _ _) (by positivity) ?_
  nlinarith [pow_le_pow_left₀ (by positivity) a 2]

/-- At every label, without any inverse density estimate. -/
theorem absolute_packet (P : ℕ → Prop) (L : ℕ) :
    ∑ x ∈ packet P L, payment x ≤ (1/3:ℝ)^L := by
  have u : packet P L ⊆ range (3^(L+1)) :=
    fun _ m => mem_range.mpr (mem_Ico.mp (mem_filter.mp m).1).2
  refine (sum_le_sum (packet_bound (P:=P) (L:=L))).trans ?_
  rw [← sum_div]
  have e := sum_le_sum_of_subset_of_nonneg (f:=h (L+1)) u (fun _ _ _ => h_nonneg ..)
  rw [h_sum] at e
  refine (div_le_div_of_nonneg_right e (by positivity : 0 ≤ 3*((3:ℝ)^L)^2)).trans_eq ?_
  rw [pow_succ,div_pow,one_pow]
  field_simp

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def inputAt (y : ℕ) := (2*y-1)/3

noncomputable def eligibleSum (P : ℕ → Prop) (N : ℕ) :=
  ∑ x ∈ (range N).filter (eligible P), payment x

variable {P : ℕ → Prop} {L : ℕ}

lemma input_relation (a : y%3=2) : 2*y=3*inputAt y+1 ∧ Odd (inputAt y) := by
  rw [Nat.odd_iff,inputAt]
  omega

lemma no_payment (c : 3 ∣ x) : payment x = 0 := by
  simp [payment,TaoDensity.H,kk,h_three _ _ c]

lemma at_input (e : ∀ x, P (T x) ↔ P x) (y : ℕ) :
    flag (P y)*unitGain y =
    if y%3=2 ∧ eligible P (inputAt y) then payment (inputAt y) else 0 := by
  by_cases a : y%3=2
  · obtain ⟨u,v⟩ := input_relation a
    have d := Nat.odd_iff.mp v
    have q : P y ↔ P (inputAt y) := (by
      have m := (to_gate (inputAt y) y).mpr (Or.inr ⟨a,rfl⟩)
      simpa only [m] using e (inputAt y))
    have r : 2*(y:ℝ) = 3*(inputAt y:ℝ)+1 := by exact_mod_cast u
    rw [unitGain,ite_eq_left a,r,q]
    change flag (P (inputAt y)) * payment (inputAt y) = _
    by_cases c : 3 ∣ inputAt y
    · simp [eligible,c,no_payment c]
    by_cases h : P (inputAt y) <;> simp [eligible,c,a,d,h,flag]
  simp [unitGain,a]

lemma pay_inputs (e : ∀ x, P (T x) ↔ P x) (N : ℕ) :
    ∑ y ∈ range N, flag (P y)*unitGain y ≤ eligibleSum P N := by
  let s := (range N).filter (fun y => y%3=2 ∧ eligible P (inputAt y))
  have g : Set.InjOn inputAt s := by
    intro x h y k r
    have a := (input_relation (mem_filter.mp h).2.1).1
    have b := (input_relation (mem_filter.mp k).2.1).1
    omega
  have v : s.image inputAt ⊆ (range N).filter (eligible P) := by
    intro x m
    obtain ⟨y,h,rfl⟩ := mem_image.mp m
    obtain ⟨l,r,p⟩ := mem_filter.mp h
    have := (input_relation r).1
    have := mem_range.mp l
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩
  simp_rw [at_input e]
  rw [← sum_filter]
  exact (sum_image g (f:=payment)).symm.trans_le
    (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => payment_nonneg _))

lemma eligible_mono (P : ℕ → Prop) : Monotone (eligibleSum P) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono h))
    (fun _ _ _ => payment_nonneg _)

lemma eligible_next (P : ℕ → Prop) (L : ℕ) :
    eligibleSum P (3^(L+1)) = eligibleSum P (3^L) + ∑ x ∈ packet P L, payment x := by
  simp only [eligibleSum,packet,sum_filter]
  rw [sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ L))]

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {P : ℕ → Prop} {L : ℕ} {a : ℕ → ℝ}

lemma eligible_telescope (e : ∀ i ≥ L, ∑ x ∈ packet P i, payment x ≤ a i - a (i+1))
    (j : ℕ) : eligibleSum P (3^(L+j)) + a (L+j) ≤ eligibleSum P (3^L) + a L := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc,eligible_next]
    linarith [e (L+j) (by omega)]

lemma gain_telescope (u : ∀ x, P (T x) ↔ P x) (t : ∀ i, 0 ≤ a i)
    (e : ∀ i ≥ L, ∑ x ∈ packet P i, payment x ≤ a i - a (i+1)) (N : ℕ) :
    ∑ y ∈ range N, flag (P y)*unitGain y ≤ eligibleSum P (3^L) + a L := by
  have g : N ≤ 3^(L+N) := by
    have d : ∀ i : ℕ, i < 3^i := by
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [pow_succ];omega
    exact (show N ≤ L+N by omega).trans (d _).le
  exact (pay_inputs u N).trans ((eligible_mono P g).trans
    ((le_add_of_nonneg_right (t _)).trans (eligible_telescope e N)))

theorem gain_abs (u : ∀ x, P (T x) ↔ P x) (L N : ℕ) :
    ∑ y ∈ range N, flag (P y)*unitGain y ≤ eligibleSum P (3^L) + 3/2*(1/3:ℝ)^L := by
  refine gain_telescope (a:=fun i => 3/2*(1/3:ℝ)^i) u (fun _ => by positivity) ?_ N
  intro i _
  refine (absolute_packet P i).trans_eq ?_
  rw [pow_succ]
  ring

theorem gain_sum : Summable unitGain := by
  apply summable_of_sum_range_le unitGain_nonneg
    (c:=eligibleSum (fun _ => True) (3^0) + 3/2*(1/3:ℝ)^0)
  intro n
  simpa only [flag_yes trivial,one_mul] using
    gain_abs (P:=fun _ => True) (fun _ => Iff.rfl) 0 n

theorem change_sum : Summable changeAt := by
  have q : changeAt = fun y => supply y - unitGain y := by
    funext y
    rw [source_split,add_sub_cancel_right]
  rw [q]
  exact supply_summable.sub gain_sum

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma h_reduce (k x : ℕ) : h k (x % 3^k) = h k x := by
  apply h_congr
  rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_mod]

/-!
## Extend the finite-period recursion to every positive integer

This allows the *actual* predecessor at every stage, even when the
integer target is much larger than the current ternary modulus.
-/

theorem trit_step (j y : ℕ) :
    h (j+1) y = 1/2*h (j+1) (2*y) +
      if y%3=2 then 3/2*h j (inputAt y) else 0 := by
  let m := 3^(j+1)
  let a := y%m
  have g : a%3=y%3 := Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : j+1 ≠ 0))
  have s : h (j+1) (2*a) = h (j+1) (2*y) := by
    apply h_congr
    rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq]
    exact Nat.mul_mod_mod ..
  have r := h_exact j a (Nat.mod_lt _ (by dsimp [m];positivity))
  rw [s,g] at r
  have b : h (j+1) a = h (j+1) y := h_reduce ..
  rw [b] at r
  by_cases u : y%3=2
  · have c : h j ((2*a-1)/3) = h j (inputAt y) := by
      have l := (input_relation (g.trans u)).1
      have q := (input_relation u).1
      have w : y = a + 3^(j+1)*(y/m) := (Nat.mod_add_div y m).symm
      rw [pow_succ,mul_assoc] at w
      have f : inputAt y = (2*a-1)/3 + 3^j * (2*(y/m)) := by
        unfold inputAt at *
        rw [show 3^j * (2*(y/m)) = 2 * (3^j*(y/m)) by ring]
        rw [show 3^j * (3*(y/m)) = 3 * (3^j*(y/m)) by ring] at w
        omega
      apply h_congr
      rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,f,Nat.add_mul_mod_self_left]
    rw [c] at r
    exact r
  simpa only [ite_eq_right u] using r

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A section of the shortcut orbit

Keep the upper halves of the ternary intervals. At any positive
omitted state the next step belongs to the section.
-/

def High (x : ℕ) := 3^(kk x) ≤ 2*x

instance highDecidable (x : ℕ) : Decidable (High x) :=
  inferInstanceAs (Decidable (3^(kk x) ≤ 2*x))

lemma level_top (x : ℕ) : x < 3^(kk x) := Nat.lt_pow_succ_log_self (by decide) _

lemma high_pos (g : High x) : 0 < x := by
  by_contra! a
  exact (show 0 < 3^(kk x) by positivity).not_ge (g.trans (by omega))

lemma high_two (g : High x) : 2 ≤ x := by
  have t := high_pos g
  by_contra! a
  have h : x = 1 := by omega
  subst x
  exact (by decide : ¬High 1) g

lemma below_next (l : 0 < x) (q : ¬High x) : High (T x) := by
  have z := Nat.pow_log_le_self 3 l.ne'
  have r : 2*x < 3*(3^(Nat.log 3 x)) := by
    unfold High kk at q
    rw [pow_succ'] at q
    omega
  rcases Nat.even_or_odd x with ⟨y,e⟩|o
  · have s : T x = y := by rw [e,← two_mul,T_even]
    rw [s]
    have m := Nat.log_lt_of_lt_pow (by omega : y ≠ 0)
      (by omega : y < 3^(Nat.log 3 x))
    exact (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show kk y ≤ Nat.log 3 x from m)).trans (by omega)
  have f := T_odd o
  have b : T x < 3^(Nat.log 3 x+1) := by rw [pow_succ'];omega
  have h := Nat.log_lt_of_lt_pow (by omega : T x ≠ 0) b
  refine (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show kk (T x) ≤ Nat.log 3 x+1 from h)).trans ?_
  rw [pow_succ']
  omega

lemma t_pos (u : 0 < x) : 0 < T x := by
  have q := lower_clock x 1
  simp only [pow_one,Function.iterate_one] at q
  omega

def turn (x : ℕ) := if High (T x) then T x else T (T x)

lemma turn_high (u : 0 < x) : High (turn x) := by
  rw [turn]
  split
  · assumption
  exact below_next (t_pos u) ‹_›

lemma turn_zero : turn 0 = 0 := by
  have v : T 0 = 0 := rfl
  simp [turn,v]

lemma turn_clock (x : ℕ) :
    ∃ n : ℕ, (n=1 ∨ n=2) ∧ T^[n] x = turn x := by
  rw [turn]
  split
  · exact ⟨1,Or.inl rfl,rfl⟩
  exact ⟨2,Or.inr rfl,rfl⟩

lemma turn_lower (x : ℕ) : x ≤ 4*turn x := by
  obtain ⟨n,g,h⟩ := turn_clock x
  have p := lower_clock x n
  rw [h] at p
  exact p.trans (Nat.mul_le_mul_right _ (by rcases g with rfl|rfl <;> decide))

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Consecutive trit tables above the physical resolution
-/

noncomputable def factor (x : ℕ) : ℝ :=
  if Odd x then 3*(x:ℝ)/(3*x+1) else 1

noncomputable def turnFactor (x : ℕ) :=
  if High (T x) then factor x else factor x * factor (T x)

lemma factor_pos (x : ℕ) : 0 < factor x := by
  rw [factor]
  split
  · next o => have := o.pos;positivity
  norm_num

lemma factor_le (x : ℕ) : factor x ≤ 1 := by
  rw [factor]
  split
  · rw [div_le_iff₀ (by positivity)]
    linarith
  exact le_rfl

lemma turn_factor_pos (x : ℕ) : 0 < turnFactor x := by
  rw [turnFactor]
  split
  · exact factor_pos _
  exact mul_pos (factor_pos _) (factor_pos _)

lemma turn_factor_le (x : ℕ) : turnFactor x ≤ 1 := by
  rw [turnFactor]
  split
  · exact factor_le _
  exact (mul_le_of_le_one_right (factor_pos _).le (factor_le _)).trans (factor_le _)

noncomputable def shiftedH (j y : ℕ) := h (kk y+j) y / (y:ℝ)

noncomputable def onHalf (j y : ℕ) := if High y then shiftedH j y else 0

noncomputable def newTrit (j y : ℕ) := onHalf (j+1) y - onHalf j y

lemma newTrit_zero (y : ℕ) : newTrit 0 y = changeAt y := by
  by_cases a : High y
  · rw [newTrit,onHalf,onHalf,ite_eq_left a,ite_eq_left a,shiftedH,
      shiftedH,upper_half a,sub_div]
    rfl
  rw [newTrit,onHalf,onHalf,ite_eq_right a,ite_eq_right a,sub_self,lower_half (lt_of_not_ge a)]

lemma shift_nonneg (j y : ℕ) : 0 ≤ shiftedH j y :=
  div_nonneg (h_nonneg _ _) (by positivity)

lemma on_half_nonneg (j y : ℕ) : 0 ≤ onHalf j y := by
  unfold onHalf
  split
  · exact shift_nonneg _ _
  exact le_rfl

lemma newTrit_off (a : ¬High y) (j : ℕ) : newTrit j y = 0 := by
  simp [newTrit,onHalf,a]

lemma newTrit_first : Summable (newTrit 0) := by
  rw [funext newTrit_zero]
  exact change_sum

lemma even_factor (x : ℕ) : factor (2*x) = 1 := by simp [factor]

lemma input_factor (u : y%3=2) :
    factor (inputAt y) = 3*(inputAt y:ℝ)/(2*y) := by
  obtain ⟨q,o⟩ := input_relation u
  rw [factor,ite_eq_left o,show (2:ℝ)*y = 3*inputAt y+1 by exact_mod_cast q]

lemma upper_step (q : High y) : kk (2*y) = kk y + 1 := by
  have v := level_top y
  exact congrArg (· + 1) (Nat.log_eq_of_pow_le_of_lt_pow q (by rw [pow_succ];omega))

lemma lower_step (l : 0 < y) (q : ¬High y) : kk (2*y) = kk y := by
  have r := Nat.log_lt_of_lt_pow (by omega : 2*y ≠ 0) (lt_of_not_ge q : 2*y < 3^(kk y))
  have a := Nat.log_mono_right (b:=3) (by omega : y ≤ 2*y)
  unfold kk at *
  omega

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A finite matrix for a deterministic map with a bound on parents
-/

noncomputable def pieceTo (U : ℕ → ℕ) (g f : ℕ → ℝ) (y x : ℕ) :=
  if U x = y then g x*f x else 0

noncomputable def pushAt (U : ℕ → ℕ) (g f : ℕ → ℝ) (M y : ℕ) :=
  ∑ x ∈ range M, pieceTo U g f y x

variable {U : ℕ → ℕ} {g f : ℕ → ℝ}

lemma push_linear (h : ℕ → ℝ) (U : ℕ → ℕ) (g f : ℕ → ℝ) (M y : ℕ) :
    pushAt U g f M y - pushAt U g h M y = pushAt U g (fun x => f x-h x) M y := by
  rw [pushAt,pushAt,pushAt,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases q : U x = y <;> simp [pieceTo,q,mul_sub]

lemma push_pos (q : ∀ x, 0 ≤ g x) (t : ∀ x, 0 ≤ f x) (M y : ℕ) :
    0 ≤ pushAt U g f M y :=
  sum_nonneg fun x _ => by unfold pieceTo; split; exact mul_nonneg (q x) (t x);exact le_rfl

lemma push_single (p : ∀ x, 0 ≤ g x) (r : ∀ x, 0 ≤ f x)
    (s : x < M) : g x*f x ≤ pushAt U g f M (U x) := by
  have v : ∀ a ∈ range M, 0 ≤ pieceTo U g f (U x) a := by
    intro a _
    unfold pieceTo
    split
    · exact mul_nonneg (p a) (r a)
    exact le_rfl
  simpa only [pushAt,pieceTo,ite_true] using single_le_sum v (mem_range.mpr s)

lemma push_pair (B : ℕ → ℝ) (U : ℕ → ℕ) (g f : ℕ → ℝ) (M N : ℕ)
    (z : ∀ y ≥ N, B y = 0) :
    (∑ y ∈ range N, B y*pushAt U g f M y) =
      ∑ x ∈ range M, B (U x)*(g x*f x) := by
  simp only [pushAt,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : U x < N
  · rw [sum_eq_single_of_mem (U x) (mem_range.mpr a),pieceTo,ite_eq_left rfl]
    intro y _ h
    rw [pieceTo,ite_eq_right h.symm,mul_zero]
  rw [z _ (le_of_not_gt a),zero_mul]
  exact sum_eq_zero fun y m => by rw [pieceTo,ite_eq_right
    (fun h => a (h.symm ▸ mem_range.mp m) : U x ≠ y),mul_zero]

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A single chronological step adds a trit exactly at a high output
-/

lemma shift_inputs (g : ℕ → ℝ) (l : 2*y < N) :
    pushAt T factor g N y = g (2*y) + if y%3=2 then
      factor (inputAt y)*g (inputAt y) else 0 := by
  have v (x : ℕ) :
      pieceTo T factor g y x =
      (if x = 2*y then g x else 0) +
      (if y%3=2 ∧ x = inputAt y then factor x * g x else 0) := by
    have r : T x = y ↔ x=2*y ∨ y%3=2 ∧ x=inputAt y := to_gate x y
    by_cases b : x = 2*y
    · subst x
      have u : ¬ (y%3=2 ∧ 2*y = inputAt y) := by unfold inputAt;omega
      rw [pieceTo,ite_eq_left (T_even y),even_factor,one_mul,ite_eq_left rfl,
        ite_eq_right u,add_zero]
    simp only [pieceTo,r,b,false_or,ite_false,zero_add]
  unfold pushAt
  simp_rw [v]
  rw [sum_add_distrib]
  have z : (∑ x ∈ range N, if x=2*y then g x else 0) = g (2*y) := by simp [l]
  rw [z]
  by_cases a : y%3=2
  · have t : inputAt y < N := by unfold inputAt;omega
    simp [a,t]
  simp [a]

lemma incoming_shifted (j : ℕ) (l : 2*y < N) :
    pushAt T factor (shiftedH j) N y = h (kk (2*y)+j) y/(y:ℝ) := by
  rw [shift_inputs _ l]
  rcases Nat.eq_zero_or_pos y with rfl|a
  · simp [shiftedH]
  have m : 0 < (y:ℝ) := by positivity
  have r := trit_step (Nat.log 3 (2*y)+j) y
  rw [show Nat.log 3 (2*y)+j+1=kk (2*y)+j by unfold kk;omega] at r
  by_cases u : y%3=2
  · have p := input_relation u
    have v : 0 < (inputAt y:ℝ) := by exact_mod_cast p.2.pos
    rw [ite_eq_left u] at r
    rw [ite_eq_left u,input_factor u,shiftedH,shiftedH,← input_scale p.1,r]
    push_cast
    field_simp
  rw [ite_eq_right u,add_zero] at r
  rw [ite_eq_right u,add_zero,shiftedH,r]
  push_cast
  ring

lemma incoming_high (b : High y) (j : ℕ) (l : 2*y < N) :
    pushAt T factor (shiftedH j) N y = shiftedH (j+1) y := by
  rw [incoming_shifted _ l,upper_step b,shiftedH,
    show kk y+1+j = kk y+(j+1) by omega]

lemma incoming_low (b : ¬High y) (j : ℕ) (l : 2*y < N) :
    pushAt T factor (onHalf j) N y = shiftedH j y := by
  rcases Nat.eq_zero_or_pos y with rfl|a
  · simp [shift_inputs _ l,onHalf,shiftedH]
  have e : pushAt T factor (onHalf j) N y = pushAt T factor (shiftedH j) N y := by
    refine sum_congr rfl fun x _ => ?_
    by_cases r : T x = y
    · have p : 0 < x := by
        by_contra! h
        have v : x = 0 := by omega
        have g : T x = 0 := v.symm ▸ (show T 0 = 0 by rfl)
        omega
      have h : High x := by
        by_contra g
        exact b (r ▸ below_next p g)
      rw [pieceTo,pieceTo,onHalf,ite_eq_left h]
    simp [pieceTo,r]
  rw [e,incoming_shifted _ l,lower_step a b,shiftedH]

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Eliminate the omitted half of each shell

Read a finite test function against the table. All changes of
order take place inside finite sums.
-/

noncomputable def readHigh (B : ℕ → ℝ) (x : ℕ) :=
  if High (T x) then B (T x)*factor x else 0

noncomputable def readLow (B : ℕ → ℝ) (x : ℕ) :=
  if High (T x) then 0 else B (T x)*factor x

variable {B : ℕ → ℝ}

lemma read_high_step (j : ℕ) (u : ∀ x ≥ N, B x = 0) :
    (∑ x ∈ range N, B x*onHalf (j+1) x) =
    ∑ y ∈ range (2*N), readHigh B y*shiftedH j y := by
  let c := fun x => if High x then B x else 0
  have z : ∀ x ≥ N, c x = 0 := by intro x l;simp [c,u x l]
  refine Eq.trans ?_ ((push_pair c T factor (shiftedH j) (2*N) N z).trans ?_)
  · refine sum_congr rfl fun x m => ?_
    have h := mem_range.mp m
    by_cases v : High x
    · simp [c,onHalf,v,incoming_high v j (by omega : 2*x < 2*N)]
    simp [c,onHalf,v]
  refine sum_congr rfl fun x _ => ?_
  simp only [c,readHigh]
  split <;> ring

lemma read_support (u : ∀ x ≥ N, B x = 0) : ∀ x ≥ 2*N, readHigh B x = 0 := by
  intro x l
  have q := lower_clock x 1
  simp only [pow_one,Function.iterate_one] at q
  simp [readHigh,u _ (by omega : N ≤ T x)]

lemma read_omitted (j : ℕ) (u : ∀ x ≥ N, B x = 0) :
    (∑ x ∈ range N, B x*shiftedH j x) =
      ∑ y ∈ range (2*N), (B y+readLow B y)*onHalf j y := by
  let c := fun x => if High x then 0 else B x
  have z : ∀ x ≥ N, c x = 0 := by intro x l;simp [c,u x l]
  have e : (∑ x ∈ range N, B x*shiftedH j x) =
      ∑ x ∈ range N, (B x*onHalf j x + c x*pushAt T factor (onHalf j) (2*N) x) := by
    refine sum_congr rfl fun x m => ?_
    have h := mem_range.mp m
    by_cases v : High x
    · simp [c,v,onHalf]
    rw [incoming_low v j (by omega)]
    simp [c,v,onHalf]
  rw [e,sum_add_distrib,push_pair _ _ _ _ _ _ z]
  simp_rw [add_mul (B _) (readLow B _) (onHalf j _)]
  rw [sum_add_distrib]
  apply congrArg₂ (· + ·)
  · exact sum_subset (range_mono (by omega)) fun x _ a => by
      rw [u x (le_of_not_gt fun l => a (mem_range.mpr l)),zero_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [c,readLow]
  split <;> ring

lemma close_step (B : ℕ → ℝ) (x j : ℕ) :
    (readHigh B x + readLow (readHigh B) x)*onHalf j x =
    (B (turn x)*turnFactor x)*onHalf j x := by
  by_cases q : x = 0
  · have a : ¬High 0 := by decide
    simp [q,onHalf,a]
  by_cases a : High (T x)
  · simp [readHigh,readLow,turn,turnFactor,a]
  have t := below_next (t_pos (Nat.pos_of_ne_zero q)) a
  simp only [readHigh,readLow,turn,turnFactor,ite_eq_right a,ite_eq_left t,zero_add]
  ring

theorem read_return (j : ℕ) (u : ∀ x ≥ N, B x = 0) :
    (∑ x ∈ range N, B x*onHalf (j+1) x) =
    ∑ x ∈ range (4*N), (B (turn x)*turnFactor x)*onHalf j x := by
  rw [read_high_step j u,read_omitted j (read_support u),show 2*(2*N)=4*N by omega]
  exact sum_congr rfl fun _ _ => close_step ..

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def discount (x : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => turnFactor x * discount (turn x) i

lemma discount_pos (x t : ℕ) : 0 < discount x t := by
  induction t generalizing x with
  | zero => simp [discount]
  | succ t ih =>
    rw [discount]
    exact mul_pos (turn_factor_pos _) (ih _)

lemma discount_le (x t : ℕ) : discount x t ≤ 1 := by
  induction t generalizing x with
  | zero => simp [discount]
  | succ t ih =>
    rw [discount]
    exact (mul_le_of_le_one_left (discount_pos ..).le (turn_factor_le _)).trans (ih _)

variable {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {A : ℝ}

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A complete shifted table from a single deterministic graph

At the section, every unit increase in resolution is exactly
one first return with its real discount. Consecutive differences
move by the very same operator.
-/

lemma discount_last (x n : ℕ) :
    discount x (n+1) = turnFactor (turn^[n] x)*discount x n := by
  induction n generalizing x with
  | zero => simp [discount]
  | succ n ih =>
    change turnFactor x * discount (turn x) (n+1) = turnFactor (turn^[n+1] x) *
      (turnFactor x * discount (turn x) n)
    rw [Function.iterate_succ_apply,ih]
    ring

theorem read_across (j n : ℕ) {B : ℕ → ℝ} (u : ∀ x ≥ N, B x = 0) :
    (∑ x ∈ range N, B x*onHalf (j+n) x) =
    ∑ x ∈ range (4^n*N), (B (turn^[n] x)*discount x n)*onHalf j x := by
  induction n generalizing B N with
  | zero => simp [discount]
  | succ n ih =>
    have h : ∀ x ≥ 4*N, B (turn x)*turnFactor x = 0 := by
      intro x a
      have := turn_lower x
      rw [u _ (by omega : N ≤ turn x),zero_mul]
    rw [← Nat.add_assoc,read_return _ u,ih h,pow_succ,mul_assoc]
    exact sum_congr rfl fun x _ => by rw [Function.iterate_succ_apply',discount_last];ring

theorem push_half (j n y : ℕ) :
    onHalf (j+n) y =
      pushAt (turn^[n]) (fun x => discount x n) (onHalf j) (4^n*(y+1)) y := by
  let B := fun x => if x = y then (1:ℝ) else 0
  have u : ∀ x ≥ y+1, B x = 0 := fun x l => ite_eq_right (by omega)
  have f : (∑ x ∈ range (y+1), B x*onHalf (j+n) x) = onHalf (j+n) y := by
    simp [B,ite_mul]
  rw [← f,read_across j n u]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : turn^[n] x = y <;> simp [B,pieceTo,a]

theorem push_difference (j n y : ℕ) :
    newTrit (j+n) y =
      pushAt (turn^[n]) (fun x => discount x n) (newTrit j) (4^n*(y+1)) y := by
  rw [newTrit,show j+n+1=j+1+n by omega,push_half (j+1) n,push_half j n,push_linear]
  rfl

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma turn_iterate_lower (x t : ℕ) : x ≤ 4^t*turn^[t] x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc]
    exact (turn_lower _).trans (Nat.mul_le_mul_left _ (ih _))

lemma turn_parent (e : turn^[n] x = y) : x < 4^n*(y+1) := by
  rw [← e,mul_add,mul_one]
  have := turn_iterate_lower x n
  have := pow_pos (by decide : 0 < (4:ℕ)) n
  omega

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A bounded positive orbit loses the whole product

There is no uniform bound on the period in this argument.
A step with factor one strictly decreases the state.
-/

lemma even_of_one (q : 1 ≤ factor x) : Even x := by
  by_contra v
  rw [factor,ite_eq_left (Nat.not_even_iff_odd.mp v),le_div_iff₀ (by positivity)] at q
  linarith

lemma lower_of_one (l : 0 < x) (q : 1 ≤ turnFactor x) : turn x < x := by
  have t : 1 ≤ factor x := by
    refine q.trans ?_
    unfold turnFactor
    split
    · exact le_rfl
    exact mul_le_of_le_one_right (factor_pos _).le (factor_le _)
  have f : 2*T x=x := by obtain ⟨a,rfl⟩ := even_of_one t;rw [← two_mul,T_even]
  rw [turn]
  split
  · omega
  next v =>
    rw [turnFactor,ite_eq_right v] at q
    have g := even_of_one (x:=T x) (q.trans
      (mul_le_of_le_one_left (factor_pos _).le (factor_le _)))
    have h : 2*T (T x)=T x := by obtain ⟨a,r⟩ := g;rw [r,← two_mul,T_even]
    omega

lemma turn_iterate_pos (l : 0 < x) (n : ℕ) : 0 < turn^[n] x := by
  induction n with
  | zero => exact l
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact high_pos (turn_high ih)

lemma discount_anti (x : ℕ) : Antitone (discount x) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [discount_last]
  exact mul_le_of_le_one_left (discount_pos ..).le (turn_factor_le _)

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A countable deterministic push

We use the absolute summability of the input. No interchange of
two series involving the original nonsummable weight is needed.
-/

noncomputable def delivered (U : ℕ → ℕ) (f : ℕ → ℝ) (x y : ℕ) :=
  if U x = y then f x else 0

noncomputable def pushed (U : ℕ → ℕ) (f : ℕ → ℝ) (y : ℕ) :=
  ∑' x, delivered U f x y

variable {U : ℕ → ℕ} {f g : ℕ → ℝ}

lemma delivered_row (U : ℕ → ℕ) (f : ℕ → ℝ) (x : ℕ) :
    (∑' y, delivered U f x y) = f x := by
  rw [tsum_eq_single (U x),delivered,ite_eq_left rfl]
  exact fun _ u => ite_eq_right u.symm

lemma delivered_series (U : ℕ → ℕ) (q : Summable f) :
    Summable (Function.uncurry (delivered U f)) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  have l (x : ℕ) : (fun y => ‖Function.uncurry (delivered U f) (x,y)‖) =
      fun y => delivered U (fun x => ‖f x‖) x y := by
    funext y
    by_cases b : U x = y <;> simp [delivered,b]
  constructor
  · intro x
    rw [l]
    unfold delivered
    exact summable_of_ne_finset_zero (s:={U x}) (fun y m =>
      ite_eq_right (fun v => m (mem_singleton.mpr v.symm)))
  simp_rw [l,delivered_row]
  exact q.norm

lemma delivered_column (U : ℕ → ℕ) (q : Summable f) (y : ℕ) :
    Summable (fun x => delivered U f x y) := by
  apply Summable.of_norm_bounded q.norm
  intro x
  rw [delivered]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

lemma pushed_total (U : ℕ → ℕ) (q : Summable f) :
    (∑' y, pushed U f y) = ∑' x, f x := by
  unfold pushed
  rw [Summable.tsum_comm (delivered_series U q)]
  exact tsum_congr (delivered_row U _)

lemma pushed_series (U : ℕ → ℕ) (q : Summable f) : Summable (pushed U f) := by
  exact (delivered_series U q).prod_symm.prod

lemma abs_pushed (U : ℕ → ℕ) (q : Summable f) (y : ℕ) :
    ‖pushed U f y‖ ≤ pushed U (fun x => ‖f x‖) y := by
  refine (norm_tsum_le_tsum_norm (delivered_column U q y).norm).trans_eq ?_
  exact tsum_congr fun x => by by_cases b : U x=y <;> simp [delivered,b]

lemma pushed_abs_total (U : ℕ → ℕ) (q : Summable f) :
    ∑' y, ‖pushed U f y‖ ≤ ∑' x, ‖f x‖ := by
  exact ((pushed_series U q).norm.tsum_le_tsum (abs_pushed U q) (pushed_series U q.norm)).trans_eq
    (pushed_total U q.norm)

lemma pushed_eq (w : ∀ x, U x = y → x < N) (g f : ℕ → ℝ) :
    pushed U (fun x => g x*f x) y = pushAt U g f N y := by
  rw [pushed,tsum_eq_sum (s:=range N) fun x e =>
    show delivered U (fun x => g x*f x) x y = 0 from
      ite_eq_right (fun b => e (mem_range.mpr (w x b)))]
  rfl

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma trit_transport (n k : ℕ) :
    newTrit (n+k) = pushed (turn^[k]) (fun x => discount x k * newTrit n x) := by
  funext y
  rw [push_difference,pushed_eq (N:=4^k*(y+1)) (fun _ e => turn_parent e)]

lemma trit_summable (n : ℕ) : Summable (newTrit n) := by
  have t := trit_transport 0 n
  rw [zero_add] at t
  rw [t]
  refine pushed_series _ (Summable.of_norm_bounded newTrit_first.norm fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_le ..)

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A variation bound over all levels

V(n) is the absolute sum of new signed entries at level n.
The cost of waiting k steps is paid for by V(n) - V(n+k).
-/

noncomputable def variation (n : ℕ) := ∑' y, ‖newTrit n y‖

lemma variation_nonneg (n : ℕ) : 0 ≤ variation n := tsum_nonneg fun _ => norm_nonneg _

lemma trit_discount_sum (n k : ℕ) : Summable (fun x => discount x k * newTrit n x) := by
  apply Summable.of_norm_bounded (trit_summable n).norm
  intro x
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_le ..)

lemma variation_push (n k : ℕ) :
    variation (n+k) ≤ ∑' y, discount y k * ‖newTrit n y‖ := by
  rw [variation,trit_transport]
  refine (pushed_abs_total _ (trit_discount_sum n k)).trans_eq (tsum_congr fun y => ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos ..)]

lemma trit_cost_sum (n k : ℕ) :
    Summable (fun y => (1-discount y k)*‖newTrit n y‖) := by
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg
    (sub_nonneg.mpr (discount_le ..)) (norm_nonneg _)) ?_ (trit_summable n).norm
  exact fun y => mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (discount_pos y k).le)

theorem variation_cost (n k : ℕ) :
    (∑' y, (1-discount y k)*‖newTrit n y‖) ≤ variation n - variation (n+k) := by
  have t : Summable (fun y => discount y k*‖newTrit n y‖) := by
    refine Summable.of_nonneg_of_le (fun y => mul_nonneg (discount_pos ..).le (norm_nonneg _))
      (fun _ => mul_le_of_le_one_left (norm_nonneg _) (discount_le ..)) (trit_summable n).norm
  simp_rw [sub_mul,one_mul]
  rw [(trit_summable n).norm.tsum_sub t]
  exact sub_le_sub_left (variation_push n k) _

lemma variation_anti : Antitone variation := by
  intro n m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact sub_nonneg.mp ((tsum_nonneg fun _ => mul_nonneg
    (sub_nonneg.mpr (discount_le ..)) (norm_nonneg _)).trans (variation_cost n k))

theorem variation_diff (k : ℕ) : Summable (fun n => variation n - variation (n+k)) := by
  refine summable_of_sum_range_le (c:=∑ n ∈ range k, variation n)
    (fun n => sub_nonneg.mpr (variation_anti (by omega))) fun m => ?_
  have a := sum_range_add variation m k
  have b := sum_range_add variation k m
  rw [add_comm k m] at b
  simp_rw [add_comm k] at b
  rw [sum_sub_distrib]
  linarith [sum_nonneg (s:=range k) (fun n _ => variation_nonneg (m+n))]

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Absolute variation and convergence at each integer

Related results in the community notes on fixed positive integers
and their integer traces use odd steps. Here all coordinates are
covered by one discount comparison.
-/

lemma discount_drops (l : 0 < x) : ∃ k, discount x k < 1 := by
  by_contra! h
  have t (n : ℕ) : turn^[n] x + n ≤ x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have u := h (n+1)
      rw [discount_last] at u
      have f := lower_of_one (turn_iterate_pos l n)
        (u.trans (mul_le_of_le_one_right (turn_factor_pos _).le (discount_le x n)))
      rw [Function.iterate_succ_apply']
      omega
  have := t (x+1)
  omega

lemma variation_at (n y k : ℕ) :
    (1-discount y k)*‖newTrit n y‖ ≤ variation n - variation (n+k) :=
  ((trit_cost_sum n k).le_tsum y (fun _ _ => mul_nonneg (sub_nonneg.mpr (discount_le ..))
    (norm_nonneg _))).trans (variation_cost n k)

theorem integer_variation (y : ℕ) : Summable (fun n => ‖newTrit n y‖) := by
  by_cases a : High y
  · obtain ⟨k,g⟩ := discount_drops (high_pos a)
    have l := sub_pos.mpr g
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((variation_diff k).div_const (1-discount y k))
    intro n
    rw [le_div_iff₀ l,mul_comm]
    exact variation_at n y k
  simp [newTrit_off a]

noncomputable def limitHalf (y : ℕ) := onHalf 0 y + ∑' n, newTrit n y

theorem limit_half (y : ℕ) : Tendsto (fun n => onHalf n y) atTop (𝓝 (limitHalf y)) := by
  have v : Summable (fun n => newTrit n y) := (integer_variation y).of_norm
  refine (v.hasSum.tendsto_sum_nat.const_add (onHalf 0 y)).congr ?_
  intro n
  simp only [newTrit,sum_range_sub (fun k => onHalf k y)]
  abel

noncomputable def rootValue (y : ℕ) :=
  if High y then limitHalf y else pushAt T factor limitHalf (2*y+1) y

lemma limit_low (v : ¬High y) : Tendsto (fun n => shiftedH n y) atTop (𝓝 (rootValue y)) := by
  have t (n : ℕ) : shiftedH n y = pushAt T factor (onHalf n) (2*y+1) y :=
    (incoming_low v n (by omega)).symm
  simp_rw [t,rootValue,ite_eq_right v,pushAt]
  refine tendsto_finsetSum _ fun x _ => ?_
  by_cases a : T x = y
  · simp only [pieceTo,a,ite_true]
    exact (limit_half x).const_mul (factor x)
  simp [pieceTo,a]

theorem root_limit (y : ℕ) :
    Tendsto (fun n => shiftedH n y) atTop (𝓝 (rootValue y)) := by
  by_cases a : High y
  · simpa only [onHalf,rootValue,a,ite_true] using limit_half y
  exact limit_low a

lemma root_nonneg (y : ℕ) : 0 ≤ rootValue y :=
  ge_of_tendsto' (root_limit y) fun _ => shift_nonneg _ _

theorem positive_integer_trace (y : ℕ) (l : 0 < y) :
    Tendsto (fun n => h n y) atTop (𝓝 (rootValue y*y)) := by
  apply (tendsto_add_atTop_iff_nat (kk y)).mp
  have s : 0 < (y:ℝ) := by positivity
  refine ((root_limit y).mul_const (y:ℝ)).congr ?_
  intro n
  rw [shiftedH,div_mul_cancel₀ _ s.ne',Nat.add_comm n]

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def kept (x : ℕ) := ⨅ n, discount x n

lemma discount_below (x : ℕ) : BddBelow (Set.range (discount x)) :=
  ⟨0,fun _ ⟨n,h⟩ => h ▸ (discount_pos x n).le⟩

lemma to_kept (x : ℕ) : Tendsto (discount x) atTop (𝓝 (kept x)) :=
  tendsto_atTop_ciInf (discount_anti x) (discount_below x)

lemma kept_range (x : ℕ) : 0 ≤ kept x ∧ kept x ≤ 1 :=
  ⟨ge_of_tendsto' (to_kept x) fun _ => (discount_pos ..).le,
    le_of_tendsto' (to_kept x) (discount_le x)⟩

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def keptTrit (x : ℕ) := kept x * newTrit 0 x

noncomputable def netTrit (n : ℕ) := ∑ y ∈ range (2^n), newTrit n y

noncomputable def netLimit := ∑' x, keptTrit x

lemma keptTrit_summable : Summable keptTrit := by
  apply Summable.of_norm_bounded newTrit_first.norm
  intro x
  rw [keptTrit,norm_mul,Real.norm_eq_abs,abs_of_nonneg (kept_range x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (kept_range x).2

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Sum the losses at all positive targets at once

The signed total decreases by the signed change in the loss.
The absolute total decreases by at least the absolute change.
-/

noncomputable def newMass (n : ℕ) := ∑' y, newTrit n y

noncomputable def lostChange (n y : ℕ) := (1-turnFactor y)*newTrit n y

lemma one_discount (x : ℕ) : discount x 1 = turnFactor x := by simp [discount]

lemma trit_total (n k : ℕ) : newMass (n+k) = ∑' y, discount y k * newTrit n y := by
  rw [newMass,trit_transport]
  exact pushed_total _ (trit_discount_sum n k)

theorem mass_limit : Tendsto newMass atTop (𝓝 netLimit) := by
  have e (k : ℕ) : newMass k = ∑' y, discount y k * newTrit 0 y := by
    simpa only [zero_add] using trit_total 0 k
  simp_rw [funext e]
  unfold netLimit
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · intro y
    exact (to_kept y).mul_const (newTrit 0 y)
  refine Eventually.of_forall fun n y => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_le ..)

lemma norm_lost (n y : ℕ) :
    ‖lostChange n y‖ = (1-discount y 1)*‖newTrit n y‖ := by
  rw [lostChange,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (turn_factor_le _)),
    one_discount]

lemma lost_series (n : ℕ) : Summable (lostChange n) := by
  apply Summable.of_norm
  simp_rw [norm_lost]
  exact trit_cost_sum n 1

lemma lost_payment (n : ℕ) :
    ∑' y, ‖lostChange n y‖ ≤ variation n - variation (n+1) := by
  simp_rw [norm_lost]
  exact variation_cost n 1

lemma lost_everywhere : Summable (Function.uncurry lostChange) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  exact ⟨fun n => (lost_series n).norm,
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) lost_payment
      (variation_diff 1)⟩

lemma lost_total (n : ℕ) :
    (∑' y, lostChange n y) = newMass n - newMass (n+1) := by
  rw [trit_total,newMass]
  rw [← (trit_summable n).tsum_sub (trit_discount_sum n 1)]
  exact tsum_congr fun y => by rw [lostChange,one_discount,sub_mul,one_mul]

lemma lost_limit :
    (∑' y, ∑' n, lostChange n y) = newMass 0 - netLimit := by
  rw [Summable.tsum_comm lost_everywhere]
  have z := (lost_everywhere.prod).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique z (((tendsto_const_nhds (x:=newMass 0)).sub mass_limit).congr ?_)
  intro n
  change _ = ∑ i ∈ range n, ∑' y, lostChange i y
  simp_rw [lost_total]
  exact (sum_range_sub' newMass n).symm

lemma lost_point (y : ℕ) :
    (1-turnFactor y)*limitHalf y =
      (1-turnFactor y)*onHalf 0 y + ∑' n, lostChange n y := by
  rw [limitHalf,mul_add,← tsum_mul_left]
  rfl

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma incoming_base (l : 2*y < N) :
    pushAt T factor TaoDensity.H N y = TaoDensity.H y + newTrit 0 y := by
  have q := incoming_shifted 0 l
  simp only [add_zero] at q
  rw [newTrit_zero,changeAt,sub_div]
  rw [show TaoDensity.H = shiftedH 0 by rfl,q]
  rw [shiftedH,add_zero]
  abel

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A nonnegative series may also be summed backwards through T
-/

lemma shortcut_parent (u : T x = y) : x < 2*y+1 := by
  have t := lower_clock x 1
  simp only [pow_one,Function.iterate_one,u] at t
  omega

lemma finite_parents (f : ℕ → ℝ) (y : ℕ) :
    Summable fun x => delivered T f x y :=
  summable_of_ne_finset_zero (s:=range (2*y+1)) (fun _ m =>
    ite_eq_right (fun v => m (mem_range.mpr (shortcut_parent v))))

lemma pull_sum {f : ℕ → ℝ} (p : ∀ x, 0 ≤ f x) (q : Summable (pushed T f)) :
    Summable f := by
  have u : Summable (Function.uncurry (delivered T f) ∘ Prod.swap) := by
    refine (summable_prod_of_nonneg ?_).mpr ⟨finite_parents f,q⟩
    intro a
    change (0:ℝ) ≤ delivered T f a.2 a.1
    rw [delivered]
    split
    · exact p _
    exact le_rfl
  have s : Summable (Function.uncurry (delivered T f)) := u.prod_symm
  have e : (fun x => ∑' y, Function.uncurry (delivered T f) (x,y)) = f :=
    funext (delivered_row T _)
  rw [← e]
  exact s.prod

lemma pushed_full (f : ℕ → ℝ) (y : ℕ) :
    pushed T f y = ∑ x ∈ range (2*y+1), flag (T x = y)*f x := by
  rw [pushed,tsum_eq_sum (s:=range (2*y+1)) fun x m =>
    show delivered T f x y = 0 from ite_eq_right (fun v => m (mem_range.mpr (shortcut_parent v)))]
  exact sum_congr rfl fun x _ => by simp [delivered,flag,ite_mul]

noncomputable def paid (f : ℕ → ℝ) (x : ℕ) := (1-factor x)*f x

lemma paid_nonneg {f : ℕ → ℝ} (h : ∀ x, 0 ≤ f x) (x : ℕ) : 0 ≤ paid f x :=
  mul_nonneg (sub_nonneg.mpr (factor_le _)) (h _)

lemma gain_push : pushed T (paid TaoDensity.H) = unitGain := by
  funext y
  let N := 2*y+1
  have d : 2*y < N := by unfold N;omega
  have z : pushed T (paid TaoDensity.H) y =
      (∑ x ∈ range N, flag (T x = y)*TaoDensity.H x) -
        pushAt T factor TaoDensity.H N y := by
    rw [pushed_full,pushAt,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases q : T x = y
    · rw [pieceTo,ite_eq_left q,flag_yes q,one_mul,one_mul,paid,sub_mul,one_mul]
    rw [pieceTo,ite_eq_right q,flag_no q,zero_mul,zero_mul,sub_zero]
  rw [z,in_sum y d,incoming_base d,newTrit_zero,source_split]
  ring

lemma paid_sum : Summable (paid TaoDensity.H) :=
  pull_sum (paid_nonneg H_nonneg) (gain_push.symm ▸ gain_sum)

lemma paid_total : (∑' x, paid TaoDensity.H x) = ∑' y, unitGain y := by
  rw [← gain_push,pushed_total T paid_sum]

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A loss on the skipped half belongs to the preceding return

Either the loss at one shortcut step or the loss per return
can be used. This is valid for nonnegative weights of infinite
total mass because only the payments are summed over all vertices.
-/

def ExtendsHalf (f w : ℕ → ℝ) :=
  ∀ y, f y = w y + if High y then 0 else pushAt T factor w (2*y+1) y

noncomputable def returnPaid (w : ℕ → ℝ) (x : ℕ) := (1-turnFactor x)*w x

noncomputable def skippedPaid (w : ℕ → ℝ) (x : ℕ) :=
  if High (T x) then 0 else (1-factor (T x))*(factor x*w x)

lemma extend_zero : ExtendsHalf TaoDensity.H (onHalf 0) := by
  intro y
  by_cases a : High y
  · rw [ite_eq_left a,add_zero,onHalf,ite_eq_left a];rfl
  rw [onHalf,ite_eq_right a,zero_add,ite_eq_right a,incoming_low a 0 (by omega : 2*y<2*y+1)]
  rfl

lemma extend_trace : ExtendsHalf rootValue limitHalf := by
  intro y
  by_cases a : High y
  · simp [rootValue,a]
  have z : limitHalf y = 0 := by simp [limitHalf,onHalf,a,newTrit_off a]
  rw [rootValue,ite_eq_right a,ite_eq_right a]
  conv_rhs => lhs;rw [z]
  rw [zero_add]

lemma half_limit_nonneg (y : ℕ) : 0 ≤ limitHalf y :=
  ge_of_tendsto' (limit_half y) fun _ => on_half_nonneg _ _

variable {f w : ℕ → ℝ}

lemma skipped_nonneg (q : ∀ x, 0 ≤ w x) (x : ℕ) : 0 ≤ skippedPaid w x := by
  rw [skippedPaid]
  split
  · exact le_rfl
  exact mul_nonneg (sub_nonneg.mpr (factor_le _)) (mul_nonneg (factor_pos _).le (q _))

lemma pay_pair (w : ℕ → ℝ) :
    returnPaid w = fun x => paid w x + skippedPaid w x := by
  funext x
  rw [returnPaid,paid,skippedPaid,turnFactor]
  split <;> ring

lemma split_pair (e : ExtendsHalf f w) :
    paid f = fun y => paid w y + pushed T (skippedPaid w) y := by
  funext y
  rw [paid,e y,mul_add,paid,pushed_full]
  congr 1
  by_cases a : High y
  · rw [ite_eq_left a,mul_zero]
    symm
    exact sum_eq_zero fun x _ => by
      by_cases r : T x=y
      · rw [skippedPaid,r,ite_eq_left a,mul_zero]
      rw [flag_no r,zero_mul]
  rw [ite_eq_right a,pushAt,mul_sum]
  exact sum_congr rfl fun x _ => by
    by_cases r : T x=y
    · rw [pieceTo,ite_eq_left r,flag_yes r,one_mul,skippedPaid,r,ite_eq_right a]
    rw [pieceTo,ite_eq_right r,flag_no r,mul_zero,zero_mul]

lemma pay_equiv (q : ∀ x, 0 ≤ w x) (e : ExtendsHalf f w) :
    Summable (paid f) ↔ Summable (returnPaid w) := by
  have b := paid_nonneg q
  have v := skipped_nonneg q
  have g : ∀ y, 0 ≤ pushed T (skippedPaid w) y :=
    fun y => tsum_nonneg fun x => by rw [delivered];split;exact v _;exact le_rfl
  rw [pay_pair,split_pair e]
  constructor
  · intro s
    exact (Summable.of_nonneg_of_le b (fun x => le_add_of_nonneg_right (g x)) s).add
      (pull_sum v (Summable.of_nonneg_of_le g (fun x => le_add_of_nonneg_left (b x)) s))
  intro s
  exact (Summable.of_nonneg_of_le b (fun x => le_add_of_nonneg_right (v x)) s).add
    (pushed_series T (Summable.of_nonneg_of_le v (fun x => le_add_of_nonneg_left (b x)) s))

theorem pay_same (q : ∀ x, 0 ≤ w x) (e : ExtendsHalf f w) (s : Summable (returnPaid w)) :
    (∑' y, paid f y) = ∑' x, returnPaid w x := by
  rw [pay_pair] at s
  have a := Summable.of_nonneg_of_le (paid_nonneg q)
    (fun x => le_add_of_nonneg_right (skipped_nonneg q x)) s
  have b := Summable.of_nonneg_of_le (skipped_nonneg q)
    (fun x => le_add_of_nonneg_left (paid_nonneg q x)) s
  rw [pay_pair,split_pair e,a.tsum_add (pushed_series T b),a.tsum_add b,pushed_total T b]

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A sign-free identity at the positive integer traces

Every summand is nonnegative. Escape is exactly the missing
mass in this series, up to the two-sided constants in net_rate.
-/

theorem initial_paid : Summable (returnPaid (onHalf 0)) :=
  (pay_equiv (on_half_nonneg 0) extend_zero).mp paid_sum

lemma start_scale : (∑' x, returnPaid (onHalf 0) x) + newMass 0 = scale := by
  rw [← pay_same (on_half_nonneg 0) extend_zero initial_paid,paid_total,newMass,
    ← gain_sum.tsum_add newTrit_first,← supply_total]
  exact tsum_congr fun x => by rw [source_split,newTrit_zero,add_comm]

lemma limit_charge :
    returnPaid limitHalf = fun x => returnPaid (onHalf 0) x + ∑' n, lostChange n x :=
  funext lost_point

lemma return_charge_sum : Summable (returnPaid limitHalf) := by
  rw [limit_charge]
  exact initial_paid.add lost_everywhere.prod_symm.prod

theorem root_summable : Summable (paid rootValue) :=
  (pay_equiv half_limit_nonneg extend_trace).mpr return_charge_sum

theorem root_total : (∑' y, paid rootValue y) + netLimit = scale := by
  rw [pay_same half_limit_nonneg extend_trace return_charge_sum,limit_charge]
  have h : Summable fun y => ∑' n, lostChange n y := lost_everywhere.prod_symm.prod
  rw [initial_paid.tsum_add h,lost_limit]
  linarith only [start_scale]

noncomputable def traceValue (y : ℕ) := rootValue y * (y:ℝ)

noncomputable def traceCost (y : ℕ) :=
  if Odd y then traceValue y / ((y:ℝ)*(3*y+1)) else 0

lemma cost_eq : traceCost = paid rootValue := by
  funext y
  rw [traceCost,paid,factor]
  by_cases a : Odd y
  · have l := a.pos
    rw [ite_eq_left a,ite_eq_left a,traceValue]
    field_simp
    ring
  rw [ite_eq_right a,ite_eq_right a,sub_self,zero_mul]

lemma cost_nonneg (y : ℕ) : 0 ≤ traceCost y := by
  rw [cost_eq]
  exact paid_nonneg root_nonneg y

theorem trace_cost_sum : Summable traceCost := cost_eq.symm ▸ root_summable

theorem trace_total : (∑' y, traceCost y) + netLimit = scale := by
  rw [cost_eq]
  exact root_total

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

theorem root_harmonic (l : 2*y < N) : pushAt T factor rootValue N y = rootValue y := by
  have t : Tendsto (fun n => pushAt T factor (shiftedH n) N y) atTop
      (𝓝 (pushAt T factor rootValue N y)) := by
    unfold pushAt
    refine tendsto_finsetSum _ fun x _ => ?_
    by_cases v : T x = y
    · simp only [pieceTo,v,ite_true]
      exact (root_limit x).const_mul _
    simp [pieceTo,v]
  apply tendsto_nhds_unique t
  by_cases a : High y
  · simp_rw [fun n => incoming_high a n l]
    exact (root_limit y).comp (tendsto_add_atTop_nat 1)
  rcases Nat.eq_zero_or_pos y with rfl|u
  · refine (root_limit 0).congr fun n => ?_
    rw [incoming_shifted n l]
    simp [shiftedH]
  simp_rw [fun n => incoming_shifted n l,lower_step u a]
  exact root_limit y

theorem read_root {B : ℕ → ℝ} (v : ∀ x ≥ N, B x = 0) :
    ∑ x ∈ range (2*N), (B (T x)-B x)*rootValue x =
      ∑ x ∈ range (2*N), B (T x)*traceCost x := by
  have z : ∑ y ∈ range (2*N), B y*rootValue y =
      ∑ x ∈ range (2*N), B (T x)*(factor x*rootValue x) := by
    rw [← push_pair B T factor rootValue (2*N) N v]
    rw [finite_defect (g:=fun x => B x*rootValue x)
      (fun x u => by rw [v x u,zero_mul]) (by omega : N ≤ 2*N)]
    exact sum_congr rfl fun y m => by rw [root_harmonic (by have := mem_range.mp m;omega : 2*y<2*N)]
  simp only [sub_mul,sum_sub_distrib,z]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [cost_eq,paid];ring

end CollatzConjecture.Ceiling.IntegerTritTrace

namespace CollatzConjecture.Ceiling.IntegerTritTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A single majorant for the integer loss weights

The absolute changes give a summable envelope after multiplication
by the loss at one return. Sending the omitted half back to the
shortcut vertices gives the envelope at ordinary integer targets.
-/

noncomputable def highEnvelope (y : ℕ) := onHalf 0 y + ∑' n, ‖newTrit n y‖

noncomputable def rootEnvelope (y : ℕ) :=
  highEnvelope y + if High y then 0 else pushAt T factor highEnvelope (2*y+1) y

lemma envelope_nonneg (y : ℕ) : 0 ≤ highEnvelope y :=
  add_nonneg (on_half_nonneg ..) (tsum_nonneg fun _ => norm_nonneg _)

lemma bounds_half (n y : ℕ) : onHalf n y ≤ highEnvelope y := by
  have t : onHalf n y - onHalf 0 y = ∑ i ∈ range n, newTrit i y :=
    (sum_range_sub (fun k => onHalf k y) n).symm
  have h := (sum_le_sum (s:=range n) (fun i _ => le_abs_self (newTrit i y)))
  simp only [← Real.norm_eq_abs] at h
  have g := h.trans ((integer_variation y).sum_le_tsum _ (fun _ _ => norm_nonneg _))
  unfold highEnvelope
  linarith

lemma envelope_zero (q : ¬High y) : highEnvelope y = 0 := by
  simp [highEnvelope,onHalf,q,newTrit_off q]

lemma bounds_shifted (n y : ℕ) : shiftedH n y ≤ rootEnvelope y := by
  by_cases a : High y
  · have t := bounds_half n y
    simpa [rootEnvelope,onHalf,a] using t
  rw [rootEnvelope,envelope_zero a,zero_add,ite_eq_right a,← incoming_low a n
    (by omega : 2*y<2*y+1)]
  refine sum_le_sum fun x _ => ?_
  by_cases b : T x=y
  · rw [pieceTo,pieceTo,ite_eq_left b,ite_eq_left b]
    exact mul_le_mul_of_nonneg_left (bounds_half n x) (factor_pos x).le
  rw [pieceTo,pieceTo,ite_eq_right b,ite_eq_right b]

lemma rootEnvelope_nonneg (y : ℕ) : 0 ≤ rootEnvelope y :=
  (shift_nonneg 0 y).trans (bounds_shifted 0 y)

lemma paid_envelope (y : ℕ) :
    returnPaid highEnvelope y = returnPaid (onHalf 0) y + ∑' n, ‖lostChange n y‖ := by
  rw [returnPaid,highEnvelope,mul_add,← tsum_mul_left,returnPaid]
  simp_rw [norm_lost,one_discount]

theorem envelope_summable : Summable (paid rootEnvelope) := by
  have a : ExtendsHalf rootEnvelope highEnvelope := fun _ => rfl
  rw [pay_equiv envelope_nonneg a,funext paid_envelope]
  exact initial_paid.add lost_everywhere.norm.prod_symm.prod

theorem cost_bound (u : kk y ≤ n) :
    (1-factor y)*(h n y / (y:ℝ)) ≤ paid rootEnvelope y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
  exact mul_le_mul_of_nonneg_left (bounds_shifted i y) (sub_nonneg.mpr (factor_le _))

end CollatzConjecture.Ceiling.IntegerTritTrace
