import Collatz.Community.Ledger.UniformFirstWeight
import Collatz.Community.Ledger.PassageCount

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
# First words below a real slope cutoff, uniformly for all positive targets

For Ryan Sandford n-e465ab2118 and Matthew Hart n-d9bdcaa9fd.
Use the shortcut step T. Write J_t(x) for the number of odd
departures. Count the positive starts x whose FIRST visit to y
is at t with y 2^t <= X 3^J_t(x). There is no upper limit on t
and no imposed bound on x. Each start counts once or zero.

* keel_starts. These sets are finite for every real X >= 0.
* keel_count. As X tends to infinity, uniformly in ALL y > 0,
    lambda * count / X = lapGap y * rootValue y + o(1).
  The gap is 1 off periodic targets and 1 minus the product in
  a single lap otherwise. Lambda is half the log of 4/3.
* keel_common. All first products admit a common finite entry
  approximation in mean absolute error. The approximation
  includes both the premature hits and the loss before entry.
* keel_window. A real subgraph count for every bounded table on
  a fixed finite entry variable, including moving table values.

Uses UniformFirstWeight with the visiting and entry densities,
and PassageCount for the integer slope identity. This is a uniform
absolute error. No relative error or Collatz conclusion follows.
-/

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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


/-- At one fixed lower threshold, all first products can be
approximated by functions of a common finite entry variable. -/
theorem keel_common (e : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ N in atTop, ∀ y, 0 < y →
      initialMean N (fun x => |firstWeight y x-firstWeight y (entry K x)|) ≤ ε := by
  obtain ⟨π,h⟩ := has_entry_law
  let δ := ε/4
  have d : 0 < δ := by unfold δ;positivity
  have s := scale_pos
  obtain ⟨U,u⟩ := guarded_all δ d
  obtain ⟨K,k,c⟩ := ((eventually_ge_atTop U).and
    (highLoss_limit.eventually (gt_mem_nhds (mul_pos s d)))).exists
  obtain ⟨L,l⟩ := initial_uniform (scale*δ) (mul_pos s d)
  obtain ⟨M,m⟩ := uniform_entry h d
  refine ⟨K,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (L*(K+1)),
    eventually_ge_atTop (M*(K+1))] with N n a b
  intro y o
  let g := restartTest K (firstWeight y)
  have p := restart_ok K (first_at_zero o) (first_range y)
  have q : (((Icc 1 N).filter (Guarded K y)).card:ℝ) ≤ δ*N := by
    by_cases t : K < y
    · exact u K k _ t _
    have z : ∀ x, ¬Guarded K y x := by
      rintro x ⟨i,r,w⟩
      exact t (r ▸ w i le_rfl)
    simpa only [z,filter_false,card_empty,Nat.cast_zero] using
      (mul_nonneg d.le (Nat.cast_nonneg (α:=ℝ) N))
  have v := le_trans (le_abs_self _) (restart_error o n q)
  have z := (le_abs_self _).trans ((entry_test_error p π K N).trans (m K N b).le)
  have r := (abs_le.mp (l K N a _ p).le).1
  have w : initialMean N (fun x => g (entry K x))-initialMean N g ≤ 3*δ := by
    apply le_of_mul_le_mul_left _ s
    unfold g
    linarith only [mul_le_mul_of_nonneg_left z s.le,r,c,(entry_bracket h p).2]
  refine le_trans (b := (initialMean N (firstWeight y) - initialMean N g) +
    (initialMean N (fun x => g (entry K x)) - initialMean N g)) ?_ ?_
  · simp only [initialMean,← sub_div,← add_div,← sum_sub_distrib,← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
    have i : g x ≤ g (entry K x) := p.2.2.1 _
    have j : g x ≤ firstWeight y x := restart_le ..
    have f : g (entry K x) = firstWeight y (entry K x) := restart_low (entry_le ..) _
    apply abs_le.mpr
    constructor <;> linarith only [i,j,f]
  change initialMean N (firstWeight y) - initialMean N g ≤ δ at v
  linarith only [v,w,show 4*δ=ε by unfold δ;ring]

end CollatzConjecture.Ceiling.FirstWordCount

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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


noncomputable def keelFlag (X : ℝ) (x : ℕ) (b : ℝ) := flag ((x:ℝ) ≤ X*b)

noncomputable def keelArea (X : ℝ) (g : ℕ → ℝ) :=
  ∑ x ∈ Icc 1 ⌊X⌋₊, keelFlag X x (g x)

lemma keel_cell_range (K m a : ℕ) : 0 ≤ entryCell K m a ∧ entryCell K m a ≤ 1 := by
  rw [entryCell,← total_norm,total]
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (by positivity)
  rcases Nat.eq_zero_or_pos m with rfl|u
  · simp
  rw [div_le_iff₀ (by positivity),one_mul]
  refine (sum_le_sum (s:=Icc 1 m) fun x _ => (flag_bounds (entry K x = a)).2).trans ?_
  simp

lemma keel_cell (d : 0 ≤ X) (v : 0 ≤ B) (w : B ≤ 1) (K a : ℕ) :
    (∑ x ∈ Icc 1 ⌊X⌋₊, keelFlag X x B * flag (entry K x = a)) =
      (⌊X*B⌋₊:ℝ)*entryCell K ⌊X*B⌋₊ a := by
  let m := ⌊X*B⌋₊
  have b : m ≤ ⌊X⌋₊ := Nat.floor_mono (mul_le_of_le_one_right d w)
  have f : (Icc 1 ⌊X⌋₊).filter (fun x : ℕ => (x:ℝ) ≤ X*B) = Icc 1 m := by
    ext x
    simp only [mem_filter,mem_Icc,← Nat.le_floor_iff (mul_nonneg d v)]
    change (1 ≤ x ∧ x ≤ ⌊X⌋₊) ∧ x ≤ m ↔ _
    omega
  have t : (∑ x ∈ Icc 1 ⌊X⌋₊, keelFlag X x B * flag (entry K x = a)) =
      total m (fun x => entry K x = a) := by
    rw [total,← f,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : (x:ℝ) ≤ X*B <;> simp [keelFlag,flag,MovingLanding.flag,h]
  rw [t,entryCell,← total_norm]
  change total m _ = (m:ℝ) * (total m _ / (m:ℝ))
  rcases Nat.eq_zero_or_pos m with z|u
  · rw [z];simp [total]
  rw [mul_div_cancel₀ _ (by positivity)]

end CollatzConjecture.Ceiling.FirstWordCount

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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


lemma keel_discrepancy (p : 0 < X) (o : 1 ≤ δ*X)
    (q : ∀ a ∈ range (K+1), ∀ m : ℕ, δ*X ≤ m →
      |entryCell K m a - entryCell K ⌊X⌋₊ a| ≤ 2*δ)
    (r : a ∈ range (K+1)) (v : 0 ≤ B) (w : B ≤ 1) :
    |(⌊X*B⌋₊:ℝ)*entryCell K ⌊X*B⌋₊ a - X*(B*entryCell K ⌊X⌋₊ a)| ≤ 3*δ*X := by
  let m := ⌊X*B⌋₊
  let n := ⌊X⌋₊
  have t := keel_cell_range K n a
  have u := keel_cell_range K m a
  have g : (m:ℝ) ≤ X*B := Nat.floor_le (mul_nonneg p.le v)
  have f : X*B < m+1 := Nat.lt_floor_add_one _
  have s : m * |entryCell K m a - entryCell K n a| ≤ 2*δ*X := by
    rcases le_total (δ*X) (m:ℝ) with h|h
    · rw [mul_comm (2*δ)]
      exact mul_le_mul (g.trans (mul_le_of_le_one_right p.le w)) (q a r m h)
        (abs_nonneg _) p.le
    have j : |entryCell K m a - entryCell K n a| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith only [t.2,u.1],by linarith only [u.2,t.1]⟩
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) j).trans
      (h.trans (by linarith only [o]))
  have h : |(m:ℝ) * entryCell K n a - X * (B * entryCell K n a)| ≤ δ*X := by
    rw [← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg t.1,abs_of_nonpos (sub_nonpos.mpr g)]
    exact (mul_le_of_le_one_right (by linarith only [g]) t.2).trans (by linarith only [o,f])
  refine (abs_sub_le _ ((m:ℝ)*entryCell K n a) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (add_le_add s h).trans (le_of_eq (by ring))

end CollatzConjecture.Ceiling.FirstWordCount

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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


/-- Count a subgraph at an arbitrary real scale. The table
values on the finite landing partition may all move with X. -/
theorem keel_window (K : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ → ℝ, (∀ a, 0 ≤ b a ∧ b a ≤ 1) →
      |keelArea X (fun x => b (entry K x)) -
        X * initialMean ⌊X⌋₊ (fun x => b (entry K x))| ≤ ε*X := by
  let δ := ε/(3*(K+1:ℝ))
  have d : 0 < δ := by unfold δ;positivity
  obtain ⟨π,v⟩ := has_entry_law
  obtain ⟨M,u⟩ := uniform_entry v d
  let W := M*(K+1)
  have f : Tendsto (fun X => δ*X) atTop atTop := Tendsto.const_mul_atTop d tendsto_id
  filter_upwards [eventually_gt_atTop 0,tendsto_nat_floor_atTop.eventually
    (eventually_ge_atTop W),f.eventually (eventually_ge_atTop (W:ℝ)),
    f.eventually (eventually_ge_atTop 1)] with X p k w o
  have t (a : ℕ) (r : a ∈ range (K+1)) (n : ℕ) (l : W ≤ n) :
      |entryCell K n a - π K a| ≤ δ := by
    refine le_trans ?_ (u K n l).le
    exact single_le_sum (f:=fun a => |entryCell K n a-π K a|) (fun _ _ => abs_nonneg _) r
  have q (a : ℕ) (r : a ∈ range (K+1)) (m : ℕ) (l : δ*X ≤ m) :
      |entryCell K m a - entryCell K ⌊X⌋₊ a| ≤ 2*δ := by
    refine (abs_sub_le _ (π K a) _).trans ?_
    rw [abs_sub_comm (π K a),two_mul]
    exact add_le_add (t a r m (Nat.cast_le.mp (w.trans l))) (t a r _ k)
  intro b h
  have j (x : ℕ) : keelFlag X x (b (entry K x)) =
      ∑ a ∈ range (K+1), keelFlag X x (b a) * flag (entry K x=a) :=
    (entry_expand (fun a => keelFlag X x (b a)) K x).symm
  rw [keelArea,sum_congr rfl (fun x _ => j x),sum_comm,read_initial,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g:=fun _ => 3*δ*X) fun a r => ?_).trans ?_)
  · rw [keel_cell p.le (h a).1 (h a).2]
    exact keel_discrepancy p o q r (h a).1 (h a).2
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by unfold δ;field_simp)

end CollatzConjecture.Ceiling.FirstWordCount

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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


lemma keel_shift (p : 0 < X) (n : 0 < ⌊X⌋₊) (d : 0 < δ) (r : δ ≤ 1)
    (j : ∀ x, 0 ≤ w x) (h : initialMean ⌊X⌋₊ w ≤ δ^2)
    (u : ∀ x, w x < δ → f x ≤ F x) (v : ∀ x, F x - f x ≤ δ+w x) :
    keelArea X f - keelArea X F ≤ δ*X ∧
      initialMean ⌊X⌋₊ F - initialMean ⌊X⌋₊ f ≤ 2*δ := by
  let m := ⌊X⌋₊
  have b : 0 < (m:ℝ) := by exact_mod_cast n
  have g : (m:ℝ) ≤ X := Nat.floor_le p.le
  constructor
  · have a (x : ℕ) :
        δ * (keelFlag X x (f x)-keelFlag X x (F x)) ≤ w x := by
      by_cases k : w x < δ
      · have z : keelFlag X x (f x) ≤ keelFlag X x (F x) := by
          by_cases l : (x:ℝ) ≤ X*f x
          · rw [keelFlag,keelFlag,flag_yes l,
              flag_yes (l.trans (mul_le_mul_of_nonneg_left (u x k) p.le))]
          rw [keelFlag,flag_no l]
          exact (flag_bounds _).1
        exact (mul_nonpos_of_nonneg_of_nonpos d.le (sub_nonpos.mpr z)).trans (j x)
      exact (mul_le_of_le_one_right d.le ((sub_le_self _
        (show 0 ≤ keelFlag X x (F x) from (flag_bounds _).1)).trans
        (show keelFlag X x (f x) ≤ 1 from (flag_bounds _).2))).trans (le_of_not_gt k)
    apply le_of_mul_le_mul_left _ d
    rw [keelArea,keelArea,← sum_sub_distrib,mul_sum]
    rw [initialMean,div_le_iff₀ b] at h
    exact (sum_le_sum (fun x _ => a x)).trans (h.trans
      ((mul_le_mul_of_nonneg_left g (sq_nonneg δ)).trans (le_of_eq (by ring))))
  rw [initialMean,initialMean,← sub_div,← sum_sub_distrib,div_le_iff₀ b]
  refine (sum_le_sum fun x _ => v x).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  rw [initialMean,div_le_iff₀ b] at h
  have a := mul_le_mul_of_nonneg_right (pow_le_of_le_one d.le r
    (by decide : (2:ℕ) ≠ 0)) b.le
  change _ ≤ (2*δ)*(m:ℝ)
  linarith only [h,a]

end CollatzConjecture.Ceiling.FirstWordCount

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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


lemma keel_squeeze (p : 0 < X) (n : 0 < ⌊X⌋₊) (d : 0 < δ) (r : δ ≤ 1)
    (v : ∀ b : ℕ → ℝ, (∀ a, 0 ≤ b a ∧ b a ≤ 1) →
      |keelArea X (fun x => b (entry K x)) -
        X * initialMean ⌊X⌋₊ (fun x => b (entry K x))| ≤ δ*X)
    (j : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h : initialMean ⌊X⌋₊ (fun x => |f x-f (entry K x)|) ≤ δ^2) :
    |keelArea X f-X*initialMean ⌊X⌋₊ f| ≤ 4*δ*X := by
  let b := fun a => min (f a+δ) 1
  let c := fun a => max (f a-δ) 0
  have B := v b (fun a => ⟨le_min (add_nonneg (j a).1 d.le) zero_le_one,min_le_right ..⟩)
  have C := v c (fun a => ⟨le_max_right ..,max_le
    ((sub_le_self _ d.le).trans (j a).2) zero_le_one⟩)
  have U := keel_shift p n d r (fun x => abs_nonneg _) h (f:=f)
    (F:=fun x => b (entry K x))
    (fun x u => le_min (by linarith only [(abs_lt.mp u).2]) (j _).2)
    (fun x => by
      unfold b
      linarith only [min_le_left (f (entry K x)+δ) 1,neg_le_abs (f x-f (entry K x))])
  have L := keel_shift p n d r (fun x => abs_nonneg _) h (F:=f)
    (f:=fun x => c (entry K x))
    (fun x u => max_le (by linarith only [(abs_lt.mp u).1]) (j _).1)
    (fun x => by
      unfold c
      linarith only [le_max_left (f (entry K x)-δ) 0,le_abs_self (f x-f (entry K x))])
  exact abs_le.mpr ⟨by linarith only [L.1,mul_le_mul_of_nonneg_left L.2 p.le,(abs_le.mp C).1],
    by linarith only [U.1,mul_le_mul_of_nonneg_left U.2 p.le,(abs_le.mp B).2]⟩

end CollatzConjecture.Ceiling.FirstWordCount

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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


/-- Each start is counted at most once. -/
noncomputable def keelFirst (X : ℝ) (y : ℕ) :=
  ((Icc 1 ⌊X⌋₊).filter (fun x : ℕ => (x:ℝ) ≤ X * firstWeight y x)).card

lemma keel_first (X : ℝ) (y : ℕ) :
    (keelFirst X y:ℝ) = keelArea X (firstWeight y) := by
  rw [keelFirst,← total_card]
  rfl

theorem keel_uniform (e : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ y, 0 < y →
      |scale*keelFirst X y/X-hitTrace y| < ε := by
  have s := scale_pos
  let δ := min (ε/(8*scale)) 1
  have d : 0 < δ := by unfold δ;positivity
  have r : δ ≤ 1 := min_le_right ..
  have b : 4*scale*δ ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
    exact le_of_eq (by field_simp;ring)
  obtain ⟨K,k⟩ := keel_common (sq_pos_of_pos d)
  filter_upwards [eventually_gt_atTop 0,tendsto_nat_floor_atTop.eventually
    (eventually_gt_atTop 0),keel_window K d,tendsto_nat_floor_atTop.eventually k,
    tendsto_nat_floor_atTop.eventually (uniform_first_weight _ (half_pos e))] with X p n v u t
  intro y o
  have q := keel_squeeze p n d r v (first_range y) (u y o)
  refine (abs_sub_le _ (scale*initialMean ⌊X⌋₊ (firstWeight y)) _).trans_lt
    (lt_of_le_of_lt (add_le_add_left (show |_ - _| ≤ ε/2 from ?_) _)
      (by linarith only [t y o]))
  rw [keel_first,div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  rw [show scale*keelArea X (firstWeight y)-X*(scale*initialMean ⌊X⌋₊ (firstWeight y)) =
    scale*(keelArea X (firstWeight y)-X*initialMean ⌊X⌋₊ (firstWeight y)) by ring,
    abs_mul,abs_of_pos s]
  exact (mul_le_mul_of_nonneg_left q s.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right b p.le])

end CollatzConjecture.Ceiling.FirstWordCount

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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

open NeighbourSlopeWalk

/-- Homogeneous inverse multiplier at most X/y. -/
def KeelSlope (X : ℝ) (y x t : ℕ) : Prop :=
  (2:ℝ)^t*y ≤ X*3^(odds t x)

lemma keel_slope (q : T^[t] x=y) :
    KeelSlope X y x t ↔ (x:ℝ) ≤ X*pathWeight x t := by
  have g := fee_numerator x t
  rw [q] at g
  rw [KeelSlope,← mul_le_mul_iff_right₀ (path_range x t).1,g,
    show pathWeight x t*(X*(3:ℝ)^(odds t x)) = (3:ℝ)^(odds t x)*(X*pathWeight x t) by ring,
    mul_le_mul_iff_right₀ (by positivity : 0 < (3:ℝ)^(odds t x))]

theorem keel_first_iff (b : 0 < x) :
    (x:ℝ) ≤ X * firstWeight y x ↔
      ∃ t, T^[t] x = y ∧ (∀ i < t, T^[i] x ≠ y) ∧ KeelSlope X y x t := by
  constructor
  · intro l
    by_cases h : Arrive y x
    · rw [firstWeight,dite_eq_left h] at l
      exact ⟨_,Nat.find_spec h,fun _ e => Nat.find_min h e,
        (keel_slope (Nat.find_spec h)).mpr l⟩
    rw [firstWeight,dite_eq_right h,mul_zero] at l
    exact ((by positivity : (0:ℝ) < x).not_ge l).elim
  rintro ⟨t,g,m,a⟩
  have h : Arrive y x := ⟨t,g⟩
  have e : Nat.find h = t := le_antisymm (Nat.find_min' h g)
    (not_lt.mp fun l => m _ l (Nat.find_spec h))
  rw [firstWeight,dite_eq_left h,e]
  exact (keel_slope g).mp a

end CollatzConjecture.Ceiling.FirstWordCount

namespace CollatzConjecture.Ceiling.FirstWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight FirstExitPredecessors
open PassageCount (fee_numerator)
open MovingLanding (total total_norm total_card entry entry_le entryCell entryDistance EntryLaw has_entry_law uniform_entry)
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

open NeighbourSlopeWalk

/-- All starts whose FIRST inverse word has slope at most X/y.
No imposed bound on the start or on the word length. -/
def keelStarts (X : ℝ) (y : ℕ) : Set ℕ := {x | 0 < x ∧
  ∃ t, T^[t] x = y ∧ (∀ i < t, T^[i] x ≠ y) ∧ KeelSlope X y x t}

theorem keel_starts (p : 0 ≤ X) (y : ℕ) :
    (keelStarts X y).Finite ∧ (keelStarts X y).ncard = keelFirst X y := by
  let S := (Icc 1 ⌊X⌋₊).filter (fun x : ℕ => (x:ℝ) ≤ X * firstWeight y x)
  have e : keelStarts X y = ↑S := by
    ext x
    simp only [keelStarts,Set.mem_ofPred_eq,S,mem_coe,mem_filter,mem_Icc]
    constructor
    · rintro ⟨b,h⟩
      have l := (keel_first_iff b).mpr h
      exact ⟨⟨b,(Nat.le_floor_iff p).mpr (l.trans
        (mul_le_of_le_one_right p (first_range y x).2))⟩,l⟩
    rintro ⟨⟨b,_⟩,l⟩
    exact ⟨b,(keel_first_iff b).mp l⟩
  rw [e,Set.ncard_coe_finset]
  exact ⟨S.finite_toSet,rfl⟩

lemma keel_first_bound (p : 0 ≤ X) (y : ℕ) : (keelFirst X y:ℝ) ≤ X := by
  refine le_trans (b:=(⌊X⌋₊:ℝ)) ?_ (Nat.floor_le p)
  apply Nat.cast_le.mpr
  rw [keelFirst]
  exact (card_filter_le _ _).trans (by simp)

theorem keel_count (e : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ y, 0 < y →
      |scale*(keelStarts X y).ncard/X-lapGap y*rootValue y| < ε := by
  filter_upwards [eventually_ge_atTop 0,keel_uniform e] with X p a
  intro y o
  rw [(keel_starts p y).2]
  exact a y o

end CollatzConjecture.Ceiling.FirstWordCount
