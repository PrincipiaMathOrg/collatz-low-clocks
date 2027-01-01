import Collatz.Ledger.PowerSixClasses
import Collatz.Ledger.PowerHarmonic
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.ShortcutOrbitCompression
import Collatz.Ledger.ShortcutEndpointPrefixScore

/-!
# An endpoint budget allowing growth with the endpoint

The dyadic endpoint estimate is unconditional. The application to Collatz
requires a bound on the callers assigned to bad endpoints.
-/
namespace CollatzConjecture.EndpointMultiplicity

open Finset PowerHarmonic PowerSixTree
open scoped Classical
noncomputable section

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def level (e : ℕ) := Nat.log 2 e
def b : ℝ := 1414213 / 1000000
def High (e : ℕ) := 0 < e ∧ (b^2) ^ level e ≤ 512 * 3 ^ shortcutOddCount (level e) e
def block (p : ℕ) := (range (2 ^ p * 2)).filter (fun e => High e ∧ level e = p)

def growth : ℝ := 103527 / 100000
private def a : ℝ := 1732051 / 1000000
def ratio : ℝ := (1 + a) / b * (growth / 2)

theorem growth_bounds : 2 < growth ^ 20 ∧ ratio < 1 := by
  norm_num [ratio,growth,a,b]

theorem mem_block (e p : ℕ) : e ∈ block p ↔ High e ∧ level e = p := by
  rw [block, mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_, rfl⟩
  rw [mem_range, ← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) _

private theorem compare (p m : ℕ) (h : (b^2)^p ≤ 512 * 3^m) :
    b^p ≤ 32*a^m := by
  have A : 3 ≤ a^2 := by norm_num [a]
  have h2 : (b^p)^2 ≤ (32*a^m)^2 := by
    rw [mul_pow, ←pow_mul, ←pow_mul, Nat.mul_comm p, Nat.mul_comm m, pow_mul, pow_mul]
    calc
      _ ≤ 512 * (3:ℝ)^m := h
      _ ≤ 32^2 * (a^2)^m := by gcongr; norm_num
  have pos : 0 ≤ 32 * a ^ m := by unfold a; positivity
  nlinarith

theorem block_estimate (p : ℕ) :
    ((block p).card : ℝ) * (growth/2)^p ≤ 64 * ratio^p := by
  have cnt : ((block p).card : ℝ) * b^p ≤ 64*(1+a)^p := by
    calc
      _ = ∑ _e ∈ block p, b^p := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ e ∈ block p, 32*a^shortcutOddCount p e := by
          apply sum_le_sum
          intro e he
          obtain ⟨⟨_,h⟩,rfl⟩ := (mem_block e p).mp he
          exact compare _ _ h
      _ ≤ ∑ e ∈ range (2^p*2), 32*a^shortcutOddCount p e :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => by unfold a; positivity)
      _ = _ := by rw [← mul_sum, sum_shortcutOddCount_pow_dyadic, two_smul]; ring
  calc
    _ ≤ (64*(1+a)^p/b^p)*(growth/2)^p :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (by unfold b; positivity)).mpr cnt)
          (by unfold growth; positivity)
    _ = _ := by rw [ratio, mul_pow ((1+a)/b), div_pow (1+a) b]; ring

def tariff (e : ℕ) : ℝ := if High e then (growth/2)^level e else 0

theorem tariff_nn (e : ℕ) : 0 ≤ tariff e := by
  unfold tariff growth
  split <;> positivity

theorem tariff_summable : Summable tariff := by
  have g : Summable (fun n : ℕ => 64 * ratio^n) :=
    (summable_geometric_of_lt_one (by unfold ratio growth a b; positivity)
      growth_bounds.2).mul_left _
  apply summable_of_sum_range_le tariff_nn (c:=∑' j : ℕ, 64*ratio^j)
  intro n
  let s := range ((range n).sup level + 1)
  calc
    _ ≤ ∑ e ∈ range n, ∑ p ∈ s, if e ∈ block p then (growth/2)^p else 0 := by
        apply sum_le_sum
        intro e he
        have l : level e ∈ s := mem_range.mpr (Nat.lt_succ_of_le (le_sup he))
        rw [sum_eq_single_of_mem (level e) l]
        · simp [tariff,mem_block]
        · intro p _ h
          simp [mem_block,Ne.symm h]
    _ ≤ ∑ p ∈ s, 64 * ratio^p := by
        rw [sum_comm]
        apply sum_le_sum
        intro p _
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        apply le_trans _ (block_estimate p)
        apply mul_le_mul_of_nonneg_right _ (by unfold growth; positivity)
        exact_mod_cast card_le_card (show ((range n).filter (fun e => e ∈ block p)) ⊆
          block p from fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := g.sum_le_tsum s (fun _ _ => by unfold ratio growth a b; positivity)

/-- v is the Lean comparison index, with actual caller 2*v+1. -/
abbrev Problem := Loss (PowerSixClasses.trit 0) (PowerBoundarySummable.label true)

def assigned (f : ℕ → ℕ) (n e : ℕ) : ℝ :=
  ∑ v ∈ range n, if f (2*v+1) = e then term Problem v else 0

/-- No compatibility between the choices for different finite cutoffs is needed. -/
theorem from_assigned {C : ℝ} (pos : 0 ≤ C)
    (bound : ∀ n, ∃ f, ∀ e, assigned f n e ≤ C * tariff e) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply (PowerSixClasses.open_steps_iff 0 (by decide) true).mpr
  apply thin_iff.mp
  apply summable_of_sum_range_le (nn Problem) (c:=C * ∑' e, tariff e)
  intro n
  obtain ⟨f,h⟩ := bound n
  let t := (range n).image (fun v => f (2*v+1))
  calc
    _ = ∑ e ∈ t, assigned f n e := by
        unfold assigned
        rw [sum_comm]
        apply sum_congr rfl
        intro v hv
        have hv' : f (2*v+1) ∈ t := mem_image_of_mem _ hv
        simp [hv']
    _ ≤ ∑ e ∈ t, C * tariff e := sum_le_sum (fun e _ => h e)
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (tariff_summable.sum_le_tsum t
          (fun e _ => tariff_nn e)) pos

/-- All callers in S allocated to the endpoint, whether or not they are failures. -/
def load (f : ℕ → ℕ) (n e : ℕ) : ℝ :=
  ∑ v ∈ range n, if v%3=0 ∧ f (2*v+1)=e then
      (e:ℝ)/(2*(v:ℝ)+1) else 0

def Routes (f : ℕ → ℕ) : Prop :=
  ∀ u, u%6=1 → ¬ReachesOne u → High (f u) ∧ ¬ReachesOne (f u)

private theorem failure {v : ℕ} (h : Problem v) :
    v%3=0 ∧ ¬ReachesOne (2*v+1) := by
  refine ⟨h.1, ?_⟩
  exact (not_imp.mp h.2).1

private theorem cost (f : ℕ → ℕ) (n e : ℕ) :
    (e:ℝ) * assigned f n e ≤ 2 * load f n e := by
  unfold assigned load
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro v _
  by_cases a : f (2*v+1)=e
  · by_cases p : Problem v
    · rw [ite_eq_left a,ite_eq_left ⟨(failure p).1,a⟩,yes p]
      have ev : (0:ℝ) ≤ e := by positivity
      field_simp
      linarith
    rw [no p]
    simp only [ite_self,mul_zero]
    split <;> positivity
  · simp [a]

private theorem level_lower {e : ℕ} (h : High e) :
    (2:ℝ)^level e ≤ e := by
  exact_mod_cast (Nat.pow_log_le_self 2 (ne_of_gt h.1))

theorem growth_allowance (e : ℕ) :
    (e:ℝ) ≤ (2 * growth ^ level e) ^ 20 := by
  have h : (e:ℝ) < 2 ^ (level e + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) e)
  rw [mul_pow, ← pow_mul,Nat.mul_comm,pow_mul]
  rw [pow_succ] at h
  apply h.le.trans
  rw [mul_comm]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) growth_bounds.1.le _)
    (by positivity) (by positivity)

/-- The only incidence bound needed here is for nonconvergent endpoints.
The factor growth^p allows more than a twentieth power, up to a constant. -/
theorem from_load {C : ℝ} (pos : 0 ≤ C)
    (bound : ∀ n, ∃ f, Routes f ∧ ∀ e, High e → ¬ReachesOne e →
      load f n e ≤ C * growth ^ level e) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply from_assigned (C:=2*C) (by positivity)
  intro n
  obtain ⟨f,route,h⟩ := bound n
  refine ⟨f,fun e => ?_⟩
  by_cases g : High e ∧ ¬ReachesOne e
  · have cap := h e g.1 g.2
    have z : (0:ℝ)<e := by exact_mod_cast g.1.1
    rw [tariff,ite_eq_left g.1,div_pow,←mul_div_assoc]
    calc
      _ ≤ 2 * (C * growth ^ level e) / (e:ℝ) := by
          apply (le_div_iff₀ z).mpr
          rw [mul_comm]
          exact (cost f n e).trans (mul_le_mul_of_nonneg_left cap (by norm_num))
      _ ≤ _ := by
          rw [←mul_assoc]
          exact div_le_div_of_nonneg_left (by unfold growth; positivity) (by positivity)
            (level_lower g.1)
  · have eq : assigned f n e = 0 := by
      apply sum_eq_zero
      intro v _
      split
      · next h' =>
          apply no
          intro p
          obtain ⟨l,a⟩ := failure p
          apply g
          rw [←h']
          exact route _ (by omega) a
      · rfl
    rw [eq]
    exact mul_nonneg (by positivity) (tariff_nn e)

/-- The pointwise scaled bound is stated using an integer power so no
rounding of a real exponent is needed. -/
theorem from_twentieth {C : ℝ} (pos : 0 ≤ C)
    (bound : ∀ n, ∃ f, Routes f ∧ ∀ e, High e → ¬ReachesOne e →
      (load f n e)^20 ≤ C^20 * (e:ℝ)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply from_load (C:=C*2) (by positivity)
  intro n
  obtain ⟨f,h,k⟩ := bound n
  refine ⟨f,h,fun e g neg => ?_⟩
  by_contra! bad
  have le : (load f n e)^20 ≤ (C*2*growth^level e)^20 := by
    rw [mul_assoc,mul_pow]
    exact (k e g neg).trans (mul_le_mul_of_nonneg_left (growth_allowance e) (by positivity))
  exact (not_lt_of_ge le) (pow_lt_pow_left₀ bad (by unfold growth; positivity) (by decide))

/-- A large odd-count class, independent of the search implementation.
This checks the moment for any nonnegative weight bounded by
e^(-19/20) on this class. -/
theorem endpoint_moment (w : ℕ → ℝ) (nnw : ∀ e, 0 ≤ w e)
    (outside : ∀ e, ¬High e → w e = 0)
    (small : ∀ e, High e → w e ^ 20 * (e:ℝ)^19 ≤ 1) :
    Summable w := by
  refine Summable.of_nonneg_of_le nnw ?_ (tariff_summable.mul_left 2)
  intro e
  by_cases h : High e
  · have pos : 0 < (e:ℝ) := by exact_mod_cast h.1
    have cal : (w e * e)^20 ≤ (e:ℝ) := by
      rw [mul_pow,show (e:ℝ)^20=(e:ℝ)^19*e by ring, ←mul_assoc]
      simpa using mul_le_mul_of_nonneg_right (small e h) pos.le
    have le : w e * e ≤ 2*growth^level e := by
      by_contra! bad
      exact (not_lt_of_ge (cal.trans (growth_allowance e)))
        (pow_lt_pow_left₀ bad (by unfold growth; positivity) (by decide))
    rw [tariff,ite_eq_left h,div_pow,←mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left (level_lower h) (nnw e)).trans le)
  rw [outside _ h]
  exact mul_nonneg (by norm_num) (tariff_nn e)

/-- Every endpoint surviving the 27 * 2^p threshold test is in High. -/
theorem gate_high {u p : ℕ} (lo : 27 * 2^p ≤ u) (hi : u < 54 * 2^p)
    (miss : 81 * 54 * 2^p < 82 * 768 * 3^shortcutOddCount p u) : High u := by
  have hp : 0 < 2^p := by positivity
  have pos : 0 < u := by omega
  have l : p ≤ level u := Nat.le_log_of_pow_le (by decide) (by omega)
  have h : 2 ^ level u ≤ u := Nat.pow_log_le_self 2 (by omega)
  have c : level u < p+6 := by
    by_contra! bad
    have b := Nat.pow_le_pow_right (by decide : 0<2) bad
    rw [pow_add] at b
    norm_num at b
    omega
  have up : 2^level u ≤ 2^(p+5) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have o : shortcutOddCount p u ≤ shortcutOddCount (level u) u := by
    conv_rhs => rw [←Nat.add_sub_of_le l,shortcutOddCount_add]
    omega
  have m := Nat.pow_le_pow_right (by decide : 0<3) o
  rw [pow_add] at up
  norm_num at up
  have raw : 2 ^ level u ≤ 512 * 3 ^ shortcutOddCount (level u) u := by omega
  refine ⟨pos,?_⟩
  apply (pow_le_pow_left₀ (sq_nonneg b) (show b^2 ≤ 2 by norm_num [b]) (level u)).trans
  exact_mod_cast raw

def threshold (p : ℕ) : ℝ := (b^2/2)^p / 4
def Drop (n j : ℕ) := (3:ℝ)^shortcutOddCount j n / 2^j < threshold (level n)

theorem drop_by_level {n : ℕ} (hn : 0<n) (low : ¬High n) :
    Drop n (level n) := by
  have a : 512 * (3:ℝ)^shortcutOddCount (level n) n < (b^2) ^ level n :=
    lt_of_not_ge (fun h => low ⟨hn,h⟩)
  rw [Drop,threshold,div_pow,div_right_comm]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by
    linarith [show 0 < (3:ℝ)^shortcutOddCount (level n) n by positivity])

def clock (n : ℕ) : ℕ :=
  if h : ∃ j, Drop n j then Nat.find h else 0

theorem clock_spec {n : ℕ} (hn : 0<n) (low : ¬High n) :
    Drop n (clock n) ∧ clock n ≤ level n ∧ ∀ i < clock n, ¬Drop n i := by
  have h : ∃ j, Drop n j := ⟨_,drop_by_level hn low⟩
  rw [clock,dite_eq_left h]
  exact ⟨Nat.find_spec h,Nat.find_min' h (drop_by_level hn low),fun _ hi => Nat.find_min h hi⟩

/-- Use the first prefix below the threshold, which bounds the affine remainder. -/
theorem step_lower {n : ℕ} (hn : 0<n) (low : ¬High n) :
    shortcutStep^[clock n] n < n := by
  obtain ⟨s,r,_⟩ := clock_spec hn low
  have p : 1 ≤ level n := by
    by_contra! h
    have z : level n = 0 := by omega
    have a := drop_by_level hn low
    norm_num [Drop,z,shortcutOddCount,threshold] at a
  have small : (shortcutSlope (clock n) n : ℝ) / (2:ℝ)^clock n < 1/4 := by
    rw [shortcutSlope_eq_three_pow]
    push_cast
    apply lt_of_lt_of_le s
    exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num [b])
      (by norm_num [b])) (by norm_num)
  have err : (3/2 : ℝ)^level n ≤ (3/4:ℝ)*n := by
    have d := pow_le_pow_of_le_one (show (0:ℝ)≤3/4 by norm_num) (by norm_num) p
    rw [pow_one] at d
    have v : (2:ℝ)^level n ≤ n := by
      exact_mod_cast (Nat.pow_log_le_self 2 (ne_of_gt hn))
    rw [show (3/2:ℝ)=3/4*2 by norm_num,mul_pow]
    exact mul_le_mul d v (by positivity) (by norm_num)
  have t := shortcutIterate_add_one_le_affine (clock n) n
  have mono := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) r
  have s := mul_lt_mul_of_pos_right small (by exact_mod_cast hn : (0:ℝ)<n)
  have goal : (shortcutStep^[clock n] n : ℝ) < n := by linarith
  exact_mod_cast goal

/-- A fully specified option that needs no comparison oracle.
The iteration may leave the residue class of its original caller. -/
def stop (n : ℕ) : ℕ :=
  if _z : n=0 then 0
  else if _h : High n then n
  else stop (shortcutStep^[clock n] n)
termination_by n
decreasing_by exact step_lower (Nat.pos_of_ne_zero _z) _h

private theorem stable (n k : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (PowerBoundarySummable.stable false _)

theorem stop_spec (n : ℕ) (hn : 0<n) :
    High (stop n) ∧ stop n ≤ n ∧ (ReachesOne n ↔ ReachesOne (stop n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [stop, dite_eq_right (ne_of_gt hn)]
    split
    · next h => exact ⟨h,le_rfl,Iff.rfl⟩
    · next h =>
      have lt := step_lower hn h
      have p : 0 < shortcutStep^[clock n] n := by
        obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (clock n) n
        rw [←hi]
        exact iterate_collatzStep_pos hn i
      obtain ⟨a,b,c⟩ := ih _ lt p
      exact ⟨a,b.trans lt.le,(stable _ _).trans c⟩

theorem stop_routes : Routes stop := by
  intro u hu bad
  obtain ⟨a,_,c⟩ := stop_spec u (by omega)
  exact ⟨a,fun h => bad (c.mpr h)⟩

/-- The sole unproved hypothesis for this particular route. The power of
the constant is absorbed into K. No integer has to be classified by a
convergence oracle to compute its endpoint or load. -/
def BadLoad : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n e : ℕ, High e → ¬ReachesOne e →
    (load stop n e)^20 ≤ K * (e:ℝ)

theorem open_steps_iff_badLoad :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ BadLoad := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨0,le_rfl,fun _ e h bad => False.elim (bad (collatz_of_open_steps a b e h.1))⟩
  · rintro ⟨K,hK,h⟩
    apply from_twentieth (C:=K+1) (by positivity)
    intro n
    refine ⟨stop,stop_routes,fun e he bad => (h n e he bad).trans ?_⟩
    have large : K ≤ (K+1)^20 := by
      have p := pow_le_pow_right₀ (show 1 ≤ K+1 by linarith) (by decide : 1 ≤ 20)
      rw [pow_one] at p
      linarith
    exact mul_le_mul_of_nonneg_right large (by positivity)

#print axioms growth_bounds
#print axioms tariff_summable
#print axioms growth_allowance
#print axioms from_load
#print axioms from_twentieth
#print axioms endpoint_moment
#print axioms gate_high
#print axioms clock_spec
#print axioms step_lower
#print axioms stop_spec
#print axioms stop_routes
#print axioms open_steps_iff_badLoad
/-- The one-step relation excludes callers which have already stopped. -/
def Edge (u y : ℕ) : Prop :=
  0<u ∧ ¬High u ∧ shortcutStep^[clock u] u=y

def slope (u j : ℕ) : ℝ := (3:ℝ)^shortcutOddCount j u / 2^j

private theorem slope_bounds {u y : ℕ} (h : Edge u y) :
    threshold (level u)/2 ≤ slope u (clock u) ∧ slope u (clock u) ≤ 1 := by
  obtain ⟨d,_,f⟩ := clock_spec h.1 h.2.1
  have ht : threshold (level u) ≤ 1 := by
    unfold threshold
    have t := pow_le_one₀ (show (0:ℝ) ≤ b^2/2 by norm_num [b])
      (show b^2/2 ≤ 1 by norm_num [b]) (n:=level u)
    linarith
  refine ⟨?_,le_trans (le_of_lt d) ht⟩
  cases e : clock u with
  | zero => simp [slope,shortcutOddCount];linarith
  | succ k =>
    have r := le_of_not_gt (f k (by omega))
    unfold slope
    have t : shortcutOddCount k u ≤ shortcutOddCount (k+1) u := by
      rw [shortcutOddCount_add];omega
    rw [pow_succ,← div_div]
    exact div_le_div_of_nonneg_right (r.trans
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) t) (by positivity)))
      (by norm_num)

/-- Keeping the first such clock bounds the absolute affine error by k/3. -/
theorem edge_affine {u y : ℕ} (h : Edge u y) :
    slope u (clock u) * u ≤ y ∧
    (y:ℝ) ≤ slope u (clock u) * u + (clock u:ℝ)/3 := by
  obtain ⟨d,_,f⟩ := clock_spec h.1 h.2.1
  let k := clock u
  let D := slope u k
  let F (i : ℕ) := if Even (shortcutStep^[i] u) then (0:ℝ)
    else (2:ℝ)^i / 3^(shortcutOddCount i u + 1)
  have eq : (y:ℝ) = D*(u:ℝ) + ∑ i ∈ range k, D * F i := by
    rw [← mul_sum,←mul_add]
    change (y:ℝ) = D*((u:ℝ)+∑ i ∈ range k, if Even (shortcutStep^[i] u) then
      (0:ℝ) else (2:ℝ)^i / 3^(shortcutOddCount i u + 1))
    rw [←shortcutEndpointScore_eq_sum]
    dsimp only [D,slope,shortcutEndpointScore,k]
    rw [h.2.2]
    field_simp
  have nn (i : ℕ) : 0 ≤ D*F i := by
    unfold D slope F
    split <;> positivity
  have small (i : ℕ) (hi : i ∈ range k) : D*F i ≤ 1/3 := by
    have t : D ≤ (3:ℝ)^shortcutOddCount i u / 2^i :=
      le_trans (le_of_lt d) (le_of_not_gt (f i (mem_range.mp hi)))
    unfold F
    split
    · norm_num
    · rw [pow_succ]
      calc
        _ ≤ ((3:ℝ)^shortcutOddCount i u / 2^i) * (2^i / (3^shortcutOddCount i u * 3)) :=
            mul_le_mul_of_nonneg_right t (by positivity)
        _ = _ := by field_simp
  have upper := sum_le_sum small
  rw [sum_const,card_range,nsmul_eq_mul] at upper
  rw [eq]
  exact ⟨le_add_of_nonneg_right (sum_nonneg (fun i _ => nn i)),
    add_le_add_right (by simpa [k,div_eq_mul_inv] using upper) _⟩

theorem edge_level {u y : ℕ} (h : Edge u y) : level u < 2 * level y + 8 := by
  have p := (slope_bounds h).1
  have low : (2:ℝ)^level u ≤ u := by exact_mod_cast Nat.pow_log_le_self 2 (ne_of_gt h.1)
  have z : (b^2)^level u ≤ 8 * (y:ℝ) := by
    have a := (mul_le_mul p low (by positivity) (by unfold slope; positivity)).trans
      (edge_affine h).1
    rw [threshold,div_pow] at a
    field_simp at a
    linarith
  have w : (2:ℝ)^level u ≤ (8*(y:ℝ))^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by unfold b; positivity) z 2)
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [b]) _
  have bound : 2^level u ≤ (8*y)^2 := by exact_mod_cast w
  have high : y < 2^(level y+1) := Nat.lt_pow_succ_log_self (by decide) y
  by_contra! g
  have m := Nat.pow_le_pow_right (by decide : 0<2) g
  have f : 8*y < 2^(level y+4) := by
    rw [show level y+4=level y+1+3 by omega,pow_add]
    norm_num
    omega
  have t := Nat.pow_lt_pow_left f (by decide : 2≠0)
  rw [←pow_mul,show (level y+4)*2=2*level y+8 by omega] at t
  omega

#print axioms edge_affine
#print axioms edge_level
private theorem one_slice (S : Finset ℕ) (y k a : ℕ)
    (h : ∀ u ∈ S, Edge u y ∧ clock u=k ∧ shortcutOddCount k u=a) :
    (∑ u ∈ S, (y:ℝ)/u) ≤ ((k:ℝ)+1)^2 := by
  rcases S.eq_empty_or_nonempty with he | hs
  · simp [he,sq_nonneg]
  let d := (3:ℝ)^a/2^k
  have dp : 0 < d := by unfold d; positivity
  have db (u : ℕ) (hu : u ∈ S) : slope u (clock u) = d := by
    obtain ⟨_,c,r⟩ := h u hu
    rw [slope,c,r]
  have aff (u : ℕ) (hu : u ∈ S) :
      d*u ≤ y ∧ (y:ℝ) ≤ d*u + (k:ℝ)/3 := by
    have t := edge_affine (h u hu).1
    rwa [db u hu,(h u hu).2.1] at t
  have pay (u : ℕ) (hu : u ∈ S) : (y:ℝ)/u ≤ d*((k:ℝ)+1) := by
    obtain ⟨e,c,_⟩ := h u hu
    have s : k ≤ level u := c ▸ (clock_spec e.1 e.2.1).2.1
    have t : (2:ℝ)^k ≤ u := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) s).trans
        (Nat.pow_log_le_self 2 (ne_of_gt e.1))
    have one : 1 ≤ d*u := by
      dsimp only [d]
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact t.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    apply (div_le_iff₀ (by exact_mod_cast e.1 : 0 < (u:ℝ))).mpr
    nlinarith [(aff u hu).2,mul_le_mul_of_nonneg_left one (show 0 ≤ (k:ℝ) by positivity)]
  let l := S.min' hs
  let r := S.max' hs
  have hl : l ∈ S := min'_mem _ _
  have hr : r ∈ S := max'_mem _ _
  have sz : S.card + l ≤ r+1 := by
    have sub : S ⊆ Icc l r := fun u hu => mem_Icc.mpr ⟨min'_le _ _ hu,le_max' _ _ hu⟩
    have small := card_le_card sub
    rw [Nat.card_Icc] at small
    have hle : l ≤ r := min'_le _ _ hr
    omega
  have sz' : (S.card:ℝ)+l ≤ (r:ℝ)+1 := by exact_mod_cast sz
  have upper : d ≤ 1 := (db l hl) ▸ (slope_bounds (h l hl).1).2
  have lim : (S.card:ℝ)*d ≤ (k:ℝ)+1 := by
    linarith [(aff l hl).2,(aff r hr).1,mul_le_mul_of_nonneg_left sz' dp.le]
  apply (sum_le_sum pay).trans
  rw [sum_const,nsmul_eq_mul,←mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right lim (by positivity)

/-- An unlabelled finite subset of *all* immediate callers of y. -/
theorem incoming (S : Finset ℕ) (y : ℕ) (h : ∀ u ∈ S, Edge u y) :
    (∑ u ∈ S, (y:ℝ)/u) ≤ (2*(level y:ℝ)+8)^4 := by
  let M := 2*level y+8
  let keys := (range M) ×ˢ (range M)
  let key (u : ℕ) := (clock u,shortcutOddCount (clock u) u)
  have inside (u : ℕ) (hu : u ∈ S) : key u ∈ keys := by
    have e := h u hu
    have a : clock u < M :=
      lt_of_le_of_lt (clock_spec e.1 e.2.1).2.1 (edge_level e)
    exact mem_product.mpr ⟨mem_range.mpr a,mem_range.mpr
      (lt_of_le_of_lt (shortcutOddCount_le _ _) a)⟩
  calc
    _ = ∑ z ∈ keys, ∑ u ∈ S, if key u=z then (y:ℝ)/u else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u hu
        simp [inside u hu]
    _ ≤ ∑ _z ∈ keys, (M:ℝ)^2 := by
        apply sum_le_sum
        rintro ⟨k,a⟩ hz
        have m : (k:ℝ)+1 ≤ M := by
          exact_mod_cast Nat.succ_le_of_lt (mem_range.mp (mem_product.mp hz).1)
        rw [←sum_filter]
        apply le_trans _ (pow_le_pow_left₀ (by positivity) m 2)
        apply one_slice _ _ _ a
        intro u hu
        obtain ⟨s,t⟩ := mem_filter.mp hu
        obtain ⟨l,r⟩ := Prod.mk.inj t
        exact ⟨h u s,l,by rwa [← l]⟩
    _ = _ := by
        rw [sum_const,nsmul_eq_mul]
        simp only [keys,card_product,card_range,M]
        push_cast
        ring

#print axioms incoming
/-- Endpoints stay fixed, so iteration to a chosen depth includes all
paths ending earlier. -/
def parent (u : ℕ) : ℕ :=
  if u=0 ∨ High u then u else shortcutStep^[clock u] u

theorem parent_or_edge {u : ℕ} (hu : 0<u) : u = parent u ∨ Edge u (parent u) := by
  unfold parent
  split
  · exact Or.inl rfl
  · next h => exact Or.inr ⟨hu,fun z => h (Or.inr z),rfl⟩

theorem parent_pos {u : ℕ} (hu : 0<u) : 0 < parent u := by
  rcases parent_or_edge hu with h|h
  · exact h ▸ hu
  rw [←h.2.2]
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (clock u) u
  rw [←hi]
  exact iterate_collatzStep_pos hu i

theorem parent_iterate_pos {u : ℕ} (hu : 0<u) (k : ℕ) : 0 < parent^[k] u := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact parent_pos ih

def limit (p : ℕ) : ℕ := 2*p+8

def bill (p : ℕ) : ℝ := 1 + (2*(p:ℝ)+8)^4

def allowance : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t+1, p => bill p * allowance t (limit p)

theorem allowance_nn (t p : ℕ) : 0 ≤ allowance t p := by
  induction t generalizing p with
  | zero => simp [allowance]
  | succ t ih =>
    rw [allowance]
    exact mul_nonneg (by unfold bill; positivity) (ih _)

theorem allowance_mono (t : ℕ) : Monotone (allowance t) := by
  induction t with
  | zero => intro i j _; simp [allowance]
  | succ t ih =>
    intro i j h
    rw [allowance,allowance]
    exact mul_le_mul (by unfold bill; gcongr)
      (ih (by unfold limit; omega)) (allowance_nn _ _) (by unfold bill; positivity)

private theorem padded_incoming (S : Finset ℕ) {e : ℕ} (he : 0<e)
    (h : ∀ u ∈ S, 0<u ∧ parent u=e) :
    (∑ u ∈ S, (e:ℝ)/u) ≤ bill (level e) := by
  have t : ∀ u ∈ S.erase e, Edge u e := by
    intro u hu
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    obtain ⟨hu',p⟩ := h u mem
    rw [←p]
    exact (parent_or_edge hu').resolve_left (by rwa [p])
  have b := incoming _ _ t
  unfold bill
  by_cases g : e ∈ S
  · rw [← add_sum_erase _ _ g,div_self (by exact_mod_cast (ne_of_gt he))]
    exact add_le_add_right b _
  rw [erase_eq_of_notMem g] at b
  linarith

/-- A uniform upper bound on all callers reaching an endpoint within t
recursive jumps. No convergence or disjointness hypothesis. -/
theorem layers (t : ℕ) (S : Finset ℕ) {e : ℕ} (he : 0<e)
    (h : ∀ u ∈ S, 0<u ∧ parent^[t] u=e) :
    (∑ u ∈ S, (e:ℝ)/u) ≤ allowance t (level e) := by
  induction t generalizing S e with
  | zero =>
    have sub : S ⊆ {e} := by
      intro u hu
      exact mem_singleton.mpr (h u hu).2
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [sum_singleton,div_self (by exact_mod_cast (ne_of_gt he)),allowance]
  | succ t ih =>
    let f := parent^[t]
    let T := S.image f
    have sub : ∀ v ∈ T, 0<v ∧ parent v=e := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      refine ⟨parent_iterate_pos (h u hu).1 t,?_⟩
      exact (Function.iterate_succ_apply' parent t u).symm.trans (h u hu).2
    let L := allowance t (limit (level e))
    calc
      _ = ∑ v ∈ T, ∑ u ∈ S, if f u=v then (e:ℝ)/u else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro u hu
          have m : f u ∈ T := mem_image_of_mem _ hu
          simp [m]
      _ ≤ ∑ v ∈ T, (e:ℝ)/v * L := by
          apply sum_le_sum
          intro v hv
          obtain ⟨pos,eq⟩ := sub v hv
          have d : level v ≤ limit (level e) := by
            rcases parent_or_edge pos with same|edge
            · rw [same.trans eq]; unfold limit; omega
            · rw [eq] at edge
              exact (edge_level edge).le
          rw [←sum_filter]
          let A := S.filter fun u => f u=v
          have g : ∀ u ∈ A, 0<u ∧ parent^[t] u=v := by
            intro u hu
            obtain ⟨m,r⟩ := mem_filter.mp hu
            exact ⟨(h u m).1,r⟩
          have z : (∑ u ∈ A, (v:ℝ)/u) ≤ L := (ih A pos g).trans (allowance_mono t d)
          apply le_trans _ (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (e:ℝ)/v))
          rw [mul_sum]
          apply sum_le_sum
          intro u hu
          have vp : (v:ℝ)≠0 := by exact_mod_cast (ne_of_gt pos)
          rw [← mul_div_assoc,div_mul_cancel₀ _ vp]
      _ ≤ _ := by
          rw [←sum_mul,allowance]
          exact mul_le_mul_of_nonneg_right (padded_incoming T he sub) (allowance_nn _ _)

#print axioms layers
/-- The greatest number of generations presently affordable, computed
by rational inequalities alone. -/
def depths (p : ℕ) :=
  (range (p+1)).filter (fun t => allowance t p ≤ growth^p)

theorem nonempty_depths (p : ℕ) : (depths p).Nonempty := by
  refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  exact one_le_pow₀ (by norm_num [growth])

def depth (p : ℕ) := (depths p).max' (nonempty_depths p)

theorem depth_spec (p : ℕ) : allowance (depth p) p ≤ growth^p :=
  (mem_filter.mp (max'_mem _ (nonempty_depths p))).2

theorem depth_max {p t : ℕ} (le : t ≤ p) (pay : allowance t p ≤ growth^p) :
    t ≤ depth p :=
  le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),pay⟩)

def early (n e : ℕ) : ℝ :=
  ∑ v ∈ range n, if v%3=0 ∧ parent^[depth (level e)] (2*v+1)=e then
    (e:ℝ)/(2*(v:ℝ)+1) else 0

theorem early_bound (n e : ℕ) (he : 0<e) : early n e ≤ growth ^ level e := by
  let A := (range n).filter fun v =>
    v%3=0 ∧ parent^[depth (level e)] (2*v+1)=e
  let f := fun v : ℕ => 2*v+1
  have g : ∀ u ∈ A.image f, 0<u ∧ parent^[depth (level e)] u=e := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact ⟨by unfold f; omega,(mem_filter.mp hv).2.2⟩
  have a := (layers _ (A.image f) he g).trans (depth_spec (level e))
  have inj : Set.InjOn f (↑A : Set ℕ) := by
    intro x _ y _ eq
    unfold f at eq
    omega
  rw [sum_image inj] at a
  rw [early,←sum_filter]
  simpa only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using a

/-- Only charge the callers that still have not reached their final
endpoint after the funded depth. -/
def late (n e : ℕ) : ℝ :=
  ∑ v ∈ range n, if v%3=0 ∧ stop (2*v+1)=e ∧ parent^[depth (level e)] (2*v+1)≠e then
    (e:ℝ)/(2*(v:ℝ)+1) else 0

theorem split (n e : ℕ) : load stop n e ≤ early n e + late n e := by
  rw [load,early,late,←sum_add_distrib]
  apply sum_le_sum
  intro v _
  have a : 0 ≤ (e:ℝ)/(2*(v:ℝ)+1) := by positivity
  split_ifs <;> first | linarith | tauto

def DeepLoad : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n e : ℕ, High e → ¬ReachesOne e →
    late n e ≤ C * growth ^ level e

/-- The finite depth bound is proved. The load beyond it is open. -/
theorem open_steps_iff_deepLoad :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ DeepLoad := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨0,le_rfl,fun _ e h bad => False.elim (bad (collatz_of_open_steps a b e h.1))⟩
  · rintro ⟨C,pos,cap⟩
    apply from_load (C:=1+C) (by positivity)
    intro n
    refine ⟨stop,stop_routes,fun e h bad => ?_⟩
    rw [add_mul,one_mul]
    exact (split n e).trans (add_le_add (early_bound n e h.1) (cap n e h bad))

#print axioms depth_spec
#print axioms depth_max
#print axioms early_bound
#print axioms split
#print axioms open_steps_iff_deepLoad
private theorem allowance_bound (t p r : ℕ) (h : p+8 ≤ 2^r) :
    allowance t p ≤ (2:ℝ)^(t*(4*(r+t)+1)) := by
  induction t generalizing p r with
  | zero => simp [allowance]
  | succ t ih =>
    have l : limit p+8 ≤ 2^(r+1) := by rw [pow_succ];unfold limit;omega
    have m : 2*(p:ℝ)+8 ≤ 2^(r+1+t) := by
      have hi : limit p ≤ 2^(r+1+t) := (by omega : limit p ≤ 2^(r+1)).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      unfold limit at hi
      exact_mod_cast hi
    have b : bill p ≤ (2:ℝ)^(4*(r+1+t)+1) := by
      unfold bill
      rw [pow_succ (2:ℝ) (4*(r+1+t)),Nat.mul_comm 4,pow_mul]
      have g := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2*p+8) m 4
      linarith [one_le_pow₀ (show (1:ℝ)≤2^(r+1+t) from one_le_pow₀ (by norm_num)) (n:=4)]
    rw [allowance]
    apply (mul_le_mul b (ih _ _ l) (allowance_nn _ _) (by positivity)).trans
    rw [←pow_add,show 4*(r+1+t)+1 + t*(4*(r+1+t)+1) =
      (t+1)*(4*(r+(t+1))+1) by ring]

private theorem square_pow (s : ℕ) : (s+1)*(s+1)+8 ≤ 2^(s+4) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s+1+4=s+4+1 by omega,pow_succ]
    nlinarith

/-- A concrete unbounded number of recursive comparisons is absorbed. -/
theorem depth_lower (p : ℕ) : Nat.sqrt p / 100 ≤ depth p := by
  let s := Nat.sqrt p
  let t := s / 100
  have low : s*s ≤ p := Nat.le_sqrt.mp (le_refl _)
  have high : p < (s+1)*(s+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have t100 : 100*t ≤ s := by unfold t;omega
  have sub : t ≤ p := by nlinarith
  apply depth_max sub
  have init : p+8 ≤ 2^(s+4) := (by omega : p+8 ≤ (s+1)*(s+1)+8).trans (square_pow _)
  apply (allowance_bound t _ _ init).trans
  have exponent : t*(4*(s+4+t)+1)*20 ≤ p := by
    by_cases zero : t=0
    · simp [zero]
    have part : 4*(s+4+t)+1 ≤ 5*s := by omega
    nlinarith [Nat.mul_le_mul t100 part]
  by_contra! bad
  have lt := pow_lt_pow_left₀ bad (by unfold growth; positivity) (by decide : (20:ℕ)≠0)
  rw [←pow_mul,←pow_mul,Nat.mul_comm p,pow_mul] at lt
  have ll : (2:ℝ)^(t*(4*(s+4+t)+1)*20) ≤ (growth^20)^p :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) exponent).trans
      (pow_le_pow_left₀ (by norm_num) growth_bounds.1.le _)
  exact (not_lt_of_ge ll) lt

#print axioms depth_lower
/-- The late requests are indexed by v, so their actual callers are 2*v+1. -/
def Short (v : ℕ) :=
  let u := 2*v+1
  parent^[depth (level (stop u))] u = stop u

def Remaining (v : ℕ) := Problem v ∧ ¬Short v

/-- The early estimate holds even if the labels are ignored. -/
theorem early_thin : Thin (fun v => v%3=0 ∧ Short v) := by
  let A := fun v : ℕ => v%3=0 ∧ Short v
  let c := fun (v e : ℕ) => if stop (2*v+1)=e then term A v else 0
  have per (n e : ℕ) : (∑ v ∈ range n, c v e) ≤ 2 * tariff e := by
    by_cases g : High e
    · have z : (0:ℝ)<e := by exact_mod_cast g.1
      have upper : (e:ℝ) * (∑ v ∈ range n, c v e) ≤ 2 * early n e := by
        rw [early,mul_sum,mul_sum]
        apply sum_le_sum
        intro v _
        by_cases a : stop (2*v+1)=e
        · by_cases p : A v
          · have paid : parent^[depth (level e)] (2*v+1)=e := by
              rw [←a]
              exact p.2
            unfold c
            rw [ite_eq_left a,ite_eq_left ⟨p.1,paid⟩,yes p]
            field_simp
            linarith
          unfold c
          rw [no p]
          simp only [ite_self,mul_zero]
          split <;> positivity
        · simp only [c,ite_eq_right a,mul_zero]
          split <;> positivity
      rw [tariff,ite_eq_left g,div_pow,←mul_div_assoc]
      apply le_trans _ (div_le_div_of_nonneg_left (by unfold growth; positivity)
        (by positivity) (level_lower g))
      apply (le_div_iff₀ z).mpr
      rw [mul_comm]
      exact upper.trans (mul_le_mul_of_nonneg_left (early_bound n e g.1) (by norm_num))
    · have none (v : ℕ) : stop (2*v+1) ≠ e := by
        intro eq
        apply g
        rw [←eq]
        exact (stop_spec _ (by omega)).1
      simp [c,none,tariff,g]
  apply summable_of_sum_range_le (nn A) (c:=2 * ∑' e, tariff e)
  intro n
  let S := (range n).image (fun v => stop (2*v+1))
  calc
    _ = ∑ e ∈ S, ∑ v ∈ range n, c v e := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v hv
        have mem : stop (2*v+1) ∈ S := mem_image_of_mem _ hv
        simp [c,mem,A]
    _ ≤ ∑ e ∈ S, 2 * tariff e := sum_le_sum (fun e _ => per n e)
    _ ≤ _ := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (tariff_summable.sum_le_tsum S
          (fun e _ => tariff_nn e)) (by norm_num)

/-- Exact remaining obligation, with no pointwise bound on endpoint loads. -/
theorem open_steps_iff_remaining :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Thin Remaining := by
  rw [PowerSixClasses.open_steps_iff 0 (by decide) true,←thin_iff]
  constructor
  · intro h
    exact h.mono (fun _ a => a.1)
  intro h
  apply (early_thin.union h).mono
  intro v a
  by_cases b : Short v
  · exact Or.inl ⟨(failure a).1,b⟩
  exact Or.inr ⟨a,b⟩

#print axioms early_thin
#print axioms open_steps_iff_remaining
end
end CollatzConjecture.EndpointMultiplicity
