import Collatz.Community.Ledger.Row314FiniteDyadicPrefix
import Collatz.Ledger.BasinDensityBridge
import Mathlib.Analysis.PSeries

/-! The unnormalized E4 row restricted to the actual finite-clock timeouts. -/

namespace CollatzConjecture.Row314FullPendingRow
open Row314FiniteDyadicPrefix Function Filter Topology
noncomputable section

def weight (i n : ℕ) : ℝ :=
  (i : ℝ)^5 * (ArithmeticFunction.sigma 3 n : ℕ) / ((i : ℝ) + n)^8

def pending (i H n : ℕ) : ℝ := by
  classical exact if 0 < n ∧ ¬ Hit H n then weight i n else 0

def W (i H : ℕ) : ℝ := ∑' n, pending i H n

theorem weight_nonneg (i n : ℕ) : 0 ≤ weight i n := by unfold weight; positivity

private theorem sigma_le {n : ℕ} (hn : 0 < n) : ArithmeticFunction.sigma 3 n ≤ n^4 := by
  rw [ArithmeticFunction.sigma_apply]
  calc
    ∑ d ∈ n.divisors, d^3 ≤ n.divisors.card • n^3 :=
      Finset.sum_le_card_nsmul _ _ _ (fun d hd => Nat.pow_le_pow_left
        (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) _)
    _ ≤ n * n^3 := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
    _ = _ := by ring

theorem summable_weight (i : ℕ) : Summable (weight i) := by
  have series := (Real.summable_one_div_nat_pow.mpr (show 1 < 4 by decide)).mul_left ((i : ℝ)^5)
  apply Summable.of_nonneg_of_le (weight_nonneg i) _ series
  intro n
  by_cases hn : n = 0
  · subst n
    simp [weight]
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hσ : (ArithmeticFunction.sigma 3 n : ℝ) ≤ (n : ℝ)^4 := by
    exact_mod_cast sigma_le (Nat.pos_of_ne_zero hn)
  calc
    weight i n ≤ (i : ℝ)^5 * (n : ℝ)^4 / ((i : ℝ)+n)^8 := by unfold weight; gcongr
    _ ≤ (i : ℝ)^5 * (n : ℝ)^4 / (n : ℝ)^8 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ pos.le (le_add_of_nonneg_left (Nat.cast_nonneg i)) 8
    _ = (i : ℝ)^5 * (1 / (n : ℝ)^4) := by field_simp

theorem pending_nonneg (i H n : ℕ) : 0 ≤ pending i H n := by
  classical
  unfold pending
  split
  · exact weight_nonneg i n
  · exact le_rfl

theorem pending_le (i H n : ℕ) : pending i H n ≤ weight i n := by
  classical
  unfold pending
  split
  · exact le_rfl
  · exact weight_nonneg i n

theorem summable_pending (i H : ℕ) : Summable (pending i H) :=
  Summable.of_nonneg_of_le (pending_nonneg i H) (pending_le i H) (summable_weight i)

/-- The positive single-column floor, in the unnormalized real row. -/
theorem weight_floor {i j : ℕ} (hj : 0 < j) (hle : j ≤ i) (hoct : i ≤ 2*j) :
    (1:ℝ)/256 ≤ weight i j := by
  have h := (Rat.cast_le (K := ℝ)).2 (entry_floor hj hle hoct)
  unfold entry at h
  push_cast at h
  have pos : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have scaled := mul_le_mul_of_nonneg_left h pos.le
  calc
    (1:ℝ)/256 = i * (1/(256*(i:ℝ))) := by field_simp
    _ ≤ _ := scaled
    _ = weight i j := by unfold weight; ring

/-- Measured strict passage forces a finite hit of every positive start through i. -/
theorem hit_of_pass {i H n : ℕ} (hn : 0 < n) (hni : n ≤ i)
    (pass : W i H < 1/256) : Hit H n := by
  classical
  by_contra h
  obtain ⟨e, le, lt, miss⟩ := missing_octave H i n hn hni h
  let j := 2^e*n
  have hj : 0 < j := by dsimp [j]; positivity
  have lower := weight_floor hj le (Nat.le_of_lt lt)
  have term := (summable_pending i H).le_tsum j (fun k _ => pending_nonneg i H k)
  have live : pending i H j = weight i j := ite_eq_left ⟨hj,miss⟩
  rw [live] at term
  exact (not_le_of_gt pass) (lower.trans term)

/-- One dyadic column, independent of the deadline, pays the real row floor forever. -/
theorem failed_octave {n i : ℕ} (hn : 0 < n) (hni : n ≤ i) (fail : ¬ ReachesOne n) :
    ∃ e : ℕ, 2^e*n ≤ i ∧ i < 2*(2^e*n) ∧ ¬ ReachesOne (2^e*n) ∧
      ∀ H, (1:ℝ)/256 ≤ pending i H (2^e*n) := by
  have not_hit {a H : ℕ} (bad : ¬ ReachesOne a) : ¬ Hit H a := by
    rintro ⟨k, _, hk⟩
    exact bad ((reachesOne_iff_shortcut a).2 ⟨k,hk⟩)
  obtain ⟨e,lo,hi,_⟩ := missing_octave 0 i n hn hni (not_hit fail)
  have all_doubles (t : ℕ) : ¬ ReachesOne (2^t*n) := by
    induction t with
    | zero => simpa using fail
    | succ t ih =>
      rw [pow_succ, Nat.mul_comm (2^t) 2, Nat.mul_assoc]
      intro reaches
      obtain ⟨k,hk⟩ := (reachesOne_iff_shortcut _).1 reaches
      cases k with
      | zero =>
        simp only [iterate_zero_apply] at hk
        omega
      | succ k =>
        have halve : shortcutStep (2*(2^t*n)) = 2^t*n := by simp [shortcutStep]
        rw [iterate_succ_apply,halve] at hk
        exact ih ((reachesOne_iff_shortcut _).2 ⟨k,hk⟩)
  have hj : 0 < 2^e*n := by positivity
  refine ⟨e,lo,hi,all_doubles e,fun H => ?_⟩
  have eq : pending i H (2^e*n) = weight i (2^e*n) := ite_eq_left ⟨hj,not_hit (all_doubles e)⟩
  rw [eq]
  exact weight_floor hj lo (Nat.le_of_lt hi)

/-- A literal ordinary nonarriver blocks all larger indices at every deadline. -/
theorem failed_blocks {n : ℕ} (hn : 0 < n) (fail : ¬ ReachesOne n)
    {i : ℕ} (hni : n ≤ i) (H : ℕ) : (1:ℝ)/256 ≤ W i H := by
  by_contra! h
  obtain ⟨k, _, hit⟩ := hit_of_pass hn hni h
  exact fail ((reachesOne_iff_shortcut n).2 ⟨k,hit⟩)

theorem reaches_of_cofinal (pass : ∀ N : ℕ, ∃ i ≥ N, ∃ H, W i H < 1/256) :
    ∀ n, 0 < n → ReachesOne n := by
  intro n hn
  obtain ⟨i, le, H, p⟩ := pass n
  obtain ⟨k, _, hit⟩ := hit_of_pass hn le p
  exact (reachesOne_iff_shortcut n).2 ⟨k,hit⟩

/-- If every positive start reaches one, every individual row eventually passes. -/
theorem pass_of_reaches (all : ∀ n, 0 < n → ReachesOne n) (i : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ H, W i H < ε := by
  classical
  have sw := summable_weight i
  let total := ∑' n, weight i n
  have lim : Tendsto (fun m => ∑ n ∈ Finset.range m, weight i n) atTop (𝓝 total) :=
    sw.hasSum_iff_tendsto_nat.mp sw.hasSum
  obtain ⟨m,hm⟩ := (lim.eventually_const_lt (show total - ε < total by linarith)).exists
  have hits (n : ℕ) : ∃ h, 0 < n → Hit h n := by
    by_cases hp : 0 < n
    · obtain ⟨h, he⟩ := (reachesOne_iff_shortcut n).1 (all n hp)
      exact ⟨h, fun _ => ⟨h, le_rfl, he⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose time arrived using hits
  let H := (Finset.range m).sup time
  have clears (n : ℕ) (hn : n ∈ Finset.range m) : pending i H n = 0 := by
    apply ite_eq_right
    rintro ⟨hp,missing⟩
    obtain ⟨k,le,he⟩ := arrived n hp
    exact missing ⟨k, le.trans (Finset.le_sup hn), he⟩
  have sp := summable_pending i H
  have bound := (sw.sub sp).sum_le_tsum (Finset.range m)
    (fun n _ => sub_nonneg.mpr (pending_le i H n))
  have eq : (∑ n ∈ Finset.range m, (weight i n - pending i H n)) =
      ∑ n ∈ Finset.range m, weight i n := by
    exact Finset.sum_congr rfl (fun n hn => by rw [clears n hn, sub_zero])
  rw [eq, sw.tsum_sub sp] at bound
  change _ ≤ total - W i H at bound
  exact ⟨H, by linarith⟩

theorem cofinal_pass_iff :
    (∀ N : ℕ, ∃ i ≥ N, ∃ H, W i H < 1/256) ↔ ∀ n, 0 < n → ReachesOne n :=
  ⟨reaches_of_cofinal, fun all N => ⟨N, le_rfl, pass_of_reaches all N (by norm_num)⟩⟩

/-- An independent nonnegative vacuum term may be included wherever it leaves
    positive room at arbitrarily large indices. -/
theorem cofinal_with_vacuum_iff (v : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ v i)
    (room : ∀ N : ℕ, ∃ i ≥ N, v i < 1/256) :
    (∀ N : ℕ, ∃ i ≥ N, ∃ H, v i + W i H < 1/256) ↔ ∀ n, 0 < n → ReachesOne n := by
  constructor
  · intro passes
    apply reaches_of_cofinal
    intro N
    obtain ⟨i, hi, H, value⟩ := passes N
    exact ⟨i,hi,H,by linarith only [nonneg i, value]⟩
  · intro all N
    obtain ⟨i,hi,gap⟩ := room N
    obtain ⟨H,small⟩ := pass_of_reaches all i (sub_pos.mpr gap)
    exact ⟨i,hi,H,by linarith only [small]⟩

end
end CollatzConjecture.Row314FullPendingRow
