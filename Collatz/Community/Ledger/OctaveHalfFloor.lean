import Collatz.Ledger.MazurPredecessorDensity

/-! # Per-half octave floors: each open step is `liminf (octave share) = 0`

For a label `P` that is invariant along `collatzStep`, let `V P k = #{n ∈ [2^k, 2^(k+1)) : P n}`.
If `P` holds at a positive start that does not reach `1`, Mazur's predecessor density (at a
unit of that orbit) and doubling-invariance give an octave floor `c·2^k ≤ V P k` for all
large `k` (`octave_floor_of_witness`; the argument is that of lean-land's octave floor for
the non-reach label, for a general invariant label).

Applied to the labels `Div` (unbounded `collatzStep` orbit), `Cyc` (bounded orbit missing `1`) and
the non-reach label:

* `noDivergentOrbit_iff_liminf`: `NoDivergentOrbit ↔ ∀ c > 0, ∀ K, ∃ k ≥ K, V Div k < c·2^k`;
* `noNontrivialCycle_iff_liminf`: `NoNontrivialCycle ↔ ∀ c > 0, ∀ K, ∃ k ≥ K, V Cyc k < c·2^k`;
* `collatz_iff_liminf`: both open steps `↔` the same for the non-reach label.

So each open step is exactly `liminf_k p_k = 0` for its own octave share `p_k = V k / 2^k`, and
when it fails the share is bounded below for ALL large `k` (`liminf > 0`). -/

namespace CollatzConjecture.OctaveHalfFloor

open Finset
open scoped Classical

/-- Positive starts in the octave `[2^k, 2^(k+1))` carrying the label `P`. -/
noncomputable def V (P : ℕ → Prop) (k : ℕ) : ℕ := ((Ico (2 ^ k) (2 ^ (k + 1))).filter P).card

/-- `P` is constant along `collatzStep` orbits. -/
def Inv (P : ℕ → Prop) : Prop := ∀ n, P (collatzStep n) ↔ P n

theorem Inv.iterate {P : ℕ → Prop} (h : Inv P) (i n : ℕ) : P (collatzStep^[i] n) ↔ P n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', h]; exact ih

theorem collatzStep_double (n : ℕ) : collatzStep (2 * n) = n := by
  simp [collatzStep]

theorem Inv.double {P : ℕ → Prop} (h : Inv P) (n : ℕ) : P (2 * n) ↔ P n := by
  rw [← h, collatzStep_double]

theorem V_le_succ {P : ℕ → Prop} (h : Inv P) (k : ℕ) : V P k ≤ V P (k + 1) := by
  unfold V
  apply card_le_card_of_injOn (fun n => 2 * n)
  · intro n hn
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hn ⊢
    refine ⟨⟨by rw [pow_succ]; omega, by rw [pow_succ, pow_succ] at *; omega⟩, ?_⟩
    exact (h.double n).mpr hn.2
  · intro a _ b _ hab
    simp only at hab
    omega

theorem V_mono {P : ℕ → Prop} (h : Inv P) : Monotone (V P) := monotone_nat_of_le_succ (V_le_succ h)

noncomputable def ind (P : ℕ → Prop) (n : ℕ) : ℕ := if 0 < n ∧ P n then 1 else 0

theorem V_eq_sum (P : ℕ → Prop) (k : ℕ) : V P k = ∑ n ∈ Ico (2 ^ k) (2 ^ (k + 1)), ind P n := by
  unfold V ind
  rw [card_filter]
  apply sum_congr rfl
  intro n hn
  have : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos k) (mem_Ico.mp hn).1
  simp [this]

theorem sum_V (P : ℕ → Prop) (K : ℕ) : ∑ j ∈ range K, V P j = ∑ n ∈ range (2 ^ K), ind P n := by
  induction K with
  | zero =>
    rw [pow_zero, range_one, sum_singleton, range_zero, sum_empty]
    unfold ind; simp
  | succ K ih =>
    rw [sum_range_succ, ih, V_eq_sum]
    exact sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))

theorem sum_V_le (P : ℕ → Prop) (K : ℕ) : ∑ j ∈ range K, V P j ≤ 2 ^ K := by
  rw [sum_V]
  calc ∑ n ∈ range (2 ^ K), ind P n ≤ ∑ _n ∈ range (2 ^ K), 1 :=
        sum_le_sum fun n _ => by unfold ind; split_ifs <;> omega
    _ = 2 ^ K := by simp

theorem density_count (P : ℕ → Prop) (K : ℕ) :
    ((range (2 ^ K - 1)).filter fun i => P (i + 1)).card = ∑ j ∈ range K, V P j := by
  rw [sum_V, card_filter]
  have h : 2 ^ K = (2 ^ K - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  rw [h, sum_range_succ', ← h]
  simp [ind]

theorem split_bound {P : ℕ → Prop} (hP : Inv P) (K L : ℕ) (hL : L ≤ K) (hK : 0 < K) :
    ∑ j ∈ range K, V P j ≤ 2 ^ (K - L) + L * V P (K - 1) := by
  rw [← sum_range_add_sum_Ico _ (Nat.sub_le K L)]
  apply add_le_add (sum_V_le P _)
  calc ∑ j ∈ Ico (K - L) K, V P j ≤ ∑ _j ∈ Ico (K - L) K, V P (K - 1) :=
        sum_le_sum fun j hj => V_mono hP (by have := mem_Ico.mp hj; omega)
    _ = L * V P (K - 1) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega

/-- **Octave floor from a lower density.** -/
theorem octave_floor {P : ℕ → Prop} (hP : Inv P) {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ}
    (hN : ∀ N ≥ N₀, δ * (N : ℝ) ≤ (((range N).filter fun i => P (i + 1)).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, c * 2 ^ k ≤ (V P k : ℝ) := by
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (4 / δ) (by norm_num : (1 : ℝ) < 2)
  set L := L₀ + 1
  have hL1 : (1 : ℝ) ≤ L := by simp [L]
  have hLpow : 4 / δ ≤ (2 : ℝ) ^ L := hL₀.le.trans (pow_le_pow_right₀ (by norm_num) (by simp [L]))
  refine ⟨δ / L, by positivity, N₀ + L + 2, fun k hk => ?_⟩
  have hd := hN (2 ^ (k + 1) - 1) (by
    have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    omega)
  rw [density_count] at hd
  have hs := split_bound hP (k + 1) L (by omega) (by omega)
  rw [show k + 1 - 1 = k by omega] at hs
  have hsR : ((∑ j ∈ range (k + 1), V P j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1 - L) + L * V P k := by
    exact_mod_cast hs
  have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; simp
  rw [hcast] at hd
  have hsplit : (2 : ℝ) ^ (k + 1 - L) * 2 ^ L = 2 ^ (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h4 : (4 : ℝ) ≤ 2 ^ (k + 1) := by
    have : 2 ≤ k + 1 := by omega
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) this
  have hsmall : (2 : ℝ) ^ (k + 1 - L) * 4 ≤ δ * 2 ^ (k + 1) := by
    have := mul_le_mul_of_nonneg_left hLpow (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1 - L) * δ)
    rw [div_eq_mul_inv] at this
    calc (2 : ℝ) ^ (k + 1 - L) * 4 = 2 ^ (k + 1 - L) * δ * (4 * δ⁻¹) := by
          field_simp
      _ ≤ 2 ^ (k + 1 - L) * δ * 2 ^ L := this
      _ = δ * 2 ^ (k + 1) := by rw [← hsplit]; ring
  have key : δ * 2 ^ k ≤ L * V P k := by
    rw [pow_succ] at h4 hsmall hd
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Octave floor from a witness.** An invariant label holding at a positive start that does
not reach `1` has `c·2^k ≤ V P k` for all large `k` (Mazur at a unit of the witness's orbit). -/
theorem octave_floor_of_witness {P : ℕ → Prop} (hP : Inv P) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hbad : ¬ ReachesOne n₀) (hw : P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, c * 2 ^ k ≤ (V P k : ℝ) := by
  obtain ⟨a, ha, h3, ⟨i, hi⟩, -⟩ := exists_bad_unit_of_not_reachesOne hn₀ hbad
  have hPa : P a := hi ▸ (hP.iterate i n₀).mpr hw
  obtain ⟨δ, hδ, N₀, hmass⟩ := positiveUnitPredecessorMass_fromMazur a ha h3
  refine octave_floor hP hδ (N₀ := N₀ + 1) fun N hN => ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm := hmass N (by omega)
  unfold predecessorFraction positiveStartsFraction at hm
  have hmul := (le_div_iff₀ hN_pos).mp hm
  refine hmul.trans ?_
  have : ((range N).filter fun j => reachesTarget a (j + 1)) ⊆
      ((range N).filter fun j => P (j + 1)) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    obtain ⟨t, ht⟩ := hj.2
    exact ⟨hj.1, (hP.iterate t (j + 1)).mp (ht ▸ hPa)⟩
  exact_mod_cast card_le_card this

/-! ## The three labels are invariant -/

theorem collatzBounded_step (n : ℕ) :
    (∃ B, ∀ m, collatzStep^[m] (collatzStep n) ≤ B) ↔ ∃ B, ∀ m, collatzStep^[m] n ≤ B := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max n B, fun m => ?_⟩
    rcases m with _ | m
    · simp
    · rw [Function.iterate_succ_apply]; exact (hB m).trans (le_max_right _ _)
  · rintro ⟨B, hB⟩
    exact ⟨B, fun m => by rw [← Function.iterate_succ_apply]; exact hB _⟩

/-- The official orbit of `n` is bounded. -/
def Bdd (n : ℕ) : Prop := ∃ B, ∀ m, collatzStep^[m] n ≤ B

/-- Divergence label: the orbit of `n` is unbounded. -/
def Div (n : ℕ) : Prop := ¬ Bdd n

/-- Cycle label: the orbit of `n` is bounded and never reaches `1`. -/
def Cyc (n : ℕ) : Prop := Bdd n ∧ ¬ ReachesOne n

theorem inv_bdd : Inv Bdd := collatzBounded_step

theorem inv_reachesOne : Inv ReachesOne := fun n => by
  have h := reachesOne_iff_iterate 1 n
  simpa using h

theorem inv_div : Inv Div := fun n => by unfold Div; rw [inv_bdd]

theorem inv_cyc : Inv Cyc := fun n => by unfold Cyc; rw [inv_bdd, inv_reachesOne]

theorem inv_nonreach : Inv (fun n => ¬ ReachesOne n) := fun n => by
  simp only; rw [inv_reachesOne]

theorem bdd_of_reachesOne {n : ℕ} (h : ReachesOne n) : Bdd n := by
  obtain ⟨m₀, hm₀⟩ := h
  refine ⟨4 + ∑ k ∈ range m₀, collatzStep^[k] n, fun m => ?_⟩
  rcases lt_or_ge m m₀ with hlt | hge
  · have := single_le_sum (f := fun k => collatzStep^[k] n) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hlt)
    omega
  · have heq : collatzStep^[m] n = collatzStep^[m - m₀] 1 := by
      rw [← hm₀, ← Function.iterate_add_apply, Nat.sub_add_cancel hge]
    rw [heq]
    rcases iterate_one_mem (m - m₀) with h1 | h1 | h1 <;> rw [h1] <;> omega

theorem noDivergentOrbit_iff_div : NoDivergentOrbit ↔ ∀ n, 0 < n → ¬ Div n := by
  unfold NoDivergentOrbit Div Bdd; simp only [not_not]

private theorem reachesOne_124 (x : ℕ) (h : x = 1 ∨ x = 2 ∨ x = 4) : ReachesOne x := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, collatzStep_two⟩
  · exact ⟨2, by
      show collatzStep (collatzStep 4) = 1
      rw [collatzStep_four, collatzStep_two]⟩

theorem noNontrivialCycle_iff_cyc : NoNontrivialCycle ↔ ∀ n, 0 < n → ¬ Cyc n := by
  constructor
  · intro hc n hn hN
    obtain ⟨⟨B, hb⟩, hr⟩ := hN
    obtain ⟨i, p, hp, hper⟩ := exists_periodic_of_bounded hb
    have hx : 0 < collatzStep^[i] n := iterate_collatzStep_pos hn i
    exact hr ((reachesOne_iff_iterate i n).mp (reachesOne_124 _ (hc _ p hx hp hper)))
  · intro h x p hx hp hper
    have hpt : Function.IsPeriodicPt collatzStep p x := hper
    have hcb : Bdd x := by
      refine ⟨∑ k ∈ range p, collatzStep^[k] x, fun m => ?_⟩
      rw [← hpt.iterate_mod_apply]
      exact single_le_sum (f := fun k => collatzStep^[k] x) (fun _ _ => Nat.zero_le _)
        (mem_range.2 (Nat.mod_lt _ hp))
    have hR : ReachesOne x := by
      by_contra hr
      exact h x hx ⟨hcb, hr⟩
    obtain ⟨m, hm⟩ := hR
    have hpm : collatzStep^[p * m] x = x := (hpt.mul_const m).eq
    have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
    have : collatzStep^[p * m] x = collatzStep^[p * m - m] 1 := by
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    rw [hpm] at this
    rw [this]
    exact iterate_one_mem _

theorem V_eq_zero {P : ℕ → Prop} (h : ∀ n, 0 < n → ¬ P n) (k : ℕ) : V P k = 0 := by
  unfold V
  rw [card_eq_zero, filter_eq_empty_iff]
  intro n hn
  exact h n (lt_of_lt_of_le (Nat.two_pow_pos k) (mem_Ico.mp hn).1)

/-- The general hub for an invariant label whose witnesses never reach `1`. -/
theorem none_iff_liminf {P : ℕ → Prop} (hP : Inv P) (hbad : ∀ n, P n → ¬ ReachesOne n) :
    (∀ n, 0 < n → ¬ P n) ↔ ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ k ≥ K, (V P k : ℝ) < c * 2 ^ k := by
  constructor
  · intro h c hc K
    exact ⟨K, le_rfl, by rw [V_eq_zero h]; simp; positivity⟩
  · intro h n hn hPn
    obtain ⟨c, hc, k₀, hk⟩ := octave_floor_of_witness hP hn (hbad n hPn) hPn
    obtain ⟨k, hk1, hk2⟩ := h c hc k₀
    exact absurd (hk k hk1) (not_le.mpr hk2)

/-- **Divergence half.** `NoDivergentOrbit ↔ liminf_k #{n ∈ octave k : unbounded orbit}/2^k = 0`. -/
theorem noDivergentOrbit_iff_liminf :
    NoDivergentOrbit ↔ ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ k ≥ K, (V Div k : ℝ) < c * 2 ^ k :=
  noDivergentOrbit_iff_div.trans
    (none_iff_liminf inv_div fun _ hD hr => hD (bdd_of_reachesOne hr))

/-- **Cycle half.** `NoNontrivialCycle ↔ liminf_k #{n ∈ octave k : bounded orbit missing 1}/2^k = 0`. -/
theorem noNontrivialCycle_iff_liminf :
    NoNontrivialCycle ↔ ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ k ≥ K, (V Cyc k : ℝ) < c * 2 ^ k :=
  noNontrivialCycle_iff_cyc.trans (none_iff_liminf inv_cyc fun _ hN => hN.2)

/-- **Both halves.** Collatz `↔ liminf_k #{n ∈ octave k : n does not reach 1}/2^k = 0`. -/
theorem collatz_iff_liminf :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ k ≥ K, (V (fun n => ¬ ReachesOne n) k : ℝ) < c * 2 ^ k := by
  rw [← none_iff_liminf inv_nonreach fun _ h => h]
  constructor
  · rintro ⟨hc, hd⟩ n hn hr
    exact hr (collatz_of_open_steps hc hd n hn)
  · intro h
    exact open_steps_of_collatz fun n hn => by
      by_contra hr; exact h n hn fun ⟨m, hm⟩ => hr ⟨m, hm⟩

/-- When a half fails, its octave share is bounded below at EVERY large octave. -/
theorem floor_of_not_noDivergentOrbit (h : ¬ NoDivergentOrbit) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, c * 2 ^ k ≤ (V Div k : ℝ) := by
  rw [noDivergentOrbit_iff_div] at h
  push Not at h
  obtain ⟨n, hn, hD⟩ := h
  exact octave_floor_of_witness inv_div hn (fun hr => hD (bdd_of_reachesOne hr)) hD

theorem floor_of_not_noNontrivialCycle (h : ¬ NoNontrivialCycle) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, c * 2 ^ k ≤ (V Cyc k : ℝ) := by
  rw [noNontrivialCycle_iff_cyc] at h
  push Not at h
  obtain ⟨n, hn, hN⟩ := h
  exact octave_floor_of_witness inv_cyc hn hN.2 hN

#print axioms noDivergentOrbit_iff_liminf
#print axioms noNontrivialCycle_iff_liminf
#print axioms collatz_iff_liminf
#print axioms floor_of_not_noDivergentOrbit
#print axioms floor_of_not_noNontrivialCycle

end CollatzConjecture.OctaveHalfFloor
