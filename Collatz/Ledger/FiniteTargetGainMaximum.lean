import Collatz.Ledger.ShortcutMarkedPhase
import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.MinimumScorePhaseMerger
import Collatz.Ledger.MinimumScoreDownstream
import Collatz.Ledger.FiniteTargetGainWitness

/-! # Gain maximization on actual paths to a nonperiodic finite target -/

namespace CollatzConjecture

open Finset Function Erdos1135.Tao

private noncomputable def finiteIncomingGain (t n : ℕ) : ℝ :=
  (3 : ℝ)^shortcutOddCount t n / (2 : ℝ)^t

private theorem finiteIncomingGain_mul_le_target (t n : ℕ) :
    finiteIncomingGain t n * n ≤ (shortcutStep^[t] n : ℝ) := by
  unfold finiteIncomingGain
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^t)]
  have h := shortcutSlope_mul_le_shortcutIterate t n
  rw [shortcutSlope_eq_three_pow, mul_comm (2^t)] at h
  exact_mod_cast h

private theorem finiteTarget_shortcut_unit {n : ℕ} (hn : ¬3 ∣ n) : ¬3 ∣ shortcutStep n := by
  rw [Nat.dvd_iff_mod_eq_zero] at hn ⊢
  by_cases he : Even n
  · rw [shortcutStep, ite_eq_left he, Nat.even_iff] at *
    omega
  · rw [shortcutStep, ite_eq_right he, Nat.even_iff] at *
    omega

private theorem finiteTarget_iterate_unit {n : ℕ} (hn : ¬3 ∣ n) (j : ℕ) :
    ¬3 ∣ shortcutStep^[j] n := by
  induction j with
  | zero => simpa using hn
  | succ j ih => rw [iterate_succ_apply']; exact finiteTarget_shortcut_unit ih

private theorem finiteTarget_hit_unique {a n t s : ℕ}
    (ha : ∀ k, 0 < k → shortcutStep^[k] a ≠ a)
    (ht : shortcutStep^[t] n = a) (hs : shortcutStep^[s] n = a) : t = s := by
  have aux (r q : ℕ) (hrq : r ≤ q) (hr : shortcutStep^[r] n = a)
      (hq : shortcutStep^[q] n = a) : r = q := by
    by_contra hne
    have hpos : 0 < q-r := by omega
    apply ha (q-r) hpos
    have heq : q-r+r = q := by omega
    rw [← heq, iterate_add_apply, hr] at hq
    exact hq
  rcases le_total t s with h | h
  · exact aux t s h ht hs
  · exact (aux s t h hs ht).symm

/-- Every positive nonperiodic unit target has one actual odd unit incoming
history of maximum homogeneous gain, even when all incoming clocks are allowed. -/
theorem exists_finiteTarget_maximizing_incoming_gain {a : ℕ} (ha : 0 < a)
    (haunit : ¬3 ∣ a) (haOdd : Odd a)
    (hnp : ∀ k, 0 < k → shortcutStep^[k] a ≠ a) :
    ∃ n t, Odd n ∧ ¬3 ∣ n ∧ shortcutStep^[t] n = a ∧
      ∀ u s, 0 < u → ¬3 ∣ u → shortcutStep^[s] u = a →
      2^t * 3^shortcutOddCount s u ≤ 2^s * 3^shortcutOddCount t n := by
  classical
  let hit (u : ℕ) := ∃ k, shortcutStep^[k] u = a
  let clock (u : ℕ) := if h : hit u then Nat.find h else 0
  let S := (Icc 1 a).filter (fun u => ¬3 ∣ u ∧ hit u)
  have hclock (u t : ℕ) (ht : shortcutStep^[t] u = a) : clock u = t := by
    have hh : hit u := ⟨t, ht⟩
    dsimp only [clock]
    rw [dite_eq_left hh]
    exact finiteTarget_hit_unique hnp (Nat.find_spec hh) ht
  have haS : a ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, le_rfl⟩, haunit, ⟨0, rfl⟩⟩
  obtain ⟨n, hnS, hmax⟩ := exists_max_image S (fun u => finiteIncomingGain (clock u) u) ⟨a, haS⟩
  have hn := mem_filter.mp hnS
  have hs : shortcutStep^[clock n] n = a := by
    dsimp only [clock]
    rw [dite_eq_left hn.2.2]
    exact Nat.find_spec hn.2.2
  have hbase : 1 ≤ finiteIncomingGain (clock n) n := by
    simpa [hclock a 0 rfl, finiteIncomingGain, shortcutOddCount] using hmax a haS
  have hglobal (u t : ℕ) (hu : 0 < u) (hunit : ¬3 ∣ u) (ht : shortcutStep^[t] u = a) :
      finiteIncomingGain t u ≤ finiteIncomingGain (clock n) n := by
    by_cases hub : u ≤ a
    · have huS : u ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hu, hub⟩, hunit, ⟨t, ht⟩⟩
      simpa only [hclock u t ht] using hmax u huS
    · apply le_trans _ hbase
      by_contra! hgt
      have hm := finiteIncomingGain_mul_le_target t u
      rw [ht] at hm
      have hp : (0 : ℝ) < u := by exact_mod_cast hu
      have hlt := mul_lt_mul_of_pos_right hgt hp
      have ha' : (a : ℝ) < u := by exact_mod_cast Nat.lt_of_not_ge hub
      linarith only [hm, hlt, ha']
  have hnpos : 0 < n := (mem_Icc.mp hn.1).1
  have hno : Odd n := by
    apply Nat.not_even_iff_odd.mp
    intro he
    cases hc : clock n with
    | zero =>
      have hn' : n = a := by simpa [hc] using hs
      exact (Nat.not_even_iff_odd.mpr haOdd) (hn' ▸ he)
    | succ t =>
      have hh : shortcutStep^[t] (shortcutStep n) = a := by
        simpa only [hc, iterate_succ_apply] using hs
      obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
      have hv : 0 < shortcutStep n := by
        rw [iterate_one] at hi
        rw [← hi]
        exact iterate_collatzStep_pos hnpos i
      have h := hglobal (shortcutStep n) t hv (finiteTarget_shortcut_unit hn.2.1) hh
      rw [hc] at h
      have hgain : finiteIncomingGain (t+1) n = finiteIncomingGain t (shortcutStep n) / 2 := by
        simp only [finiteIncomingGain, shortcutOddCount, ite_eq_left he, add_zero,
          pow_succ (2 : ℝ)]
        ring
      rw [hgain] at h
      have hp : 0 < finiteIncomingGain t (shortcutStep n) := by unfold finiteIncomingGain; positivity
      linarith only [h, hp]
  refine ⟨n, clock n, hno, hn.2.1, hs, ?_⟩
  intro u t hu hunit ht
  have h := hglobal u t hu hunit ht
  unfold finiteIncomingGain at h
  have hmul := (div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^t)
    (by positivity : (0 : ℝ) < (2 : ℝ)^(clock n))).1 h
  exact_mod_cast (by simpa only [mul_comm] using hmul :
    (2 : ℝ)^(clock n) * 3^shortcutOddCount t u ≤ (2 : ℝ)^t * 3^shortcutOddCount (clock n) n)

/-- At every intermediate state of a maximizing incoming path, the actual
prefix is itself maximal over arrivals from positive units of any clock. -/
theorem finiteTarget_maximizing_gain_at_prefix {a n t j u s : ℕ}
    (hn : shortcutStep^[t] n = a)
    (hmax : ∀ v k, 0 < v → ¬3 ∣ v → shortcutStep^[k] v = a →
      2^t * 3^shortcutOddCount k v ≤ 2^k * 3^shortcutOddCount t n)
    (hj : j ≤ t) (hu : 0 < u) (huunit : ¬3 ∣ u)
    (hhit : shortcutStep^[s] u = shortcutStep^[j] n) :
    2^j * 3^shortcutOddCount s u ≤ 2^s * 3^shortcutOddCount j n := by
  let r := t-j
  have ht : j+r=t := by dsimp [r]; omega
  have ha : shortcutStep^[s+r] u = a := by
    rw [Nat.add_comm s r, iterate_add_apply, hhit, ← iterate_add_apply, Nat.add_comm r j, ht, hn]
  have hc := hmax u (s+r) hu huunit ha
  rw [← ht, shortcutOddCount_add s r, shortcutOddCount_add j r, hhit,
    pow_add (2 : ℕ), pow_add (2 : ℕ), pow_add (3 : ℕ), pow_add (3 : ℕ)] at hc
  let Q : ℕ := 2^r*3^shortcutOddCount r (shortcutStep^[j] n)
  have hpos : 0 < Q := by dsimp [Q]; positivity
  refine Nat.le_of_mul_le_mul_right (c := Q) ?_ hpos
  simpa only [Q, mul_assoc, mul_left_comm, mul_comm] using hc

/-- Every forward prefix of a maximizing finite history has coefficient at
least one, while every arriving unit path into its start has gain at most one. -/
theorem finiteTarget_maximizing_gain_critical {a n t : ℕ} (hn : 0 < n) (hnunit : ¬3 ∣ n)
    (hhit : shortcutStep^[t] n = a)
    (hmax : ∀ v k, 0 < v → ¬3 ∣ v → shortcutStep^[k] v = a →
      2^t * 3^shortcutOddCount k v ≤ 2^k * 3^shortcutOddCount t n) :
    (∀ j ≤ t, (2 : ℕ)^j ≤ 3^shortcutOddCount j n) ∧
      (∀ u s, 0 < u → ¬3 ∣ u → shortcutStep^[s] u = n → 3^shortcutOddCount s u ≤ 2^s) := by
  constructor
  · intro j hj
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
    have hpos : 0 < shortcutStep^[j] n := hi ▸ iterate_collatzStep_pos hn i
    simpa [shortcutOddCount] using finiteTarget_maximizing_gain_at_prefix (s := 0)
      hhit hmax hj hpos (finiteTarget_iterate_unit hnunit j)
      (by simp : shortcutStep^[0] (shortcutStep^[j] n) = _)
  · intro u s hu huunit huHit
    simpa [shortcutOddCount] using finiteTarget_maximizing_gain_at_prefix (j := 0)
      hhit hmax (Nat.zero_le t) hu huunit (by simpa using huHit)

/-- A terminating path can obey every inverse gain test at each of its
intermediate states and still have arbitrarily many forward critical odd inputs. -/
theorem exists_terminating_forward_critical_with_maximal_prefix_gain (H : ℕ) :
    ∃ n t : ℕ, Odd n ∧ ¬3 ∣ n ∧ (∃ k, shortcutStep^[k] n = 1) ∧
      H ≤ shortcutOddCount t n ∧ (∀ j ≤ t, (2 : ℕ)^j ≤ 3^shortcutOddCount j n) ∧
      (∀ j ≤ t, ∀ u s, 0 < u → ¬3 ∣ u → shortcutStep^[s] u = shortcutStep^[j] n →
        2^j * 3^shortcutOddCount s u ≤ 2^s * 3^shortcutOddCount j n) := by
  let e := 3^(H+1)+1
  let b := ((2 : ℕ)^e-1)/3
  have hw := shortcut_explicit_terminating_target_with_allOdd_incoming H
  change 2 < b ∧ Odd b ∧ ¬3 ∣ b ∧ shortcutStep^[e] b = 1 ∧
    (∀ k, 0 < k → shortcutStep^[k] b ≠ b) ∧
    ∃ u : ℕ, Odd u ∧ ¬3 ∣ u ∧ shortcutStep^[H] u = b ∧ shortcutOddCount H u = H at hw
  obtain ⟨hb, hbo, hbunit, hb₁, hbnp, u, huo, huunit, huhit, huCount⟩ := hw
  obtain ⟨n, t, hn, hnunit, hhit, hmax⟩ :=
    exists_finiteTarget_maximizing_incoming_gain (by omega : 0 < b) hbunit hbo hbnp
  have hgain := hmax u H huo.pos huunit huhit
  rw [huCount] at hgain
  let K := shortcutOddCount t n
  change 2^t * 3^H ≤ 2^H * 3^K at hgain
  have hgainR : (2 : ℝ)^t * 3^H ≤ 2^H * 3^K := by exact_mod_cast hgain
  have hlower : (3/2 : ℝ)^H ≤ (3 : ℝ)^K / 2^t := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [mul_comm] using hgainR
  have hupper : (3 : ℝ)^K / 2^t ≤ (3/2 : ℝ)^K := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (shortcutOddCount_le t n))
  have hlen : H ≤ K := by
    by_contra! hbad
    exact (hlower.trans hupper).not_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3/2) hbad)
  refine ⟨n,t,hn,hnunit,⟨e+t, ?_⟩,hlen,
    (finiteTarget_maximizing_gain_critical hn.pos hnunit hhit hmax).1, ?_⟩
  · rw [iterate_add_apply, hhit, hb₁]
  · intro j hj u s hu huunit hs
    exact finiteTarget_maximizing_gain_at_prefix hhit hmax hj hu huunit hs

private theorem exists_marked_phase_after {n : ℕ} (hn : Odd n)
    (hcritical : ∀ t, (2 : ℕ)^t ≤ 3^shortcutOddCount t n) (J : ℕ) :
    ∃ j ≥ J, let r := Erdos1135.Tao.syracuse^[j] n % 16; r = 7 ∨ r = 11 ∨ r = 15 := by
  classical
  by_contra hb
  let N := 3*(J+1)
  let P (j : ℕ) := let r := Erdos1135.Tao.syracuse^[j] n % 16; r = 7 ∨ r = 11 ∨ r = 15
  have hsub : (range N).filter P ⊆ range J := by
    intro j hj
    apply mem_range.mpr
    by_contra! hj'
    exact hb ⟨j, hj', (mem_filter.mp hj).2⟩
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  have hN : 0 < N := by dsimp [N]; omega
  have hl := forward_critical_markedModSixteen_lower hn hcritical hN
  change 41*N < 100*(((range N).filter P).card+1) at hl
  dsimp only [N] at hl hcard
  omega

/-- The incoming homogeneous gain is sublinear in the physical terminal
height on the two marked arrival classes exactly when divergence is absent.
The statement uses reciprocal gain through the existing endpoint score. -/
theorem noDivergentOrbit_iff_marked_arrival_endpointScore_grows :
    NoDivergentOrbit ↔ ∀ A : ℕ, ∃ B : ℕ, ∀ u t : ℕ, 0 < u → ¬3 ∣ u →
      B < shortcutStep^[t] u → Odd (shortcutStep^[t] u) →
      (shortcutStep^[t] u % 9 = 4 ∨ shortcutStep^[t] u % 9 = 8) →
      (A : ℝ) < shortcutEndpointScore t u := by
  classical
  constructor
  · intro H A
    have hbounded : ∀ v : ℕ, ∃ B : ℕ, ∀ t, shortcutStep^[t] (v+1) ≤ B :=
      fun v => (hasBoundedOrbit_iff_shortcutBound _).1 (H (v+1) (by omega))
    choose C hC using hbounded
    refine ⟨(range A).sup C, ?_⟩
    intro u t hu _ hhigh _ _
    by_contra! hsmall
    have hzero : shortcutEndpointScore 0 u = (u : ℝ) := by
      simp [shortcutEndpointScore, shortcutOddCount]
    have huA : u ≤ A := by
      have h := (shortcutEndpointScore_mono u (Nat.zero_le t)).trans hsmall
      change shortcutEndpointScore 0 u ≤ (A : ℝ) at h
      rw [hzero] at h
      exact_mod_cast h
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    exact hhigh.not_ge ((hC v t).trans (le_sup (f := C) (mem_range.mpr (by omega))))
  · intro H n hn
    by_contra hbounded
    have hdiv := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hbounded
    obtain ⟨y, hayo, hayu, hay, hmin⟩ := exists_odd_unit_minimizing_shortcutLimitScore hn hdiv
    have hcritical (j : ℕ) : (2 : ℕ)^j ≤ 3^shortcutOddCount j y := by
      obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j y
      have hp : 0 < shortcutStep^[j] y := hi ▸ iterate_collatzStep_pos hayo.pos i
      simpa [shortcutOddCount] using shortcut_downstream_gain_le_of_minimizing_limitScore (t := 0)
        hayo.pos hay hmin hp (finiteTarget_iterate_unit hayu j)
        (by simp : shortcutStep^[0] (shortcutStep^[j] y) = _)
    obtain ⟨A, hA⟩ := exists_nat_gt (shortcutLimitScore y)
    obtain ⟨B, hB⟩ := H A
    have hshort : ∀ C : ℕ, ∃ k, C < shortcutStep^[k] y := by
      by_contra! hh
      exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit y).1 hay
        ((hasBoundedOrbit_iff_shortcutBound y).2 hh)
    obtain ⟨J, _, hJ⟩ := exists_last_visit_of_unbounded (le_max_left y B) hshort
    obtain ⟨j, hj, hm⟩ := exists_marked_phase_after hayo hcritical (J+1)
    obtain ⟨h₁, h₂⟩ := (syracuse_shortOddPair_iff_mod_sixteen (syracuse^[j] y)).2 hm
    have hp := syracuseExponent_pos_of_odd (syracuse_odd (syracuse^[j] y))
    have hr := syracuse_two_exponents_one_then_small_mod_nine h₁ (by omega)
    obtain ⟨t, hclock, hhit, _⟩ := exists_shortcut_clock_of_syracuse_iterate hayo (j+2)
    have hmod : shortcutStep^[t] y % 9 = 4 ∨ shortcutStep^[t] y % 9 = 8 := by
      rw [hhit, Nat.add_comm j 2, iterate_add_apply]
      simpa only [iterate_succ_apply', iterate_zero_apply, id_eq] using hr
    have hodd : Odd (shortcutStep^[t] y) := by
      rw [hhit, show j+2 = (j+1)+1 by omega, iterate_succ_apply']
      exact syracuse_odd _
    have hhigh : B < shortcutStep^[t] y := (le_max_right y B).trans_lt (hJ t (by omega))
    have hscore : shortcutEndpointScore t y ≤ shortcutLimitScore y :=
      le_csSup (bddAbove_shortcutEndpointScore_of_unbounded hayo.pos hay) (Set.mem_range_self t)
    exact ((hB y t hayo.pos hayu hhigh hodd hmod).trans_le hscore).not_ge hA.le

#print axioms exists_finiteTarget_maximizing_incoming_gain
#print axioms finiteTarget_maximizing_gain_at_prefix
#print axioms finiteTarget_maximizing_gain_critical
#print axioms exists_terminating_forward_critical_with_maximal_prefix_gain
#print axioms noDivergentOrbit_iff_marked_arrival_endpointScore_grows

end CollatzConjecture
