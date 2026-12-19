import Collatz.Ledger.OddMergerObstruction

/-!
# Counting bounds on row-314 gate chains

Two components for the row-314 v2=9 notes. First, the odd count of a shortcut
word splits along the word, and the three small starts a positive integer shadow
can reach have clock at most twice their odd count plus two. Second, a gain
budget argument: if every gate of a chain gains less than a half unit at its own
ternary exponent, a chain whose exponents are all large must be long, which
turns the published one-, two- and three-gate exclusions into one statement with
an explicit gate count.

Nothing here identifies a shadow with those small starts, and nothing here
discharges either row-314 callback. The per-gate gain bound is a hypothesis.
-/

namespace CollatzConjecture.Row314GateCounting
open Function

/-! ## Odd counts and the small tails -/

/-- The odd inputs of a word are those of its prefix plus those of its suffix. -/
theorem shortcutOddCount_add (a b n : ℕ) :
    shortcutOddCount (a+b) n=
      shortcutOddCount a n+shortcutOddCount b (shortcutStep^[a] n) := by
  induction a generalizing n with
  | zero => simp [shortcutOddCount]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by ring,shortcutOddCount,shortcutOddCount,ih,
      iterate_succ_apply]
    omega

private theorem step_one : shortcutStep 1=2 := by decide
private theorem step_two : shortcutStep 2=1 := by decide

/-- On the two-cycle through one, the clock is at most twice the odd count plus one. -/
theorem tail_one : ∀ j, j ≤ 2*shortcutOddCount j 1+1
  | 0 => by simp [shortcutOddCount]
  | 1 => by decide
  | (j+2) => by
    have ih := tail_one j
    have e : shortcutOddCount (j+2) 1=shortcutOddCount j 1+1 := by
      rw [shortcutOddCount,step_one,shortcutOddCount,step_two]
      simp [Nat.even_iff]
    omega

theorem tail_two (j : ℕ) : j ≤ 2*shortcutOddCount j 2+2 := by
  cases j with
  | zero => simp [shortcutOddCount]
  | succ i =>
    have e : shortcutOddCount (i+1) 2=shortcutOddCount i 1 := by
      rw [shortcutOddCount,step_two]
      simp [Nat.even_iff]
    have := tail_one i
    omega

theorem tail_three (j : ℕ) : j ≤ 2*shortcutOddCount j 3+2 := by
  rcases Nat.lt_or_ge j 5 with h|h
  · interval_cases j <;> decide
  · obtain ⟨i,rfl⟩ : ∃ i,j=5+i := ⟨j-5,by omega⟩
    have e : shortcutOddCount (5+i) 3=shortcutOddCount i 1+2 := by
      rw [shortcutOddCount_add,show shortcutStep^[5] 3=1 by decide,
        show shortcutOddCount 5 3=2 by decide]
      omega
    have := tail_one i
    omega

/-- Every start a positive integer shadow can reach obeys the same clock bound. -/
theorem tail_small {n : ℕ} (pos : 0<n) (small : n ≤ 3) (j : ℕ) :
    j ≤ 2*shortcutOddCount j n+2 := by
  interval_cases n
  · exact (tail_one j).trans (by omega)
  · exact tail_two j
  · exact tail_three j

/-- The counting step behind the penultimate-exponent claim: a gate whose entry
exponent is at most a third of the exit exponent cannot reach it once its clock
obeys the shadow bound. -/
theorem no_low_penultimate {K k j : ℕ} (reach : K ≤ k+2+j) (clock : j+3 ≤ 2*k)
    (low : 3*k ≤ K) : False := by omega

/-- A gate whose entry shadow is one of the three small starts has its clock
bounded by its own odd budget. -/
theorem clock_bound_of_small_shadow {z j k : ℕ} (pos : 0<z) (small : z ≤ 3)
    (budget : shortcutOddCount j z+6 ≤ k) : j+10 ≤ 2*k := by
  have tail := tail_small pos small j
  omega

/-- The penultimate-exponent step, with the shadow hypothesis in place of the
clock bound: no last gate into an exit exponent at least three times its own. -/
theorem no_low_penultimate_of_shadow {K k j z : ℕ} (pos : 0<z) (small : z ≤ 3)
    (budget : shortcutOddCount j z+6 ≤ k) (reach : K ≤ k+2+j) (low : 3*k ≤ K) :
    False := by
  have clock := clock_bound_of_small_shadow pos small budget
  omega

/-! ## The gain budget -/

private theorem two_pow_mono {k e : ℕ} (h : k ≤ e) : (2:ℚ)^k ≤ 2^e := by
  have step : (2:ℕ)^k ≤ 2^e := Nat.pow_le_pow_right (by decide) h
  exact_mod_cast step

private theorem term_le {k e : ℕ} (h : k ≤ e) : (1:ℚ)/2^(e+1) ≤ 1/2^(k+1) := by
  have hk : (0:ℚ)<2^(k+1) := by positivity
  have mono := two_pow_mono (show k+1 ≤ e+1 by omega)
  exact one_div_le_one_div_of_le hk mono

private theorem sum_le {k : ℕ} : ∀ es : List ℕ, (∀ e ∈ es, k ≤ e) →
    (es.map fun e => (1:ℚ)/2^(e+1)).sum ≤ (es.length:ℚ)*(1/2^(k+1))
  | [],_ => by simp
  | e::rest,h => by
    have hd := term_le (h e (by simp))
    have tl := sum_le rest (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    push_cast
    rw [add_mul,one_mul]
    linarith

/-- A chain of gates whose gains are bounded by a half unit at each gate's own
exponent, all of them at least `k`, needs at least `g*2^(k+1)` gates to cover a
required gain `g`. -/
theorem many_gates {g : ℚ} {es : List ℕ} {k : ℕ}
    (total : g ≤ (es.map fun e => (1:ℚ)/2^(e+1)).sum)
    (deep : ∀ e ∈ es, k ≤ e) : g*2^(k+1) ≤ (es.length:ℚ) := by
  have hk : (0:ℚ)<2^(k+1) := by positivity
  have chain : g ≤ (es.length:ℚ)*(1/2^(k+1)) := total.trans (sum_le es deep)
  have scaled := mul_le_mul_of_nonneg_right chain (le_of_lt hk)
  have cancel : (es.length:ℚ)*(1/2^(k+1))*2^(k+1)=es.length := by field_simp
  linarith

set_option exponentiation.threshold 1000 in
/-- At a minimal first placement, a chain whose gates all sit at ternary exponent
at least 82 has more than seven thousand billion billion gates. The required gain
and the per-gate bound are hypotheses, from the published gate-gain note. -/
theorem long_chain_of_deep {es : List ℕ} {g : ℚ}
    (need : (5:ℚ)/3^8-5/3^243 ≤ g)
    (total : g ≤ (es.map fun e => (1:ℚ)/2^(e+1)).sum)
    (deep : ∀ e ∈ es, 82 ≤ e) : 7*10^21 ≤ es.length := by
  have count := many_gates total deep
  have base : (7:ℚ)*10^21 ≤ ((5:ℚ)/3^8-5/3^243)*2^83 := by norm_num
  have mono : ((5:ℚ)/3^8-5/3^243)*2^83 ≤ g*2^83 := by
    have pos : (0:ℚ) ≤ 2^83 := by positivity
    exact mul_le_mul_of_nonneg_right need pos
  have final : (7:ℚ)*10^21 ≤ (es.length:ℚ) := calc
    (7:ℚ)*10^21 ≤ ((5:ℚ)/3^8-5/3^243)*2^83 := base
    _ ≤ g*2^83 := mono
    _ ≤ (es.length:ℚ) := count
  exact_mod_cast final

#print axioms shortcutOddCount_add
#print axioms tail_small
#print axioms no_low_penultimate
#print axioms no_low_penultimate_of_shadow
#print axioms many_gates
#print axioms long_chain_of_deep
end CollatzConjecture.Row314GateCounting
