import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic
import Collatz.Community.Ledger.OneFamilyCashIntegerTail

/-! Port of the Lean source in note n-022027fe79 (kelvinleung,
"Exact high-clock signed cash paths ending below one"). Changes from
the original: `#print axioms` lines removed; the
`OneFamilyCashIntegerTail` import and the final `cash_fee_combined`
bridge added. The 16 note declarations (classification of normalized
paths ending below one as `I^j` or `I D I^(j-1)`, the congruences
`3^j ∣ 2^(tau-2e)-1`, the sharp clock thresholds, and the all-odd legal
family) are verbatim. Remaining link, per the note itself: the
source-affine matching is separate; these are inverse-move runs from
`1/2^tau`, not landed `FractionPrefix` constructor paths. -/

namespace CollatzConjecture.OneFamilyCashBelowOne

inductive Move where
  | odd
  | double
  deriving DecidableEq

def applyMove (x : ℚ) : Move → ℚ
  | .odd => (2*x+1)/3
  | .double => 2*x

def traceBelow : ℚ → List Move → Prop
  | _,[] => True
  | x,u::us => applyMove x u < 1 ∧ traceBelow (applyMove x u) us

def run (x : ℚ) (moves : List Move) : ℚ := moves.foldl applyMove x

theorem all_odds_after_half {x : ℚ} {moves : List Move} (half : (1/2 : ℚ) ≤ x)
    (trace : traceBelow x moves) : ∃ j, moves = List.replicate j Move.odd := by
  induction moves generalizing x with
  | nil => exact ⟨0,rfl⟩
  | cons first rest ih =>
    obtain ⟨head,tail⟩ := trace
    cases first with
    | double => change 2*x<1 at head; linarith
    | odd =>
      have larger : (1/2 : ℚ) ≤ applyMove x .odd := by simp [applyMove]; linarith
      obtain ⟨j,rfl⟩ := ih larger tail
      exact ⟨j+1,rfl⟩

/-- After the normalized first odd move, a path that stays below one can only
continue with odd moves, or put one half-inverse immediately after that odd. -/
theorem classify {x : ℚ} {rest : List Move} (pos : 0<x) (trace : traceBelow x (.odd::rest)) :
    (∃ j, rest = List.replicate j Move.odd) ∨
      ∃ j, rest = .double :: List.replicate j Move.odd := by
  cases rest with
  | nil => exact .inl ⟨0,rfl⟩
  | cons next after =>
    obtain ⟨_,_,tail⟩ := trace
    cases next with
    | odd =>
      have atLeast : (1/2 : ℚ) ≤ applyMove (applyMove x .odd) .odd := by
        simp [applyMove]; linarith
      obtain ⟨j,rfl⟩ := all_odds_after_half atLeast tail
      exact .inl ⟨j+1,rfl⟩
    | double =>
      have atLeast : (1/2 : ℚ) ≤ applyMove (applyMove x .odd) .double := by
        simp [applyMove]; linarith
      obtain ⟨j,rfl⟩ := all_odds_after_half atLeast tail
      exact .inr ⟨j,rfl⟩

theorem odd_gap (x : ℚ) (j : ℕ) :
    1-run x (List.replicate j Move.odd) = (2/3 : ℚ)^j * (1-x) := by
  induction j generalizing x with
  | zero => simp [run]
  | succ j ih =>
    change 1-run (applyMove x .odd) (List.replicate j .odd) = _
    rw [ih,pow_succ,applyMove]
    ring

theorem gap_after_double (x : ℚ) (j : ℕ) :
    1-run x (.odd::.double::List.replicate j Move.odd) = (2/3 : ℚ)^j*(1-4*x)/3 := by
  change 1-run (applyMove (applyMove x .odd) .double) (List.replicate j .odd) = _
  rw [odd_gap,applyMove,applyMove]
  ring

theorem no_return_above {x : ℚ} (moves : List Move) (above : 1≤x) : 1≤run x moves := by
  induction moves generalizing x with
  | nil => exact above
  | cons m ms ih =>
    apply ih
    cases m <;> simp [applyMove] <;> linarith

theorem ending_below {x : ℚ} {moves : List Move} (finish : run x moves<1) :
    traceBelow x moves := by
  induction moves generalizing x with
  | nil => trivial
  | cons m ms ih =>
    change run (applyMove x m) ms<1 at finish
    exact ⟨lt_of_not_ge (fun h => (not_le_of_gt finish) (no_return_above ms h)),ih finish⟩

private theorem divisor_from_gap {a d j p u : ℕ} (depth : p=d+u) (bound : a ≤ 2^d)
    (gap : 1-(a : ℚ)/2^d = (2 : ℚ)^u/3^j * (1-1/(2 : ℚ)^p)) : 3^j ∣ 2^p-1 := by
  have p₂ : (2 : ℚ)^d ≠ 0 := by positivity
  have p₃ : (3 : ℚ)^j ≠ 0 := by positivity
  have pᵤ : (2 : ℚ)^u ≠ 0 := by positivity
  have scaled : ((2 : ℚ)^d-a)*(3 : ℚ)^j = (2 : ℚ)^p-1 := by
    rw [depth,pow_add] at gap ⊢
    calc
      ((2 : ℚ)^d-a)*(3 : ℚ)^j = (1-(a : ℚ)/2^d)*((2 : ℚ)^d*(3 : ℚ)^j) := by
        field_simp
      _ = ((2 : ℚ)^u/3^j * (1-1/((2 : ℚ)^d*2^u)))*((2 : ℚ)^d*(3 : ℚ)^j) := by rw [gap]
      _ = (2 : ℚ)^d*2^u-1 := by field_simp
  have positive : 1≤(2 : ℕ)^p := Nat.succ_le_of_lt (by positivity)
  have integral : ((2 : ℕ)^d-a)*3^j = 2^p-1 := by
    apply (Nat.cast_injective (R := ℚ))
    simpa only [Nat.cast_mul,Nat.cast_sub bound,Nat.cast_sub positive,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one] using scaled
  exact ⟨2^d-a,by rw [←integral,Nat.mul_comm]⟩

theorem odd_only_divisible {tau d j a : ℕ} (clock : tau=d+j) (bound : a≤2^d)
    (terminal : run (1/(2 : ℚ)^tau) (List.replicate j Move.odd) = (a : ℚ)/2^d) :
    3^j ∣ 2^tau-1 := by
  have gap := odd_gap (1/(2 : ℚ)^tau) j
  rw [terminal,div_pow] at gap
  exact divisor_from_gap clock bound gap

theorem one_double_divisible {tau d j a : ℕ} (clock : tau=d+j+2) (bound : a≤2^d)
    (terminal : run (1/(2 : ℚ)^tau) (.odd::.double::List.replicate j Move.odd) = (a : ℚ)/2^d) :
    3^(j+1) ∣ 2^(tau-2)-1 := by
  have gap := gap_after_double (1/(2 : ℚ)^tau) j
  have offset : (4 : ℚ)*(1/2^tau) = 1/2^(tau-2) := by
    rw [clock,show d+j+2-2=d+j by omega,pow_add (2 : ℚ) (d+j) 2]
    field_simp
    norm_num
  rw [terminal,offset,div_pow] at gap
  have rearranged : 1-(a : ℚ)/2^d = (2 : ℚ)^j/3^(j+1)*(1-1/(2 : ℚ)^(tau-2)) := by
    rw [gap,pow_succ]
    ring
  exact divisor_from_gap (by omega) bound rearranged

private theorem power_four_mod_three (n : ℕ) : 4^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ,Nat.mul_mod,ih]

theorem signed_divisor {tau j : ℕ} (tau_pos : 0<tau) (odd_pos : 0<j) :
    3^j ∣ 2^tau-1 ↔ ∃ n>0, tau=2*n ∧ 3^(j-1) ∣ n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have div_lift (n : ℕ) (n_pos : 0<n) : 3^j ∣ 4^n-1 ↔ 3^(j-1) ∣ n := by
    have mult : multiplicity (3 : ℕ) (4^n-1) = 1+multiplicity (3 : ℕ) n := by
      simpa using Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
        (by decide : Odd 3) (by decide) (by decide) (by decide) (by omega : n ≠ 0)
    have lt : 1 < (4 : ℕ)^n := by
      simpa using (pow_lt_pow_iff_right₀ (show 1 < (4 : ℕ) by decide)).mpr n_pos
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.sub_ne_zero_of_lt lt),mult,
      Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega : n ≠ 0)]
    omega
  constructor
  · intro divisible
    have base : 3 ∣ 2^tau-1 := (pow_dvd_pow 3 (by omega : 1≤j)).trans divisible
    have power : (2^tau)%3=1 := by
      have residue := Nat.mod_eq_zero_of_dvd base
      have pos : 1 ≤ (2 : ℕ)^tau := Nat.succ_le_of_lt (by positivity)
      calc
        (2^tau)%3 = ((2^tau-1)+1)%3 := by rw [Nat.sub_add_cancel pos]
        _ = 1 := by rw [Nat.add_mod,residue]
    let n := tau/2
    have even : tau=2*n := by
      by_contra uneven
      have eq : tau=2*n+1 := by dsimp [n] at *; omega
      rw [eq,pow_succ,pow_mul,show (2 : ℕ)^2=4 by decide,Nat.mul_mod,power_four_mod_three] at power
      contradiction
    have n_pos : 0<n := by omega
    rw [even,pow_mul,show (2 : ℕ)^2=4 by decide] at divisible
    exact ⟨n,n_pos,even,(div_lift n n_pos).mp divisible⟩
  · rintro ⟨n,n_pos,rfl,divisible⟩
    rw [pow_mul,show (2 : ℕ)^2=4 by decide]
    exact (div_lift n n_pos).mpr divisible

theorem cash_odds_minimum {j H : ℕ} (cash : 4*196609*2^(j+H) < 3^j) : 34≤j := by
  have pow : (2 : ℕ)^j ≤ 2^(j+H) := Nat.pow_le_pow_right (by decide) (by omega)
  have weak : 4*196609*2^j < 3^j := (Nat.mul_le_mul_left _ pow).trans_lt cash
  by_contra! small
  interval_cases j <;> norm_num at weak

theorem all_odd_cash {j : ℕ} (enough : 34≤j) : 4*196609*2^j < 3^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le enough
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 34+(k+1)=34+k+1 by omega,pow_succ,pow_succ,←Nat.mul_assoc]
    omega

theorem first_possible_clock {tau e j H : ℕ}
    (clock : 2*e<tau) (divisible : 3^j ∣ 2^(tau-2*e)-1)
    (cash : 4*196609*2^(j+H)<3^j) : 11118121133111046 ≤ tau := by
  have minimum := cash_odds_minimum cash
  obtain ⟨n,n_pos,eq,dvd⟩ := (signed_divisor (by omega : 0<tau-2*e) (by omega : 0<j)).mp divisible
  have lower : 3^(j-1)≤n := Nat.le_of_dvd n_pos dvd
  have power : 3^33≤3^(j-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have bound := power.trans lower
  norm_num at bound
  omega

theorem unbounded_all_odd_cash {j n : ℕ} (enough : 34≤j) (n_pos : 0<n) :
    3^j ∣ 2^(2*(3^(j-1)*n))-1 ∧ 4*196609*2^j<3^j := by
  refine ⟨?_,all_odd_cash enough⟩
  have positive : 0 < 3^(j-1)*n := by positivity
  exact (signed_divisor (by omega : 0 < 2*(3^(j-1)*n)) (by omega : 0<j)).mpr
    ⟨3^(j-1)*n,positive,rfl,dvd_mul_right _ _⟩

theorem run_odds_bounds {x : ℚ} (positive : 0<x) (below : x<1) (j : ℕ) :
    0 < run x (List.replicate j Move.odd) ∧ run x (List.replicate j Move.odd) < 1 := by
  induction j generalizing x with
  | zero => exact ⟨positive,below⟩
  | succ j ih =>
    change 0<run (applyMove x .odd) (List.replicate j .odd) ∧
      run (applyMove x .odd) (List.replicate j .odd)<1
    exact ih (by unfold applyMove; linarith) (by unfold applyMove; linarith)

private theorem power_three_mod_two (k : ℕ) : 3^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

/-- The all-odd cash family is legal at every intermediate displayed depth,
with the exact positive odd numerator of a normalized signed prefix. -/
theorem all_odd_legal_at_depth {tau j k : ℕ} (count : k≤j) (fractional : k<tau)
    (divides : 3^j ∣ 2^tau-1) : ∃ a : ℕ, 0<a ∧ a%2=1 ∧ a<2^(tau-k) ∧
      run (1/(2 : ℚ)^tau) (List.replicate k Move.odd) = (a : ℚ)/2^(tau-k) := by
  let d := tau-k
  let x := run (1/(2 : ℚ)^tau) (List.replicate k Move.odd)
  have tau_pos : 0<tau := by omega
  have start_lt : (1/(2 : ℚ)^tau)<1 := by
    have large : (1 : ℚ)<2^tau := by
      simpa using (pow_lt_pow_iff_right₀ (show (1 : ℚ)<2 by norm_num)).mpr tau_pos
    exact (div_lt_iff₀ (by positivity)).mpr (by simpa using large)
  have bounds : 0<x ∧ x<1 := run_odds_bounds (by positivity) start_lt k
  obtain ⟨q,eq⟩ := (pow_dvd_pow 3 count).trans divides
  have pNat : 1≤(2 : ℕ)^tau := Nat.succ_le_of_lt (by positivity)
  have real_eq : (2 : ℚ)^tau-1 = (3 : ℚ)^k*q := by
    have cast := congrArg (fun n : ℕ => (n : ℚ)) eq
    simpa only [Nat.cast_sub pNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using cast
  have scale : (2 : ℚ)^tau = (2 : ℚ)^d*2^k := by
    rw [←pow_add, show d+k=tau by dsimp [d]; omega]
  have signed : 1-x = (q : ℚ)/2^d := by
    calc
      1-x = (2/3 : ℚ)^k*(1-1/(2 : ℚ)^tau) := odd_gap _ _
      _ = ((2 : ℚ)^k / 3^k) * (((2 : ℚ)^tau-1)/2^tau) := by
        rw [div_pow]
        field_simp
      _ = (q : ℚ)/2^d := by
        rw [real_eq,scale]
        field_simp
  have pow_pos : 0 < (2 : ℚ)^d := by positivity
  have qlt : q<2^d := by
    have ratio : (q : ℚ)/2^d<1 := by linarith [bounds.1]
    have smaller : (q : ℚ)<2^d := by simpa only [one_mul] using (div_lt_iff₀ pow_pos).mp ratio
    exact_mod_cast smaller
  have qpos : 0<q := by
    by_contra! zero
    have : q=0 := by omega
    simp [this] at signed
    linarith [bounds.2]
  let a := 2^d-q
  have power_even (b : ℕ) (positive : 0<b) : 2^b%2=0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 1≤b))
  have one_mod : (2^tau-1)%2=1 := by
    have add_mod := Nat.add_mod (2^tau-1) 1 2
    rw [Nat.sub_add_cancel pNat,power_even tau tau_pos] at add_mod
    have lt := Nat.mod_lt (2^tau-1) (show 0<2 by decide)
    omega
  have q_mod : q%2=1 := by
    rw [eq,Nat.mul_mod,power_three_mod_two,one_mul,Nat.mod_mod] at one_mod
    exact one_mod
  have a_mod : a%2=1 := by
    have add_mod := Nat.add_mod a q 2
    rw [show a+q=2^d by dsimp [a]; omega,power_even d (by dsimp [d]; omega),q_mod] at add_mod
    have lt := Nat.mod_lt a (show 0<2 by decide)
    omega
  refine ⟨a,Nat.sub_pos_of_lt qlt,a_mod,Nat.sub_lt (show 0<(2 : ℕ)^d by positivity) qpos,?_⟩
  change x = (a : ℚ)/2^d
  dsimp [a]
  rw [Nat.cast_sub qlt.le,Nat.cast_pow,Nat.cast_ofNat]
  rw [sub_div,div_self (ne_of_gt pow_pos)]
  linarith

private theorem clock_growth (n : ℕ) : 34+n+20 ≤ 2*3^(33+n) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show 33+(n+1)=33+n+1 by omega,pow_succ]; omega

theorem legal_all_odd_cash_family {j n : ℕ} (enough : 34≤j) (n_pos : 0<n) :
    let tau := 2*(3^(j-1)*n)
    j+20≤tau ∧ 4*196609*2^j<3^j ∧
      ∀ k≤j, ∃ a : ℕ, 0<a ∧ a%2=1 ∧ a<2^(tau-k) ∧
        run (1/(2 : ℚ)^tau) (List.replicate k Move.odd) = (a : ℚ)/2^(tau-k) := by
  let tau := 2*(3^(j-1)*n)
  change j+20≤tau ∧ _
  obtain ⟨divisible,cash⟩ := unbounded_all_odd_cash enough n_pos
  have base : j+20≤2*3^(j-1) := by
    have grow := clock_growth (j-34)
    rwa [show 34+(j-34)=j by omega,show 33+(j-34)=j-1 by omega] at grow
  have scaled : 2*3^(j-1)≤tau := by
    apply Nat.mul_le_mul_left
    simpa using Nat.mul_le_mul_left (3^(j-1)) (show 1≤n by omega)
  have le := base.trans scaled
  exact ⟨le,cash,fun k hk => all_odd_legal_at_depth hk (by omega) divisible⟩

theorem first_possible_clock_with_double {tau j H : ℕ}
    (clock : 2<tau) (divisible : 3^j ∣ 2^(tau-2)-1)
    (half : 1≤H) (cash : 4*196609*2^(j+H)<3^j) : 100063090197999416≤tau := by
  have pow : (2 : ℕ)^(j+1) ≤ 2^(j+H) := Nat.pow_le_pow_right (by decide) (by omega)
  have weak : 4*196609*2^(j+1)<3^j := (Nat.mul_le_mul_left _ pow).trans_lt cash
  have minimum : 36≤j := by
    by_contra! small
    interval_cases j <;> norm_num at weak
  obtain ⟨n,n_pos,eq,dvd⟩ := (signed_divisor (by omega : 0<tau-2) (by omega : 0<j)).mp divisible
  have lower : 3^(j-1)≤n := Nat.le_of_dvd n_pos dvd
  have power : 3^35≤3^(j-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have bound := power.trans lower
  norm_num at bound
  omega

/-- The two possible normalized shapes, with their distinct sharp necessary
clock thresholds, follow from the original cash inequality and a positive
fractional ending below one. -/
theorem paid_below_one_shapes {tau d a j H : ℕ} {rest : List Move}
    (clock : tau=d+(.odd::rest : List Move).length) (fractional : 0<d)
    (odds : (.odd::rest).count Move.odd=j) (halves : (.odd::rest).count Move.double≤H)
    (bound : a<2^d)
    (terminal : run (1/(2 : ℚ)^tau) (.odd::rest) = (a : ℚ)/2^d)
    (cash : 4*196609*2^(j+H)<3^j) :
    (∃ k, rest=List.replicate k Move.odd ∧ 11118121133111046≤tau) ∨
      ∃ k, rest=.double::List.replicate k Move.odd ∧ 100063090197999416≤tau := by
  have finish : run (1/(2 : ℚ)^tau) (.odd::rest)<1 := by
    rw [terminal]
    apply (div_lt_iff₀ (by positivity)).mpr
    have cast : (a : ℚ)<2^d := by exact_mod_cast bound
    simpa only [one_mul] using cast
  obtain ⟨k,rfl⟩ | ⟨k,rfl⟩ := classify (by positivity : 0<(1 : ℚ)/2^tau) (ending_below finish)
  · have oddCount : j=k+1 := by simp at odds; omega
    have time : tau=d+(k+1) := by simpa [Nat.add_assoc,Nat.add_comm 1 k] using clock
    have result : 3^(k+1) ∣ 2^tau-1 := odd_only_divisible time bound.le terminal
    exact .inl ⟨k,rfl,first_possible_clock (e := 0) (by omega)
      (by simpa [oddCount] using result) cash⟩
  · have oddCount : j=k+1 := by simp at odds; omega
    have halfCount : 1≤H := by simpa [List.count_replicate] using halves
    have time : tau=d+k+2 := by simp at clock; omega
    have result := one_double_divisible time bound.le terminal
    exact .inr ⟨k,rfl,first_possible_clock_with_double (by omega)
      (by simpa [oddCount] using result) halfCount cash⟩


/-- Integration bridge: the note's cash minimum (`cash_odds_minimum`)
combined with the landed `OneFamilyCashIntegerTail.cash_exponent_inequality`
under the same fee `4*196609*2^(j+H) < 3^j`. -/
theorem cash_fee_combined {j H : ℕ} (fee : 4*196609*2^(j+H)<3^j) :
    34≤j ∧ 200*H+3917<117*j :=
  ⟨cash_odds_minimum fee,
    CollatzConjecture.OneFamilyCashIntegerTail.cash_exponent_inequality fee⟩

end CollatzConjecture.OneFamilyCashBelowOne
