import Collatz.Community.Ledger.SymbolicPhysicalPotentialNow

namespace CollatzConjecture.SymbolicCombinedCompactNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicPhysicalPotentialNow
open SymbolicWaitCorrector
noncomputable section
set_option maxHeartbeats 5000000
open Classical

def compact (s : State) : Prop := s.1=0 ∧ V s≤5340

def G (A : ℕ) (s : State) : ℝ := F A s+(A:ℝ)/16*S s
def J (s : State) : ℝ := (s.1:ℝ)+S s/128

private theorem q_mean (s : State) (hq : 0<s.1) :
    ((next s false).1:ℝ)/2+((next s true).1:ℝ)/2=(s.1:ℝ) := by
  rcases s with ⟨q,e⟩
  change 0<q at hq
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, q=j+1 := ⟨q-1,by omega⟩
  by_cases he : e%2=0 <;> simp [next,he] <;> ring

private theorem q_zero (e : ℤ) (b : Bool) : (next (0,e) b).1≤1 := by
  by_cases he : e%2=0 <;> cases b <;> simp [next,he]

private theorem G_nonneg (A : ℕ) (s : State) : 0≤G A s := by
  unfold G
  exact add_nonneg (F_nonneg _ _) (mul_nonneg (by positivity) (S_bounds s).1)

private theorem J_ge (s : State) : (s.1:ℝ)≤J s := by
  unfold J
  linarith [(S_bounds s).1]

private theorem J_nonneg (s : State) : 0≤J s :=
  (by positivity : 0≤(s.1:ℝ)).trans (J_ge s)

/-- The two direct physical-tick inequalities needed for the compact
barrier. They hold at all states outside compact and below A. -/
theorem drift (A : ℕ) (s : State) (hA : 0<A) (hqA : s.1<A) (hc : ¬compact s) :
    1+(G A (next s false)+G A (next s true))/2≤G A s ∧
    (J (next s false)+J (next s true))/2≤J s := by
  by_cases hz : s.1=0
  · obtain ⟨q,e⟩ := s
    change q=0 at hz
    subst q
    have hV : 5340<V (0,e) := by
      by_contra! h
      exact hc ⟨rfl,h⟩
    have hs := S_zero_outside e hV
    have hS : 5340<S (0,e) := by rwa [S_zero]
    have hcut : (S (next (0,e) false)+S (next (0,e) true))/2≤S (0,e)-5340/32 := by
      norm_num [rho] at hs
      linarith
    have q0 : ((next (0,e) false).1:ℝ)≤1 := by exact_mod_cast q_zero e false
    have q1 : ((next (0,e) true).1:ℝ)≤1 := by exact_mod_cast q_zero e true
    have hF0 := (F_bounds A (next (0,e) false)).2
    have hF1 := (F_bounds A (next (0,e) true)).2
    have h0 := mul_le_mul_of_nonneg_right q0 (show 0≤9*(A:ℝ) by positivity)
    have h1 := mul_le_mul_of_nonneg_right q1 (show 0≤9*(A:ℝ) by positivity)
    have hmeanF : (F A (next (0,e) false)+F A (next (0,e) true))/2≤9*(A:ℝ) := by linarith
    have hmeanS := mul_le_mul_of_nonneg_left hcut (show 0≤(A:ℝ)/16 by positivity)
    have hF : F A (0,e)=0 := by simp [F]
    have ha1 : (1:ℕ)≤A := by omega
    have hAR : (1:ℝ)≤A := by exact_mod_cast ha1
    constructor
    · unfold G
      rw [hF]
      linarith
    · unfold J
      change (((next (0,e) false).1:ℝ)+S (next (0,e) false)/128+
        (((next (0,e) true).1:ℝ)+S (next (0,e) true)/128))/2≤0+S (0,e)/128
      linarith
  · have hpos : 0<s.1 := by omega
    have hF := F_drift A s hpos hqA
    have hS := S_pos_drift s hpos
    have hq := q_mean s hpos
    have hh := mul_le_mul_of_nonneg_left hS (show 0≤(A:ℝ)/16 by positivity)
    constructor
    · unfold G
      linarith
    · unfold J
      linarith

/-- Finite expected capped physical clock for any terminal predicate. -/
def cap (stop : State → Prop) : ℕ → State → ℝ
  | 0,_ => 0
  | n+1,s => if stop s then 0 else 1+(cap stop n (next s false)+cap stop n (next s true))/2

theorem cap_bounds (stop : State → Prop) (n : ℕ) (s : State) :
    0≤cap stop n s ∧ cap stop n s≤(n:ℝ) := by
  induction n generalizing s with
  | zero => simp [cap]
  | succ n ih =>
    simp only [cap,Nat.cast_succ]
    split
    · exact ⟨le_rfl,by positivity⟩
    · have h0 := ih (next s false)
      have h1 := ih (next s true)
      constructor <;> linarith [h0.1,h1.1,h0.2,h1.2]

def stopA (A : ℕ) (s : State) : Prop := compact s ∨ A ≤ s.1

abbrev B (A : ℕ) := cap (stopA A)
abbrev D := cap compact

/-- The stopped clock before either compact entry or the upper
barrier is bounded by the physical potential G. -/
theorem B_le (A n : ℕ) (s : State) (hA : 0<A) : B A n s≤G A s := by
  induction n generalizing s with
  | zero => exact G_nonneg A s
  | succ n ih =>
    by_cases h : stopA A s
    · simp [B,cap,h,G_nonneg A s]
    · have hc : ¬compact s := fun hc => h (Or.inl hc)
      have hq : s.1<A := by
        by_contra! hh
        exact h (Or.inr hh)
      have hd := (drift A s hA hq hc).1
      change cap (stopA A) (n+1) s≤_
      simp only [cap,h,if_false]
      linarith [ih (next s false),ih (next s true)]

/-- The finite loss from paths crossing the upper barrier is paid
by nJ/A. This estimate uses the same actual two children. -/
theorem D_compare (A n : ℕ) (s : State) (hA : 0<A) :
    D n s≤B A n s+(n:ℝ)/(A:ℝ)*J s := by
  have hAR : 0<(A:ℝ) := by exact_mod_cast hA
  induction n generalizing s with
  | zero => simp [D,B,cap]
  | succ n ih =>
    by_cases hc : compact s
    · have hstop : stopA A s := Or.inl hc
      simp only [D,B,cap,hc,hstop,if_true,zero_add]
      exact mul_nonneg (by positivity) (J_nonneg s)
    · by_cases hq : A ≤ s.1
      · have hstop : stopA A s := Or.inr hq
        have hJ : (A:ℝ)≤J s := (by exact_mod_cast hq : (A:ℝ)≤(s.1:ℝ)).trans (J_ge s)
        have h := (cap_bounds compact (n+1) s).2
        have hm := mul_le_mul_of_nonneg_left hJ (show 0≤((n+1:ℕ):ℝ)/(A:ℝ) by positivity)
        have hd : ((n+1:ℕ):ℝ)/(A:ℝ)*(A:ℝ)=(n+1:ℕ) := by field_simp
        rw [hd] at hm
        change cap compact (n+1) s≤cap (stopA A) (n+1) s+_
        simp only [cap,hstop,if_true,zero_add]
        change cap compact (n+1) s≤_
        linarith
      · have hstop : ¬stopA A s := by
          intro h
          exact h.elim hc hq
        have hlt : s.1<A := by omega
        have hj := (drift A s hA hlt hc).2
        have hj' := mul_le_mul_of_nonneg_left hj (show 0≤(n:ℝ)/(A:ℝ) by positivity)
        have hj'' : (n:ℝ)/(A:ℝ)*J s≤((n+1:ℕ):ℝ)/(A:ℝ)*J s := by
          apply mul_le_mul_of_nonneg_right _ (J_nonneg s)
          apply div_le_div_of_nonneg_right _ hAR.le
          norm_num
        change cap compact (n+1) s≤cap (stopA A) (n+1) s+_
        simp only [cap,hc,hstop,if_false]
        linarith [ih (next s false),ih (next s true)]

/-- Explicit two-potential upper bound at an arbitrary positive
barrier, for every finite physical tick horizon. -/
theorem compact_cap (A n : ℕ) (s : State) (hA : 0<A) :
    D n s≤(A:ℝ)*(9*(s.1:ℝ)+S s/16)+(n:ℝ)/(A:ℝ)*((s.1:ℝ)+S s/128) := by
  have hB := B_le A n s hA
  have hD := D_compare A n s hA
  have hF := (F_bounds A s).2
  unfold G at hB
  unfold J at hD
  linarith

/-- Choosing a barrier between sqrt(n) and twice sqrt(n) gives the
square-root clock bound with the explicit constants from the two
potentials. -/
theorem compact_cap_sqrt (n : ℕ) (s : State) (hn : 0<n) :
    D n s≤Real.sqrt (n:ℝ)*(19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186)) := by
  let R : ℝ := Real.sqrt (n:ℝ)
  have hn1 : (1:ℕ)≤n := by omega
  have hNR : (1:ℝ)≤n := by exact_mod_cast hn1
  have hR : 1≤R := by
    dsimp [R]
    have h := Real.sqrt_le_sqrt hNR
    simpa using h
  let A : ℕ := ⌈R⌉₊
  have hRA : R≤(A:ℝ) := Nat.le_ceil R
  have hApos : 0<A := by
    by_contra! hz
    have hAz : A=0 := by omega
    simp [hAz] at hRA
    linarith
  have hAR : 0<(A:ℝ) := by exact_mod_cast hApos
  have hA2 : (A:ℝ)≤2*R := by
    have hh : (A:ℝ)<R+1 := Nat.ceil_lt_add_one (by linarith : 0≤R)
    linarith
  have hS := S_bounds s
  have hRN : R*R=(n:ℝ) := by
    dsimp [R]
    nlinarith [Real.sq_sqrt (show 0≤(n:ℝ) by positivity)]
  have hNRA : (n:ℝ)/(A:ℝ)≤R := by
    apply (div_le_iff₀ hAR).2
    rw [←hRN]
    exact mul_le_mul_of_nonneg_left hRA (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hA2
    (show 0≤9*(s.1:ℝ)+S s/16 by linarith [hS.1,show 0≤(s.1:ℝ) by positivity])
  have h2 := mul_le_mul_of_nonneg_right hNRA
    (show 0≤(s.1:ℝ)+S s/128 by linarith [hS.1,show 0≤(s.1:ℝ) by positivity])
  have h3 := mul_le_mul_of_nonneg_left hS.2 (show 0≤R*(17/128:ℝ) by positivity)
  have h := compact_cap A n s hApos
  change D n s≤R*(19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186))
  linarith

#print axioms drift
#print axioms B_le
#print axioms D_compare
#print axioms compact_cap_sqrt
end
end CollatzConjecture.SymbolicCombinedCompactNow
