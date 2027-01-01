import Collatz.Community.Ledger.SymbolicMergerValuation

namespace CollatzConjecture.SymbolicMergerPairCarryNow
open SymbolicMergerClocks SymbolicMergerReset SymbolicMergerValuation
open private odd_pow from Collatz.Community.Ledger.SymbolicAffineMerger
open private nu_even floor_pos from Collatz.Community.Ledger.SymbolicMergerValuation
set_option maxRecDepth 6000
set_option maxHeartbeats 7000000

def potential (q : ℕ) (e : ℤ) : ℕ := e.natAbs+11*3^q

private theorem cast_abs (e : ℤ) : (e.natAbs:ℤ)=|e| := by
  cases e with
  | ofNat n =>
    change (n:ℤ)=|(n:ℤ)|
    rw [abs_of_nonneg (by positivity)]
  | negSucc n =>
    change ((n+1:ℕ):ℤ)=|Int.negSucc n|
    rw [show Int.negSucc n=-((n+1:ℕ):ℤ) by rfl,abs_neg,abs_of_nonneg (by positivity)]

private theorem cast_potential (q : ℕ) (e : ℤ) :
    (potential q e:ℤ)=|e|+11*3^q := by
  unfold potential
  push_cast <;> rfl

private theorem two_ge (a b : ℕ) (h : a≤b) : (2:ℤ)^a≤2^b := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) h

/-- Preserve the actual carry bound, with two cheap even-gap cases.
All cases give the same checked whole-cylinder backward implication. -/
theorem decrement_carry (q : ℕ) (e : ℤ) :
    ∃ l : ℕ, l≤tau (q+1)+1 ∧ ∃ f : ℤ,
      ((q+1)%2=0 →
        (l≤1 ∧ 2*f.natAbs≤e.natAbs+3^q) ∨
        (l≤2 ∧ 4*f.natAbs≤e.natAbs+2*3^q) ∨
        16*f.natAbs≤3*e.natAbs+11*3^q) ∧
      4*f.natAbs≤3*e.natAbs+5*3^q ∧
      ∀ H : ℕ, At q f H → At (q+1) e (H+l) := by
  let τ := tau (q+1)
  obtain ⟨u,hu,hfactor⟩ := ternary_valuation (q+1) (by omega)
  change (3:ℤ)^(q+1)-1=2^τ*u at hfactor
  have hτ : 0<τ := by dsimp [τ];unfold tau;split <;> omega
  have hτeven (he : (q+1)%2=0) : 3≤τ := by
    dsimp [τ]
    unfold tau
    rw [if_pos he,nu_even (q+1) (by omega) he]
    omega
  let Z : ℤ := 3^q
  have zp : 0<Z := by dsimp [Z];positivity
  have pow3 : (3:ℤ)^(q+1)=3*Z := by dsimp [Z];rw [pow_succ];ring
  have pow2pos (k : ℕ) : 0<(2:ℤ)^k := by positivity
  have pow2one (k : ℕ) : 1≤(2:ℤ)^k := by have h := pow2pos k;omega
  rcases factor_or_dvd (τ+1) e with ⟨v,hv⟩|⟨k,hk,w,hw,hf⟩
  · let j := τ-1
    have hj : j+1=τ := by dsimp [j];omega
    have h2 : (2:ℤ)^τ=2*2^j := by rw [←hj,pow_succ];ring
    have h4 : (2:ℤ)^(τ+1)=4*2^j := by rw [pow_succ,h2];ring
    let w : ℤ := 6*v-u
    have wp : w%2=1 := by dsimp [w];omega
    let f : ℤ := (w-Z)/2
    have fh : w=Z+2*f := by
      have hZ : Z%2=1 := odd_pow q
      dsimp [f]
      omega
    have up : 0<u := by
      by_contra h
      have hnon := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (pow2pos τ)) (show u≤0 by omega)
      rw [pow3] at hfactor
      omega
    have eu : 2^τ*u=3*Z-1 := by rw [pow3] at hfactor;omega
    have absv : |e|=2^(τ+1)*|v| := by rw [hv,abs_mul,abs_of_pos (pow2pos _)]
    have hF : 2*|f|≤6*|v|+u+Z := by
      have hEq : 2*f=6*v-u-Z := by dsimp [w] at fh;omega
      have hA := abs_add_le (6*v-u) (-Z)
      have hB := abs_add_le (6*v) (-u)
      rw [abs_neg,abs_of_pos zp] at hA
      rw [abs_neg,abs_of_pos up,abs_mul,abs_of_nonneg (by norm_num : 0≤(6:ℤ))] at hB
      have hc : |2*f|=2*|f| := by rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℤ))]
      rw [hEq] at hc
      simp only [←sub_eq_add_neg] at hA hB
      linarith
    have evn (he : (q+1)%2=0) : 16*f.natAbs≤3*e.natAbs+11*3^q := by
      have p16 : (16:ℤ)≤2^(τ+1) := by
        simpa using two_ge 4 (τ+1) (by have h := hτeven he;omega)
      have p8 : (8:ℤ)≤2^τ := by simpa using two_ge 3 τ (hτeven he)
      have hvb : 16*|v|≤|e| := by rw [absv];exact mul_le_mul_of_nonneg_right p16 (abs_nonneg _)
      have hub : 8*u≤3*Z-1 := by rw [←eu];exact mul_le_mul_of_nonneg_right p8 up.le
      have heq : 16*(f.natAbs:ℤ)≤3*(e.natAbs:ℤ)+11*3^q := by
        rw [cast_abs,cast_abs]
        change 16*|f|≤3*|e|+11*Z
        linarith
      exact_mod_cast heq
    have oddn : 4*f.natAbs≤3*e.natAbs+5*3^q := by
      have p4 : (4:ℤ)≤2^(τ+1) := by simpa using two_ge 2 (τ+1) (by omega)
      have p2 : (2:ℤ)≤2^τ := by simpa using two_ge 1 τ (by omega)
      have hvb : 4*|v|≤|e| := by rw [absv];exact mul_le_mul_of_nonneg_right p4 (abs_nonneg _)
      have hub : 2*u≤3*Z-1 := by rw [←eu];exact mul_le_mul_of_nonneg_right p2 up.le
      have heq : 4*(f.natAbs:ℤ)≤3*(e.natAbs:ℤ)+5*3^q := by
        rw [cast_abs,cast_abs]
        change 4*|f|≤3*|e|+5*Z
        linarith
      exact_mod_cast heq
    refine ⟨j+2,by change j+2≤τ+1;omega,f,fun he=>Or.inr (Or.inr (evn he)),oddn,?_⟩
    intro H hH
    have hstep := lower_q q H f hH
    change At (q+1) (Z+2*f) (H+1) at hstep
    rw [←fh] at hstep
    have hstrip := many_even (q+1) (H+1) j w hstep
    let c : ℤ := -2^j*u
    have hc : 2*c=1-(3:ℤ)^(q+1) := by
      have hh := hfactor
      rw [h2] at hh
      dsimp [c]
      linear_combination hh
    have heq : (2:ℤ)^j*w=3*((2:ℤ)^τ*v)+c := by
      dsimp [w,c]
      rw [h2]
      ring
    rw [heq] at hstrip
    have hfinal := both_odd (q+1) (H+1+j) ((2:ℤ)^τ*v) c hc hstrip
    have hinit : 2*((2:ℤ)^τ*v)=e := by rw [hv,pow_succ];ring
    rw [hinit] at hfinal
    convert hfinal using 1 <;> omega
  · let f : ℤ := (w-Z)/2
    have fh : w=Z+2*f := by
      have hZ : Z%2=1 := odd_pow q
      dsimp [f]
      omega
    have absv : |e|=2^k*|w| := by rw [hf,abs_mul,abs_of_pos (pow2pos _)]
    have hwle : |w|≤|e| := by
      rw [absv]
      have hh := mul_le_mul_of_nonneg_right (pow2one k) (abs_nonneg w)
      simpa using hh
    have hF : 2*|f|≤|w|+Z := by
      have hA := abs_add_le w (-Z)
      rw [abs_neg,abs_of_pos zp] at hA
      have heq : w+(-Z)=2*f := by omega
      rw [heq,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℤ))] at hA
      exact hA
    have h0 : 2*f.natAbs≤e.natAbs+3^q := by
      have hh : 2*(f.natAbs:ℤ)≤(e.natAbs:ℤ)+3^q := by
        rw [cast_abs,cast_abs]
        change 2*|f|≤|e|+Z
        linarith
      exact_mod_cast hh
    have h1 (hk1 : 1≤k) : 4*f.natAbs≤e.natAbs+2*3^q := by
      have h2 : (2:ℤ)≤2^k := by simpa using two_ge 1 k hk1
      have hw2 : 2*|w|≤|e| := by rw [absv];exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      have hh : 4*(f.natAbs:ℤ)≤(e.natAbs:ℤ)+2*3^q := by
        rw [cast_abs,cast_abs]
        change 4*|f|≤|e|+2*Z
        linarith
      exact_mod_cast hh
    have h2 (hk2 : 2≤k) : 16*f.natAbs≤3*e.natAbs+11*3^q := by
      have h4 : (4:ℤ)≤2^k := by simpa using two_ge 2 k hk2
      have hw4 : 4*|w|≤|e| := by rw [absv];exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
      have hh : 16*(f.natAbs:ℤ)≤3*(e.natAbs:ℤ)+11*3^q := by
        rw [cast_abs,cast_abs]
        change 16*|f|≤3*|e|+11*Z
        linarith [abs_nonneg e]
      exact_mod_cast hh
    have ho : 4*f.natAbs≤3*e.natAbs+5*3^q := by omega
    refine ⟨k+1,by change k+1≤τ+1;omega,f,?_,ho,?_⟩
    intro _
    by_cases hk0 : k=0
    · exact Or.inl ⟨by omega,h0⟩
    by_cases hk1 : k=1
    · exact Or.inr (Or.inl ⟨by omega,h1 (by omega)⟩)
    exact Or.inr (Or.inr (h2 (by omega)))
    intro H hH
    have hstep := lower_q q H f hH
    change At (q+1) (Z+2*f) (H+1) at hstep
    rw [←fh] at hstep
    have hstrip := many_even (q+1) (H+1) k w hstep
    rw [←hf] at hstrip
    convert hstrip using 1 <;> omega


#print axioms decrement_carry
end CollatzConjecture.SymbolicMergerPairCarryNow
