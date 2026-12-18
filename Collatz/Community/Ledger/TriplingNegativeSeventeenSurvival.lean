import Collatz.Community.Ledger.TriplingBinarySurvivalRays

namespace CollatzConjecture.TriplingNegativeSeventeenSurvival
open Function TriplingBinarySurvivalRays
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem worst_halving (i x : ℕ) : x ≤ 2^i * shortcutStep^[i] x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have one : x ≤ 2*shortcutStep x := by
      unfold shortcutStep
      split
      next h => rw [Nat.even_iff] at h; omega
      next => omega
    rw [iterate_succ_apply,pow_succ]
    calc
      x ≤ 2*shortcutStep x := one
      _ ≤ 2*(2^i*shortcutStep^[i] (shortcutStep x)) := Nat.mul_le_mul_left 2 (ih (shortcutStep x))
      _ = _ := by ring

private theorem one_cycle (z : ℕ) (hz : 0<z) :
    shortcutStep^[11] (2048*z-17)=2187*z-17 ∧
    ∀ i ≤ 11, 2048*z-17 ≤ shortcutStep^[i] (2048*z-17) := by
  have s0 : shortcutStep (2048*z-17)=3072*z-25 := by
    have he : ¬ Even (2048*z-17) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right he]
    omega
  have s1 : shortcutStep (3072*z-25)=4608*z-37 := by
    have he : ¬ Even (3072*z-25) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right he]
    omega
  have s2 : shortcutStep (4608*z-37)=6912*z-55 := by
    have he : ¬ Even (4608*z-37) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right he]
    omega
  have s3 : shortcutStep (6912*z-55)=10368*z-82 := by
    have he : ¬ Even (6912*z-55) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right he]
    omega
  have s4 : shortcutStep (10368*z-82)=5184*z-41 := by
    have he : Even (10368*z-82) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_left he]
    omega
  have s5 : shortcutStep (5184*z-41)=7776*z-61 := by
    have he : ¬ Even (5184*z-41) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right he]
    omega
  have s6 : shortcutStep (7776*z-61)=11664*z-91 := by
    have he : ¬ Even (7776*z-61) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right he]
    omega
  have s7 : shortcutStep (11664*z-91)=17496*z-136 := by
    have he : ¬ Even (11664*z-91) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right he]
    omega
  have s8 : shortcutStep (17496*z-136)=8748*z-68 := by
    have he : Even (17496*z-136) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_left he]
    omega
  have s9 : shortcutStep (8748*z-68)=4374*z-34 := by
    have he : Even (8748*z-68) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_left he]
    omega
  have s10 : shortcutStep (4374*z-34)=2187*z-17 := by
    have he : Even (4374*z-34) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_left he]
    omega
  have e0 : shortcutStep^[0] (2048*z-17)=2048*z-17 := rfl
  have e1 : shortcutStep^[1] (2048*z-17)=3072*z-25 := by rw [iterate_succ_apply',e0,s0]
  have e2 : shortcutStep^[2] (2048*z-17)=4608*z-37 := by rw [iterate_succ_apply',e1,s1]
  have e3 : shortcutStep^[3] (2048*z-17)=6912*z-55 := by rw [iterate_succ_apply',e2,s2]
  have e4 : shortcutStep^[4] (2048*z-17)=10368*z-82 := by rw [iterate_succ_apply',e3,s3]
  have e5 : shortcutStep^[5] (2048*z-17)=5184*z-41 := by rw [iterate_succ_apply',e4,s4]
  have e6 : shortcutStep^[6] (2048*z-17)=7776*z-61 := by rw [iterate_succ_apply',e5,s5]
  have e7 : shortcutStep^[7] (2048*z-17)=11664*z-91 := by rw [iterate_succ_apply',e6,s6]
  have e8 : shortcutStep^[8] (2048*z-17)=17496*z-136 := by rw [iterate_succ_apply',e7,s7]
  have e9 : shortcutStep^[9] (2048*z-17)=8748*z-68 := by rw [iterate_succ_apply',e8,s8]
  have e10 : shortcutStep^[10] (2048*z-17)=4374*z-34 := by rw [iterate_succ_apply',e9,s9]
  have e11 : shortcutStep^[11] (2048*z-17)=2187*z-17 := by rw [iterate_succ_apply',e10,s10]
  refine ⟨e11,?_⟩
  intro i hi
  interval_cases i
  · simp only [iterate_zero_apply,le_refl]
  · rw [e1]; omega
  · rw [e2]; omega
  · rw [e3]; omega
  · rw [e4]; omega
  · rw [e5]; omega
  · rw [e6]; omega
  · rw [e7]; omega
  · rw [e8]; omega
  · rw [e9]; omega
  · rw [e10]; omega
  · rw [e11]; omega

/-- A forced negative17 block stays above its positive starting point. -/
theorem block_trace (L v : ℕ) (hv : 0<v) :
    shortcutStep^[11*L] (2048^L*v-17)=2187^L*v-17 ∧
    ∀ i ≤ 11*L, 2048^L*v-17 ≤ shortcutStep^[i] (2048^L*v-17) := by
  induction L generalizing v with
  | zero =>
    constructor
    · simp
    · intro i hi
      have : i=0 := by omega
      subst i
      simp
  | succ L ih =>
    let z := 2048^L*v
    have hz : 0<z := by dsimp [z]; positivity
    have start : 2048^(L+1)*v-17=2048*z-17 := by dsimp [z]; rw [pow_succ]; congr 1 <;> ring
    have next : 2187*z-17=2048^L*(2187*v)-17 := by dsimp [z]; congr 1 <;> ring
    have cyc := one_cycle z hz
    have tail := ih (2187*v) (by omega)
    constructor
    · rw [show 11*(L+1)=11*L+11 by omega,iterate_add_apply,start,cyc.1,next,tail.1,pow_succ]
      congr 1 <;> ring
    · intro i hi
      rw [start]
      by_cases first : i ≤ 11
      · exact cyc.2 i first
      let j := i-11
      have hj : j ≤ 11*L := by dsimp [j]; omega
      have eqi : i=j+11 := by dsimp [j]; omega
      rw [eqi,iterate_add_apply,cyc.1,next]
      have bridge : 2048*z-17 ≤ 2048^L*(2187*v)-17 := by simpa only [cyc.1,next] using cyc.2 11 le_rfl
      exact bridge.trans (tail.2 j hj)

/-- Eleven negative17 laps gain at least one binary digit. -/
theorem power_gain (L : ℕ) : 2^(L/11)*2048^L ≤ 2187^L := by
  let q := L/11
  let r := L%11
  have eqL : 11*q+r=L := by dsimp [q,r]; omega
  have block : 2^q*2048^(11*q) ≤ 2187^(11*q) := by
    have h := Nat.pow_le_pow_left (by norm_num : 2*2048^11 ≤ 2187^11) q
    simpa only [mul_pow,←pow_mul] using h
  calc
    2^(L/11)*2048^L = (2^q*2048^(11*q))*2048^r := by change 2^q*2048^L=_; rw [Nat.mul_assoc,←pow_add,eqL]
    _ ≤ 2187^(11*q)*2187^r := Nat.mul_le_mul block (Nat.pow_le_pow_left (by decide : 2048 ≤ 2187) r)
    _ = 2187^L := by rw [←pow_add,eqL]

private theorem crest_buffer (L v : ℕ) (positive : 17 ≤ 2048^L*v) :
    2^(L/11)*(2048^L*v-17) ≤ 2187^L*v-17 := by
  have gain := Nat.mul_le_mul_right v (power_gain L)
  have one : 1 ≤ 2^(L/11) := Nat.succ_le_of_lt (by positivity : 0<2^(L/11))
  have h : 2^(L/11)*(2048^L*v-17)+17 ≤ 2187^L*v := by
    calc
      2^(L/11)*(2048^L*v-17)+17 ≤ 2^(L/11)*(2048^L*v-17)+2^(L/11)*17 := by nlinarith only [one]
      _ = 2^(L/11)*(2048^L*v) := by rw [←Nat.mul_add,Nat.sub_add_cancel positive]
      _ ≤ 2187^L*v := by simpa only [Nat.mul_assoc] using gain
  omega

/-- Any safe prefix into a negative17 block inherits the block's extra binary
buffer, with the original source and its full binary horizon fixed. -/
theorem survives_crest {n m L v : ℕ} (hv : 0<v)
    (positive : 17 ≤ 2048^L*v)
    (prefix_ok : ∀ i ≤ m, n ≤ shortcutStep^[i] n)
    (crest : shortcutStep^[m] n=2048^L*v-17)
    (bits : n<2^(m+11*L+L/11)) : Survives n := by
  have tr := block_trace L v hv
  have initial := prefix_ok m le_rfl
  rw [crest] at initial
  have buffer : 2^(L/11)*n ≤ 2187^L*v-17 :=
    (Nat.mul_le_mul_left _ initial).trans (crest_buffer L v positive)
  intro i hi
  have size : n.size ≤ m+11*L+L/11 := Nat.size_le.mpr bits
  by_cases first : i ≤ m
  · exact prefix_ok i first
  by_cases middle : i ≤ m+11*L
  · let j:=i-m
    have hj : j ≤ 11*L := by dsimp [j]; omega
    have eqi : i=j+m := by dsimp [j]; omega
    rw [eqi,iterate_add_apply,crest]
    exact initial.trans (tr.2 j hj)
  · let s:=i-(m+11*L)
    have hs : s ≤ L/11 := by dsimp [s]; omega
    have eqi : i=s+(11*L+m) := by dsimp [s]; omega
    rw [eqi,iterate_add_apply,iterate_add_apply,crest,tr.1]
    have price : 2^s*n ≤ 2^(L/11)*n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0<2) hs)
    exact Nat.le_of_mul_le_mul_left (price.trans (buffer.trans (worst_halving s _))) (by positivity)

#print axioms block_trace
#print axioms power_gain
#print axioms survives_crest
end CollatzConjecture.TriplingNegativeSeventeenSurvival
