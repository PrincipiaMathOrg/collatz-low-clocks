import Collatz.Community.Ledger.OptimalEndpoint

/-!
An exact rigidity of the price interval just below x+1. The numerator
of a positive remaining gap is a power of two. In particular a better
arrival cannot tie the shifted price of a prefix in a long detour.
-/
namespace CollatzConjecture.ShiftedGapPower
open Function CommonContinuation ExactArrival ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

/-- Before the first even input every odd input doubles the numerator.
After an even input positivity permits at most one more odd input. -/
theorem dyadic (s x : ℕ)
    (h : 2^s*shortcutStep^[s] x < 3^shortcutOddCount s x * (x+1)) :
    ∃ d ≤ shortcutOddCount s x,
      3^shortcutOddCount s x * (x+1) = 2^s*shortcutStep^[s] x + 2^d := by
  induction s generalizing x with
  | zero => exact ⟨0,le_rfl,by simp [shortcutOddCount]⟩
  | succ s ih =>
    let v := shortcutStep x
    let k := shortcutOddCount s v
    let y := 2^s*shortcutStep^[s] v
    by_cases he : Even x
    · have hx : x=2*v := by
        unfold v
        rw [shortcutStep,ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      rw [shortcutOddCount,ite_eq_left he,Nat.add_zero,iterate_succ_apply,pow_succ,
        mul_right_comm] at h ⊢
      change y*2 < 3^k*(x+1) at h
      have eq : 3^k*(x+1)+3^k = 2*(3^k*(v+1)) := by
        conv_lhs => rw [hx]
        ring
      have hu : y < 3^k*(v+1) := by
        have hz : 0 < 3^k := by positivity
        omega
      obtain ⟨a,ha,ha'⟩ := ih v hu
      change a ≤ k at ha
      change 3^k*(v+1)=y+2^a at ha'
      have hb : 3^k < 2*2^a := by omega
      have hc := Nat.pow_le_pow_right (by norm_num : 0<2) ha
      have hk : k ≤ 1 := by
        by_contra! hlt
        obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
        have h2 : 2^k = 4*2^b := by rw [hb',pow_add]; norm_num
        have h3 : 3^k = 9*3^b := by rw [hb',pow_add]; norm_num
        have hd := Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) b
        omega
      refine ⟨0,by omega,?_⟩
      change 3^k*(x+1)=y*2+2^0
      have hu' : 3^k+1=2*2^a := by
        rcases (show k=0 ∨ k=1 by omega) with h0|h1
        · rw [h0,show a=0 by omega]
          norm_num
        · have ha' : a=1 := by
            by_contra hne
            rw [h1,show a=0 by omega] at hb
            norm_num at hb
          rw [h1,ha']
          norm_num
      omega
    · have hx : 3*(x+1)=2*(v+1) := by
        unfold v
        rw [shortcutStep,ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      rw [shortcutOddCount,ite_eq_right he,iterate_succ_apply,pow_succ 2,
        mul_right_comm (2^s)] at h ⊢
      change y*2 < 3^(k+1)*(x+1) at h
      have eq : 3^(k+1)*(x+1)=2*(3^k*(v+1)) := by
        rw [pow_succ,mul_assoc,hx]
        ring
      have hu : y < 3^k*(v+1) := by omega
      obtain ⟨a,ha,ha'⟩ := ih v hu
      change a ≤ k at ha
      change 3^k*(v+1)=y+2^a at ha'
      refine ⟨a+1,Nat.succ_le_succ ha,?_⟩
      change 3^(k+1)*(x+1)=y*2+2^(a+1)
      rw [pow_succ 2]
      omega

/-- Two powers of three and two cannot differ by one in this direction
once the second exponent is at least four. -/
theorem not_one {a b : ℕ} (hb : 4 ≤ b) (he : 3^a=2^b+1) : False := by
  have hb4 : 4 ∣ 2^b := pow_dvd_pow 2 (show 2≤b by omega)
  have hh (t : ℕ) : 3^(2*t)%4=1 := by
    rw [pow_mul,Nat.pow_mod]
    norm_num
  have ha : a=2*(a/2) := by
    by_contra ho
    have hf : 3^a%4=3 := by
      conv_lhs => rw [show a=2*(a/2)+1 by omega,pow_succ,Nat.mul_mod,hh]
    omega
  let t := a/2
  have hf : (3^t-1)*(3^t+1)=2^b := by
    have hp : 1 ≤ 3^t := by exact Nat.one_le_pow _ _ (by omega)
    have hg : (3^t)^2=2^b+1 := by rw [←pow_mul,mul_comm]; exact (congrArg (3^·) ha).symm.trans he
    rw [Nat.sub_mul,Nat.one_mul]
    apply Nat.sub_eq_of_eq_add
    nlinarith
  have hlarge : 16 ≤ 2^b := Nat.pow_le_pow_right (by norm_num : 0<2) hb
  have ht : 5 ≤ 3^t := by
    have hp : (3^t)^2=2^b+1 := by rw [←pow_mul,mul_comm]; exact (congrArg (3^·) ha).symm.trans he
    by_contra! hlt
    nlinarith
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show 3^t-1 ∣ 2^b from ⟨3^t+1,hf.symm⟩)
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show 3^t+1 ∣ 2^b from ⟨3^t-1,by rw [mul_comm]; exact hf.symm⟩)
  have h4 (w : ℕ) (hw : 4 ≤ 2^w) : 4 ∣ 2^w :=
    pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num : 1<2)).mp
      (show 2^2 ≤ 2^w from hw))
  have h1 := h4 u (by omega)
  have h2 := h4 v (by omega)
  omega

theorem distinct {a b d z : ℕ} (hb : 4 ≤ b) (hp : 2^b < 3^a)
    (he : 3^a*z=2^b*z+2^d) : False := by
  have hu : 2 ∣ 2^b := pow_dvd_pow 2 (show 1≤b by omega)
  have hv := Nat.odd_iff.mp ((show Odd 3 by decide).pow (n:=a))
  have hc : (3^a-2^b).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hm : 3^a-2^b ∣ 2^d := ⟨z,by rw [Nat.sub_mul,he,Nat.add_sub_cancel_left]⟩
  have ht := (hc.pow_right d).eq_one_of_dvd hm
  exact not_one hb (by omega : 3^a=2^b+1)

def shifted (t m : ℕ) : ℝ := price t m + 1/gain t m

theorem expand (h x : ℕ) :
    price h x * 3^shortcutOddCount h x = 2^h*(shortcutStep^[h] x : ℝ) := by
  rw [price,gain_formula]
  field_simp

theorem shift_expand (h x : ℕ) :
    shifted h x * 3^shortcutOddCount h x = 2^h*((shortcutStep^[h] x : ℝ)+1) := by
  rw [shifted,add_mul,expand,gain_formula]
  field_simp

theorem counts (t s m : ℕ) : shortcutOddCount (t+s) m =
    shortcutOddCount t m + shortcutOddCount s (shortcutStep^[t] m) := by
  apply (Nat.pow_right_injective (by norm_num : 2≤3))
  dsimp only
  rw [pow_add,←shortcutSlope_eq_three_pow,←shortcutSlope_eq_three_pow,
    ←shortcutSlope_eq_three_pow,shortcutSlope_add]

/-- Normal form for a late arrival that costs less than the current
shifted price. No floor on the trajectory is required. -/
theorem normal {m t j : ℕ} (ht : t ≤ j) (hh : price j m < shifted t m) :
    ∃ d ≤ shortcutOddCount j m - shortcutOddCount t m,
    shifted t m * 3^shortcutOddCount j m =
      2^j*(shortcutStep^[j] m : ℝ) + 2^(t+d) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  let x := shortcutStep^[t] m
  have he : price s x < (x:ℝ)+1 := by
    have h := mul_lt_mul_of_pos_right hh (gain_pos t m)
    rw [price_add,shifted,add_mul,price_mul,div_mul_cancel₀ _ (gain_pos _ _).ne'] at h
    exact h
  have ha := mul_lt_mul_of_pos_right he (by positivity : (0:ℝ) < 3^shortcutOddCount s x)
  rw [expand,mul_comm ((x:ℝ)+1)] at ha
  obtain ⟨d,hd,heq⟩ := dyadic s x (by exact_mod_cast ha)
  have hy : (3:ℝ)^shortcutOddCount s x*((x:ℝ)+1) =
      2^s*(shortcutStep^[s] x:ℝ) + 2^d := by exact_mod_cast heq
  rw [counts,Nat.add_sub_cancel_left]
  refine ⟨d,hd,?_⟩
  rw [pow_add,←mul_assoc,shift_expand,show shortcutStep^[t+s] m=shortcutStep^[s] x by
    rw [add_comm,iterate_add_apply],pow_add,pow_add]
  change 2^t*((x:ℝ)+1)*3^shortcutOddCount s x = _
  linear_combination (2:ℝ)^t * hy

theorem cheaper {n m h j : ℕ} (hn : 0 < n)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    price j m < price h n := by
  rw [price,price,←he]
  have hp : (0:ℝ) < shortcutStep^[h] n := by exact_mod_cast positive_iter hn h
  exact div_lt_div_of_pos_left hp (gain_pos _ _) hg

theorem more_odds {n m h j : ℕ} (hj : h ≤ j) (hg : gain h n < gain j m) :
    shortcutOddCount h n < shortcutOddCount j m := by
  by_contra! ha
  rw [gain_formula,gain_formula] at hg
  apply (not_lt_of_ge _ hg)
  calc
    _ ≤ (3:ℝ)^shortcutOddCount h n / 2^j :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)

/-- No clock, height or first-arrival cutoff is needed to rule out equality. -/
theorem no_tie {n m h j t : ℕ} (hn : 0 < n) (hj : h+4 ≤ j) (ht : t ≤ j)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    price h n ≠ shifted t m := by
  intro heq
  have hp := cheaper hn he hg
  obtain ⟨d,_,hd⟩ := normal ht (hp.trans_eq heq)
  let a := shortcutOddCount j m - shortcutOddCount h n
  let b := j-h
  let z := shortcutStep^[h] n
  have hc : shortcutOddCount j m=shortcutOddCount h n + a :=
    (Nat.add_sub_of_le (more_odds (by omega) hg).le).symm
  have hb : j=h+b := by omega
  rw [←heq,hc,pow_add,←mul_assoc,expand,←he] at hd
  have hg' : 2^h*z * 3^a = 2^j*z + 2^(t+d) := by exact_mod_cast hd
  rw [hb,pow_add] at hg'
  have hh : 3^a*(2^h*z)=2^b*(2^h*z)+2^(t+d) := by
    linarith only [hg']
  have hl : 2^b < 3^a := by
    by_contra! hu
    have hx := Nat.mul_le_mul_right (2^h*z) hu
    have hy : 0 < 2^(t+d) := by positivity
    omega
  exact distinct (by omega) hl hh

#print axioms dyadic
#print axioms normal
#print axioms distinct
#print axioms no_tie
end
end CollatzConjecture.ShiftedGapPower
