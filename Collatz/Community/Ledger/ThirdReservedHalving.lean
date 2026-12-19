import Collatz.Community.Ledger.SeparatedArrival

/- A ternary obstruction to spending exactly two even steps.
   After using the pair, the next value plus one has exactly one
   factor of three, so two more inverse odd steps are impossible. -/
namespace CollatzConjecture.ThirdReservedHalving
open Function DoubleExitBarrier FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem need_three {b v Y j m : ℕ} (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (hs : shortcutStep^[j] m=Y) (hc : b<shortcutOddCount j m) :
    shortcutOddCount j m+3≤j := by
  induction b generalizing v Y j with
  | zero =>
    have ht : shortcutOddCount j m=0 := by
      have hy3 : Y%3=0 := by norm_num at hv hy;omega
      by_contra! h
      exact MixedVisitRefinement.unit (Nat.pos_of_ne_zero h) (by rw [hs,hy3])
    omega
  | succ b ih =>
    have hy3 : Y%3=2 := by rw [pow_succ',mul_assoc] at hy;omega
    cases j with
    | zero => have := shortcutOddCount_le 0 m;omega
    | succ j =>
      rw [shortcutOddCount_succ_last] at hc ⊢
      rw [iterate_succ_apply'] at hs
      by_cases he : shortcutStep^[j] m%2=0
      · rw [shortcutStep_of_mod_two_eq_zero he] at hs
        cases j with
        | zero => have := shortcutOddCount_le 0 m;omega
        | succ j =>
          have hz : shortcutStep^[j] m%2=0 := by
            by_contra! h
            have h1 : shortcutStep^[j+1] m%3=2 := by
              rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[j] m%2=1)]
              omega
            omega
          rw [shortcutOddCount_succ_last] at hc ⊢
          have hh : shortcutStep^[j] m=4*Y := by
            rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero hz] at hs he;omega
          have h9 : ¬9 ∣ 4*Y+1 := by
            cases b with
            | zero => norm_num at hy hv;omega
            | succ t =>
              rw [show t+1+1=2+t by omega,pow_add,mul_assoc,show (3:ℕ)^2=9 by rfl] at hy
              omega
          have hlt : shortcutOddCount j m<j := by
            by_contra! h
            have hf := full (show shortcutOddCount j m=j by have := shortcutOddCount_le j m;omega)
            rw [hh] at hf
            have hd : 9 ∣ 2^j*(4*Y+1) := by
              rw [hf]
              exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (show 2≤j by
                have := shortcutOddCount_le j m;omega)) _
            exact h9 (((show Nat.Coprime 9 2 by decide).pow_right j).dvd_of_dvd_mul_left hd)
          omega
      · rw [shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[j] m%2=1)] at hs
        have hy' : shortcutStep^[j] m+1=3^b*(2*v) := by
          rw [pow_succ',mul_assoc] at hy
          rw [mul_left_comm]; omega
        have hv' : (2^(b+1)*(2*v))%3=2 := by rwa [←mul_assoc,←pow_succ]
        have := ih hy' hv' rfl (show b<shortcutOddCount j m by omega)
        omega

/-- Every fresh arrival to an odd-step endpoint after at least four
    separated halvings must spend five even steps including the last two. -/
theorem fresh {n f m j : ℕ} (hn : 9≤n) (hc : shortcutOddCount (f+1) n+4 ≤ f+1)
    (hsep : TwoHalvingBarrier.Separated (f+1) n)
    (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n)
    (ho : shortcutStep^[f] n%2=1) (hm : m<n)
    (hs : shortcutStep^[j] m=shortcutStep^[f+1] n)
    (hne : ∀ i : ℕ, j=i+1 → shortcutStep^[i] m≠shortcutStep^[f] n) :
    shortcutOddCount j m+5 ≤ j := by
  obtain ⟨b,v,_,hy,hv,hl⟩ := SeparatedArrival.tag hn hc hsep hsafe ho
  have hh := hsafe _ (by omega) le_rfl
  have he : 2*shortcutStep^[f+1] n=3*shortcutStep^[f] n+1 := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  obtain ⟨i,rfl,hp⟩ := peel hs (by omega)
  have h2 : shortcutStep^[i] m=2*shortcutStep^[f+1] n := by have := hne i rfl;omega
  obtain ⟨l,rfl,h4⟩ := peel h2 (by omega)
  have hw : shortcutStep^[l] m=4*shortcutStep^[f+1] n := by omega
  have hq : b<shortcutOddCount l m := by
    by_contra! h
    have h0 := ceiling h
    rw [hw,hy,mul_left_comm] at h0
    have := Nat.le_of_mul_le_mul_left h0 (by positivity : 0<3^b)
    omega
  have := need_three hy hv hw hq
  rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last,h2,hw];omega

#print axioms need_three
#print axioms fresh
end CollatzConjecture.ThirdReservedHalving
