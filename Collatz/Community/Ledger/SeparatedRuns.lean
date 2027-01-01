import Collatz.Community.Ledger.FourHalvingBarrier

/- For a prefix with four or more isolated halvings, powers of three
   dividing the final value plus one are accounted for by terminal odds.
   A long terminal run thus forces a short initial run. -/
namespace CollatzConjecture.SeparatedRuns
open Function FirstForkClock OneHalvingBarrier TwoHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem short {n f : ℕ} (hc : shortcutOddCount f n+2 ≤ f) (hsep : Separated f n) :
    ¬ 2^shortcutOddCount f n ∣ n+1 := by
  let k := shortcutOddCount f n
  rintro ⟨u,hu⟩
  have hu' : 0<u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
  have he := shortcutOddCount_two_pow_mul_sub_one k hu'
  change n+1=2^k*u at hu
  rw [←hu,Nat.add_sub_cancel] at he
  have h : k+2≤f := hc
  have ht : shortcutOddCount (k+2) n≤k := by
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le h
    have hh := shortcutOddCount_iterate_add (k+2) p n
    rw [←hp] at hh
    have hfk : shortcutOddCount f n=k := rfl
    omega
  rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last] at ht
  have := hsep k h (by omega)
  omega

theorem prior {n f : ℕ} (hn : 9≤n) (hc : shortcutOddCount f n+4 ≤ f)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    7 ≤ shortcutOddCount f n := by
  induction f with
  | zero => omega
  | succ f ih =>
    have h := shortcutOddCount_succ_last f n
    by_cases ht : shortcutOddCount f n+4 ≤ f
    · have := ih ht (fun i a b => hsafe i a (by omega))
      omega
    let k := shortcutOddCount (f+1) n
    have hfk : f+1=k+4 := by unfold k;omega
    have hu := FourHalvingBarrier.cap hn (by omega : f+1 ≤ shortcutOddCount (f+1) n+4) hsafe
    have hl := hsafe _ (by omega) le_rfl
    have hb := (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (2^(f+1))
      (show n+2 ≤ shortcutStep^[f+1] n+1 by omega))).trans hu
    change 3*(2^(f+1)*(n+2)) ≤ 3^k*(3*n+8) at hb
    rw [hfk] at hb
    change 7 ≤ k
    by_contra! h'
    interval_cases k <;> norm_num at hb <;> omega

theorem end_run {n f b : ℕ} (hn : 9≤n) (hc : shortcutOddCount f n+4 ≤ f)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hd : 3^b ∣ shortcutStep^[f] n+1) :
    b+7 ≤ shortcutOddCount f n ∧ ¬ 2^(shortcutOddCount f n-b) ∣ n+1 := by
  induction b generalizing f with
  | zero => exact ⟨prior hn hc hsafe,short (by omega) hsep⟩
  | succ b ih =>
    cases f with
    | zero => omega
    | succ f =>
      have he := shortcutOddCount_succ_last f n
      have ho : shortcutStep^[f] n%2=1 := by
        by_contra! h
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
        have hodd : shortcutStep^[t] n%2=1 := by
          by_contra! h'
          have hp := hsep t (by omega) (by omega)
          rw [show t+1=f by omega] at hp
          omega
        have hv : shortcutStep^[f] n%3=2 := by
          rw [ht,iterate_succ_apply',shortcutStep_of_mod_two_eq_one hodd];omega
        have h3 := (dvd_pow_self 3 (Nat.succ_ne_zero b)).trans hd
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero (by omega : shortcutStep^[f] n%2=0)] at h3
        omega
      have hx : 2*(shortcutStep^[f+1] n+1)=3*(shortcutStep^[f] n+1) := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
      have h1 := dvd_mul_of_dvd_right hd 2
      rw [hx,pow_succ'] at h1
      have h2 := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h1)
      obtain ⟨h3,h4⟩ := ih (by omega) (fun i a => hsep i (by omega))
        (fun i a a' => hsafe i a (by omega)) h2
      rw [he,ho,show shortcutOddCount f n+1-(b+1)=shortcutOddCount f n-b by omega]
      exact ⟨by omega,h4⟩

theorem boundary {n f : ℕ} (hn : 9≤n) (hc : shortcutOddCount (f+1) n+5 ≤ f+1)
    (hsep : Separated (f+1) n) (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n)
    (ho : shortcutStep^[f] n%2=1) :
    ∃ b v : ℕ, b+7 ≤ shortcutOddCount (f+1) n ∧
      4*shortcutStep^[f+1] n+1=3^b*v ∧ (2^(b+1)*v)%3=2 ∧ n<2^b*v ∧
      ¬ 2^(shortcutOddCount (f+1) n-b) ∣ n+1 := by
  have he := shortcutOddCount_succ_last f n
  have hX : 4*shortcutStep^[f+1] n+1=3*(2*shortcutStep^[f] n+1) := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  cases f with
  | zero => omega
  | succ t =>
    have ht := shortcutOddCount_succ_last t n
    by_cases hz : shortcutStep^[t] n%2=0
    · obtain ⟨b,v,_,hy,hv,hl⟩ := SeparatedArrival.tail (f:=t) hn (by omega) (fun i h => hsep i (by omega))
        (fun i a h => hsafe i a (by omega))
      obtain ⟨hb,hd⟩ := end_run (f:=t) (b:=b) hn (by omega) (fun i h => hsep i (by omega))
        (fun i a h => hsafe i a (by omega)) ⟨v,hy⟩
      have hw : 2*shortcutStep^[t+1] n=shortcutStep^[t] n := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero hz]; omega
      refine ⟨b+1,v,by omega,?_,?_,?_,?_⟩
      · rw [hX,hw,hy,pow_succ',mul_assoc]
      · rw [show b+1+1=2+b by omega,pow_add,mul_assoc,show (2:ℕ)^2=4 by rfl]
        omega
      · rw [pow_succ,mul_right_comm];omega
      · rwa [show shortcutOddCount (t+1+1) n-(b+1)=shortcutOddCount t n-b by omega]
    · have hw : shortcutStep^[t+1] n%3=2 := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[t] n%2=1)]
        omega
      have hk := prior (f:=t+1) hn (by omega) (fun i a h => hsafe i a (by omega))
      refine ⟨1,2*shortcutStep^[t+1] n+1,by omega,hX,?_,?_,?_⟩
      · rw [show (2:ℕ)^(1+1)=4 by rfl];omega
      · rw [pow_one]
        have := hsafe (t+1) (by omega) (by omega)
        omega
      · rw [show shortcutOddCount (t+1+1) n-1=shortcutOddCount (t+1) n by omega]
        exact short (by omega) (fun i h => hsep i (by omega))

#print axioms end_run
#print axioms boundary
end CollatzConjecture.SeparatedRuns
