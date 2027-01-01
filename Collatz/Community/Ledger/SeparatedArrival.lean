import Collatz.Community.Ledger.DoubleExitBarrier

/- Ternary information transported through an arbitrary final run.
   No upper bound on how many separated even departures have occurred. -/
namespace CollatzConjecture.SeparatedArrival
open Function FirstForkClock OneHalvingBarrier TwoHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem prior {n f : ℕ} (hn : 9≤n) (hc : shortcutOddCount f n+3 ≤ f)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    4 ≤ shortcutOddCount f n := by
  induction f with
  | zero => omega
  | succ f ih =>
    have h := shortcutOddCount_succ_last f n
    by_cases ht : shortcutOddCount f n+3 ≤ f
    · have := ih ht (fun i a b => hsafe i a (by omega))
      omega
    let k := shortcutOddCount (f+1) n
    have hfk : f+1=k+3 := by unfold k;omega
    have hu := even_cap (f+1) n
    have hl := hsafe _ (by omega) le_rfl
    have hb := (Nat.mul_le_mul_left (2^(f+1)) (show n+2 ≤ shortcutStep^[f+1] n+1 by omega)).trans hu
    change 2^(f+1)*(n+2) ≤ 3^k*(n+2^(f+1-k)) at hb
    rw [show f+1-k=3 by omega,hfk] at hb
    change 4 ≤ k
    by_contra! h'
    interval_cases k <;> norm_num at hb <;> omega

/-- On leaving an isolated halving, the new value plus one is 2 mod 3.
    An ensuing odd step preserves its normalized residue. -/
theorem tail {n f : ℕ} (hn : 9≤n) (hc : shortcutOddCount f n+3 ≤ f)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    ∃ b v : ℕ, b+4 ≤ shortcutOddCount f n ∧ shortcutStep^[f] n+1=3^b*v ∧ (2^b*v)%3=2 ∧ n<2^b*v := by
  induction f with
  | zero => omega
  | succ f ih =>
    have he := shortcutOddCount_succ_last f n
    by_cases hz : shortcutStep^[f] n%2=0
    · have hres : shortcutStep^[f] n%3=2 := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
        have hodd : shortcutStep^[t] n%2=1 := by
          by_contra! h
          have hp := hsep t (by omega) (by omega)
          rw [show t+1=f by omega] at hp
          omega
        rw [ht,iterate_succ_apply',shortcutStep_of_mod_two_eq_one hodd]; omega
      refine ⟨0,shortcutStep^[f+1] n+1,prior hn hc hsafe,by simp,?_,by simpa using (show n < shortcutStep^[f+1] n+1 by have := hsafe _ (by omega) le_rfl;omega)⟩
      rw [pow_zero,one_mul,iterate_succ_apply',shortcutStep_of_mod_two_eq_zero hz]
      omega
    · have ho : shortcutStep^[f] n%2=1 := by omega
      obtain ⟨b,v,hb,hy,hv,hl⟩ := ih (by omega) (fun i h => hsep i (by omega))
        (fun i a h => hsafe i a (by omega))
      have h3 : 3^b%2=1 := Nat.odd_iff.mp ((show Odd (3:ℕ) from ⟨1,rfl⟩).pow)
      have h2 := congrArg (fun x : ℕ => x%2) hy
      rw [Nat.mul_mod,h3,one_mul] at h2
      have hv2 : 2*(v/2)=v := by omega
      refine ⟨b+1,v/2,by omega,?_,?_,?_⟩
      · have hL : 2*(shortcutStep^[f+1] n+1)=3*(shortcutStep^[f] n+1) := by
          rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
        rw [hL,hy,pow_succ',mul_left_comm 2,mul_assoc,hv2]
      · rwa [pow_succ,mul_assoc,hv2]
      · rwa [pow_succ,mul_assoc,hv2]

/-- A fresh even entrance after an odd step must pass through 4X. -/
theorem tag {n f : ℕ} (hn : 9≤n) (hc : shortcutOddCount (f+1) n+4 ≤ f+1)
    (hsep : Separated (f+1) n) (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n)
    (ho : shortcutStep^[f] n%2=1) :
    ∃ b v : ℕ, b+4 ≤ shortcutOddCount (f+1) n ∧
      4*shortcutStep^[f+1] n+1=3^b*v ∧ (2^(b+1)*v)%3=2 ∧ n<2^b*v := by
  have he := shortcutOddCount_succ_last f n
  have hX : 4*shortcutStep^[f+1] n+1=3*(2*shortcutStep^[f] n+1) := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  cases f with
  | zero => omega
  | succ t =>
    have ht := shortcutOddCount_succ_last t n
    by_cases hz : shortcutStep^[t] n%2=0
    · obtain ⟨b,v,hb,hy,hv,hl⟩ := tail (f:=t) hn (by omega) (fun i h => hsep i (by omega))
        (fun i a h => hsafe i a (by omega))
      have hw : 2*shortcutStep^[t+1] n=shortcutStep^[t] n := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero hz]; omega
      refine ⟨b+1,v,by omega,?_,?_,?_⟩
      · rw [hX,hw,hy,pow_succ',mul_assoc]
      · rw [show b+1+1=2+b by omega,pow_add,mul_assoc,show (2:ℕ)^2=4 by rfl]
        omega
      · rw [pow_succ,mul_right_comm];omega
    · have hw : shortcutStep^[t+1] n%3=2 := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[t] n%2=1)]
        omega
      have hk := prior (f:=t+1) hn (by omega) (fun i a h => hsafe i a (by omega))
      refine ⟨1,2*shortcutStep^[t+1] n+1,by omega,hX,?_,?_⟩
      · rw [show (2:ℕ)^(1+1)=4 by rfl];omega
      · rw [pow_one]
        have := hsafe (t+1) (by omega) (by omega)
        omega

/-- For arbitrarily many isolated halvings after the fourth, every
    smaller start that reaches 4X has already spent two even steps. -/
theorem extra_pair {n f m j : ℕ} (hn : 9≤n) (hc : shortcutOddCount (f+1) n+4 ≤ f+1)
    (hsep : Separated (f+1) n) (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n)
    (ho : shortcutStep^[f] n%2=1) (hm : m<n) (hs : shortcutStep^[j] m=4*shortcutStep^[f+1] n) :
    shortcutOddCount j m+2 ≤ j := by
  obtain ⟨b,v,_,hy,hv,hl⟩ := tag hn hc hsep hsafe ho
  apply DoubleExitBarrier.need_two hy hv hs
  by_contra! h
  have h0 := ceiling h
  rw [hs,hy,mul_left_comm] at h0
  have := Nat.le_of_mul_le_mul_left h0 (by positivity : 0<3^b)
  omega

#print axioms tag
#print axioms extra_pair
end CollatzConjecture.SeparatedArrival
