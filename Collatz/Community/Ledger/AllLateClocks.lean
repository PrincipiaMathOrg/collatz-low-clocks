import Collatz.Community.Ledger.LongMergerConstruction

/- Strengthen the five-length existence theorem to an arbitrary prescribed
   length H >= 6 and a visitor taking at most five steps. -/
namespace CollatzConjecture.AllLateClocks
open Function DirectLagMerger LongMergerConstruction
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def Extended (H n : ℕ) : Prop :=
  (∀ i : ℕ, 0 < i → i ≤ H → n < shortcutStep^[i] n) ∧
  (∃ m j : ℕ, 0 < m ∧ m < n ∧ Odd m ∧ 1 ≤ j ∧ j ≤ 5 ∧
    shortcutStep^[H] n = shortcutStep^[j] m) ∧ MeetsSmaller n

theorem pad {k : ℕ → ℕ} {t H : ℕ} (ht : t+3 ≤ H) (h0 : k 0=0)
    (hd : ∀ i<t, k i ≤ k (i+1) ∧ k (i+1) ≤ k i+1) (N : ℕ) :
    ∃ n>N, ∃ u : ℕ, shortcutStep^[t] n=8*u+5 ∧
      (∀ i≤t, shortcutOddCount i n=k i) ∧
      ∀ i, t+3 ≤ i → i<H → ¬Even (shortcutStep^[i] n) := by
  let f (i : ℕ) := if i ≤ t then k i else k t + 1 + (i-(t+3))
  have hf : ∀ i<H, f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1 := by
    intro i _
    by_cases h : i<t
    · simpa [f,h.le,h] using hd i h
    by_cases h' : i=t
    · subst i; simp [f]
    dsimp [f]
    split_ifs <;> omega
  obtain ⟨n,hn,hk⟩ := realize f H N (by simp [f,h0]) hf
  have hstep (i : ℕ) (hi : i<H) :
      f (i+1)=f i + shortcutStep^[i] n % 2 := by
    rw [← hk _ hi,← hk _ hi.le,LongMergerConstruction.next]
  have ha := hstep t (by omega)
  have hb := hstep (t+1) (by omega)
  have hc := hstep (t+2) (by omega)
  simp [f] at ha hb hc
  change shortcutStep^[t+1] n%2 = 0 at hb
  change shortcutStep^[t+2] n%2 = 0 at hc
  have he : shortcutStep^[t] n % 8 = 5 := by
    rw [iterate_succ_apply'] at hb
    rw [iterate_succ_apply',iterate_succ_apply'] at hc
    rw [shortcutStep,ite_eq_right (show ¬ Even (shortcutStep^[t] n) by rw [Nat.even_iff]; omega)] at hb
    rw [shortcutStep,shortcutStep,ite_eq_right (show ¬ Even (shortcutStep^[t] n) by rw [Nat.even_iff]; omega)] at hc
    split_ifs at hc with h <;> rw [Nat.even_iff] at h <;> omega
  refine ⟨n,hn,shortcutStep^[t] n/8,by omega,?_,?_⟩
  · intro i hi
    rw [hk i (by omega)]
    simp [f,hi]
  intro i hi hi'
  have hp := hstep i hi'
  rw [Nat.even_iff]
  dsimp [f] at hp
  split_ifs at hp <;> omega

theorem padded {t p H : ℕ} (ht : 0<t) (hp : p≤t)
    (hu : 9*3^p ≤ 8*2^(t+2)) (hl : 2*2^(t+2)<3*3^p)
    (haH : t+3 ≤ H) (hbH : H≤t+7) (N : ℕ) :
    ∃ n>N, Extended H n := by
  have hr : 2^t < 3^p := by rw [pow_add] at hl; norm_num at hl; omega
  obtain ⟨h0,hend,hd,hbal⟩ := rises_spec ht hp
  obtain ⟨n,hn,u,he,hk,hodd⟩ := pad haH h0 hd (N+2*(t+3))
  have hlast : ∀ i, t < i → i≤t+3 → shortcutOddCount i n=p+1 := by
    intro i hi hh
    rw [last_three he i hi hh,hk t le_rfl,hend]
  have hs : ∀ i : ℕ, 0 < i → i ≤ t+3 → (2:ℕ)^i < 3^shortcutOddCount i n := by
    intro i hi hh
    by_cases hb : i≤t
    · rw [hk i hb]
      have hpow : (2^i)^t < (3^rises t p i)^t := by
        rw [←pow_mul,←pow_mul,Nat.mul_comm i,Nat.mul_comm _ t,pow_mul]
        apply lt_of_lt_of_le (Nat.pow_lt_pow_left hr hi.ne')
        rw [←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (hbal i)
      by_contra! hle
      exact (not_le_of_gt hpow) (Nat.pow_le_pow_left hle t)
    rw [hlast i (by omega) hh]
    apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) hh)
    rw [pow_succ (2:ℕ) (t+2),pow_succ (3:ℕ) p]
    omega
  have hg : 3*3^shortcutOddCount (t+3) n ≤ (4:ℕ)*2^(t+3) := by
    rw [hlast _ (by omega) le_rfl,pow_succ,pow_succ]
    omega
  obtain ⟨ha,hb,hc,hm⟩ := family_any_length (by omega) he hs hg
  refine ⟨n,by omega,?_,⟨2*u+1,H-(t+3)+1,hb,hc,⟨u,rfl⟩,by omega,by omega,?_⟩,hm⟩
  · intro i hi hh
    by_cases hh' : i≤t+3
    · exact ha i hi hh'
    have hh'' : t+3 ≤ i := by omega
    clear hi hh'
    induction i,hh'' using Nat.le_induction with
    | base => exact ha _ (by omega) le_rfl
    | succ i hi ih =>
      have hv := ih (by omega)
      rw [iterate_succ_apply',shortcutStep,ite_eq_right (hodd i hi (by omega))]
      omega
  · have he' : shortcutStep^[t+3] n=shortcutStep (2*u+1) := by
      rw [add_comm,iterate_add_apply,he,oee]
    rw [iterate_succ_apply,←he',←iterate_add_apply,Nat.sub_add_cancel haH]

theorem every_length (H : ℕ) (hH : 6≤H) (N : ℕ) : ∃ n>N, Extended H n := by
  by_cases hs : H<8
  · exact padded (t:=3) (p:=3) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) N
  obtain ⟨b,p,hb,hu,h1,h2⟩ := five (H-5)
  have hbp : 3≤b := by omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2≤b by omega)
  rw [add_comm] at ht
  subst b
  have hpow : 2^(t+2) < 3^(t+1) := by
    have ht' : 1≤t := by omega
    clear hb hu h1 h2 hbp
    induction t,ht' using Nat.le_induction with
    | base => norm_num
    | succ t _ ih =>
      rw [pow_succ (2:ℕ) (t+2),pow_succ (3:ℕ) (t+1)]
      omega
  have hp : p ≤ t := by
    by_contra! hlt
    have hle := Nat.pow_le_pow_right (by decide : 0<3) hlt
    omega
  exact padded (by omega) hp h1 h2 (by omega) (by omega) N

#print axioms pad
#print axioms padded
#print axioms every_length
end CollatzConjecture.AllLateClocks
