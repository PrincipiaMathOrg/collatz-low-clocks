import Collatz.Community.Ledger.DirectLagMerger

/- Construct long prefixes from a schedule of accumulated odd counts.
   A lift by 2^i leaves earlier letters unchanged and toggles date i. -/
namespace CollatzConjecture.LongMergerConstruction
open Function DirectLagMerger
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem extend (h i n w : ℕ) (hi : i≤h) :
    shortcutOddCount i (n+2^h*w) = shortcutOddCount i n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,mul_assoc,shortcutOddCount_add_pow]

theorem next (h n : ℕ) :
    shortcutOddCount (h+1) n = shortcutOddCount h n +
      (shortcutStep^[h] n % 2) := by
  apply Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ))
  dsimp only
  rw [←shortcutSlope_eq_three_pow,shortcutSlope_add,pow_add,←shortcutSlope_eq_three_pow]
  have he : shortcutSlope 1 (shortcutStep^[h] n) = 3^(shortcutStep^[h] n % 2) := by
    rw [shortcutSlope,shortcutSlope]
    split_ifs with hp <;> rw [Nat.even_iff] at hp
    · rw [hp]; norm_num
    rw [show shortcutStep^[h] n%2=1 by omega]; norm_num
  rw [he]

theorem realize (k : ℕ → ℕ) (h N : ℕ) (h0 : k 0=0)
    (hd : ∀ i<h, k i ≤ k (i+1) ∧ k (i+1) ≤ k i+1) :
    ∃ n>N, ∀ i≤h, shortcutOddCount i n=k i := by
  induction h with
  | zero =>
    refine ⟨N+1,by omega,?_⟩
    intro i hi
    rw [show i=0 by omega,h0,shortcutOddCount]
  | succ h ih =>
    obtain ⟨n,hn,he⟩ := ih (fun i hi => hd i (by omega))
    have ht := hd h (by omega)
    have hh := he h le_rfl
    by_cases hk : shortcutOddCount (h+1) n=k (h+1)
    · refine ⟨n,hn,?_⟩
      intro i hi
      rcases eq_or_lt_of_le hi with rfl|hi
      · exact hk
      exact he i (by omega)
    refine ⟨n+2^h*1,by omega,?_⟩
    intro i hi
    rcases eq_or_lt_of_le hi with rfl|hi
    · rw [next,extend _ _ _ _ le_rfl,shortcutIterate_add_pow,mul_one]
      have ho : shortcutSlope h n %2=1 := by
        rw [shortcutSlope_eq_three_pow]
        exact Nat.odd_iff.mp (Odd.pow (show Odd (3:ℕ) from ⟨1,rfl⟩))
      rw [next] at hk
      omega
    exact (extend _ _ _ _ (by omega)).trans (he i (by omega))

/-- Lift the realized prefix to have exactly the desired final three letters. -/
theorem ending (k : ℕ → ℕ) (t N : ℕ) (h0 : k 0=0)
    (hd : ∀ i<t, k i ≤ k (i+1) ∧ k (i+1) ≤ k i+1) :
    ∃ n>N, ∃ u : ℕ, shortcutStep^[t] n=8*u+5 ∧ ∀ i≤t, shortcutOddCount i n=k i := by
  obtain ⟨n,hn,he⟩ := realize k t N h0 hd
  let x := shortcutStep^[t] n
  let a := shortcutSlope t n
  let w := a*(7*x+5)
  have ha : a*a % 8 = 1 := by
    dsimp [a]
    rw [shortcutSlope_eq_three_pow,←mul_pow,Nat.pow_mod]
    norm_num
  have hx : (x+a*w)%8=5 := by
    dsimp [w]
    rw [←mul_assoc,Nat.add_mod,Nat.mul_mod (a*a),ha]
    omega
  refine ⟨n+2^t*w,by omega,(x+a*w)/8,?_,fun i hi => (extend _ _ _ _ hi).trans (he i hi)⟩
  rw [shortcutIterate_add_pow]
  change x+a*w=8*((x+a*w)/8)+5
  omega

def rises (t p i : ℕ) : ℕ := (p*i+(t-1))/t

theorem rises_spec {t p : ℕ} (ht : 0<t) (hp : p≤t) :
    rises t p 0=0 ∧ rises t p t=p ∧
    (∀ i<t, rises t p i ≤ rises t p (i+1) ∧ rises t p (i+1) ≤ rises t p i+1) ∧
    (∀ i, p*i ≤ t*rises t p i) := by
  have hz : (t-1)/t = 0 := Nat.div_eq_of_lt (by omega)
  unfold rises
  refine ⟨by simpa using hz,?_,?_,?_⟩
  · rw [add_comm,mul_comm p,Nat.add_mul_div_left _ _ ht,hz,zero_add]
  · intro i _
    rw [Nat.mul_add,mul_one]
    constructor
    · exact Nat.div_le_div_right (by omega)
    · rw [← Nat.add_div_right _ ht]
      exact Nat.div_le_div_right (by omega)
  · intro i
    have hr := Nat.mod_add_div (p*i+(t-1)) t
    have hm := Nat.mod_lt (p*i+(t-1)) ht
    omega

theorem last_three {n t u : ℕ} (he : shortcutStep^[t] n = 8*u+5) :
    ∀ i, t < i → i≤t+3 → shortcutOddCount i n = shortcutOddCount t n+1 := by
  have h1 : shortcutStep^[t+1] n=12*u+8 := by
    rw [iterate_succ_apply',he,shortcutStep,
      ite_eq_right (show ¬Even (8*u+5) by rw [Nat.even_iff]; omega)]
    omega
  have h2 : shortcutStep^[t+2] n=6*u+4 := by
    rw [iterate_succ_apply',h1,shortcutStep,
      ite_eq_left (show Even (12*u+8) by rw [Nat.even_iff]; omega)]
    omega
  have ha : shortcutOddCount (t+1) n = shortcutOddCount t n+1 := by rw [next,he]; omega
  have hb : shortcutOddCount (t+2) n = shortcutOddCount t n+1 := by rw [next,h1,ha]; omega
  have hc : shortcutOddCount (t+3) n = shortcutOddCount t n+1 := by rw [next,h2,hb]; omega
  intro i hi hu
  rcases (show i=t+1 ∨ i=t+2 ∨ i=t+3 by omega) with rfl|rfl|rfl
  · exact ha
  · exact hb
  exact hc

def Witness (H n : ℕ) : Prop :=
  (∀ i : ℕ, 0 < i → i ≤ H → n < shortcutStep^[i] n) ∧
    (∃ m : ℕ, 0 < m ∧ m < n ∧ shortcutStep^[H] n=shortcutStep m) ∧ MeetsSmaller n

theorem construct {t p : ℕ} (ht : 0<t) (hp : p≤t)
    (hu : 9*3^p ≤ 8*2^(t+2)) (hl : 2*2^(t+2)<3*3^p) (N : ℕ) :
    ∃ n>N, Witness (t+3) n := by
  have hr : 2^t < 3^p := by rw [pow_add] at hl; norm_num at hl; omega
  obtain ⟨h0,hend,hd,hbal⟩ := rises_spec ht hp
  obtain ⟨n,hn,u,he,hk⟩ := ending _ t (N+2*(t+3)) h0 hd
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
  refine ⟨n,by omega,ha,⟨2*u+1,hb,hc,?_⟩,hm⟩
  rw [add_comm,iterate_add_apply,he,oee]

/-- The horizon can be chosen before the lower bound on the start.
    Every one of these paths has a one-step smaller visitor at its endpoint. -/
theorem every_five (H : ℕ) (hH : 4≤H) :
    ∃ h : ℕ, H≤h ∧ h≤H+4 ∧ ∀ N : ℕ, ∃ n>N, Witness h n := by
  obtain ⟨b,p,hb,hu,h1,h2⟩ := five (H-1)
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
  exact ⟨t+3,by omega,by omega,construct (by omega) hp h1 h2⟩

#print axioms construct
#print axioms every_five
#print axioms ending
#print axioms rises_spec
end CollatzConjecture.LongMergerConstruction
