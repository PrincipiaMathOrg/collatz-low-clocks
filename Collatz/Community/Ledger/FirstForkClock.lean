import Collatz.Community.Ledger.BlockPrefixTransfer

/- An exact classification at the first odd fork from a multiple of three.
   The reverse analysis uses four forced steps and a growth inequality.
   No word search is required. The sufficient progression and visitor
   appear in the project's note n-5cfb59c785. Here we recover them by
   transfer and prove necessity, uniqueness and clock optimality. -/
namespace CollatzConjecture.FirstForkClock
open Function CommonContinuation RepeatedBlockInverse
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- One reverse step at a target larger than the visitor's start. -/
theorem peel {m j x : ℕ} (h : shortcutStep^[j] m = x) (hm : m < x) :
    ∃ i, j=i+1 ∧ (shortcutStep^[i] m = 2*x ∨ 3*shortcutStep^[i] m+1 = 2*x) := by
  cases j with
  | zero => simp only [iterate_zero_apply] at h; omega
  | succ i =>
    refine ⟨i,rfl,?_⟩
    rw [iterate_succ_apply',shortcutStep] at h
    split_ifs at h with he <;> rw [Nat.even_iff] at he <;> omega

/-- An inbound path to a multiple of three can only halve. -/
theorem triple {m j x : ℕ} (h : shortcutStep^[j] m = x) (hx : 3 ∣ x) : x ≤ m := by
  induction j generalizing x with
  | zero => exact le_of_eq h.symm
  | succ j ih =>
    by_contra! hm
    obtain ⟨i,hi,hp⟩ := peel h hm
    have e : i=j := by omega
    subst i
    have h2 := ih (x:=2*x) (by omega) (by omega)
    omega

/-- Growth depends only on the odd departures. A halving never increases
    the shifted value. -/
theorem growth (j m : ℕ) :
    2^shortcutOddCount j m * (shortcutStep^[j] m + 1) ≤
      3^shortcutOddCount j m * (m+1) := by
  induction j generalizing m with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    have h := ih (shortcutStep m)
    rw [iterate_succ_apply,shortcutOddCount]
    split_ifs with he
    · rw [add_zero]
      exact h.trans (Nat.mul_le_mul_left _ (by rw [shortcutStep,ite_eq_left he]; omega))
    · have heq : 2*(shortcutStep m + 1)=3*(m+1) := by
        rw [shortcutStep,ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      rw [pow_succ,pow_succ,mul_right_comm,mul_assoc _ 3,←heq]
      nlinarith only [h]

theorem ceiling {j m u : ℕ} (hu : shortcutOddCount j m ≤ u) :
    2^u * (shortcutStep^[j] m + 1) ≤ 3^u * (m+1) := by
  induction u,hu using Nat.le_induction with
  | base => exact growth j m
  | succ u _ ih =>
    rw [pow_succ,pow_succ,mul_right_comm,mul_right_comm _ 3]
    omega

theorem full {m j : ℕ} (h : shortcutOddCount j m = j) :
    2^j * (shortcutStep^[j] m + 1) = 3^j * (m+1) := by
  have hb := (shortcutIterate_add_one_bounds j m).1
  rw [shortcutSlope_eq_three_pow,h] at hb
  exact le_antisymm (ceiling h.le) hb

/-- Four steps before the first visit the candidate must be at one of
    two high values, regardless of its earlier history. -/
theorem fork {n x m j : ℕ} (hn : 3 ∣ n) (hx : 2*x=3*n+1)
    (hm : m < n) (h : shortcutStep^[j] m=x) :
    ∃ i, j=i+4 ∧ (shortcutStep^[i] m=8*n+2 ∨ shortcutStep^[i] m=16*x) := by
  obtain ⟨a,ha,ea⟩ := peel h (by omega)
  have e1 : shortcutStep^[a] m=2*x := by
    rcases ea with hh|hh
    · exact hh
    · have := triple (m:=m) (j:=a) (by omega) hn
      omega
  obtain ⟨b,hb,eb⟩ := peel e1 (by omega)
  have e2 : shortcutStep^[b] m=4*x := by omega
  obtain ⟨c,hc,ec⟩ := peel e2 (by omega)
  have e3 : shortcutStep^[c] m=4*n+1 ∨ shortcutStep^[c] m=8*x := by omega
  obtain ⟨d,hd,ed⟩ := peel (m:=m) (j:=c) rfl (by omega)
  exact ⟨d,by omega,by omega⟩

theorem necessary {n x m j : ℕ} (hn : 3 ∣ n) (hx : 2*x=3*n+1)
    (hm : m < n) (h : shortcutStep^[j] m=x) (hj : j ≤ 10) :
    j=10 ∧ ∃ t : ℕ, n=273+1458*t ∧ m=191+1024*t := by
  obtain ⟨i,hi,hf⟩ := fork hn hx hm h
  have hi6 : shortcutOddCount i m = 6 := by
    have := shortcutOddCount_le i m
    by_contra hne
    have h5 := ceiling (j:=i) (m:=m) (u:=5) (by omega)
    norm_num at h5
    omega
  have hi' : i=6 := by have := shortcutOddCount_le i m; omega
  subst i
  have h6 := full hi6
  change 64*(shortcutStep^[6] m+1)=729*(m+1) at h6
  have hsmall : shortcutStep^[6] m=8*n+2 := by omega
  rw [hsmall,show 8*n+2+1=8*n+3 by omega] at h6
  have hd : 729 ∣ 8*n+3 :=
    (show Nat.Coprime 729 64 by decide).dvd_of_dvd_mul_left ⟨m+1,h6⟩
  have he : 8*n+3 ≡ 8*273+3 [MOD 729] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (by decide)
  have er := Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 729 8 by decide)
    ((Nat.ModEq.refl 3).add_right_cancel he)
  have en : n%729=273 := er
  have em := Nat.mod_add_div n 729
  rw [en] at em
  refine ⟨by omega,n/729/2,?_⟩
  omega

/-- Five odd departures, a half, another odd departure, two halves. -/
def pattern : Block :=
  ⟨9,287,by norm_num,by change 512 < 729; decide⟩

theorem family (t : ℕ) :
    shortcutStep^[10] (191+1024*t) = shortcutStep (273+1458*t) ∧
    MeetsSmaller (273+1458*t) := by
  let p := 273+1458*t
  have ho : ¬ Even p := by rw [Nat.even_iff]; unfold p; omega
  have ex : shortcutStep^[1] p=410+2187*t := by
    rw [iterate_one,shortcutStep,ite_eq_right ho]; unfold p; omega
  have es : shortcutSlope 1 p=3 := by simp [shortcutSlope,ho]
  have ep : pattern.a=729 := rfl
  have ef (x : ℕ) : pattern.F x = 217*x+697 := rfl
  have e : pattern.F (shortcutStep^[1] p) = pattern.a * shortcutSlope 1 p * (41+217*t) := by
    rw [ex,es,ep,ef]; ring
  obtain ⟨_,m,hm,hp,he,_⟩ := pattern.transfer (p:=p) (l:=1) (q:=41+217*t) (by unfold p; omega) e
  have em : m=191+1024*t := by unfold p at hp; norm_num at hp; omega
  rw [em] at he
  exact ⟨he,pattern.smaller_prefix (l:=1) (n:=p) (by unfold p; omega) ⟨_,e⟩⟩

#print axioms family
#print axioms necessary
end CollatzConjecture.FirstForkClock
