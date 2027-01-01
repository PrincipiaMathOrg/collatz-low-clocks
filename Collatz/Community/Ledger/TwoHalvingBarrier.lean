import Collatz.Community.Ledger.OneHalvingBarrier

/- The obstruction survives the second halving if the two halvings are
   separated. Adjacent halves at the first exit give a short visitor,
   as in allOddExit_shortcutMerger. -/
namespace CollatzConjecture.TwoHalvingBarrier
open Function FirstForkClock OneHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Separated (f n : ℕ) : Prop :=
  ∀ i, i+2≤f → shortcutStep^[i] n%2=0 → shortcutStep^[i+1] n%2=1

private theorem credit {k : ℕ} (hk : 3≤k) : 3*2^k < 3^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ t _ ih => rw [pow_succ,pow_succ 3]; omega

private theorem last_four {k X m j n : ℕ} (hk : 3≤k) (hm : m<n)
    (lo : 3^k*(n+1) ≤ 2^(k+2)*(X+1)) (hs : shortcutStep^[j] m=4*X) :
    k < j := by
  by_contra! h
  have ht := ceiling ((shortcutOddCount_le j m).trans h)
  rw [hs] at ht
  have h1 := ht.trans (Nat.mul_le_mul_left _ (show m+1≤n by omega))
  have h2 := credit hk
  rw [pow_add,show (2:ℕ)^2=4 by rfl,mul_add (2^k*4),mul_one,mul_add (3^k),mul_one] at lo
  rw [mul_add,mul_one,←mul_assoc] at h1
  omega

private theorem lower {k c : ℕ} (hc : c<k) : 2^(k+2-c) ≤ 3*3^(k-c) := by
  have aux (a : ℕ) (ha : 1≤a) : 2^(a+2) ≤ 3*3^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ _ (a+2),pow_succ 3]; omega
  rw [show k+2-c=k-c+2 by omega]
  exact aux _ (by omega)

private theorem mod_four {n f : ℕ} (hf : 2≤f)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) : n%4=3 := by
  have h1 := hsafe 1 (by decide) (by omega)
  have h2 := hsafe 2 (by decide) hf
  rw [iterate_one] at h1
  rw [show 2=1+1 by rfl,iterate_succ_apply',iterate_one] at h2
  by_cases hn : Even n
  · rw [shortcutStep,ite_eq_left hn] at h1; omega
  · by_cases he : Even (shortcutStep n)
    · rw [shortcutStep,ite_eq_left he,shortcutStep,ite_eq_right hn] at h2; omega
    rw [Nat.even_iff,shortcutStep,ite_eq_right hn] at he
    rw [Nat.even_iff] at hn
    omega

/-- A fresh arrival at the last odd departure with exactly two halvings. -/
theorem fresh {k n K j m X : ℕ} (hk : 3≤k) (hn : 3<n) (hn4 : n%4=3) (hn3 : 3 ∣ n)
    (hd : 3^K ∣ n-3)
    (lo : 3^k*(n+1) ≤ 2^(k+2)*(X+1)) (hi : 2^(k+2)*(X+1) ≤ 3^k*(n+4))
    (hm : m<n) (hs : shortcutStep^[j] m=4*X) :
    k+K < shortcutOddCount (j+2) m := by
  have hj := last_four hk hm lo hs
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hj.le
  let x := shortcutStep^[p] m
  have hx : shortcutStep^[k] x=4*X := by unfold x; rw [← iterate_add_apply,←hp,hs]
  let c := shortcutOddCount k x
  have hx1 : shortcutStep^[k+1] x=2*X := by
    rw [iterate_succ_apply',hx,show 4*X=2*(2*X) by omega,shortcutStep_two_mul]
  have ht : shortcutStep^[k+2] x=X := by rw [iterate_succ_apply',hx1,shortcutStep_two_mul]
  have hc' : shortcutOddCount (k+2) x=c := by
    rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last,hx,hx1]; unfold c; omega
  have lb := (shortcutIterate_add_one_bounds (k+2) x).1
  rw [shortcutSlope_eq_three_pow,hc',ht] at lb
  have hc : c<k := by
    by_contra! h
    have he : c=k := le_antisymm (shortcutOddCount_le _ _) h
    have hxm : 2^k ∣ x+1 :=
      ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right k).dvd_of_dvd_mul_left
        ⟨_,(full (show shortcutOddCount k x=k from he)).symm⟩
    have h4 := (pow_dvd_pow 2 (show 2≤k by omega)).trans hxm
    rw [he] at lb
    have hxn : x+1≤n+4 := Nat.le_of_mul_le_mul_left (lb.trans hi) (by positivity)
    have hl : n ≤ x := le_of_not_gt (fun hlt => (lt_irrefl k) (last_four hk hlt lo hx))
    have heq : x=n := by norm_num at h4; omega
    exact (not_le_of_gt hm) (triple (m:=m) (j:=p) heq hn3)
  let d := 3^(k-c)
  have hd3 : 3≤d := Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤k-c by omega)
  have hprod : 3^c*d=3^k := by unfold d; rw [←pow_add,Nat.add_sub_of_le hc.le]
  have ub := even_cap (k+2) x
  rw [hc',ht] at ub
  have hlow : d*(n+1) ≤ x+3*d := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    exact lo.trans (ub.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (lower hc) _)))
  have hu : x+1 ≤ d*(n+4) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    exact lb.trans hi
  by_contra! h
  have hct : shortcutOddCount p m+c ≤ k+K := by
    rw [hp,add_comm k p,add_assoc,shortcutOddCount_iterate_add] at h
    exact hc' ▸ h
  have hdiv : shortcutSlope p m ∣ d*(n-3) := by
    rw [shortcutSlope_eq_three_pow]
    refine (pow_dvd_pow 3 (show shortcutOddCount p m≤k-c+K by omega)).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul_left d hd
  exact forbid hd3 hn hm hdiv hlow hu

/-- For all prefixes with at most two separated halvings. No limit
    on intervening odds, the final odd run, or the visitor's length. -/
theorem all_visits {n K f m j : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hcount : f ≤ shortcutOddCount f n+2)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    shortcutOddCount f n+K < shortcutOddCount j m := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  induction f generalizing j with
  | zero => exact OneHalvingBarrier.all_visits hn hk hd (by omega) hsafe hm hlt hs
  | succ f ih =>
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+1
    · exact OneHalvingBarrier.all_visits hn hk hd hshort hsafe hm hlt hs
    have hcf := shortcutOddCount_succ_last f n
    have hi := even_cap (f+1) n
    have lo := (shortcutIterate_add_one_bounds (f+1) n).1
    rw [shortcutSlope_eq_three_pow] at lo
    let k := shortcutOddCount (f+1) n
    have hfk : f+1=k+2 := by unfold k; omega
    have hstep : f+1-k=2 := by omega
    change 2^(f+1)*(shortcutStep^[f+1] n+1) ≤ 3^k*(n+2^(f+1-k)) at hi
    rw [hstep,show (2:ℕ)^2=4 by rfl] at hi
    have hlast := hsafe _ (by omega) le_rfl
    have hk3 : 3≤k := by
      have hbd := (Nat.mul_le_mul_left (2^(f+1)) (show n+2 ≤ shortcutStep^[f+1] n+1 by omega)).trans hi
      rw [hfk] at hbd
      by_contra! hb
      interval_cases k <;> norm_num at hbd <;> omega
    obtain ⟨l,rfl,he⟩ := peel hs (hlt.trans hlast)
    have common (hc : shortcutStep^[l] m=shortcutStep^[f] n) :
        shortcutOddCount (f+1) n + K < shortcutOddCount (l+1) m := by
      have hh : Separated f n := fun i hle => hsep i (by omega)
      have := ih (by omega) hh (fun i h1 h2 => hsafe i h1 (by omega)) hc
      rw [shortcutOddCount_succ_last l,hc]
      omega
    by_cases ho : shortcutStep^[f] n%2=1
    · rcases he with he|he
      · have hx : shortcutStep^[f+1] n%3=2 := by
          rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho]; omega
        obtain ⟨i,rfl,hp⟩ := peel he (by omega)
        have hi' : 2^(k+2)*(shortcutStep^[f+1] n+1) ≤ 3^k*(n+4) := by rwa [←hfk]
        have lo' : 3^k*(n+1) ≤ 2^(k+2)*(shortcutStep^[f+1] n+1) := by rwa [←hfk]
        exact TwoHalvingBarrier.fresh (j:=i) hk3 hn (mod_four (by omega) hsafe)
          hn3 hd lo' hi' hlt (by omega)
      · apply common
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho] at he
        omega
    · have hres : shortcutStep^[f] n%3=2 := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
        have hodd : shortcutStep^[t] n%2=1 := by
          by_contra! h
          have hp := hsep t (by omega) (by omega)
          rw [show t+1=f by omega] at hp
          omega
        rw [ht,iterate_succ_apply',shortcutStep_of_mod_two_eq_one hodd]; omega
      rw [iterate_succ_apply',shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega))] at he
      exact common (by omega)

/-- Anton's first-exit switch in a form that consumes odd counts and
    two even inputs directly. Carry the half companion up the odd run. -/
private theorem companion {i n : ℕ} (hc : shortcutOddCount i n=i) (hi : 0 < i)
    (he : shortcutStep^[i] n%2=0) (he' : shortcutStep^[i+1] n%2=0) :
    shortcutStep^[i+1] (n/2)=shortcutStep^[i+2] n := by
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    rw [shortcutOddCount_succ_mod] at hc
    have := shortcutOddCount_le i (shortcutStep n)
    have hn : n%2=1 := by omega
    rw [iterate_succ_apply] at he he'
    rw [iterate_succ_apply,iterate_succ_apply shortcutStep (i+2)]
    cases i with
    | zero =>
      rw [iterate_zero_apply,shortcutStep_of_mod_two_eq_one hn] at he
      rw [iterate_one,shortcutStep_of_mod_two_eq_one hn,shortcutStep,ite_eq_left (Nat.even_iff.mpr he)] at he'
      have h1 : n/2%2=0 := by omega
      have h2 : n/2/2%2=1 := by omega
      rw [iterate_one,shortcutStep_of_mod_two_eq_zero h1,
        shortcutStep_of_mod_two_eq_one h2,show 0+2=1+1 by rfl,iterate_succ_apply',
        iterate_one,shortcutStep_of_mod_two_eq_one hn,shortcutStep_of_mod_two_eq_zero he,
        shortcutStep_of_mod_two_eq_zero he']
      omega
    | succ i =>
      have hco : shortcutOddCount (i+1) (shortcutStep n)=i+1 := by omega
      have ho : shortcutStep n%2=1 := by
        have hb := shortcutOddCount_le i (shortcutStep (shortcutStep n))
        rw [shortcutOddCount_succ_mod] at hco
        omega
      have hcomm : shortcutStep (n/2)=shortcutStep n/2 := by
        rw [shortcutStep_of_mod_two_eq_one hn] at ho
        rw [shortcutStep_of_mod_two_eq_one (by omega : n/2%2=1),shortcutStep_of_mod_two_eq_one hn]
        omega
      rw [hcomm]
      exact ih hco (by omega) he he'

/-- If the two halvings are adjacent the same explicit half companion
    reaches the last endpoint a step earlier, however long the tail. -/
theorem adjacent {f n : ℕ} (hcount : f ≤ shortcutOddCount f n+2)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) (h : ¬Separated f n) :
    shortcutStep^[f-1] (n/2)=shortcutStep^[f] n := by
  unfold Separated at h
  push Not at h
  obtain ⟨i,hi,he,he'⟩ := h
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hi
  have hp : 0 < i := by
    by_contra! hz
    rw [show i=0 by omega,iterate_zero_apply] at he
    have ht := hsafe 1 (by omega) (by omega)
    rw [iterate_one,shortcutStep,ite_eq_left (Nat.even_iff.mpr he)] at ht
    omega
  have hc : shortcutOddCount i n=i := by
    have h1 := shortcutOddCount_le i n
    have h2 := shortcutOddCount_le b (shortcutStep^[i+2] n)
    rw [hb,shortcutOddCount_iterate_add,shortcutOddCount_succ_last,shortcutOddCount_succ_last] at hcount
    omega
  rw [show f-1=b+(i+1) by omega,show f=b+(i+2) by omega,iterate_add_apply,
    iterate_add_apply shortcutStep b (i+2),companion hc hp he (by omega)]

/-- Exact agreement between cheap meetings and two adjacent halves
    in the shifted ternary class. The visitor clock itself is unrestricted. -/
theorem characterized {n K f : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hcount : f ≤ shortcutOddCount f n+2)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    (∃ m j : ℕ, 0 < m ∧ m<n ∧ shortcutStep^[j] m=shortcutStep^[f] n ∧
      shortcutOddCount j m ≤ shortcutOddCount f n+K) ↔ ¬Separated f n := by
  constructor
  · rintro ⟨m,j,hm,hlt,hs,hu⟩ sep
    exact (not_lt_of_ge hu) (TwoHalvingBarrier.all_visits hn hk hd hcount sep hsafe hm hlt hs)
  · intro h
    refine ⟨n/2,f-1,by omega,by omega,adjacent hcount hsafe h,?_⟩
    exact (shortcutOddCount_le _ _).trans (by omega)

#print axioms characterized
#print axioms adjacent

#print axioms fresh
#print axioms all_visits
end CollatzConjecture.TwoHalvingBarrier
