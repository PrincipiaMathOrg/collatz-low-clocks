import Collatz.Community.Ledger.DoubleExitClock
import Collatz.Community.Ledger.DoubleExitBarrier

/- A threshold at twice the starting value for an odd run followed
   by two halvings. No condition on the number of earlier steps. -/
namespace CollatzConjecture.ExitThreshold
open Function FirstForkClock OneHalvingBarrier DoubleExitBarrier
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- From U take b+1 odd steps and two even steps to X. The odd
    alternative parent of X is z. The residue condition holds just
    after a halving preceded by an odd step. -/
structure Exit (U b v z X : ℕ) : Prop where
  start : U+1=2^(b+1)*v
  parent : 2*z+1=3^b*v
  target : 3*z+1=2*X
  residue : U%3=1

variable {U b v z X n p m j : ℕ}

theorem original (w : Exit U b v z X) :
    shortcutStep^[b+2] U=2*X ∧ shortcutStep^[b+3] U=X ∧
    shortcutOddCount (b+2) U=b+1 ∧ shortcutOddCount (b+3) U=b+1 := by
  have hv : 0<v := Nat.pos_of_ne_zero (by
    intro h; have := w.parent;rw [h,mul_zero] at this;omega)
  have ho := shortcutOddCount_two_pow_mul_sub_one (b+1) hv
  have he := shortcutIterate_two_pow_mul_sub_one_add_one (b+1) hv
  rw [←w.start,Nat.add_sub_cancel] at ho he
  rw [pow_succ',mul_assoc,←w.parent] at he
  have ht := w.target
  have hx : shortcutStep^[b+1] U=2*(2*X) := by omega
  have hx' : shortcutStep^[b+2] U=2*X := by rw [iterate_succ_apply',hx,shortcutStep_two_mul]
  have hc : shortcutOddCount (b+2) U=b+1 := by rw [shortcutOddCount_succ_last,ho,hx];omega
  exact ⟨hx',by rw [iterate_succ_apply',hx',shortcutStep_two_mul],hc,
    by rw [shortcutOddCount_succ_last,hc,hx'];omega⟩

theorem unit (w : Exit U b v z X) : (2^(b+1)*v)%3=2 ∧ z%3≠2 ∧ ¬ 3 ∣ v := by
  have h : (2^(b+1)*v)%3=2 := by rw [←w.start];have := w.residue;omega
  refine ⟨h,?_,?_⟩
  · have hy := w.parent
    cases b with
    | zero => norm_num at h hy;omega
    | succ b => rw [pow_succ',mul_assoc] at hy;omega
  · intro hd
    have := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd (2^(b+1)))
    omega

/-- An explicit smaller start, using only the height at the start
    of the run or the other parent of its endpoint. -/
theorem visitor (w : Exit U b v z X) (h : z<n ∨ U<2*n) :
    ∃ m j : ℕ, 0 < m ∧ m<n ∧ shortcutStep^[j] m=X ∧ j≤b+2 ∧ shortcutOddCount j m≤b+1 := by
  have hx := w.target
  have he : shortcutStep z=X := by rw [shortcutStep_of_mod_two_eq_one (by omega : z%2=1),hx];omega
  rcases h with hz|hu
  · exact ⟨z,1,by omega,hz,by rwa [iterate_one],by omega,(shortcutOddCount_le 1 z).trans (by omega)⟩
  by_cases hz : z<n
  · exact ⟨z,1,by omega,hz,by rwa [iterate_one],by omega,(shortcutOddCount_le 1 z).trans (by omega)⟩
  have hy := w.parent
  have hv : 0<v := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hy;omega)
  have hu' : U+1=2*(2^b*v) := by rw [w.start,pow_succ',mul_assoc]
  have hp : 1<2^b*v := by
    cases b with
    | zero => norm_num at hy ⊢;omega
    | succ t => rw [pow_succ',mul_assoc];have := Nat.mul_pos (by positivity : 0<2^t) hv;omega
  have ht : shortcutStep^[b] (2^b*v-1)=2*z := by
    rw [shortcutIterate_two_pow_mul_sub_one,←hy,Nat.add_sub_cancel]
  refine ⟨2^b*v-1,b+2,by omega,by omega,?_,le_rfl,?_⟩
  · rw [iterate_succ_apply',iterate_succ_apply',ht,shortcutStep_two_mul,he]
  · rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last,ht,shortcutOddCount_two_pow_mul_sub_one b hv]
    omega

theorem discounted {e u : ℕ} (he : shortcutOddCount j m+e≤j) (hu : shortcutOddCount j m≤u) :
    2^u*2^e*(shortcutStep^[j] m+1) ≤ 3^u*(m+2^e) := by
  induction u,hu using Nat.le_induction with
  | base =>
    let q := shortcutOddCount j m
    have h := even_cap j m
    rw [←pow_add]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^(j-(q+e)))
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel he]
    apply h.trans
    rw [mul_left_comm (2^(j-(q+e)))]
    apply Nat.mul_le_mul_left
    rw [mul_add,←pow_add,show j-(q+e)+e=j-q by unfold q;omega]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
  | succ u _ ih =>
    rw [pow_succ,pow_succ 3]
    linarith only [ih,Nat.zero_le (2^u*2^e*(shortcutStep^[j] m+1))]

/-- For a run beginning at or above 2n the first possible time jumps
    by at least five steps above the general growth bound p+2. -/
theorem gap (w : Exit U b v z X) (hn : 17≤n) (hz : n≤z) (hu : 2*n≤U)
    (lo : 2*(3^p*n) < 3*(2^p*(2*z+1)))
    (hm : m<n) (hs : shortcutStep^[j] m=X) : p+7≤j ∧ p+4 ≤ shortcutOddCount j m := by
  obtain ⟨hres,hz3,hv⟩ := unit w
  have hx := w.target
  have hy := w.parent
  have hU : U+1=2*(2^b*v) := by rw [w.start,pow_succ',mul_assoc]
  obtain ⟨i,rfl,he⟩ := peel hs (by omega)
  rcases he with he|he
  · obtain ⟨l,rfl,hl⟩ := peel he (by omega)
    have hh : shortcutStep^[l] m=4*X := by omega
    have h4 : 4*X+1=3^(b+1)*v := by rw [pow_succ',mul_assoc,←hy];omega
    have hc : b+1<shortcutOddCount l m := by
      by_contra! h
      have := ceiling h
      rw [hh,h4,mul_left_comm,←w.start] at this
      have := Nat.le_of_mul_le_mul_left this (by positivity : 0<3^(b+1))
      omega
    have hodd : shortcutOddCount l m+1≤l := by
      by_contra! h
      have hf := full (show shortcutOddCount l m=l by have := shortcutOddCount_le l m;omega)
      rw [hh,h4,mul_left_comm] at hf
      have hle := shortcutOddCount_le l m
      have hd : 3^(b+1+1) ∣ 3^(b+1)*(2^l*v) :=
        hf.symm ▸ (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : b+1+1≤l)) (m+1))
      rw [pow_succ (3:ℕ) (b+1)] at hd
      have h3 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^(b+1)) hd
      exact hv (((show Nat.Coprime 3 2 by decide).pow_right l).dvd_of_dvd_mul_left h3)
    have hq : p+4 ≤ shortcutOddCount l m := by
      by_contra! h
      have hf := discounted (u:=p+3) hodd (by omega)
      rw [hh,pow_add _ p,pow_add (3:ℕ) p,show 4*X+1=3*(2*z+1) by omega] at hf
      have hmul := Nat.mul_le_mul_left (3^p) (show 27*(m+2)≤32*n by omega)
      linarith only [hf,hmul,lo]
    rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last];omega
  · have hi : shortcutStep^[i] m=z := by omega
    obtain ⟨l,rfl,hl⟩ := peel hi (by omega)
    have hh : shortcutStep^[l] m=2*z := by omega
    have hc : b<shortcutOddCount l m := by
      by_contra! h
      have := ceiling h
      rw [hh,hy,mul_left_comm] at this
      have := Nat.le_of_mul_le_mul_left this (by positivity : 0<3^b)
      omega
    have hodd := need_two hy hres hh hc
    have hq : p+3 ≤ shortcutOddCount l m := by
      by_contra! h
      have hf := discounted (u:=p+2) hodd (by omega)
      rw [hh,pow_add _ p,pow_add (3:ℕ) p] at hf
      have hmul := Nat.mul_le_mul_left (3^p) (show 27*(m+4)≤32*n by omega)
      linarith only [hf,hmul,lo]
    rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last,hi]
    omega

/-- Existence of the least expansion exponent, in integer arithmetic. -/
theorem price {z n : ℕ} (hn : 0<n) (hz : n≤z) :
    ∃ p : ℕ, 2*(3^p*n)<3*(2^p*(2*z+1)) ∧ 2^p*(2*z+1)≤3^p*n := by
  have cost (x : ℕ) (h : 1≤x) : 2^(2*x)*x ≤ 3^(2*x) := by
    induction x,h using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      rw [show 2*(x+1)=2*x+2 by omega,pow_add,pow_add (3:ℕ)]
      have := Nat.mul_le_mul_left (2^(2*x)) (show 4*(x+1)≤9*x by omega)
      linarith only [this,ih]
  have hex : ∃ i : ℕ, 2^i*(2*z+1) ≤ 3^i*n :=
    ⟨2*(2*z+1),(cost _ (by omega)).trans (Nat.le_mul_of_pos_right _ hn)⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  have hp : 0<Nat.find hex := by
    have hh := Nat.find_spec hex
    by_contra! h
    rw [show Nat.find hex=0 by omega,pow_zero,pow_zero,one_mul,one_mul] at hh;omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hm := Nat.find_min hex (show i<Nat.find hex by omega)
  rw [hi,pow_succ,pow_succ]
  push Not at hm
  linarith only [hm]

/-- For z at least n either the lower bound p+2 is attained by
    a unique smaller visitor, or every visitor takes at least p+7. -/
theorem threshold (w : Exit U b v z X) (hn : 17≤n) (hz : n≤z)
    (lo : 2*(3^p*n) < 3*(2^p*(2*z+1))) (hi : 2^p*(2*z+1) ≤ 3^p*n) :
    (∀ m j : ℕ, m<n → shortcutStep^[j] m=X → p+2≤j) ∧
    (U<2*n → ∃! m, 0 < m ∧ m<n ∧ shortcutStep^[p+2] m=X) ∧
    (2*n≤U → ∀ m j : ℕ, m<n → shortcutStep^[j] m=X →
      p+7≤j ∧ p+4 ≤ shortcutOddCount j m) := by
  obtain ⟨hmin,hiff,heq⟩ := DoubleExitClock.sharp (by omega : 0<n) hz
    (unit w).2.1 w.target lo hi
  refine ⟨hmin,?_,fun h _ _ hm hs => gap w hn hz h lo hm hs⟩
  intro h
  obtain ⟨m,j,_,hm,hs,hj,_⟩ : ∃ m j : ℕ, 0 < m ∧ m<n ∧ shortcutStep^[j] m=X ∧ j≤b+2 ∧
      shortcutOddCount j m≤b+1 := visitor w (Or.inr h)
  have hp := hmin m j hm hs
  have hd : 3^p ∣ 2*z+1 := (pow_dvd_pow 3 (by omega : p≤b)).trans ⟨v,w.parent⟩
  obtain ⟨r,hr,hrn,he⟩ := hiff.mpr hd
  refine ⟨r,⟨hr,hrn,he⟩,?_⟩
  rintro s ⟨_,hsn,hs'⟩
  have : s+1=r+1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^p)
    ((heq s hsn hs').trans (heq r hrn he).symm)
  omega

#print axioms threshold
#print axioms price
#print axioms original
#print axioms visitor
#print axioms gap
end CollatzConjecture.ExitThreshold
