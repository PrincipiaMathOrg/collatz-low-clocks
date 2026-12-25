import Collatz.Community.Ledger.ShortcutBasics

/- A lower bound on any shortcut period using only its minimum height.
   Compare powers across two adjacent rational slopes. The numerical
   corollaries need a few integer inequalities, no orbit enumeration. -/
namespace CollatzConjecture.ShortcutPeriodFloor
open Function
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem upper {s x p : ℕ}
    (hf : ∀ i, i<p → s ≤ shortcutStep^[i] x) :
    2^p*s^shortcutOddCount p x*shortcutStep^[p] x ≤
      (3*s+1)^shortcutOddCount p x*x := by
  induction p with
  | zero => simp [shortcutOddCount]
  | succ p ih =>
    have ht := hf p (by omega)
    have hi := ih (fun i h => hf i (by omega))
    rw [shortcutOddCount_succ_last,iterate_succ_apply',pow_succ (2:ℕ)]
    by_cases he : shortcutStep^[p] x%2=0
    · rw [shortcutStep_of_mod_two_eq_zero he,he,add_zero]
      have h := Nat.mul_le_mul_left (2^p*s^shortcutOddCount p x)
        (show 2*(shortcutStep^[p] x/2) ≤ shortcutStep^[p] x by omega)
      linarith only [hi,h]
    · have ho : shortcutStep^[p] x%2=1 := by omega
      rw [shortcutStep_of_mod_two_eq_one ho,ho,pow_succ s,pow_succ (3*s+1)]
      have h : 2*s*((3*shortcutStep^[p] x+1)/2) ≤ (3*s+1)*shortcutStep^[p] x := by
        have he := Nat.mul_le_mul_left s (show 2*((3*shortcutStep^[p] x+1)/2) ≤
          3*shortcutStep^[p] x+1 by omega)
        linarith only [he,ht]
      linarith only [Nat.mul_le_mul_left (2^p*s^shortcutOddCount p x) h,
        Nat.mul_le_mul_left (3*s+1) hi]

theorem bernoulli (m b : ℕ) : (m-b)*(m+1)^b ≤ m*m^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hb : m≤ b
    · rw [Nat.sub_eq_zero_of_le (by omega : m≤ b+1),zero_mul];exact Nat.zero_le _
    have h : (m-(b+1))*(m+1)≤ (m-b)*m := by
      have he := congrArg (fun t => t*m) (show m-b=m-(b+1)+1 by omega)
      have hl : m-(b+1)≤ m := by omega
      linarith only [he,hl]
    rw [pow_succ,pow_succ]
    linarith only [Nat.mul_le_mul_right ((m+1)^b) h,Nat.mul_le_mul_left m ih]

theorem test {s N a b : ℕ} (hs : N≤ s) (hn : 0<N)
    (h : 3*N*3^b < (3*N-b)*2^a) :
    (3*s+1)^b < 2^a*s^b := by
  have h1 : b≤3*N := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le,zero_mul] at h
    omega
  have hb := bernoulli (3*s) b
  rw [mul_pow] at hb
  have h2 := Nat.mul_lt_mul_of_pos_right h (show 0<s by omega)
  have h3 := Nat.mul_le_mul_right (b*2^a) hs
  have h4 := congrArg (fun r => r*2^a*s) (Nat.sub_add_cancel h1)
  have h5 := congrArg (fun r => r*2^a*N) (Nat.sub_add_cancel (show b≤3*s by omega))
  have h6 : 3*s*3^b < (3*s-b)*2^a := by
    apply Nat.lt_of_mul_lt_mul_right (a:=N)
    linarith only [h2,h3,h4,h5]
  apply Nat.lt_of_mul_lt_mul_left (a:=3*s-b)
  linarith only [hb,Nat.mul_lt_mul_of_pos_right h6 (Nat.pow_pos (hn.trans_le hs) : 0<s^b)]

theorem period {s x p l d a b : ℕ} (hs : 0<s)
    (hf : ∀ i, i<p → s ≤ shortcutStep^[i] x)
    (hp : 0<p) (he : shortcutStep^[p] x=x)
    (hl : 2^l<3^d) (hu : (3*s+1)^b < 2^a*s^b)
    (hd : a*d=l*b+1) : a+l≤ p := by
  let k := shortcutOddCount p x
  have hx : 0<x := hs.trans_le (by simpa using hf 0 hp)
  have h0 := shortcutSlope_mul_le_shortcutIterate p x
  rw [he,shortcutSlope_eq_three_pow] at h0
  have hh : 3^k ≤ 2^p := Nat.le_of_mul_le_mul_right h0 hx
  have h1 : l*k < p*d := by
    by_contra! h
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) h
    rw [pow_mul,pow_mul] at h2
    have h4 := Nat.pow_le_pow_left hh d
    have hd' : 0<d := by
      by_contra! hh
      rw [show d=0 by omega,mul_zero] at hd
      omega
    have hk' : 0<k := by
      by_contra! hk
      rw [show k=0 by omega,mul_zero] at h
      exact (Nat.mul_pos hp hd').not_ge h
    have hlt := Nat.pow_lt_pow_left hl hk'.ne'
    rw [←pow_mul (3:ℕ),mul_comm d k,pow_mul] at hlt
    exact hlt.not_ge (h4.trans h2)
  have hk : 0<k := by
    by_contra! h
    have h2 := upper hf
    rw [he] at h2
    change 2^p*s^k*x ≤ (3*s+1)^k*x at h2
    rw [show k=0 by omega,pow_zero,pow_zero,mul_one,one_mul] at h2
    have := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow hp.ne') hx
    omega
  have h2 := upper hf
  rw [he] at h2
  have h3 : 2^p*s^k ≤ (3*s+1)^k := Nat.le_of_mul_le_mul_right h2 hx
  have h4 : p*b < a*k := by
    by_contra! h
    have h5 := Nat.pow_le_pow_left h3 b
    have h6 := Nat.pow_lt_pow_left hu hk.ne'
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at h5
    rw [←pow_mul,mul_comm b k,mul_pow,←pow_mul,←pow_mul,mul_comm b k] at h6
    exact (h5.trans_lt h6).not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) h))
  have h5 := Nat.mul_le_mul_left a h1
  have h6 := Nat.mul_le_mul_left l h4
  have h7 := congrArg (fun z => z*p) hd
  linarith only [h5,h6,h7]

set_option exponentiation.threshold 26000

theorem medium {s x p : ℕ} (hs : 2^17≤ s)
    (hf : ∀ i, i<p → s ≤ shortcutStep^[i] x)
    (hp : 0<p) (he : shortcutStep^[p] x=x) : 1539≤ p :=
  period (l:=1054) (d:=665) (a:=485) (b:=306) (by omega) hf hp he
    (by decide) (test hs (by decide) (by decide)) (by decide)

theorem large {s x p : ℕ} (hs : 2^36≤ s)
    (hf : ∀ i, i<p → s ≤ shortcutStep^[i] x)
    (hp : 0<p) (he : shortcutStep^[p] x=x) : 25781≤ p :=
  period (l:=1054) (d:=665) (a:=24727) (b:=15601) (by omega) hf hp he
    (by decide) (test hs (by decide) (by decide)) (by decide)

#print axioms medium
#print axioms large

end CollatzConjecture.ShortcutPeriodFloor
