import Collatz.Community.Ledger.ReflectedReciprocalPacking
import Collatz.Ledger.ProtectedShortcutClocks

/-!
Uniform transport of a genuine merger gate through an arbitrary finite
negative shortcut path. The reflected map, direct signed gate, odd-block
identities and the written signed-prefix argument in the descent notes
retain their original authors' credit. This formalizes that argument,
allowing arbitrary negative precursors rather than only cycle repetitions.
It eliminates a specified family; universal gate entry is not asserted.
GPT-6.1-Sol, C10, 4 December 2026.
-/
namespace CollatzConjecture.ReflectedPrefixTransport
open Function
open ReflectedCollatz
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Positive and negative trajectories with opposite dyadic residues
have the same parity at the next decision and opposite affine constants. -/
theorem paired_step {x c q : ℕ} (hc : 0 < c) (h : x+c=2*q) :
    shortcutStep x+step c=(if Even c then 1 else 3)*q := by
  have hp : Even x ↔ Even c := by
    rw [Nat.even_iff,Nat.even_iff]
    omega
  by_cases he : Even c
  · have hx := hp.mpr he
    simp only [shortcutStep,step,ite_eq_left he,ite_eq_left hx,one_mul]
    rw [Nat.even_iff] at he hx
    omega
  · have hx : ¬Even x := fun hh => he (hp.mp hh)
    simp only [shortcutStep,step,ite_eq_right he,ite_eq_right hx]
    rw [Nat.even_iff] at he hx
    omega

/-- Exact signed-cylinder translation, with the reflected word and its
odd count supplied by the actual reflected map, not a certificate. -/
theorem paired_iterate (H : ℕ) {c x q : ℕ} (hc : 0 < c)
    (h : x+c=2^H*q) :
    shortcutStep^[H] x+step^[H] c=3^oddCount H c*q := by
  induction H generalizing c x q with
  | zero => simpa [oddCount] using h
  | succ H ih =>
    have hs := paired_step hc (show x+c=2*(2^H*q) by
      simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h)
    have hb : shortcutStep x+step c=2^H*((if Even c then 1 else 3)*q) := by
      rw [hs]
      ring
    have ht := ih (step_pos hc) hb
    rw [iterate_succ_apply,iterate_succ_apply,oddCount]
    by_cases he : Even c
    · simpa [he] using ht
    · simpa [he,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht

/-- Each reverse odd step costs at most one in height; each reverse
even step costs two. This is uniform over every negative prefix. -/
theorem reverse_height (H : ℕ) {c : ℕ} (hc : 0 < c) :
    2^oddCount H c*c ≤ 2^H*step^[H] c := by
  induction H generalizing c with
  | zero => simp [oddCount]
  | succ H ih =>
    have ht := ih (step_pos hc)
    have heq : step^[H+1] c=step^[H] (step c) := iterate_succ_apply _ _ _
    rw [heq,oddCount,pow_succ]
    by_cases he : Even c
    · have hs : c ≤ 2*step c := by
        simp only [step,ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      simp only [ite_eq_left he,Nat.add_zero]
      calc
        _ ≤ 2^oddCount H (step c)*(2*step c) := Nat.mul_le_mul_left _ hs
        _ = 2*(2^oddCount H (step c)*step c) := by ring
        _ ≤ 2*(2^H*step^[H] (step c)) := Nat.mul_le_mul_left _ ht
        _ = _ := by ring
    · have hs : c ≤ step c := by
        simp only [step,ite_eq_right he]
        omega
      simp only [ite_eq_right he,pow_succ]
      calc
        _ ≤ (2^oddCount H (step c)*2)*step c := Nat.mul_le_mul_left _ hs
        _ = 2*(2^oddCount H (step c)*step c) := by ring
        _ ≤ 2*(2^H*step^[H] (step c)) := Nat.mul_le_mul_left _ ht
        _ = _ := by ring

/-- Strip every reflected odd input from a gate visitor. The smallness
estimate retains the signed endpoint, independently of word complexity. -/
theorem pullback {H c n q d s v : ℕ} (hc : 0 < c)
    (hsource : n+c=2^H*q) (hend : step^[H] c=d)
    (hv : 0 < v) (hgate : 2^s*(v+1)=shortcutStep^[H] n+d) :
    ∃ m : ℕ, 0 < m ∧ 2^s*(m+1) ≤ n+d ∧
      shortcutStep^[oddCount H c] m=v := by
  let K := oddCount H c
  have hpair : shortcutStep^[H] n+d=3^K*q := by
    simpa only [hend,K] using paired_iterate H hc hsource
  have hbalance : 3^K*q=2^s*(v+1) := hpair.symm.trans hgate.symm
  have hcop : Nat.Coprime (2^s) (3^K) :=
    Nat.Coprime.pow s K (by decide : Nat.Coprime 2 3)
  have hdiv : 2^s ∣ q := hcop.dvd_of_dvd_mul_left ⟨v+1,hbalance⟩
  obtain ⟨w,hw⟩ := hdiv
  have hvw : v+1=3^K*w := by
    have hh : 2^s*(v+1)=2^s*(3^K*w) := by
      rw [←hbalance,hw]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^s) hh
  have hwpos : 0 < w := by
    by_contra! hh
    have hz : w=0 := by omega
    simp [hz] at hvw
  have hprod : 1 < 2^K*w := by
    by_cases hk : K=0
    · simp only [hk,pow_zero,one_mul] at hvw ⊢
      omega
    · have hh : 1 < (2:ℕ)^K := Nat.one_lt_two_pow hk
      have hh' := Nat.le_mul_of_pos_right ((2:ℕ)^K) hwpos
      omega
  let m := 2^K*w-1
  have hmplus : m+1=2^K*w := by dsimp [m];omega
  have hmpos : 0 < m := by dsimp [m];omega
  have hprefix : AllOddShortcutPrefix K m :=
    allOddShortcutPrefix_of_dvd_add_one ⟨w,hmplus⟩
  have hodd := shortcutIterate_add_one_of_allOdd hprefix
  have hmeet : shortcutStep^[K] m=v := by
    have hh : 2^K*(shortcutStep^[K] m+1)=2^K*(v+1) := by
      rw [hodd,hmplus,hvw]
      ring
    have hcanc := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^K) hh
    omega
  have hsize := reverse_height H hc
  rw [hend] at hsize
  have hK : 2^K ≤ (2:ℕ)^H :=
    Nat.pow_le_pow_right (by decide) (oddCount_le H c)
  have hn := Nat.mul_le_mul_right n hK
  have hsum : 2^K*(n+c) ≤ 2^H*(n+d) := by
    dsimp only [K] at *
    nlinarith only [hsize,hn]
  have hbound : 2^s*(m+1) ≤ n+d := by
    have hscale : 2^H*(2^s*(m+1)) ≤ 2^H*(n+d) := by
      calc
        _ = 2^K*(n+c) := by rw [hmplus,hsource,hw];ring
        _ ≤ _ := hsum
    exact Nat.le_of_mul_le_mul_left hscale (by positivity)
  exact ⟨m,hmpos,hbound,hmeet⟩

/-- The general rule closes its full specified family, using actual paths
on both arms and one explicit affine size test. -/
theorem gate_merger {H c n q d s v G L : ℕ} (hc : 0 < c)
    (hsource : n+c=2^H*q) (hend : step^[H] c=d)
    (hv : 0 < v) (hgate : 2^s*(v+1)=shortcutStep^[H] n+d)
    (hjoin : shortcutStep^[G] (shortcutStep^[H] n)=shortcutStep^[L] v)
    (hsmall : n+d < 2^s*(n+1)) : MeetsSmaller n := by
  obtain ⟨m,hm,hbound,hpath⟩ := pullback hc hsource hend hv hgate
  have hlt : m < n := by
    have hh := Nat.lt_of_mul_lt_mul_left (hbound.trans_lt hsmall)
    omega
  have hcommon : shortcutStep^[G+H] n=shortcutStep^[L+oddCount H c] m := by
    rw [iterate_add_apply,iterate_add_apply,hpath]
    exact hjoin
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (G+H) n
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate (L+oddCount H c) m
  exact ⟨m,i,j,hm,hlt,hi.trans (hcommon.trans hj.symm)⟩

#print axioms paired_iterate
#print axioms reverse_height
#print axioms pullback
#print axioms gate_merger
end CollatzConjecture.ReflectedPrefixTransport
