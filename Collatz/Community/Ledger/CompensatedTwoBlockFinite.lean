import Collatz.Community.Ledger.CompensatedTwoBlockMerger

/-!
Turn the unbounded compensated family into a complete finite decision rule
below 2^71. This supplies an executable gate for overlap-aware remainder
counting; it proves no numerical coverage or convergence claim.
The imported all-height merger construction and its original authors retain
credit. GPT-6.1-Sol / C8, user-requested finite-remainder work.
-/
namespace CollatzConjecture.CompensatedTwoBlockFinite
open Function CompensatedTwoBlockMerger
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem fork_upper (k n : ℕ) :
    fork k n+1 ≤ 2^(2*k+1)*(n+1) := by
  induction k with
  | zero => simp [fork]; omega
  | succ k ih =>
    have hf : fork (k+1) n=4*fork k n+1 := by
      simp only [fork,iterate_succ_apply']
    have hp : (2:ℕ)^(2*(k+1)+1)=4*2^(2*k+1) := by
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
      norm_num
      ring
    rw [hf,hp]
    nlinarith only [ih]

theorem divisor_forces_height {k p n : ℕ} (hp : 2≤p)
    (hd : 3^(2*p) ∣ denominator p*fork k n+offset p) :
    3^p < fork k n+1 := by
  have hD := denominator_balance hp
  have hsum : 3^p*(fork k n+1)=
      (denominator p*fork k n+offset p)+2^p*(2*fork k n+1) := by
    rw [←hD,offset]
    ring
  have hpos : 0<denominator p*fork k n+offset p := by
    unfold offset
    have : 0<(2:ℕ)^p := by positivity
    omega
  have hle := Nat.le_of_dvd hpos hd
  rw [show 2*p=p+p by omega,pow_add] at hle
  have hextra : 0<2^p*(2*fork k n+1) := by positivity
  have hstrict : 3^p*3^p < 3^p*(fork k n+1) := by omega
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- This is a completeness bound, derived from the positive divisor;
it is not an arbitrary search cutoff. -/
theorem parameters_below71 {k p n : ℕ} (hn : n<2^71)
    (hk : 2≤k) (hp : 2*k+2≤p)
    (hd : 3^(2*p) ∣ denominator p*fork k n+offset p) : p<120 ∧ k<59 := by
  have hp2 : 2≤p := by omega
  have hf := divisor_forces_height hp2 hd
  have hn1 : n+1≤2^71 := by omega
  have hu : fork k n+1 ≤ 2^(p+70) := by
    calc
      _ ≤ 2^(2*k+1)*(n+1) := fork_upper k n
      _ ≤ 2^(2*k+1)*2^71 := Nat.mul_le_mul_left _ hn1
      _ = 2^(2*k+72) := by rw [←pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hg : 3^p < 2^(p+70) := hf.trans_le hu
  have hp120 : p<120 := by
    by_contra hh
    have hp120 : 120≤p := by omega
    let j := p-120
    have he : p=120+j := by dsimp [j]; omega
    have hbase : (2:ℕ)^190 ≤ 3^120 := by decide
    have hj : (2:ℕ)^j ≤ 3^j := Nat.pow_le_pow_left (by decide) j
    have hrev : 2^(p+70) ≤ 3^p := by
      calc
        _ = 2^190*2^j := by rw [←pow_add]; congr 1; omega
        _ ≤ 3^120*3^j := Nat.mul_le_mul hbase hj
        _ = _ := by rw [←pow_add,←he]
    exact (Nat.not_lt_of_ge hrev) hg
  exact ⟨hp120,by omega⟩

def Covered (n : ℕ) : Prop :=
  ∃ k p : ℕ,2≤k ∧ 2*k+2≤p ∧
    3^(2*p) ∣ denominator p*fork k n+offset p

def Finite (n : ℕ) : Prop :=
  ∃ k : Fin 59, ∃ p : Fin 120,2≤k.val ∧ 2*k.val+2≤p.val ∧
    3^(2*p.val) ∣ denominator p.val*fork k.val n+offset p.val
instance (n : ℕ) : Decidable (Finite n) := by unfold Finite; infer_instance

theorem finite_iff_covered {n : ℕ} (hn : n<2^71) : Finite n ↔ Covered n := by
  constructor
  · rintro ⟨k,p,hk,hp,hd⟩
    exact ⟨k.val,p.val,hk,hp,hd⟩
  · rintro ⟨k,p,hk,hp,hd⟩
    obtain ⟨hpB,hkB⟩ := parameters_below71 hn hk hp hd
    exact ⟨⟨k,hkB⟩,⟨p,hpB⟩,hk,hp,hd⟩

theorem finite_smaller {n : ℕ} (h : Finite n) : MeetsSmaller n := by
  obtain ⟨k,p,hk,hp,hd⟩ := h
  exact CompensatedTwoBlockMerger.family hk hp hd

#print axioms parameters_below71
#print axioms finite_iff_covered
#print axioms finite_smaller
end CollatzConjecture.CompensatedTwoBlockFinite
