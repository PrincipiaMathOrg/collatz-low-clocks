import Collatz.Community.Ledger.PreparedExactWalletNow
import Collatz.Community.Ledger.EvenCoverActualParent

namespace CollatzConjecture.PureHybridInheritedWalletNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open PreparedExactWalletNow (kappa exact_shrink)
open EvenCoverActualParent (W cost small_label)
open private small_form large_form pow_floor from Collatz.Community.Ledger.PreparedExactWalletNow
set_option maxHeartbeats 7000000

/-- Exact lower key: every positive paid prepared even helper lies
strictly between 3071/4096 and one in its normalized dyadic band. -/
theorem key_price (t e k : ℕ) (he : 64≤e) (ev : e%2=0) (hk : 2≤k)
    (hkey : e+kappa e+k=a t) :
    3071*B t<4096*(2^k*C e) ∧ 2^k*C e<B t := by
  have hfloor := pow_floor he
  have hscale : 3071*(2:ℕ)^(e+kappa e)≤4096*C e := by
    by_cases hs : e%6=0
    · have hf := small_form e he hs
      rw [kappa,if_pos hs,pow_add]
      norm_num
      omega
    · have hf := large_form e he ev hs
      rw [kappa,if_neg hs,pow_add]
      norm_num
      omega
  have ha : (2:ℕ)^a t=2^k*2^(e+kappa e) := by
    rw [←pow_add,show k+(e+kappa e)=a t by omega]
  have hb : B t<(2:ℕ)^a t := by
    unfold B
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  refine ⟨?_,(exact_shrink t e k he ev hk).mpr (by omega)⟩
  calc
    3071*B t < 3071*(2:ℕ)^a t := Nat.mul_lt_mul_of_pos_left hb (by decide)
    _ = 2^k*(3071*2^(e+kappa e)) := by rw [ha];ring
    _ ≤ 2^k*(4096*C e) := Nat.mul_le_mul_left _ hscale
    _ = 4096*(2^k*C e) := by ring

/-- Entire dyadic bands one hundred and one bits below the exact
lower key always fit the smaller donor's inherited full wallet. -/
theorem pay_whole_band (t e k D U : ℕ)
    (he : 64≤e) (ev : e%2=0) (hk : 2≤k)
    (hkey : e+kappa e+k=a t) (hD : k+101≤D)
    (hu : 2^D*U<B t) : cost*U<81000*C e := by
  have hp := (key_price t e k he ev hk hkey).1
  have hu' : (2:ℕ)^(k+101)*U<B t :=
    (Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hD)).trans_lt hu
  have htar : 4096*cost≤3071*(81000*(2:ℕ)^101) := by decide +kernel
  have hcmp : (4096*2^k)*(cost*U)<(4096*2^k)*(81000*C e) := by
    calc
      (4096*2^k)*(cost*U)= (4096*cost)*(2^k*U) := by ring
      _ ≤ (3071*(81000*2^101))*(2^k*U) := Nat.mul_le_mul_right _ htar
      _ = 3071*81000*(2^(k+101)*U) := by rw [pow_add];ring
      _ < 3071*81000*B t := Nat.mul_lt_mul_of_pos_left hu' (by decide)
      _ = 81000*(3071*B t) := by ring
      _ < 81000*(4096*(2^k*C e)) := Nat.mul_lt_mul_of_pos_left hp (by decide)
      _ = (4096*2^k)*(81000*C e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hcmp

/-- Even the non-strict full tariff fails on an entire nearer
adjacent dyadic band. This is only the inherited lower wallet,
not a necessary condition on arbitrary upper helper routes. -/
theorem no_nearer_band (t e k D U : ℕ)
    (he : 64≤e) (ev : e%2=0) (hk : 2≤k)
    (hkey : e+kappa e+k=a t) (hD : D≤k+99)
    (hu : B t<2^(D+1)*U) : 81000*C e<cost*U := by
  have hl := (key_price t e k he ev hk hkey).2
  have hpow : (2:ℕ)^(D+1)≤2^(k+100) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hU : 2^k*C e<2^k*(2^100*U) := by
    calc
      _ < B t := hl
      _ < 2^(D+1)*U := hu
      _ ≤ 2^(k+100)*U := Nat.mul_le_mul_right U hpow
      _ = _ := by rw [pow_add];ring
  have h := Nat.lt_of_mul_lt_mul_left hU
  have hc : 81000*(2:ℕ)^100≤cost := by decide +kernel
  calc
    81000*C e < 81000*(2^100*U) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = (81000*2^100)*U := by ring
    _ ≤ cost*U := Nat.mul_le_mul_right _ hc

/-- The sharp boundary band can pay with a fixed narrow rational
price. No grade or cofactor census is used for this arithmetic. -/
theorem pay_boundary_band (t e k U : ℕ)
    (he : 64≤e) (ev : e%2=0) (hk : 2≤k)
    (hkey : e+kappa e+k=a t) (hu : 32*(2^(k+100)*U)<17*B t) :
    cost*U<81000*C e := by
  have hp := (key_price t e k he ev hk hkey).1
  have htar : 17*4096*cost≤3071*32*81000*(2:ℕ)^100 := by decide +kernel
  have hcmp : (17*4096*2^k)*(cost*U)<(17*4096*2^k)*(81000*C e) := by
    calc
      (17*4096*2^k)*(cost*U)=(17*4096*cost)*(2^k*U) := by ring
      _ ≤ (3071*32*81000*2^100)*(2^k*U) := Nat.mul_le_mul_right _ htar
      _ = (3071*81000)*(32*(2^(k+100)*U)) := by rw [pow_add];ring
      _ < (3071*81000)*(17*B t) := Nat.mul_lt_mul_of_pos_left hu (by decide)
      _ = (17*81000)*(3071*B t) := by ring
      _ < (17*81000)*(4096*(2^k*C e)) := Nat.mul_lt_mul_of_pos_left hp (by decide)
      _ = (17*4096*2^k)*(81000*C e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hcmp

/-- The upper portion of the boundary price band cannot pay. -/
theorem no_expensive_boundary (t e k U : ℕ)
    (he : 64≤e) (ev : e%2=0) (hk : 2≤k)
    (hkey : e+kappa e+k=a t) (hu : 3*B t<4*(2^(k+100)*U)) :
    81000*C e<cost*U := by
  have hl := (key_price t e k he ev hk hkey).2
  have h : 2^k*(3*C e)<2^k*(4*(2^100*U)) := by
    calc
      _ = 3*(2^k*C e) := by ring
      _ < 3*B t := Nat.mul_lt_mul_of_pos_left hl (by decide)
      _ < 4*(2^(k+100)*U) := hu
      _ = _ := by rw [pow_add];ring
  have h' := Nat.lt_of_mul_lt_mul_left h
  have hc : 4*81000*(2:ℕ)^100≤3*cost := by decide +kernel
  have hcmp : 3*(81000*C e)<3*(cost*U) := by
    calc
      3*(81000*C e)=81000*(3*C e) := by ring
      _ < 81000*(4*(2^100*U)) := Nat.mul_lt_mul_of_pos_left h' (by decide)
      _ = (4*81000*2^100)*U := by ring
      _ ≤ (3*cost)*U := Nat.mul_le_mul_right _ hc
      _ = 3*(cost*U) := by ring
  exact Nat.lt_of_mul_lt_mul_left hcmp

/-- Pay the upper label inside the strictly smaller lower donor's own
inherited wallet, assuming its actual direct contact and lower label.
This uses the full certified tariff, not only the physical 196609. -/
theorem inherited_upper_label (t e k U I : ℕ)
    (he : 64≤e) (ev : e%2=0) (hk : 2≤k)
    (hkey : e+kappa e+k=a t) (hu : 0<U)
    (hfee : W U=81000*U)
    (hcontact : shortcutStep^[I] U=9*B t-1)
    (hpay : cost*U≤81000*C e) :
    W U<W (C e) ∧ W (C e)<W (B t) ∧
      ∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
        TriplingAgreementBelowWith W P (B t) →
        (P (B t)↔P 1) → (P (B t)↔P (9*B t-1)) := by
  obtain ⟨_,_,hCfee⟩ := PureMersenneUpperDonor.even_fee e he ev
  have hBfee := PureIntegerRelayTail.parent_fee t
  have hl := (key_price t e k he ev hk hkey).2
  have hpow : 1≤(2:ℕ)^k := by have := Nat.two_pow_pos k;omega
  have hsmall : C e<B t := by
    have hm := Nat.mul_le_mul_right (C e) hpow
    simp only [one_mul] at hm
    exact hm.trans_lt hl
  have hwallet : W (C e)<W (B t) := by rw [hCfee,hBfee];omega
  have hc : 81000<cost := by decide +kernel
  have hcU := Nat.mul_lt_mul_of_pos_right hc hu
  have horder : W U<W (C e) := by rw [hfee,hCfee];exact hcU.trans_le hpay
  refine ⟨horder,hwallet,?_⟩
  intro P inv below hL
  have belowL : TriplingAgreementBelowWith W P (C e) := by
    intro x hx hu' hw
    exact below x hx hu' (hw.trans hwallet)
  have hp : cost*U≤W (C e) := by rwa [hCfee]
  have hUL := small_label inv belowL hu hp
  have hit (j x : ℕ) : P x↔P (shortcutStep^[j] x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have hU := hit I U
  rw [hcontact] at hU
  exact hL.trans (hUL.symm.trans hU)

#print axioms key_price
#print axioms pay_whole_band
#print axioms no_nearer_band
#print axioms pay_boundary_band
#print axioms no_expensive_boundary
#print axioms inherited_upper_label
end CollatzConjecture.PureHybridInheritedWalletNow
