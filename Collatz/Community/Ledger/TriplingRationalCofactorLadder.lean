import Collatz.Ledger.MixedResiduesMore

/-! # A variable-length ordinary return for the coupled minus-five comparisons

The basic five-step clock and the fourteen-step return on L extend to every
repetition count because K and tau commute. A separate fifteen-step clock
at a positive odd preimage transports the lower endpoint and its K endpoint.
The strict decrease in the second theorem is measured from K^[7] c.

313 found the rational cycles and original four-edge relation. The paired-rank
calculation gave the unbounded and odd-input transports. The coordinating root
gave the integer induction, and the constructive audit verified the input domains.
-/

namespace CollatzConjecture.TriplingRationalCofactorLadder

private def kMap (c : ℕ) := 12*c-5
private def lMap (c : ℕ) := 18*c-5
private def tauMap (c : ℕ) := 243*c-110

private theorem k_succ (t : ℕ) : kMap (t+1)=(12*t+6)+1 := by unfold kMap; omega
private theorem l_succ (t : ℕ) : lMap (t+1)=18*t+13 := by unfold lMap; omega
private theorem tau_succ (t : ℕ) : tauMap (t+1)=(243*t+132)+1 := by unfold tauMap; omega

private theorem k_pos (c : ℕ) (hc : 0<c) : 0<kMap c := by unfold kMap; omega
private theorem tau_pos (c : ℕ) (hc : 0<c) : 0<tauMap c := by unfold tauMap; omega

private theorem iter_pos (f : ℕ → ℕ) (pos : ∀ c, 0<c → 0<f c) (m c : ℕ) (hc : 0<c) :
    0<f^[m] c := by
  induction m generalizing c with
  | zero => exact hc
  | succ m ih => exact ih (f c) (pos c hc)

private theorem commute : Function.Commute tauMap kMap := by
  intro c
  cases c with
  | zero => rfl
  | succ t => simp only [k_succ,tau_succ]; ring

private theorem k_shift (x t : ℕ) (hx : 0<x) : kMap (x+t)=kMap x+12*t := by
  unfold kMap
  omega

private theorem tau_shift (x t : ℕ) (hx : 0<x) : tauMap (x+t)=tauMap x+243*t := by
  unfold tauMap
  omega

/-- On positive inputs, iterating an affine map multiplies its translation slope. -/
private theorem iter_form (f : ℕ → ℕ) (a : ℕ) (pos : ∀ x, 0<x → 0<f x)
    (shift : ∀ x t, 0<x → f (x+t)=f x+a*t) (m t : ℕ) :
    f^[m] (t+1)=f^[m] 1+a^m*t := by
  induction m with
  | zero => simp [Nat.add_comm]
  | succ m ih =>
    rw [Function.iterate_succ_apply' f m (t+1),Function.iterate_succ_apply' f m 1,ih,
        shift _ _ (iter_pos f pos m 1 (by decide)),pow_succ]
    ring

private theorem k3_form (t : ℕ) : kMap^[3] (t+1)=943+1728*t := by
  rw [iter_form kMap 12 k_pos k_shift 3 t,show kMap^[3] 1=943 by decide +kernel,
      show (12:ℕ)^3=1728 by decide]

private theorem k7_form (t : ℕ) : kMap^[7] (t+1)=19544623+35831808*t := by
  rw [iter_form kMap 12 k_pos k_shift 7 t,show kMap^[7] 1=19544623 by decide +kernel,
      show (12:ℕ)^7=35831808 by decide]

private theorem tau3_form (t : ℕ) : tauMap^[3] (t+1)=7826677+14348907*t := by
  rw [iter_form tauMap 243 tau_pos tau_shift 3 t,show tauMap^[3] 1=7826677 by decide +kernel,
      show (243:ℕ)^3=14348907 by decide]

/-- The finite intercept and its exact slope determine the whole positive progression. -/
private theorem affine_run (m a u b v t : ℕ)
    (clock : 2^m ∣ u ∧ shortcutStep^[m] a=b ∧ shortcutSlope m a*(u/2^m)=v) :
    shortcutStep^[m] (a+u*t)=b+v*t := by
  have shape : a+u*t=a+2^m*((u/2^m)*t) := by
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' clock.1]
  rw [shape,shortcutIterate_add_pow,clock.2.1,← Nat.mul_assoc,clock.2.2]

/-- OOOOH on K³(c), for every positive c. -/
private theorem base_clock (c : ℕ) (hc : 0<c) :
    shortcutStep^[5] (kMap^[3] c)=lMap (tauMap c) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  rw [k3_form,tau_succ,l_succ,show 18*(243*t+132)+13=2389+4374*t by ring]
  exact affine_run 5 943 1728 2389 4374 t (by decide +kernel)

/-- OHOOOHHOHHOOOH on L(K⁷(c)), for every positive c. -/
private theorem l_clock (c : ℕ) (hc : 0<c) :
    shortcutStep^[14] (lMap (kMap^[7] c))=lMap (tauMap^[3] c) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  rw [k7_form,tau3_form]
  have lo : lMap (19544623+35831808*t)=351803209+644972544*t := by unfold lMap; omega
  have hi : lMap (7826677+14348907*t)=140880181+258280326*t := by unfold lMap; omega
  rw [lo,hi]
  exact affine_run 14 351803209 644972544 140880181 258280326 t (by decide +kernel)

/-- OOOOHOHOOOHHOHH starts on the odd-preimage progression and meets one ordinary step. -/
private theorem odd_clock (c : ℕ) (ho : Odd c) :
    shortcutStep^[15] (kMap^[7] c)=shortcutStep (tauMap^[3] c) := by
  obtain ⟨t,rfl⟩ := ho
  rw [k7_form,tau3_form,show 19544623+35831808*(2*t)=19544623+71663616*t by ring]
  have turn : shortcutStep (7826677+14348907*(2*t))=11740016+43046721*t := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  rw [turn]
  exact affine_run 15 19544623 71663616 11740016 43046721 t (by decide +kernel)

/-- The five-step return followed by one fourteen-step return per repetition. -/
theorem rational_ladder (c ell : ℕ) (hc : 0 < c) :
    let K : ℕ → ℕ := fun x => 12*x - 5
    let L : ℕ → ℕ := fun x => 18*x - 5
    let tau : ℕ → ℕ := fun x => 243*x - 110
    shortcutStep^[5 + 14*ell] (K^[3 + 7*ell] c) =
      L (tau^[1 + 3*ell] c) := by
  change shortcutStep^[5+14*ell] (kMap^[3+7*ell] c) = lMap (tauMap^[1+3*ell] c)
  induction ell generalizing c with
  | zero => exact base_clock c hc
  | succ ell ih =>
    have hk := iter_pos kMap k_pos 7 c hc
    have ht := iter_pos tauMap tau_pos (1+3*ell) c hc
    calc
      shortcutStep^[5+14*(ell+1)] (kMap^[3+7*(ell+1)] c) =
          shortcutStep^[14] (shortcutStep^[5+14*ell] (kMap^[3+7*ell] (kMap^[7] c))) := by
        rw [show 5+14*(ell+1)=14+(5+14*ell) by omega,
            show 3+7*(ell+1)=(3+7*ell)+7 by omega,
            Function.iterate_add_apply shortcutStep 14,Function.iterate_add_apply kMap (3+7*ell)]
      _ = shortcutStep^[14] (lMap (tauMap^[1+3*ell] (kMap^[7] c))) := by rw [ih _ hk]
      _ = lMap (tauMap^[3] (tauMap^[1+3*ell] c)) := by
        rw [commute.iterate_iterate (1+3*ell) 7 c]
        exact l_clock _ ht
      _ = lMap (tauMap^[1+3*(ell+1)] c) := by
        rw [show 1+3*(ell+1)=3+(1+3*ell) by omega,
            Function.iterate_add_apply tauMap 3 (1+3*ell) c]

/-- On the positive odd preimage the argument decreases and all three endpoint pairs meet. -/
theorem odd_pair_transport (c : ℕ) (hc : 0 < c) (ho : Odd c) :
    let K : ℕ → ℕ := fun x => 12*x - 5
    let L : ℕ → ℕ := fun x => 18*x - 5
    let tau : ℕ → ℕ := fun x => 243*x - 110
    let a := K^[7] c
    let b := tau^[3] c
    b < a ∧
      shortcutStep^[15] a = shortcutStep b ∧
      shortcutStep^[15] (K a) = shortcutStep (K b) ∧
      shortcutStep^[14] (L a) = L b := by
  change tauMap^[3] c < kMap^[7] c ∧
    shortcutStep^[15] (kMap^[7] c)=shortcutStep (tauMap^[3] c) ∧
    shortcutStep^[15] (kMap (kMap^[7] c))=shortcutStep (kMap (tauMap^[3] c)) ∧
    shortcutStep^[14] (lMap (kMap^[7] c))=lMap (tauMap^[3] c)
  have strict : tauMap^[3] c < kMap^[7] c := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
    rw [tau3_form,k7_form]
    omega
  have odd_k : Odd (kMap c) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
    exact ⟨6*t+3,by rw [k_succ]; ring⟩
  refine ⟨strict,odd_clock c ho,?_,l_clock c hc⟩
  have at_k := odd_clock (kMap c) odd_k
  have self : Function.Commute kMap kMap := fun _ => rfl
  rw [self.iterate_left 7 c,commute.iterate_left 3 c] at at_k
  exact at_k

#print axioms rational_ladder
#print axioms odd_pair_transport

end CollatzConjecture.TriplingRationalCofactorLadder
