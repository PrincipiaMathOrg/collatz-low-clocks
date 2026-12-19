import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneFamilySharedTerminalReturn
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

private theorem affine_run (k r s t : ℕ) (precise : 2^k∣s) :
    shortcutStep^[k] (r+s*t)=shortcutStep^[k] r+shortcutSlope k r*(s/2^k)*t := by
  obtain ⟨q,hq⟩ := precise
  have div : s/2^k=q := by
    rw [hq,Nat.mul_comm,Nat.mul_div_cancel]
    exact Nat.two_pow_pos k
  rw [div,show r+s*t=r+2^k*(q*t) by rw [hq];ring,
    shortcutIterate_add_pow]
  ring

theorem shared_terminal_return (t : ℕ) :
    let z := 291360545503889819293+295147905179352825856*t
    let v := 16615+2239488*z
    let n := 765510016645126310171295+775460786620486819774464*t
    let w := 517302714991127740737589+524027068967664255762432*t
    shortcutStep^[42] v=w ∧
      shortcutStep^[47] (9*(2188+294912*z)-1)=w ∧
      0<w ∧ w<n ∧ w%3≠0 := by
  dsimp only
  have v_eq : 16615+2239488*(291360545503889819293+295147905179352825856*t)=
      652498445329415203628858599+660980191874298501270601728*t := by ring
  have upper_eq : 9*(2188+294912*(291360545503889819293+295147905179352825856*t))-1=
      773331490760788389486054635+783383931110279705209602048*t := by omega
  have v_clock : shortcutStep^[42] 652498445329415203628858599=517302714991127740737589 := by decide +kernel
  have v_slope : shortcutSlope 42 652498445329415203628858599*
      (660980191874298501270601728/2^42)=524027068967664255762432 := by decide +kernel
  have upper_clock : shortcutStep^[47] 773331490760788389486054635=517302714991127740737589 := by decide +kernel
  have upper_slope : shortcutSlope 47 773331490760788389486054635*
      (783383931110279705209602048/2^47)=524027068967664255762432 := by decide +kernel
  refine ⟨?_,?_,by omega,by omega,by omega⟩
  · rw [v_eq,affine_run 42 _ _ t (by decide +kernel),v_clock,v_slope]
  · rw [upper_eq,affine_run 47 _ _ t (by decide +kernel),upper_clock,upper_slope]

#print axioms shared_terminal_return
end CollatzConjecture.OneFamilySharedTerminalReturn
