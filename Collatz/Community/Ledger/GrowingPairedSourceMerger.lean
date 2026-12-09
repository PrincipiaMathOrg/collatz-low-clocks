import Collatz.Ledger.MixedResiduesMore

/-! Actual shared-origin identities for the ORIGINAL growing-depth paired
landing scheme. Adjacent endpoint identity: Lab Paper227/kolpakovalexander.
All-depth385-mod1024 extension and formalization: GPT-6.1-Sol. The first-
landing embedding and residual graph cover are separate mathematical links. -/
namespace CollatzConjecture.GrowingPairedSourceMerger
open Function
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem two_cycle (e : Fin 2) (z : ℕ) :
    shortcutStep^[2] (e.val+1+4*z)=e.val+1+3*z := by
  have hb : ∀ e : Fin 2, shortcutStep^[2] (e.val+1)=e.val+1 ∧
      shortcutSlope 2 (e.val+1)=3 := by decide +kernel
  simpa only [show (2:ℕ)^2=4 by decide,(hb e).1,(hb e).2] using
    shortcutIterate_add_pow 2 (e.val+1) z

theorem two_cycle_long (e : Fin 2) (t z : ℕ) :
    shortcutStep^[2*t] (e.val+1+4^t*z)=e.val+1+3^t*z := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
      rw [show 2*(t+1)=2*t+2 by omega,iterate_add_apply]
      rw [show e.val+1+4^(t+1)*z=e.val+1+4*(4^t*z) by rw [pow_succ];ring,two_cycle]
      rw [show e.val+1+3*(4^t*z)=e.val+1+4^t*(3*z) by ring,ih]
      rw [pow_succ]
      ring

private theorem endpoint_power (t : ℕ) : 3^t*(81*3^t)=(3:ℕ)^(4+2*t) := by
  rw [show 4+2*t=4+t+t by omega,pow_add,pow_add]
  norm_num
  ring

/-- The actual two arms are adjacent after the forced growing prefix. -/
theorem adjacent_endpoints (t u : ℕ) :
    shortcutStep^[7+2*t] (1+128*12^t*u)=2+3^(4+2*t)*u ∧
    shortcutStep^[7+2*t] (3*(1+128*12^t*u))=1+3^(4+2*t)*u := by
  have hb : shortcutStep^[7] 1=2 ∧ shortcutSlope 7 1=81 ∧
      shortcutStep^[7] 3=1 ∧ shortcutSlope 7 3=27 := by decide +kernel
  have hq : shortcutStep^[7] (1+128*12^t*u)=2+81*12^t*u := by
    simpa only [show (2:ℕ)^7=128 by decide,hb.1,hb.2.1,mul_assoc] using
      shortcutIterate_add_pow 7 1 (12^t*u)
  have h3q : shortcutStep^[7] (3*(1+128*12^t*u))=1+81*12^t*u := by
    rw [show 3*(1+128*12^t*u)=3+128*(3*12^t*u) by ring]
    have hh := shortcutIterate_add_pow 7 3 (3*12^t*u)
    rw [show (2:ℕ)^7=128 by decide,hb.2.2.1,hb.2.2.2] at hh
    calc
      shortcutStep^[7] (3+128*(3*12^t*u))=1+27*(3*12^t*u) := hh
      _=1+81*12^t*u := by ring
  have hp : (12:ℕ)^t=4^t*3^t := by
    simpa only [show (4:ℕ)*3=12 by decide] using mul_pow (4:ℕ) 3 t
  have heq : 81*12^t*u=4^t*(81*3^t*u) := by rw [hp];ring
  rw [show 7+2*t=2*t+7 by omega,iterate_add_apply,iterate_add_apply,hq,h3q,heq]
  have h1 := two_cycle_long (0:Fin 2) t (81*3^t*u)
  have h2 := two_cycle_long (1:Fin 2) t (81*3^t*u)
  have hr : 3^t*(81*3^t*u)=(3:ℕ)^(4+2*t)*u := by
    calc
      3^t*(81*3^t*u)=(3^t*(81*3^t))*u := by ring
      _=3^(4+2*t)*u := by rw [endpoint_power]
  constructor
  · simpa only [show (1:Fin 2).val+1=2 by rfl,hr] using h2
  · simpa only [show (0:Fin 2).val+1=1 by rfl,hr] using h1

theorem even_power_mod_eight (t : ℕ) : (3:ℕ)^(4+2*t)%8=1 := by
  rw [show 4+2*t=2*(t+2) by omega,pow_mul,Nat.pow_mod]
  norm_num

private theorem three_suffix (A u : ℕ) (hA : A%8=1) :
    shortcutStep^[3] (A*(3+8*u)+1)=(9*A+7)/8+3*A*u ∧
    shortcutStep^[3] (A*(3+8*u)+2)=(9*A+7)/8+3*A*u := by
  let z := A/8
  have hz : A=8*z+1 := by dsimp [z];omega
  have hb : shortcutStep^[3] 4=2 ∧ shortcutSlope 3 4=3 ∧
      shortcutStep^[3] 5=2 ∧ shortcutSlope 3 5=3 := by decide +kernel
  have hfour := shortcutIterate_add_pow 3 4 (3*z+A*u)
  have hfive := shortcutIterate_add_pow 3 5 (3*z+A*u)
  rw [show (2:ℕ)^3=8 by decide,hb.1,hb.2.1] at hfour
  rw [show (2:ℕ)^3=8 by decide,hb.2.2.1,hb.2.2.2] at hfive
  have hbase : (9*A+7)/8=9*z+2 := by rw [hz];omega
  have h1 : A*(3+8*u)+1=4+8*(3*z+A*u) := by rw [hz];ring
  have h2 : A*(3+8*u)+2=5+8*(3*z+A*u) := by rw [hz];ring
  rw [h1,h2,hfour,hfive,hbase]
  constructor <;> ring

/-- A genuine coalescing subprogression inside EVERY allowed depth t.
For t=0 this is exactly q=385+1024u, common endpoint92+243u. -/
theorem shared_endpoint (t u : ℕ) :
    let q := 1+128*12^t*(3+8*u)
    let y := (9*3^(4+2*t)+7)/8+3^(5+2*t)*u
    shortcutStep^[10+2*t] q=y ∧ shortcutStep^[10+2*t] (3*q)=y := by
  dsimp only
  have hp := adjacent_endpoints t (3+8*u)
  have hs := three_suffix (3^(4+2*t)) u (even_power_mod_eight t)
  have hpow : (3:ℕ)^(5+2*t)=3*3^(4+2*t) := by
    rw [show 5+2*t=(4+2*t)+1 by omega,pow_succ];ring
  simp only [show 10+2*t=3+(7+2*t) by omega,
    iterate_add_apply (f:=shortcutStep) 3 (7+2*t),hp.1,hp.2]
  rw [hpow]
  simpa only [add_comm] using And.intro hs.2 hs.1

#print axioms adjacent_endpoints
#print axioms shared_endpoint
end CollatzConjecture.GrowingPairedSourceMerger
