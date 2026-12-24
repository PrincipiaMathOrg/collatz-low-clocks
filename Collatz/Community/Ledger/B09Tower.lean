import Collatz.Community.Ledger.AdjacentSmoothTransport

/-! A direct power-pair merger and its lift through every initial run.
No earlier comparison or change of price is used. -/
namespace CollatzConjecture.B09Tower
open Function AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option Elab.async false
set_option maxRecDepth 5000

private theorem lift {k b c s w l : ℕ} (u : ℕ)
    (hb : b = 2^k*l) (hw : shortcutStep^[k] s=w) (hc : shortcutSlope k s*l=c) :
    shortcutStep^[k] (s+b*u)=w+c*u := by
  rw [shortcutIterate_add_mul_of_eq hb,hw,hc]

theorem v (m : ℕ) :
    let t := 2239+4096*m
    shortcutStep^[12] t = 1196+2187*m ∧
    shortcutStep^[12] (81*t+2) = 1196+2187*m := by
  dsimp only
  rw [show 81*(2239+4096*m)+2=181361+331776*m by omega]
  constructor
  · exact lift (l:=1) m (by decide) (by decide +kernel) (by decide +kernel)
  · exact lift (l:=81) m (by decide) (by decide +kernel) (by decide +kernel)

#print axioms v
theorem enter (t : ℕ) :
    shortcutStep^[6] (64*t)=t ∧ shortcutStep^[6] (192*t+2)=81*t+2 := by
  refine ⟨shortcutIterate_two_pow_mul 6 t,?_⟩
  rw [show 192*t+2=2+192*t by omega,show 81*t+2=2+81*t by omega]
  exact lift (l:=3) t (by decide) (by decide +kernel) (by decide +kernel)

#print axioms enter
theorem run (x r q : ℕ) (e : x+2=2^(r+1)*q) :
    shortcutStep^[r+1] x=3^r*q-1 ∧
    shortcutStep^[r+1] (x+1)=3*(3^r*q)-1 := by
  rw [pow_succ',Nat.mul_assoc] at e
  have hx : x=2*(2^r*q-1) := by omega
  have hy : x+1=2^(r+1)*q-1 := by rw [pow_succ',Nat.mul_assoc]; omega
  constructor
  · rw [iterate_succ_apply,hx,shortcutStep_two_mul,shortcutIterate_two_pow_mul_sub_one]
  · rw [hy,shortcutIterate_two_pow_mul_sub_one,pow_succ',Nat.mul_assoc]

#print axioms run
theorem merger {x r q m : ℕ} (e : x+2=2^(r+1)*q)
    (a : 3^r*q=1+64*(2239+4096*m)) :
    shortcutStep^[r+19] x = shortcutStep^[r+19] (x+1) := by
  let t := 2239+4096*m
  obtain ⟨l,h⟩ := run x r q e
  rw [a,show 1+64*(2239+4096*m)-1=64*t by unfold t;omega] at l
  rw [a,show 3*(1+64*(2239+4096*m))-1=192*t+2 by unfold t;omega] at h
  have comp (u : ℕ) : shortcutStep^[r+19] u =
      shortcutStep^[12] (shortcutStep^[6] (shortcutStep^[r+1] u)) := by
    have f := iterate_add_apply shortcutStep 12 (6+(r+1)) u
    rw [show 12+(6+(r+1))=r+19 by omega] at f
    exact f.trans (congrArg (shortcutStep^[12]) (iterate_add_apply shortcutStep 6 (r+1) u))
  have e2 : shortcutStep^[6] (shortcutStep^[r+1] x) = t :=
    (congrArg (shortcutStep^[6]) l).trans (enter t).1
  have e3 : shortcutStep^[6] (shortcutStep^[r+1] (x+1)) = 81*t+2 :=
    (congrArg (shortcutStep^[6]) h).trans (enter t).2
  have f : shortcutStep^[12] t = shortcutStep^[12] (81*t+2) :=
    (v m).1.trans (v m).2.symm
  exact (comp x).trans ((congrArg (shortcutStep^[12]) e2).trans
    (f.trans ((congrArg (shortcutStep^[12]) e3.symm).trans (comp (x+1)).symm)))

theorem all_runs {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j r q m : ℕ) (e : 48340+59049*j+2=2^(r+1)*q)
    (a : 3^r*q=1+64*(2239+4096*m)) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [← Nat.add_assoc,← Nat.add_assoc 2]
  rw [show 2+48339+59049*j=48340+59049*j+1 by omega]
  exact invariantLabel_of_meet inv (merger e a)

#print axioms v
#print axioms merger
#print axioms all_runs
end CollatzConjecture.B09Tower
