import Collatz.Community.Ledger.ThreeHalvingBarrier
import Collatz.Community.Ledger.MixedVisitRefinement

/-! A competing path carries y=3x+2 through arbitrarily many odd
steps. After E,O the paths coalesce on the other incoming edge.
The delay is 36 throughout the indicated ternary progression. -/
namespace CollatzConjecture.SeparatedDelayBridge
open Function OddForkConstruction
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem carry {x t : ℕ} (ho : ∀ i<t, shortcutStep^[i] x%2=1) :
    shortcutStep^[t] (3*x+2)=3*shortcutStep^[t] x+2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht := ho t (by omega)
    rw [iterate_succ_apply',iterate_succ_apply',ih (fun i h => ho i (by omega)),
        shortcutStep_of_mod_two_eq_one (by omega : (3*shortcutStep^[t] x+2)%2=1),
        shortcutStep_of_mod_two_eq_one ht]
    omega

theorem catch_up {x t : ℕ} (ho : ∀ i<t, shortcutStep^[i] x%2=1)
    (he : shortcutStep^[t] x%2=0) (hn : shortcutStep^[t+1] x%2=1) :
    shortcutStep^[t+1] (3*x+2)=2*shortcutStep^[t+2] x ∧
    shortcutStep^[t+2] (3*x+2)=shortcutStep^[t+2] x := by
  have ha : shortcutStep^[t+1] (3*x+2)=2*shortcutStep^[t+2] x := by
    rw [iterate_succ_apply',carry ho,
        shortcutStep_of_mod_two_eq_zero (by omega : (3*shortcutStep^[t] x+2)%2=0),
        iterate_succ_apply',shortcutStep_of_mod_two_eq_one hn]
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero he] at hn ⊢
    omega
  refine ⟨ha,?_⟩
  rw [iterate_succ_apply',ha,shortcutStep_of_mod_two_eq_zero (by omega)]
  omega

theorem base (q : ℕ) :
    shortcutStep^[43] (3686922297343+2^43*q) =
       3*shortcutStep^[7] (5050949187135+2^7*(94143178827*q))+2 := by
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[43] 3686922297343=86300202127082 by decide,
      show shortcutStep^[7] 5050949187135=28766734042360 by decide,
      show shortcutSlope 43 3686922297343=205891132094649 by decide,
      show shortcutSlope 7 5050949187135=729 by decide]
  omega

theorem thirty_six {n t : ℕ} (ha : n%128=63) (hr : n%94143178827=61360709304)
    (ho : ∀ i<t, shortcutStep^[i] (shortcutStep^[7] n)%2=1)
    (he : shortcutStep^[t] (shortcutStep^[7] n)%2=0)
    (hn : shortcutStep^[t+1] (shortcutStep^[7] n)%2=1) :
    Contact n (7+(t+2)) (43+(t+2)) := by
  let q := n/12050326889856
  have hb : n=5050949187135+2^7*(94143178827*q) := by
    have hx : n%12050326889856=5050949187135 := by
      have h1 : n ≡ 5050949187135 [MOD 128] := ha
      have h2 : n ≡ 5050949187135 [MOD 94143178827] := hr
      have h3 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 128 94143178827)).mp ⟨h1,h2⟩
      exact h3
    unfold q
    omega
  let m := 3686922297343+2^43*q
  have hc : shortcutStep^[43] m=3*shortcutStep^[7] n+2 := by
    rw [hb]
    exact base q
  obtain ⟨h1,h2⟩ := catch_up ho he hn
  refine ⟨m,by unfold m;omega,by unfold m;omega,?_,?_⟩
  · rw [show 43+(t+2)-1=(t+1)+43 by omega,show 7+(t+2)=(t+2)+7 by omega,
      iterate_add_apply,iterate_add_apply,hc]
    exact h1
  · rw [add_comm 43,add_comm 7,iterate_add_apply,iterate_add_apply,hc]
    exact h2

#print axioms carry
#print axioms thirty_six
end CollatzConjecture.SeparatedDelayBridge
