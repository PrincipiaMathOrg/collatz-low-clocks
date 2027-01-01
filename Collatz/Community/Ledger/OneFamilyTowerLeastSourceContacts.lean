import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneFamilyTowerLeastSourceContacts
open Function
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

private theorem run (i a s b d k : ℕ) (div : 2^i ∣ s)
    (base : shortcutStep^[i] a=b) (slope : shortcutSlope i a*(s/2^i)=d) :
    shortcutStep^[i] (a+s*k)=b+d*k := by
  obtain ⟨u,hu⟩ := div
  have quotient : s/2^i=u := by rw [hu,Nat.mul_comm,Nat.mul_div_cancel];exact Nat.two_pow_pos i
  rw [quotient] at slope
  rw [show a+s*k=a+2^i*(u*k) by rw [hu];ring,shortcutIterate_add_pow,base,← Nat.mul_assoc,slope]

theorem contacts_below_least (j : ℕ) (phase : j%3≠2) :
    let k:=311525164053+352638738432*j
    let B:=10+144*k
    let n:=(17+243*k)/4-1
    ∃ u w : ℕ, 0<u ∧ u<n ∧ u%3≠0 ∧ 0<w ∧ w<n ∧ w%3≠0 ∧
      shortcutStep^[4] B=u ∧ shortcutStep^[29] w=shortcutStep^[2] (9*B-1) := by
  let k:=311525164053+352638738432*j
  let B:=10+144*k
  let n:=(17+243*k)/4-1
  change ∃ u w : ℕ, 0<u ∧ u<n ∧ u%3≠0 ∧ 0<w ∧ w<n ∧ w%3≠0 ∧
      shortcutStep^[4] B=u ∧ shortcutStep^[29] w=shortcutStep^[2] (9*B-1)
  have buyer : B=44859623623642+50779978334208*j := by dsimp [B,k]; ring
  have upper : 9*B-1=403736612612777+457019805007872*j := by rw [buyer]; omega
  have least : n=18925153716223+21422803359744*j := by dsimp [n,k]; omega
  rw [least]
  refine ⟨8411179429433+9521245937664*j,15541141815295+17592186044416*j,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod]
    change (1+(1*(j%3))%3)%3≠0
    have hcases : j%3=0 ∨ j%3=1 := by omega
    rcases hcases with c|c <;> rw [c] <;> decide
  · rw [buyer]
    exact run 4 44859623623642 50779978334208 8411179429433 9521245937664 j
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [upper]
    exact (run 29 15541141815295 17592186044416 302802459459583 342764853755904 j
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (run 2 403736612612777 457019805007872 302802459459583 342764853755904 j
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm

#print axioms contacts_below_least
end CollatzConjecture.OneFamilyTowerLeastSourceContacts
