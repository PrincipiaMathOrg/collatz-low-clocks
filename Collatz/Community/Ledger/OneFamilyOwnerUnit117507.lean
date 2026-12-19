import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneFamilyOwnerUnit117507
open Function
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private abbrev owner (j : ℕ) := 76211539649138025927327+86162309624498535530496*(58458+59049*j)
private abbrev donor (j : ℕ) := 4902273961526428518119892991+4951760157141521099596496896*j

private theorem run (i a s b d k : ℕ) (div : 2^i ∣ s)
    (base : shortcutStep^[i] a=b) (slope : shortcutSlope i a*(s/2^i)=d) :
    shortcutStep^[i] (a+s*k)=b+d*k := by
  obtain ⟨u,hu⟩ := div
  have quotient : s/2^i=u := by rw [hu,Nat.mul_comm,Nat.mul_div_cancel];exact Nat.two_pow_pos i
  rw [quotient] at slope
  rw [show a+s*k=a+2^i*(u*k) by rw [hu];ring,shortcutIterate_add_pow,base,← Nat.mul_assoc,slope]

theorem ordinary_meeting (j : ℕ) :
    shortcutStep^[39] (4902273961526428518119892991+4951760157141521099596496896*j) =
      shortcutStep (76211539649138025927327+86162309624498535530496*(58458+59049*j)) := by
  change shortcutStep^[39] (donor j)=shortcutStep^[1] (owner j)
  have form : owner j=5036952507568584528067662495+5087798221017014024540258304*j := by unfold owner; ring
  rw [form]
  exact (run 39 4902273961526428518119892991 4951760157141521099596496896
    7555428761352876792101493743 7631697331525521036810387456 j
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (run 1 5036952507568584528067662495 5087798221017014024540258304
      7555428761352876792101493743 7631697331525521036810387456 j
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ x : ℕ, P x ↔ P (shortcutStep x)) (i x : ℕ) :
    P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

theorem source_label {P : ℕ → Prop} (hp : ∀ x : ℕ, P x ↔ P (shortcutStep x)) (j : ℕ) (unitPhase : j%3≠2)
    (earlier : ∀ w : ℕ, 0<w → w<76211539649138025927327+86162309624498535530496*(58458+59049*j) →
      w%3≠0 → (P w ↔ P 1)) :
    P (76211539649138025927327+86162309624498535530496*(58458+59049*j)) ↔ P 1 := by
  have fromOwner := hp (owner j)
  have meet : shortcutStep^[39] (donor j)=shortcutStep (owner j) := ordinary_meeting j
  rw [←meet] at fromOwner
  have positive : 0<donor j := Nat.add_pos_left (by decide : 0<4902273961526428518119892991) _
  have smaller : donor j<owner j := by
    rw [show owner j=5036952507568584528067662495+5087798221017014024540258304*j by unfold owner; ring]
    exact Nat.add_lt_add_of_lt_of_le (by decide : 4902273961526428518119892991<5036952507568584528067662495)
      (Nat.mul_le_mul_right j (by decide : 4951760157141521099596496896≤5087798221017014024540258304))
  have unit : (donor j)%3≠0 := by
    unfold donor
    rw [Nat.add_mod, Nat.mul_mod]
    change (1+(1*(j%3))%3)%3≠0
    have phases : j%3=0 ∨ j%3=1 := by omega
    rcases phases with h|h <;> rw [h] <;> decide
  have small := earlier (donor j) positive smaller unit
  exact fromOwner.trans ((iterate_label hp 39 (donor j)).symm.trans small)

#print axioms ordinary_meeting
#print axioms source_label
end CollatzConjecture.OneFamilyOwnerUnit117507
