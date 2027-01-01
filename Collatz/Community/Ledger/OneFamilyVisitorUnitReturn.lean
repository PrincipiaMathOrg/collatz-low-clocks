import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneFamilyVisitorUnitReturn
open Function
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private abbrev owner (k : ℕ) :=
  76211539649138025927327+86162309624498535530496*(73687238+129140163*k)
private abbrev donor (k : ℕ) :=
  5786560613284139711435206733855+10141204801825835211973625643008*k

private theorem run (i a s b d k : ℕ) (div : 2^i ∣ s)
    (base : shortcutStep^[i] a=b) (slope : shortcutSlope i a*(s/2^i)=d) :
    shortcutStep^[i] (a+s*k)=b+d*k := by
  obtain ⟨u,hu⟩ := div
  have quotient : s/2^i=u := by rw [hu,Nat.mul_comm,Nat.mul_div_cancel];exact Nat.two_pow_pos i
  rw [quotient] at slope
  rw [show a+s*k=a+2^i*(u*k) by rw [hu];ring,shortcutIterate_add_pow,base,← Nat.mul_assoc,slope]

/-- The two original ordinary orbits meet for every parameter, including the third ternary class. -/
theorem ordinary_meeting (k : ℕ) :
    shortcutStep^[56] (5786560613284139711435206733855+10141204801825835211973625643008*k) =
    shortcutStep^[7] (76211539649138025927327+86162309624498535530496*(73687238+129140163*k)) := by
  change shortcutStep^[56] (donor k)=shortcutStep^[7] (owner k)
  have form : owner k=6349062692141653867425140937375+11127014709364209671669544910848*k := by
    unfold owner
    ring
  rw [form]
  let b := 36159896113838013041819747994899
  let d := 63371825961925850395680455000064
  exact (run 56 _ _ b d k (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (run 7 _ _ b d k (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ x : ℕ, P x ↔ P (shortcutStep x)) (i x : ℕ) :
    P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

/-- In the two unit classes, the donor is bought by the smaller-unit hypothesis at the original source. -/
theorem source_label {P : ℕ → Prop} (hp : ∀ x : ℕ, P x ↔ P (shortcutStep x))
    (k : ℕ) (unitPhase : k%3≠2)
    (earlier : ∀ y : ℕ, 0<y →
      y<76211539649138025927327+86162309624498535530496*(73687238+129140163*k) →
      y%3≠0 → (P y ↔ P 1)) :
    P (76211539649138025927327+86162309624498535530496*(73687238+129140163*k)) ↔ P 1 := by
  have fromOwner := iterate_label hp 7 (owner k)
  have hit : shortcutStep^[56] (donor k)=shortcutStep^[7] (owner k) := ordinary_meeting k
  rw [←hit] at fromOwner
  have pos : 0<donor k :=
    Nat.add_pos_left (by decide : 0<5786560613284139711435206733855) _
  have smaller : donor k<owner k := by
    have form : owner k=6349062692141653867425140937375+11127014709364209671669544910848*k := by
      unfold owner
      ring
    rw [form]
    exact Nat.add_lt_add_of_lt_of_le (by decide : 5786560613284139711435206733855<6349062692141653867425140937375)
      (Nat.mul_le_mul_right k (by decide : 10141204801825835211973625643008≤11127014709364209671669544910848))
  have unit : (donor k)%3≠0 := by
    unfold donor
    rw [Nat.add_mod, Nat.mul_mod]
    change (2+(2*(k%3))%3)%3≠0
    have phases : k%3=0 ∨ k%3=1 := by omega
    rcases phases with h|h <;> rw [h] <;> decide
  have label := earlier (donor k) pos smaller unit
  exact fromOwner.trans ((iterate_label hp 56 (donor k)).symm.trans label)

#print axioms ordinary_meeting
#print axioms source_label
end CollatzConjecture.OneFamilyVisitorUnitReturn
