import Collatz.Community.Ledger.SparseLinearClock
namespace CollatzConjecture.SparseLinearGate
open Function SparseReverseBlocks SparseMixedGate SparseLinearClock SparseLinearPath
open SparseBalancedGate (X)
open TriplingSparseObstruction (oorWitness)
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

structure Link (k i q z w v : ℕ) : Prop where
  timer : Clock i q
  core : SafePath (X k) z (length i) i
  tern : 3^(q+2)*w=z+1
  bin : 2^q*w=tower v

variable {k i q z w v : ℕ}
theorem Link.pos (h : Link k i q z w v) : 0<w := by
  have e:=h.tern
  by_contra! a
  rw [show w=0 by omega,mul_zero] at e;omega

theorem Link.ratio (h : Link k i q z w v) :
    buyer k < 3*buyer v ∧ 5*buyer v < 3*buyer k := by
  have A : 27*buyer v+2=16*(2^q*w) := by rw [h.bin];unfold tower buyer;omega
  have R : 3^(i+q)*(243*buyer v+18)=16*(2^q*(3^i*(z+1))) := by
    rw [←h.tern,show 243*buyer v+18=9*(27*buyer v+2) by ring,A,pow_add,pow_add];ring
  have M : 2^q*(3^i*(z+1))≤3^(i+q)*(X k+1) := by
    rw [Nat.mul_add (3^i),mul_one,Nat.mul_add (2^q),Nat.mul_add (3^(i+q)),mul_one]
    refine Nat.add_le_add ((Nat.mul_le_mul_left _ h.core.high).trans ?_) ?_
    · rw [←mul_assoc,←pow_add,add_comm q];exact Nat.mul_le_mul_right _ h.timer.left
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) q)
  have J : 2*(3^(i+q)*(X k-1))≤3*(2^q*(3^i*(z+1))) := by
    have a:=Nat.mul_le_mul_right (X k-1) h.timer.right
    rw [mul_assoc,mul_assoc,pow_add 2,mul_comm (2^(length i)),mul_assoc (2^q)] at a
    exact a.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (h.core.low.trans (Nat.mul_le_mul_left _ (by omega)))))
  have L : 3^(i+q)*(32*(X k-1)) ≤ 3^(i+q)*(3*(243*buyer v+18)) := by
    rw [mul_left_comm (3^(i+q)) 3,R,mul_left_comm (3^(i+q)) 32];omega
  have U : 3^(i+q)*(243*buyer v+18) ≤ 3^(i+q)*(16*(X k+1)) := by
    rw [R,mul_left_comm (3^(i+q))]
    exact Nat.mul_le_mul_left _ M
  have a:=Nat.le_of_mul_le_mul_left L (by positivity : 0<3^(i+q))
  have b:=Nat.le_of_mul_le_mul_left U (by positivity : 0<3^(i+q))
  unfold X buyer at *;omega

theorem Link.ascent (h : Link k i q z w v) :
    shortcutStep^[q+2] (4*tower v-1)=z ∧
    ∀ i≤q+2, S0 v ≤ shortcutStep^[i] (4*tower v-1) := by
  have e : 4*tower v=2^(q+2)*w := by rw [←h.bin,pow_add];ring
  rw [e]
  constructor
  · rw [TriplingSparseWitness.tower _ _ h.pos,h.tern,Nat.add_sub_cancel]
  intro j hi
  rw [TriplingSparseWitness.tower_prefix _ _ _ hi h.pos]
  have lt:=Nat.mul_le_mul_right (2^(q+2-j)*w) (Nat.pow_le_pow_left (by decide : 2≤3) j)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi,←e] at lt
  unfold S0 buyer;unfold tower at lt;omega

theorem Link.bridge (h : Link k i q z w v) :
    shortcutStep^[length i+(q+4)] (9*buyer v-1)=X k := by
  rw [show q+4=q+2+2 by omega,iterate_add_apply,iterate_add_apply shortcutStep (q+2) 2,
    (source v).2.1,h.ascent.1,h.core.hit]

theorem Link.preserve (h : Link k i q z w v) (mem : oorWitness (buyer k)) :
    oorWitness (buyer v) := by
  have vp : 0<v := by
    have b:=h.bin
    have d : 2∣tower v := b ▸ dvd_mul_of_dvd_left
      (dvd_pow_self _ (by have := h.timer.high;omega)) w
    unfold tower at d;omega
  obtain ⟨r,form,hit,safe⟩:=mem
  have sh : S0 v=615+576*(v-1) := by unfold S0 buyer;omega
  have lt:=h.ratio.2
  have rel : S0 v≤615+576*r := by unfold S0;omega
  refine ⟨v-1,by unfold buyer;omega,by rw [←sh];exact (source v).1,?_⟩
  rw [←sh]
  intro j hi
  by_cases a : j<4
  · exact (source v).2.2 j a
  have four : shortcutStep^[4] (S0 v)=4*tower v-1 := by
    rw [show 4=2+2 by decide,iterate_add_apply,(source v).1,(source v).2.1]
  by_cases b : j≤q+6
  · rw [show j=j-4+4 by omega,iterate_add_apply,four]
    exact h.ascent.2 _ (by omega)
  have six : shortcutStep^[q+6] (S0 v)=z := by
    rw [show q+6=q+2+4 by omega,iterate_add_apply,four,h.ascent.1]
  by_cases c : j<length i+(q+6)
  · rw [show j=j-(q+6)+(q+6) by omega,iterate_add_apply,six]
    exact (show S0 v≤X k by unfold S0 X;omega).trans (h.core.safe _ (by omega))
  have sl : (S0 v).size ≤ (615+576*r).size := Nat.size_le.mpr (lt_of_le_of_lt rel
    (Nat.size_le.mp (le_refl _)))
  have orig := rel.trans (safe (j-(length i+(q+6))+2) (by omega))
  rw [iterate_add_apply,hit] at orig
  rw [show j=j-(length i+(q+6))+(length i+(q+4)+2) by omega,iterate_add_apply,
    iterate_add_apply shortcutStep (length i+(q+4)) 2,(source v).1,h.bridge]
  exact orig

#print axioms Link.ratio
#print axioms Link.bridge
#print axioms Link.preserve
end CollatzConjecture.SparseLinearGate
