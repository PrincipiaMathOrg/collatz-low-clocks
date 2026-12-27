import Collatz.Community.Ledger.SparseMixedGate
namespace CollatzConjecture.SparseMixedCRT
open SparseMixedGate SparseReverseBlocks
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

private theorem invert {a m : ℕ} (c : Nat.Coprime a m) (p : 1 < m) (b : ℕ) :
    ∃ r, a*r ≡ b [MOD m] := by
  obtain ⟨z,_,eq⟩:=Nat.exists_mul_mod_eq_one_of_coprime c p
  have f : a*z ≡ 1 [MOD m] := by unfold Nat.ModEq; rw [eq,Nat.mod_eq_of_lt p]
  exact ⟨z*b,by rw [←mul_assoc];simpa only [one_mul] using f.mul_right b⟩

theorem address (q : ℕ) (d : 3≤q) :
    ∃ r, r<3^(q+5) ∧ ∀ i, ∃ w v, Link (r+3^(q+5)*i) q w v := by
  obtain ⟨a,ea⟩:=invert ((show Nat.Coprime 3 65536 by decide).pow_left q) (by decide) 55
  obtain ⟨b,eb⟩:=invert ((show Nat.Coprime 2 243 by decide).pow_left q) (by decide) 17
  have cp : Nat.Coprime 65536 243 := by decide
  let w:=Nat.chineseRemainder cp a b
  have ht : w.val<65536*243 := Nat.chineseRemainder_lt_mul cp a b (by decide) (by decide)
  have e : (3^q*w.val)%65536=55 := (w.property.1.mul_left _).trans ea
  have f : (2^q*w.val)%243=17 := (w.property.2.mul_left _).trans eb
  let r:=(3^q*w.val)/65536
  let u:=(2^q*w.val)/243
  have x : 3^q*w.val=55+65536*r := by
    have t:=Nat.mod_add_div (3^q*w.val) 65536;rw [e] at t;exact t.symm
  have y : 2^q*w.val=17+243*u := by
    have t:=Nat.mod_add_div (2^q*w.val) 243;rw [f] at t;exact t.symm
  refine ⟨r,?_,?_⟩
  · have z:=Nat.mul_lt_mul_of_pos_left ht (by positivity : 0<3^q)
    rw [x,←mul_assoc,mul_comm (3^q) 65536,mul_assoc] at z
    rw [pow_add];omega
  intro i
  refine ⟨w.val+65536*243*i,u+2^q*65536*i,d,?_,?_⟩
  · rw [mul_add,x,pow_add];ring
  unfold tower
  rw [mul_add,y];ring

theorem first (i : ℕ) :
    Link (4289+6561*i) 3 (10410517+15925248*i) (342733+524288*i) := by
  constructor
  · decide
  · omega
  unfold tower;omega

theorem exact_order {l q w v} (h : Link l q w v) :
    3^q ∣ 55+65536*l ∧ ¬3^(q+1) ∣ 55+65536*l ∧ ¬3∣l := by
  have a : ¬3∣w := by
    intro e
    have r : 3∣2^q*w := dvd_mul_of_dvd_right e _
    rw [h.bin] at r; unfold tower at r;omega
  have e : 3∣55+65536*l := by
    rw [←h.tern]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by have := h.depth;omega)) _
  refine ⟨⟨w,h.tern.symm⟩,?_,by omega⟩
  rw [←h.tern,pow_succ]
  exact fun dv => a (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^q) dv)

theorem distinct {l q w v q' w' v'} (a : Link l q w v) (b : Link l q' w' v') : q=q' := by
  rcases lt_trichotomy q q' with lt|eq|gt
  · exact ((exact_order a).2.1 ((pow_dvd_pow 3 lt).trans (exact_order b).1)).elim
  · exact eq
  exact ((exact_order b).2.1 ((pow_dvd_pow 3 gt).trans (exact_order a).1)).elim

#print axioms address
#print axioms first
#print axioms exact_order
#print axioms distinct
end CollatzConjecture.SparseMixedCRT
