import Collatz.Community.Ledger.SparseReversePaid
namespace CollatzConjecture.SparseMixedGate
open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

def B (l : ℕ) := buyer (81*l)
def S0 (v : ℕ) := 4*buyer v-1
def Z (l : ℕ) := 494+589824*l
structure Link (l q w v : ℕ) : Prop where
  depth : 3≤q
  tern : 3^q*w=55+65536*l
  bin : 2^q*w=tower v

variable {l q w v : ℕ}

theorem Link.pos (h : Link l q w v) : 0<w := by
  have e:=h.tern
  by_contra! a
  rw [show w=0 by omega,mul_zero] at e;omega

theorem Link.less (h : Link l q w v) : buyer v<B l := by
  have lt : 27*2^q ≤ 8*3^q := by
    have e : q=3+(q-3) := by have := h.depth;omega
    rw [e,pow_add,pow_add]
    have aux : 2^(q-3) ≤ (3:ℕ)^(q-3) := Nat.pow_le_pow_left (by decide) _
    omega
  have e:=Nat.mul_le_mul_right w lt
  rw [mul_assoc,mul_assoc,h.bin,h.tern] at e
  unfold tower at e
  unfold B buyer; omega

private def maintain (j : ℕ) : Bool := decide (40≤ shortcutStep^[j] 494 ∧
  2^j∣589824 ∧ 46656≤ shortcutSlope j 494*(589824/2^j))

theorem core (l : ℕ) : shortcutStep^[12] (Z l)=9*B l-1 ∧
    ∀ i<12, 4*B l≤ shortcutStep^[i] (Z l) := by
  constructor
  · rw [show Z l=494+2^12*(144*l) by unfold Z;omega,
      shortcutIterate_add_pow,show shortcutStep^[12] 494=89 by decide +kernel,
      show shortcutSlope 12 494=729 by decide +kernel]
    unfold B buyer;omega
  intro i hi
  have chk : (List.range 12).all maintain=true := by decide +kernel
  have h:=List.all_eq_true.mp chk i (List.mem_range.mpr hi)
  obtain ⟨a,d,s⟩:=of_decide_eq_true h
  rw [show Z l=494+2^i*((589824/2^i)*l) by rw [←mul_assoc,Nat.mul_div_cancel' d];rfl,
    shortcutIterate_add_pow,←mul_assoc]
  exact (show 4*B l=40+46656*l by unfold B buyer;omega).le.trans
    (Nat.add_le_add a (Nat.mul_le_mul_right l s))

theorem source (v : ℕ) : shortcutStep^[2] (S0 v)=9*buyer v-1 ∧
    shortcutStep^[2] (9*buyer v-1)=4*tower v-1 ∧
    ∀ i<4, S0 v ≤ shortcutStep^[i] (S0 v) := by
  have run (i : ℕ) (hi : i≤4) :
      shortcutStep^[i] (S0 v)=shortcutStep^[i] 39+shortcutSlope i 39*((576/2^i)*v) := by
    have d : 2^i∣576 := dvd_trans (pow_dvd_pow 2 hi) (by decide)
    rw [show S0 v=39+2^i*((576/2^i)*v) by
          rw [←mul_assoc,Nat.mul_div_cancel' d];unfold S0 buyer;omega,shortcutIterate_add_pow]
  have first : shortcutStep^[2] (S0 v)=9*buyer v-1 := by
    rw [run 2 (by decide)]
    change 89+9*(144*v)=_;unfold buyer;omega
  refine ⟨first,?_,?_⟩
  · rw [←first,←iterate_add_apply,run 4 (by decide)]
    change 67+27*(36*v)=_;unfold tower;omega
  intro i hi
  rw [run i (by omega)]
  have tests : ∀ j ∈ List.range 4, 39≤ shortcutStep^[j] 39 ∧
      576≤ shortcutSlope j 39*(576/2^j) := by decide +kernel
  obtain ⟨a,b⟩:=tests i (List.mem_range.mpr hi)
  rw [←mul_assoc]
  exact (show S0 v=39+576*v by unfold S0 buyer;omega).le.trans
    (Nat.add_le_add a (Nat.mul_le_mul_right v b))

theorem Link.run (h : Link l q w v) :
    shortcutStep^[q+2] (4*tower v-1)=Z l ∧
    ∀ i≤q+2, S0 v≤ shortcutStep^[i] (4*tower v-1) := by
  have e : 4*tower v=2^(q+2)*w := by rw [←h.bin,pow_add];ring
  rw [e]
  constructor
  · rw [TriplingSparseWitness.tower _ _ h.pos,pow_add,mul_right_comm,h.tern]
    unfold Z;omega
  intro i hi
  rw [TriplingSparseWitness.tower_prefix _ _ _ hi h.pos]
  have lt:=Nat.mul_le_mul_right (2^(q+2-i)*w) (Nat.pow_le_pow_left (by decide : 2≤3) i)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi,←e] at lt
  unfold S0 buyer;unfold tower at lt;omega

theorem Link.bridge (h : Link l q w v) :
    shortcutStep^[q+16] (9*buyer v-1)=9*B l-1 := by
  rw [show q+16=12+(q+2+2) by omega,iterate_add_apply,iterate_add_apply shortcutStep (q+2) 2,
    (source v).2.1,h.run.1,(core l).1]

theorem Link.keep (h : Link l q w v) (mem : oorWitness (B l)) :
    oorWitness (buyer v) := by
  have vp : 0<v := by
    have b:=h.bin
    have d : 2∣tower v := b ▸ dvd_mul_of_dvd_left
      (dvd_pow_self 2 (by have := h.depth; omega)) w
    unfold tower at d;omega
  obtain ⟨j,form,hit,safe⟩:=mem
  have sh : S0 v=615+576*(v-1) := by unfold S0 buyer;omega
  have rel : S0 v≤615+576*j := by
    have lt:=h.less
    unfold S0;omega
  refine ⟨v-1, by unfold buyer;omega,by rw [←sh];exact (source v).1,?_⟩
  rw [←sh]
  intro i hi
  by_cases a : i<4
  · exact (source v).2.2 i a
  have four : shortcutStep^[4] (S0 v)=4*tower v-1 := by
    rw [show 4=2+2 by decide,iterate_add_apply,(source v).1,(source v).2.1]
  by_cases b : i≤q+6
  · rw [show i=i-4+4 by omega,iterate_add_apply,four]
    exact h.run.2 _ (by omega)
  have six : shortcutStep^[q+6] (S0 v)=Z l := by
    rw [show q+6=q+2+4 by omega,iterate_add_apply,four,h.run.1]
  by_cases c : i<q+18
  · rw [show i=i-(q+6)+(q+6) by omega,iterate_add_apply,six]
    exact (show S0 v≤4*B l by unfold S0;have := h.less;omega).trans
      ((core l).2 _ (by omega))
  have sl : (S0 v).size ≤ (615+576*j).size := Nat.size_le.mpr (lt_of_le_of_lt rel
    (Nat.size_le.mp (le_refl _)))
  have orig := rel.trans (safe (i-(q+18)+2) (by omega))
  rw [iterate_add_apply,hit] at orig
  rw [show i=i-(q+18)+(q+16+2) by omega,iterate_add_apply,
    iterate_add_apply shortcutStep (q+16) 2,(source v).1,h.bridge]
  exact orig

#print axioms Link.less
#print axioms Link.bridge
#print axioms Link.keep
end CollatzConjecture.SparseMixedGate
