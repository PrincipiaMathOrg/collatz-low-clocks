import Collatz.Community.Ledger.SparseMixedGate
namespace CollatzConjecture.SparseBalancedGate
open Function SparseReverseBlocks SparseMixedGate
open TriplingSparseObstruction (oorWitness)
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

def Balance (p q : ℕ) := 2^(p+q) ≤ (3:ℕ)^q ∧ 2*3^q ≤ (3:ℕ)*2^(p+q)

theorem choose (p : ℕ) (pos : 0<p) :
    ∃ q, p<q ∧ q≤2*p ∧ Balance p q := by
  have ex : ∃ q : ℕ, 2^(p+q) ≤ (3:ℕ)^q := by
    refine ⟨2*p,?_⟩
    rw [show p+2*p=3*p by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  let q:=Nat.find ex
  have a : 2^(p+q)≤ (3:ℕ)^q := Nat.find_spec ex
  have big : p<q := by
    by_contra! lo
    have hq : 0<q := by
      by_contra! z
      rw [show q=0 by omega,pow_zero,add_zero] at a
      have lt := Nat.one_lt_pow pos.ne' (by decide : 1<(2:ℕ));omega
    have h : 2^(2*q)≤ (3:ℕ)^q :=
      (Nat.pow_le_pow_right (by decide) (show 2*q≤p+q by omega)).trans a
    rw [pow_mul] at h
    exact (Nat.pow_lt_pow_left (by decide : 3<(2:ℕ)^2) hq.ne').not_ge h
  refine ⟨q,big,Nat.find_min' ex ?_,a,?_⟩
  · rw [show p+2*p=3*p by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have prev : ¬2^(p+(q-1)) ≤ (3:ℕ)^(q-1) := Nat.find_min ex (show q-1<q by omega)
  rw [show q=q-1+1 by omega,←add_assoc,pow_succ,pow_succ];omega

def X (k : ℕ) := 9*buyer k-1

structure Link (k p q w v : ℕ) : Prop where
  high : 77≤q
  cash : Balance p q
  tern : 3^(q+2)*w=2^p*X k+1
  bin : 2^q*w=tower v

variable {k p q w v : ℕ}

theorem Link.pos (h : Link k p q w v) : 0<w := by
  have e:=h.tern
  by_contra! a
  rw [show w=0 by omega,mul_zero] at e;omega

theorem Link.ratio (h : Link k p q w v) :
    buyer k < 3*buyer v ∧ 5*buyer v < 3*buyer k := by
  have A : 27*buyer v+2=16*(2^q*w) := by rw [h.bin];unfold tower buyer;omega
  have R : 3^q*(243*buyer v+18)=16*(2^(p+q)*X k+2^q) := by
    have t:=h.tern
    rw [pow_add] at t
    rw [pow_add]
    linear_combination 9*3^q*A+16*2^q*t
  have L:=Nat.mul_le_mul_right (X k) h.cash.1
  have U:=Nat.mul_le_mul_right (X k) h.cash.2
  have Y : X k + 1 = 9*buyer k := by unfold X buyer;omega
  have posq : 0 < (2:ℕ)^q := by positivity
  have small : 2^q ≤ (3:ℕ)^q := Nat.pow_le_pow_left (by decide) _
  have lo : 3^q * (32*X k) ≤ 3^q * (3*(243*buyer v+18)) := by
    rw [show 3^q*(32*X k)=32*(3^q*X k) by ring,
      show 3^q*(3*(243*buyer v+18))=3*(3^q*(243*buyer v+18)) by ring,R]
    rw [mul_assoc,mul_assoc] at U;omega
  have hi : 3^q*(243*buyer v+18)≤3^q*(16*(X k+1)) := by
    rw [R,show 3^q*(16*(X k+1))=16*(3^q*X k+3^q) by ring];omega
  have a:=Nat.le_of_mul_le_mul_left lo (by positivity : 0<3^q)
  have b:=Nat.le_of_mul_le_mul_left hi (by positivity : 0<3^q)
  have base : 10≤buyer k := by unfold buyer;omega
  omega

theorem Link.ascent (h : Link k p q w v) :
    shortcutStep^[q+2] (4*tower v-1)=2^p*X k ∧
    ∀ i≤q+2, S0 v ≤ shortcutStep^[i] (4*tower v-1) := by
  have e : 4*tower v=2^(q+2)*w := by rw [←h.bin,pow_add];ring
  rw [e]
  constructor
  · rw [TriplingSparseWitness.tower _ _ h.pos,h.tern,Nat.add_sub_cancel]
  intro i hi
  rw [TriplingSparseWitness.tower_prefix _ _ _ hi h.pos]
  have lt:=Nat.mul_le_mul_right (2^(q+2-i)*w) (Nat.pow_le_pow_left (by decide : 2≤3) i)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi,←e] at lt
  unfold S0 buyer;unfold tower at lt;omega

theorem Link.bridge (h : Link k p q w v) :
    shortcutStep^[p+(q+4)] (9*buyer v-1)=X k := by
  rw [show q+4=q+2+2 by omega,iterate_add_apply,iterate_add_apply shortcutStep (q+2) 2,
    (source v).2.1,h.ascent.1,Row314HeavyEscape.halve]

theorem Link.preserve (h : Link k p q w v) (mem : oorWitness (buyer k)) :
    oorWitness (buyer v) := by
  have vp : 0<v := by
    have b:=h.bin
    have d : 2∣tower v := b ▸ dvd_mul_of_dvd_left
      (dvd_pow_self _ (by have := h.high;omega)) w
    unfold tower at d;omega
  obtain ⟨j,form,hit,safe⟩:=mem
  have sh : S0 v=615+576*(v-1) := by unfold S0 buyer;omega
  have lt:=h.ratio.2
  have rel : S0 v≤615+576*j := by unfold S0;omega
  refine ⟨v-1,by unfold buyer;omega,by rw [←sh];exact (source v).1,?_⟩
  rw [←sh]
  intro i hi
  by_cases a : i<4
  · exact (source v).2.2 i a
  have four : shortcutStep^[4] (S0 v)=4*tower v-1 := by
    rw [show 4=2+2 by decide,iterate_add_apply,(source v).1,(source v).2.1]
  by_cases b : i≤q+6
  · rw [show i=i-4+4 by omega,iterate_add_apply,four]
    exact h.ascent.2 _ (by omega)
  have six : shortcutStep^[q+6] (S0 v)=2^p*X k := by
    rw [show q+6=q+2+4 by omega,iterate_add_apply,four,h.ascent.1]
  by_cases c : i<p+(q+6)
  · let d:=i-(q+6)
    have e : p=d+(p-d) := by unfold d;omega
    rw [show i=d+(q+6) by unfold d;omega,iterate_add_apply,six,e,pow_add,mul_assoc,
      Row314HeavyEscape.halve]
    exact (show S0 v≤X k by unfold S0 X;omega).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have sl : (S0 v).size ≤ (615+576*j).size := Nat.size_le.mpr (lt_of_le_of_lt rel
    (Nat.size_le.mp (le_refl _)))
  have orig := rel.trans (safe (i-(p+(q+6))+2) (by omega))
  rw [iterate_add_apply,hit] at orig
  rw [show i=i-(p+(q+6))+(p+(q+4)+2) by omega,iterate_add_apply,
    iterate_add_apply shortcutStep (p+(q+4)) 2,(source v).1,h.bridge]
  exact orig

#print axioms choose
#print axioms Link.ratio
#print axioms Link.bridge
#print axioms Link.preserve
end CollatzConjecture.SparseBalancedGate
