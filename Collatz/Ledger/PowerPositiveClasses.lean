import Collatz.Ledger.PowerPositiveRange

/-!
# A whole odd residue class with strict saving at every shift

For each admissible return length and number of extra binary
factors at exit the class has period a pure power of two. It
meets every prescribed ternary residue in arbitrarily large
indices. The rank used in the conclusion is the actual left
price at that index.
-/
namespace CollatzConjecture.PowerPositiveClasses
open PowerPositiveRange (Room automatic)
open PowerPositivePair (Saving paid)
open PowerLeftFocus (cost toll)
set_option maxHeartbeats 7000000
set_option maxRecDepth 54000

variable {r a t k u v b w x n : ℕ}

def bits (r t a : ℕ) := 4+2*t+(r+a)

theorem size (r t a : ℕ) : 2^(bits r t a)=16*4^t*2^(r+a) := by
  rw [bits,pow_add,pow_add,pow_mul]
  rfl

theorem solve {m d : ℕ} (cop : m.Coprime d) (z : ℕ) :
    ∃ v, m*v ≡ z [MOD d] := by
  let c:=Nat.chineseRemainder cop 0 z
  obtain ⟨v,e⟩:=Nat.modEq_zero_iff_dvd.mp c.prop.1
  exact ⟨v,e ▸ c.prop.2⟩

theorem entry (p : 3≤r) (t a : ℕ) :
    ∃ w, w < 3^r*2^(r+a) ∧ 3^r ∣ 21+16*(4^t*w) ∧ 2^(r+a) ∣ 2+3^t*w := by
  have f : 21≤3^r := le_trans (by decide : 21≤3^3) (Nat.pow_le_pow_right (by decide) p)
  have g : 2≤2^(r+a) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1≤r+a by omega)
  have h : Nat.Coprime (16*4^t) (3^r) := by
    have e:=(by decide : Nat.Coprime 2 3).pow (4+2*t) r
    rw [pow_add,pow_mul] at e
    exact e
  obtain ⟨y,z⟩:=solve h (3^r-21)
  obtain ⟨v,d⟩:=solve ((by decide : Nat.Coprime 3 2).pow t (r+a)) (2^(r+a)-2)
  let cp:=(by decide : Nat.Coprime 3 2).pow r (r+a)
  let c:=Nat.chineseRemainder cp y v
  refine ⟨c.val,Nat.chineseRemainder_lt_mul cp y v (by positivity) (by positivity),?_,?_⟩
  · have j:=(((c.prop.1.mul_left _).trans z).add_left 21)
    rw [Nat.add_sub_of_le f,mul_assoc] at j
    exact Nat.modEq_zero_iff_dvd.mp (j.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have j:=(((c.prop.2.mul_left _).trans d).add_left 2)
  rw [Nat.add_sub_of_le g] at j
  exact Nat.modEq_zero_iff_dvd.mp (j.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

theorem odd (e : 3^r*u=21+16*(4^t*w)) : u%2=1 := by
  by_contra h
  have z : 2 ∣ 3^r*u := dvd_mul_of_dvd_right (by omega : 2∣u) _
  omega

theorem base (p : 3≤r) (t a : ℕ) :
    ∃ u w x, u ≤ 2^(bits r t a) ∧ 0<w ∧
    3^r*u=21+16*(4^t*w) ∧ 2+3^t*w=2^(r+a)*x := by
  obtain ⟨w,q,⟨u,e⟩,⟨x,d⟩⟩:=entry p t a
  have f : 21<3^r := lt_of_lt_of_le (by decide : 21<3^3) (Nat.pow_le_pow_right (by decide) p)
  have o:=odd e.symm
  have h : 3^r≤3^r*u := Nat.le_mul_of_pos_right _ (by omega)
  have z : 0<w := by
    by_contra! no
    rw [show w=0 by omega,mul_zero,mul_zero,add_zero] at e
    omega
  refine ⟨u,w,x,?_,z,e.symm,d⟩
  apply Nat.le_of_lt_succ
  apply (Nat.mul_lt_mul_left (by positivity : 0<3^r)).mp
  rw [←e,size]
  calc
    _ < 3^r+16*(4^t*(3^r*2^(r+a))) :=
      Nat.add_lt_add_of_lt_of_le f (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q.le))
    _ = _ := by rw [Nat.succ_eq_add_one]; ring

theorem extend (h : Room (40+k) t a) (p : 0<w)
    (e : 3^(40+k+2)*u=21+16*(4^t*w)) (d : 2+3^t*w=2^(40+k+2+a)*x)
    (j : ℕ) : let v:=u+2^(bits (40+k+2) t a)*j
              v%2=1 ∧ Saving k v ∧ cost k v < toll k v := by
  let r:=40+k+2
  let y:=w+3^r*2^(r+a)*j
  let v:=u+2^(bits r t a)*j
  have e' : 3^r*v=21+16*(4^t*y) := by
    unfold v y
    rw [size,mul_add,show 3^r*u=21+16*(4^t*w) from e]
    ring
  have d' : 2+3^t*y=2^(r+a)*(x+3^t*3^r*j) := by
    unfold y
    rw [mul_add,←add_assoc,show 2+3^t*w=2^(r+a)*x from d]
    ring
  have z:=odd e'
  have b:=automatic (by unfold y;omega : 0<y) h e' d'
  exact ⟨z,b,paid (by omega : 0<v) b⟩

theorem entire (h : Room (40+k) t a) :
    ∃ u, 0<u ∧ u≤2^(bits (40+k+2) t a) ∧
      ∀ v, v ≡ u [MOD 2^(bits (40+k+2) t a)] →
        v%2=1 ∧ Saving k v ∧ cost k v < toll k v := by
  obtain ⟨u,w,x,m,p,e,d⟩:=base (by omega : 3≤40+k+2) t a
  have o:=odd e
  have z : 2∣2^(bits (40+k+2) t a) := dvd_pow_self _ (by unfold bits;omega)
  refine ⟨u,by omega,m,?_⟩
  intro v f
  have l : u≤v := by
    by_contra! lt
    unfold Nat.ModEq at f
    rw [Nat.mod_eq_of_lt (lt.trans_le m),Nat.mod_eq_of_lt (by omega : u<2^(bits (40+k+2) t a))] at f
    omega
  obtain ⟨j,g⟩:=(Nat.modEq_iff_dvd' l).mp f.symm
  rw [show v=u+2^(bits (40+k+2) t a)*j by omega]
  exact extend h p e d j

theorem any_trits (h : Room (40+k) t a) (b n N : ℕ) :
    ∃ v, N < v ∧ v ≡ n [MOD 3^b] ∧ v%2=1 ∧ Saving k v ∧ cost k v < toll k v := by
  obtain ⟨u,_,_,g⟩:=entire h
  let D:=2^(bits (40+k+2) t a)
  let c:=Nat.chineseRemainder ((by decide : Nat.Coprime 2 3).pow (bits (40+k+2) t a) b) u n
  let v:=c.val+D*3^b*(N+1)
  have j : N+1≤D*3^b*(N+1) := Nat.le_mul_of_pos_left _ (by unfold D;positivity)
  have m : c.val ≡ v [MOD D*3^b] := by
    unfold v Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  refine ⟨v,by unfold v;omega,?_,g v ?_⟩
  · exact (m.symm.of_dvd (dvd_mul_left _ _)).trans c.prop.2
  exact (m.symm.of_dvd (dvd_mul_right _ _)).trans c.prop.1

#print axioms entry
#print axioms extend
#print axioms entire
#print axioms any_trits
end CollatzConjecture.PowerPositiveClasses
