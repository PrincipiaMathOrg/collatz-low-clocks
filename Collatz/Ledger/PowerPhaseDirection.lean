import Collatz.Ledger.PowerPhaseTrits

/-!
# Directed use of the three paths

The left comparison at an index has two normalized inputs. Only
one implication is needed at each helper. The low 13 bits determine
both the helper's role and the direction to take.
-/

namespace CollatzConjecture.PowerPhaseDirection
open PowerPhaseTrits (rate)
open PowerPhaseRoutes (Source Good Check Node val arm price decode)
open Row314CriticalTransfer (Inv)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

def Forward (q : ℕ) := q=4092 ∨ q=465 ∨ q=1957
instance (q : ℕ) : Decidable (Forward q) := by unfold Forward;infer_instance

def Arrow (P : ℕ → Prop) (u : ℕ) :=
  if Forward (u%8192) then P (3^40*u-1) → P (3^42*u-5)
  else P (3^42*u-5) → P (3^40*u-1)

def Group (P : ℕ → Prop) (r w : ℕ) := ∀ u, Source rate r w u → Arrow P u

variable {P : ℕ → Prop} {r q h j w : ℕ} {x y : Node}

theorem residue (g : Good rate r q h j) (w : ℕ) : (q+rate q*w)%8192=q := by
  obtain ⟨_,b,c,_,_,f,_,_⟩:=g
  have z : 8192 ∣ rate q := by
    rw [f]
    exact dvd_mul_of_dvd_left (show 2^13∣2^h from pow_dvd_pow _ c) _
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left z w),add_zero,Nat.mod_mod,
    Nat.mod_eq_of_lt b]

theorem ends (i : Inv P) (w : ℕ) (g : Check rate r q h j x y) :
    (P (3^40*(q+rate q*w)-1) ↔ P (val x w)) ∧
    (P (3^42*(q+rate q*w)-5) ↔ P (val y w)) := by
  obtain ⟨⟨a,_,_,_,_,f,_,_⟩,l,m⟩:=g
  have lo : 3^40*(q+rate q*w)-1=3^40*q-1+2^h*(3^40*3^j)*w := by
    rw [f,show 2^h*(3^40*3^j)*w=3^40*(2^h*3^j*w) by ring]
    omega
  have hi : 3^42*(q+rate q*w)-5=3^42*q-5+2^h*(3^42*3^j)*w := by
    rw [f,show 2^h*(3^42*3^j)*w=3^42*(2^h*3^j*w) by ring]
    omega
  rw [lo,hi]
  exact ⟨arm i w l,arm i w m⟩

def Move (r : ℕ) (x y : Node) :=
  ∀ (P : ℕ → Prop) (w : ℕ), Inv P → 0<w → Group P r w → P (val x w) → P (val y w)

theorem up (g : Check rate r q h j x y) (f : Forward q) : Move r x y := by
  intro P w i p l a
  have t:=l _ (price g.1 p)
  rw [Arrow,residue g.1,ite_eq_left f] at t
  obtain ⟨b,c⟩:=ends i w g
  exact c.mp (t (b.mpr a))

theorem down (g : Check rate r q h j x y) (f : ¬Forward q) : Move r y x := by
  intro P w i p l a
  have t:=l _ (price g.1 p)
  rw [Arrow,residue g.1,ite_eq_right f] at t
  obtain ⟨b,c⟩:=ends i w g
  exact b.mp (t (c.mpr a))

theorem Move.trans {z : Node} (a : Move r x y) (b : Move r y z) : Move r x z :=
  fun P w i p l u => b P w i p l (a P w i p l u)

private theorem at4092 : Move 0 (2,3^170) (1,3^169) :=
  up (q:=4092) (h:=279) (j:=1) (by decide +kernel) (by decide)

private theorem at5877 : Move 0 (1,3^169) (1,3^163) :=
  down (q:=5877) (h:=271) (j:=6) (by decide +kernel) (by decide)

private theorem at3021 : Move 0 (1,3^163) (1,3^164) :=
  down (q:=3021) (h:=267) (j:=3) (by decide +kernel) (by decide)

private theorem at465 : Move 0 (1,3^164) (1,3^170) :=
  up (q:=465) (h:=261) (j:=11) (by decide +kernel) (by decide)

private theorem at1159 : Move 1 (2,3^170) (2,3^169) :=
  down (q:=1159) (h:=271) (j:=5) (by decide +kernel) (by decide)

private theorem at1957 : Move 1 (2,3^169) (1,3^170) :=
  up (q:=1957) (h:=271) (j:=6) (by decide +kernel) (by decide)

private theorem at2318 : Move 2 (2,3^170) (2,3^169) :=
  down (q:=2318) (h:=272) (j:=5) (by decide +kernel) (by decide)

private theorem at2783 : Move 2 (2,3^169) (1,3^165) :=
  down (q:=2783) (h:=277) (j:=1) (by decide +kernel) (by decide)

private theorem at1631 : Move 2 (1,3^165) (1,3^170) :=
  down (q:=1631) (h:=274) (j:=4) (by decide +kernel) (by decide)

theorem transfer (b : r<3) : Move r (2,3^170) (1,3^170) := by
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact at4092.trans (at5877.trans (at3021.trans at465))
  · exact at1159.trans at1957
  exact at2318.trans (at2783.trans at1631)

def F (P : ℕ → Prop) (x : ℕ) := P (1+3^170*x)
def Lift (P : ℕ → Prop) (x : ℕ) := F P x → F P (2*x)

theorem lift (i : Inv P) (p : 0<w) (b : r<3) (l : Group P r (2*w)) : Lift P w := by
  have f:=PowerCycleBudget.toOdd i (3^170*w)
  rw [mul_left_comm 2] at f
  exact fun a => transfer b P (2*w) i (by omega) l (f.mpr a)

theorem contrary (i : Inv P) (p : 0<w) (n : ¬Lift P w) (r : ℕ) (b : r<3) :
    ∃ u, Source rate r (2*w) u ∧ ¬Arrow P u := by
  by_contra! h
  exact n (lift i p b h)

theorem packing (i : Inv P) :
    ∃ f : {w : ℕ // 0<w ∧ ¬Lift P w} × Fin 3 → ℕ,
      Function.Injective f ∧ ∀ a, Source rate a.2.val (2*a.1.val) (f a) ∧ ¬Arrow P (f a) := by
  let T:={w : ℕ // 0<w ∧ ¬Lift P w} × Fin 3
  have a (v : T) := contrary i v.1.property.1 v.1.property.2 v.2.val v.2.isLt
  choose f hf using a
  refine ⟨f,?_,hf⟩
  intro x y h
  have p:=(hf x).1
  rw [h] at p
  obtain ⟨r,g⟩:=decode p (hf y).1
  exact Prod.ext (Subtype.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) g)) (Fin.ext r)

#print axioms ends
#print axioms up
#print axioms down
#print axioms transfer
#print axioms lift
#print axioms contrary
#print axioms packing
end CollatzConjecture.PowerPhaseDirection
