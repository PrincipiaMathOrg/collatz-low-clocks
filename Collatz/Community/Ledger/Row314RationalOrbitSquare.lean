import Collatz.Community.Ledger.Row314RationalLoopPowers

namespace CollatzConjecture.Row314RationalOrbitSquare

open Row314BatchRationalReturns (Returns arm)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

/-- The two kinds of orbit meeting around the four physical starts. -/
structure Contacts (x c e f : ℕ) : Prop where
  xc : Meets x c
  xe : Meets (9*x-1) (9*e-1)
  cf : Meets (9*c-1) (9*f-1)
  ef : Meets e f

private theorem padded_arm {d a w : ℤ} {j p o H b c : ℕ}
    (hd : d%2=1) (loop : Returns d a j p o) (precision : j≤H)
    (source : d*(b:ℤ)=a+2^(H+p)*w)
    (helper : d*(c:ℤ)=a+2^H*3^o*w) : Meets b c := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le precision
  apply arm (t:=(2:ℤ)^v*w) hd loop
  · rw [source]
    simp only [pow_add]
    ring
  · rw [helper]
    simp only [pow_add]
    ring

private theorem upper_eq {d a v : ℤ} {x : ℕ} (positive : 0<x) (eqn : d*(x:ℤ)=a+v) :
    d*((9*x-1:ℕ):ℤ)=(9*a-d)+9*v := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  linear_combination 9*eqn

/-- Independent loops at the two signed anchors. The common binary precision H
    only needs to exceed both entry clocks, and the displacement w may be signed. -/
theorem contacts {d a w : ℤ} {j k p r o s H x c e f : ℕ}
    (hd : d%2=1) (lower : Returns d a j p o) (upper : Returns d (9*a-d) k r s)
    (hj : j≤H) (hk : k≤H) (xp : 0<x) (cp : 0<c) (ep : 0<e) (fp : 0<f)
    (X : d*(x:ℤ)=a+2^(H+p+r)*w)
    (C : d*(c:ℤ)=a+2^(H+r)*3^o*w)
    (E : d*(e:ℤ)=a+2^(H+p)*3^s*w)
    (F : d*(f:ℤ)=a+2^H*3^(o+s)*w) : Contacts x c e f := by
  constructor
  · apply padded_arm (w:=2^r*w) hd lower hj
    · rw [X]; simp only [pow_add]; ring
    · rw [C]; simp only [pow_add]; ring
  · apply padded_arm (w:=9*2^p*w) hd upper hk
    · rw [upper_eq xp X]; simp only [pow_add]; ring
    · rw [upper_eq ep E]; simp only [pow_add]; ring
  · apply padded_arm (w:=9*3^o*w) hd upper hk
    · rw [upper_eq cp C]; ring
    · rw [upper_eq fp F]; simp only [pow_add]; ring
  · apply padded_arm (w:=3^s*w) hd lower hj
    · rw [E]; ring
    · rw [F]; simp only [pow_add]; ring

/-- Repeat the lower and upper loops independently before forming the square. -/
theorem contacts_repeated {d a w : ℤ} {j k p r o s H x c e f : ℕ}
    (hd : d%2=1) (lower : Returns d a j p o) (upper : Returns d (9*a-d) k r s)
    (n m : ℕ) (hj : j≤H) (hk : k≤H) (xp : 0<x) (cp : 0<c) (ep : 0<e) (fp : 0<f)
    (X : d*(x:ℤ)=a+2^(H+p*n+r*m)*w)
    (C : d*(c:ℤ)=a+2^(H+r*m)*3^(o*n)*w)
    (E : d*(e:ℤ)=a+2^(H+p*n)*3^(s*m)*w)
    (F : d*(f:ℤ)=a+2^H*3^(o*n+s*m)*w) : Contacts x c e f :=
  contacts hd (Row314RationalLoopPowers.repeated lower n) (Row314RationalLoopPowers.repeated upper m)
    hj hk xp cp ep fp X C E F

/-- The two singly contracted requests and the doubly contracted request
    prove the original comparison. The middle request is traversed backwards. -/
theorem Contacts.pay {x c e f : ℕ} {P : ℕ → Prop} (sq : Contacts x c e f)
    (inv : ∀ v, P v ↔ P (shortcutStep v)) (qc : Q P c) (qe : Q P e) (qf : Q P f) : Q P x :=
  (meet_labels inv sq.xc).trans (qc.trans ((meet_labels inv sq.cf).trans
    (qf.symm.trans ((meet_labels inv sq.ef).symm.trans (qe.trans (meet_labels inv sq.xe).symm)))))

/-- All three costs are compared to the same original caller. -/
theorem Contacts.buy {x c e f : ℕ} {P : ℕ → Prop} {W : ℕ → ℕ} (sq : Contacts x c e f)
    (inv : ∀ v, P v ↔ P (shortcutStep v)) (below : Below W P x)
    (cp : 0<c) (cu : c%9=1) (cc : W c<W x)
    (ep : 0<e) (eu : e%9=1) (ec : W e<W x)
    (fp : 0<f) (fu : f%9=1) (fc : W f<W x) : Q P x :=
  sq.pay inv (below c cp cu cc) (below e ep eu ec) (below f fp fu fc)

#print axioms contacts
#print axioms contacts_repeated
#print axioms Contacts.pay
#print axioms Contacts.buy
end CollatzConjecture.Row314RationalOrbitSquare
