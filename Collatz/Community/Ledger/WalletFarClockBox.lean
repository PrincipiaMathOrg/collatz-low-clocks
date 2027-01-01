import Mathlib.Tactic
namespace CollatzConjecture.WalletFarClockBox
def Bounds (q e l u:ℕ):Prop:=l*2^e≤3^q ∧ 3^q≤u*2^e
theorem step {q e l u b s l' u':ℕ} (old:Bounds q e l u)
    (low:l'*2^s≤3^b*l*l) (up:3^b*u*u≤u'*2^s):Bounds (q+q+b) (e+e+s) l' u':=by
  obtain ⟨left,right⟩:=old
  have lo:=Nat.mul_le_mul_left (3^b) (Nat.mul_le_mul left left)
  have hi:=Nat.mul_le_mul_left (3^b) (Nat.mul_le_mul right right)
  constructor
  · calc
      _=(l'*2^s)*(2^e*2^e):=by rw [pow_add,pow_add];ring
      _≤(3^b*l*l)*(2^e*2^e):=Nat.mul_le_mul_right _ low
      _=3^b*((l*2^e)*(l*2^e)):=by ring
      _≤_:=by simpa only [pow_add] using (show 3^b*((l*2^e)*(l*2^e))≤3^(q+q+b) by rw [pow_add,pow_add];linear_combination lo)
  · calc
      _≤3^b*((u*2^e)*(u*2^e)):=by rw [pow_add,pow_add];linear_combination hi
      _=(3^b*u*u)*(2^e*2^e):=by ring
      _≤(u'*2^s)*(2^e*2^e):=Nat.mul_le_mul_right _ up
      _=_:=by rw [pow_add,pow_add];ring
theorem lower {q e l u p a b:ℕ} (old:Bounds q e l u) (le:e≤p)
    (hit:a*2^(p-e)<b*l):a*2^p<b*3^q:=by
  have eq:p=(p-e)+e:=by omega
  calc
    _=(a*2^(p-e))*2^e:=by nth_rw 1 [eq];rw [pow_add];ring
    _<(b*l)*2^e:=Nat.mul_lt_mul_of_pos_right hit (by positivity)
    _≤b*3^q:=by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left b old.1
theorem upper {q e l u p a b:ℕ} (old:Bounds q e l u) (le:e≤p)
    (hit:b*u<a*2^(p-e)):b*3^q<a*2^p:=by
  have eq:p=(p-e)+e:=by omega
  calc
    _≤(b*u)*2^e:=by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left b old.2
    _<(a*2^(p-e))*2^e:=Nat.mul_lt_mul_of_pos_right hit (by positivity)
    _=_:=by nth_rw 2 [eq];rw [pow_add];ring
def Above (q p a b:ℕ):Prop:=a*2^p<b*3^q
def Below (q p a b:ℕ):Prop:=b*3^q<a*2^p
theorem origin:Bounds 0 0 1 1:=by unfold Bounds;decide
theorem above {q e l u p a b:ℕ} (old:Bounds q e l u) (le:e≤p)
    (hit:a*2^(p-e)<b*l):Above q p a b:=lower old le hit
theorem below {q e l u p a b:ℕ} (old:Bounds q e l u) (le:e≤p)
    (hit:b*u<a*2^(p-e)):Below q p a b:=upper old le hit
attribute [irreducible] Bounds Above Below
#print axioms step
end CollatzConjecture.WalletFarClockBox
