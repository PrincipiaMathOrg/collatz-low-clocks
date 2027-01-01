import Collatz.Ledger.PowerInteriorWord

/-!
# A meeting after changing both the word and the clock

N starts with a run of h odds and its exit has D-2 final halvings.
The test on D does not look ahead at any further step of the orbit.
-/
namespace CollatzConjecture.PowerInterior
open private shortcutIterate_shortExit_halve from Collatz.Ledger.GapTwoRationalRestart
open PowerPairTransfer (Inv)
open PowerLeftRay (iterate)
set_option maxHeartbeats 4300000
set_option maxRecDepth 65000

variable {N C k l e q y h r D : ℕ} {P : ℕ → Prop}

def Budget (C b e h D : ℕ) :=
  C*2^(b+e)*3^(h+1) ≤ 3^b*2^(D+h)

structure Rise (N h r D y : ℕ) : Prop where
  high : 0<h
  scale : 0<r
  width : 2≤D
  start : N+1=2^h*r
  endpt : 3^(h+1)*r=1+2^D*y

structure Test (N C h r D y k l e q : ℕ) : Prop where
  rise : Rise N h r D y
  pay : 0<C
  pos : 0<k
  offpos : 0<q
  offset : Offset l e q
  count : k+l≤h+1
  phase : 3^(k+l) ∣ 2^(e+l)+q*2^D
  price : Budget C (k+l) e h D

def Pattern (C N : ℕ) :=
  ∃ h r D y k l e q, Test N C h r D y k l e q

def Drop (C N : ℕ) :=
  ∃ u i j, 0<u ∧ C*u<N ∧ shortcutStep^[i] u=shortcutStep^[j] N

theorem Rise.exit (g : Rise N h r D y) :
    shortcutStep^[h+2] N=2^(D-2)*y := by
  have p := g.endpt
  rw [pow_succ',mul_assoc,show 2^D=4*2^(D-2) by
    rw [← show (2:ℕ)^2=4 by decide,← pow_add, Nat.add_sub_of_le g.width],mul_assoc 4] at p
  have e : N=2^h*r-1 := by rw [← g.start,Nat.add_sub_cancel]
  rw [e,add_comm h,Function.iterate_add_apply,adaptive_odd_shift _ _ g.scale]
  exact PowerShiftContact.exit p

theorem Rise.arrive (g : Rise N h r D y) : shortcutStep^[h+D] N=y := by
  have w:=g.width
  rw [show h+D=(D-2)+(h+2) by omega,Function.iterate_add_apply,g.exit,
    shortcutIterate_shortExit_halve]

theorem Test.allow (g : Test N C h r D y k l e q) :
    C*2^(k+l+e)*y ≤ 3^(k+l)*(N+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^D by positivity)
  calc
    _ = C*2^(k+l+e)*(2^D*y) := by ring
    _ ≤ C*2^(k+l+e)*(3^(h+1)*r) := Nat.mul_le_mul_left _ (by rw [g.rise.endpt]; omega)
    _ = C*2^(k+l+e)*3^(h+1)*r := by ring
    _ ≤ 3^(k+l)*2^(D+h)*r := Nat.mul_le_mul_right _ g.price
    _ = _ := by rw [g.rise.start,pow_add 2 D h]; ring

theorem smaller {b u : ℕ} (p : 0<C) (f : 3^b*(u+1)<2^(b+e)*y)
    (h : C*2^(b+e)*y ≤ 3^b*(N+1)) : C*u<N := by
  have w : C*(u+1) < N+1 := by
    suffices z : 3^b*(C*(u+1))<3^b*(N+1) from Nat.lt_of_mul_lt_mul_left z
    calc
      _ = C*(3^b*(u+1)) := by ring
      _ < C*(2^(b+e)*y) := Nat.mul_lt_mul_of_pos_left f p
      _ ≤ _ := by rw [← mul_assoc]; exact h
  rw [mul_add,mul_one] at w
  omega

theorem Test.meet (g : Test N C h r D y k l e q) :
    ∃ u, 0<u ∧ C*u<N ∧ shortcutStep^[k+l+e] u=y ∧ shortcutStep^[h+D] N=y := by
  obtain ⟨u,p,s,t⟩:=word g.pos g.offpos g.offset (residue g.phase g.count g.rise.endpt)
  exact ⟨u,p,smaller g.pay s g.allow,t,g.rise.arrive⟩

theorem Pattern.drop (p : Pattern C N) : Drop C N := by
  obtain ⟨h,r,D,y,k,l,e,q,g⟩:=p
  obtain ⟨u,w,s,t,j⟩:=g.meet
  exact ⟨u,k+l+e,h+D,w,s,t.trans j.symm⟩

theorem Drop.transfer (g : Drop C N) (i : Inv P) (f : ∀ u, 0<u → C*u<N → P u) : P N := by
  obtain ⟨u,a,b,p,s,t⟩:=g
  exact (iterate i b N).mpr (t ▸ (iterate i a u).mp (f u p s) : P (shortcutStep^[b] N))

theorem excluded (f : PowerSixBand.First P N) (i : Inv P) : ¬Pattern 1 N := by
  intro p
  exact f.missing (p.drop.transfer i (fun u w s => f.earlier u w (by omega)))

#print axioms Rise.exit
#print axioms Rise.arrive
#print axioms Test.allow
#print axioms smaller
#print axioms Test.meet
#print axioms Pattern.drop
#print axioms Drop.transfer
#print axioms excluded
end CollatzConjecture.PowerInterior
