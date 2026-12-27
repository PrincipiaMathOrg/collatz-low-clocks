import Collatz.Ledger.PowerPairedCrest
import Collatz.Ledger.SignedFiveThreeHalving
import Collatz.Ledger.SignedFiveDeepExit
import Collatz.Ledger.SignedExitOddRelocation

/-!
# One doubled input for every long odd run at the two-halving exit

At the end of the complete negative five periods, the negative seven
periods supply one neighbour. One more step from the doubled parameter
supplies the other. The choice of clock uses the full next odd run.
-/
namespace CollatzConjecture.PowerPairedEcho
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerPairedSlide (half)
open PowerLeftRay (iterate)
open Row314TowerZero (zero_line minus_line)
open private shortExit_minusSeven_periods shortExit_doubledLift_visitor from
  Collatz.Ledger.SignedFiveThreeHalving
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {N m u h a b p e r R L i j s : ℕ}

theorem transport (f : Inv P) (z : shortcutStep^[i] m = shortcutStep^[j] s) (v : P s) :
    P m := (iterate f i m).mpr (z.symm ▸ (iterate f j s).mp v)

theorem neighbours (f : Inv P) (c : N%16=1) (g : 1<N)
    (l : P (N-7)) (v : P (2*N-5)) : P (N-5) := by
  have lo : P ((N-5)/4/2) := by
    have h₁ := (half f (a:=N-7) (n:=N/2-3) (by omega)).mp l
    have h₂ := (turn f (x:=N/2-3) (y:=12*(N/16)-4) (by omega) (by omega)).mp h₁
    have h₃ := (half f (a:=12*(N/16)-4) (n:=6*(N/16)-2) (by omega)).mp h₂
    have h₄ := (half f (a:=6*(N/16)-2) (n:=3*(N/16)-1) (by omega)).mp h₃
    exact (turn f (by omega) (by omega)).mpr h₄
  have hi : P (2*((N-5)/4)+1) := by
    have h₁ := (turn f (x:=2*N-5) (y:=3*N-7) (by omega) (by omega)).mp v
    have h₂ := (half f (a:=3*N-7) (n:=24*(N/16)-2) (by omega)).mp h₁
    have h₃ := (half f (a:=24*(N/16)-2) (n:=12*(N/16)-1) (by omega)).mp h₂
    exact (turn f (by omega) (by omega)).mpr h₃
  apply (half f (a:=N-5) (n:=(N-5)/2) (by omega)).mpr
  apply (half f (a:=(N-5)/2) (n:=(N-5)/4) (by omega)).mpr
  rcases PowerSixTriple.triple f (m:=(N-5)/4) (by omega) with h|h
  · exact h.mpr lo
  exact h.mpr hi

theorem echo (f : Inv P) (d : 0<h) (t : 0<u) (g : m+5=2^(3*h)*u)
    (c : (3^(2*h)*u)%16=1) (l : P (m-2)) (v : P (2*m+5)) : P m := by
  have hi : 1 < 3^(2*h)*u :=
    lt_of_lt_of_le (one_lt_pow₀ (by decide : (1:ℕ)<3) (by omega : 2*h≠0))
      (Nat.le_mul_of_pos_right _ t)
  have w₁ := shortExit_minusSeven_periods h u t
  have w₂ := shortcut_signedFive_periods_of_positive d (by omega : 0<2*u)
  have w₃ := shortcut_signedFive_periods_of_positive d t
  rw [←g,show m+5-7=m-2 by omega] at w₁
  rw [mul_left_comm,←g,show 2*(m+5)-5=2*m+5 by omega,mul_left_comm] at w₂
  rw [←g,Nat.add_sub_cancel] at w₃
  apply (iterate f (3*h) m).mpr
  rw [w₃]
  apply neighbours f c hi
  · rw [←w₁]
    exact (iterate f _ _).mp l
  rw [←w₂]
  exact (iterate f _ _).mp v

/-- The inverse word is O^b E^r O^p E^e. Both divisibilities and
    the strict purchase are checked at the actual doubled endpoint. -/
theorem visitor (f : Inv P) (hr : 0<R) (hl : 0<L)
    (left : 3^b*R=2^r*(2^p*L-1)+1) (right : 3^p*L=2^e*(2*m+5)+1)
    (paid : P (2^b*R-1)) : P (2*m+5) := by
  have l := (minus_line f b R hr).mp paid
  rw [left,Nat.add_sub_cancel] at l
  have h := (minus_line f p L hl).mp ((zero_line f _ _).mp l)
  rw [right,Nat.add_sub_cancel] at h
  exact (zero_line f _ _).mp h

theorem paid43 (f : Inv P) (t : First P m) (c : m%729=43) : P (2*m+5) := by
  obtain ⟨x,h,g,z⟩ := shortExit_doubledLift_visitor c
  rw [←z]
  exact (iterate f _ _).mp (t.earlier _ h g)

theorem four (f : Inv P) (t : First P m) (d : 2≤h) (p : 0<u)
    (g : m+5=2^(3*h)*u) (c : (3^(2*h)*u)%32=21) : False := by
  let N := 3^(2*h)*u
  change N%32=21 at c
  have a : 0<2^(2*h)*u := by positivity
  have q : 4*(2^(2*h)*u) ≤ m+5 := by
    rw [g,←mul_assoc,show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have x : 16≤2^(2*h)*u :=
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4≤2*h)).trans
      (Nat.le_mul_of_pos_right _ p)
  have l : P (N-1) := (minus_line f (2*h) u p).mp (t.earlier _ (by omega) (by omega))
  have z : shortcutStep^[5] (N-5) = shortcutStep^[5] (N-1) := by
    obtain ⟨s,_,r,_⟩ := shortcut_signedExit_oddRelocation 2 (N/32)
    rw [show N-5=2^(2+2)*(2*(N/32)+1) by norm_num;omega,
      show N-1=2^(2+2)*(2*(N/32)+1)+2^2 by norm_num;omega]
    exact s.trans r.symm
  have w : shortcutStep^[3*h] m = N-5 := by
    rw [show m=2^(3*h)*u-5 by omega]
    exact shortcut_signedFive_periods_of_positive (by omega) p
  exact t.missing ((iterate f (3*h) m).mpr (w.symm ▸ transport f z l))

/-- The first failure can survive the full 1 mod 4 cofactor sector
    only at the long two-halving exit with an unpaid doubled input. -/
theorem residual (f : Inv P) (t : First P m) (d : 2≤h) (p : 0<u)
    (g : m+5=2^(3*h)*u) (c : (3^(2*h)*u)%4=1) :
    (3^(2*h)*u)%16=1 ∧ ¬P (2*m+5) := by
  have sz := t.high
  have eq : 2^(3*h)*u-5=m := by omega
  have go (y i j : ℕ) (a : 0<y) (b : y < m)
      (e : shortcutStep^[i] (2^(3*h)*u-5)=shortcutStep^[j] y) : False := by
    rw [eq] at e
    exact t.missing (transport f e (t.earlier _ a b))
  rcases (show (3^(2*h)*u)%16=1 ∨ (3^(2*h)*u)%16=9 ∨
      (3^(2*h)*u)%16=13 ∨ (3^(2*h)*u)%32=21 ∨ (3^(2*h)*u)%32=5 by omega)
    with r|r|r|r|r
  · have hi : 8≤2^(3*h)*u :=
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤3*h)).trans
        (Nat.le_mul_of_pos_right _ p)
    exact ⟨r,fun a => t.missing (echo f (by omega) p g r
      (t.earlier _ (by omega) (by omega)) a)⟩
  · obtain ⟨y,i,j,a,b,e⟩ := signedFive_twoHalvingSingleOdd_smallerVisitor
      (q:=h) (by omega) p r
    exact (go y i j a (by omega) e).elim
  · obtain ⟨y,i,j,a,b,e⟩ := signedFive_threeHalving_smallerVisitor
      (i:=h) (m:=u) (by omega) r
    exact (go y i j a (by omega) e).elim
  · exact (four f t d p g r).elim
  obtain ⟨n,hn⟩ : ∃ n, h=n+2 := ⟨h-2,by omega⟩
  subst h
  obtain ⟨y,a,_,_,b,e⟩ := signedFive_deepEvenExit_smallerVisitor (n:=n) p r
  exact (go y _ _ a (by omega) e).elim

#print axioms transport
#print axioms neighbours
#print axioms echo
#print axioms visitor
#print axioms paid43
#print axioms four
#print axioms residual
end CollatzConjecture.PowerPairedEcho
