import Collatz.Ledger.PowerShiftPrefix
import Collatz.Ledger.GapTwoRationalRestart
import Collatz.Ledger.PowerPositivePair

/-!
# A variable shortening followed by an adjacent pair

At the shortened checkpoint the signed calculation can leave an
offset of one. First reduce a run of pairs at 1 and 2. A second
independently chosen valuation lets the two reduced values meet.
-/
namespace CollatzConjecture.PowerShiftContact
open PowerPairTransfer (Inv)
open PowerLeftRay (iterate)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open Row314TowerZero (zero_line minus_line)
open WalletBottomFork (adjacent)
open PowerShiftPrefix (Start)
open PowerSixBand (First)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {z a w v b j h d r x k n q : ℕ} {C : ℤ}

def Neighbors (z : ℕ) :=
  ∃ j b w a v, z=1+4^j*b ∧ 1+3^j*b=2*w ∧ w+1=2^a*v ∧ (3^a*v)%4=3

theorem even (i : Inv P) (e : w+1=2^a*v) (g : (3^a*v)%4=3) :
    P (2*w) ↔ P (2*w+1) := by
  have p : 0 < v := by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at e
    omega
  rw [halves i w,turn i (x:=2*w+1) (y:=3*w+2) (by omega) (by omega)]
  have l : w=2^a*v-1 := by omega
  have u : 3*w+2=2^a*(3*v)-1 := by
    rw [mul_left_comm];omega
  conv => lhs;rw [l,minus_line i a v p]
  rw [u,minus_line i a (3*v) (by omega),mul_left_comm (3^a) 3 v]
  exact adjacent i g

theorem Neighbors.agree (g : Neighbors z) (i : Inv P) : P z ↔ P (z+1) := by
  obtain ⟨j,b,w,a,v,rfl,k,e,u⟩:=g
  rw [show 1+4^j*b+1=2+4^j*b by omega,PowerRayUniversal.transport i,
    PowerPositivePair.two i,k,show 2+3^j*b=2*w+1 by omega]
  exact even i e u

/-- Test based only on a finite word and its signed rational control. -/
def Match (h r d z q : ℕ) :=
  ∃ (n k : ℕ) (C : ℤ),
    shortcutStep^[n] (3^h*r-1)=z ∧
    (2:ℤ)^n*(z:ℤ)=3^(h+k)*(r:ℤ)+C ∧
    (let D:=(3:ℤ)^(k+d)
     (shortcutRationalNumeratorStep D)^[n] (-D-C)=D*q ∧
     shortcutRationalOddCount D n (-D-C)=k+d)

theorem shifted (l : d ≤ h) (p : 0 < r)
    (e : (2:ℤ)^n*(z:ℤ)=3^(h+k)*(r:ℤ)+C)
    (u : let D:=(3:ℤ)^(k+d)
         (shortcutRationalNumeratorStep D)^[n] (-D-C)=D*q ∧
         shortcutRationalOddCount D n (-D-C)=k+d) :
    shortcutStep^[n+(h-d)] (2^(h-d)*r-1)=z+q := by
  have y:=shortcut_pureOddRestart_scaledCheckpoint l p e
  dsimp only at y u
  rw [u.1,u.2] at y
  have g : (3:ℤ)^(k+d)*(shortcutStep^[n+(h-d)] (2^(h-d)*r-1):ℤ)=
      (3:ℤ)^(k+d)*((z+q:ℕ):ℤ) := by
    rw [y]
    push_cast
    ring
  exact_mod_cast (mul_left_cancel₀ (by positivity : (3:ℤ)^(k+d)≠0) g)

theorem Match.compare (g : Match h r d z q) (i : Inv P) (l : d ≤ h) (p : 0 < r) :
    (P (2^h*r-1) ↔ P (2^(h-d)*r-1)) ↔ (P z ↔ P (z+q)) := by
  obtain ⟨n,k,C,a,e,b⟩:=g
  have w:=shifted l p e b
  rw [minus_line i h r p,iterate i n (3^h*r-1),a,
    iterate i (n+(h-d)) (2^(h-d)*r-1),w]

def Contact (h r d : ℕ) :=
  ∃ z, Match h r d z 0 ∨ (Match h r d z 1 ∧ Neighbors z)

theorem Contact.agree (g : Contact h r d) (i : Inv P) (l : d ≤ h) (p : 0 < r) :
    P (2^h*r-1) ↔ P (2^(h-d)*r-1) := by
  rcases g with ⟨z,a|⟨a,b⟩⟩
  · exact (a.compare i l p).mpr Iff.rfl
  exact (a.compare i l p).mpr (b.agree i)

theorem Contact.smaller (g : Contact h r d) (i : Inv P) (p : 0 < r)
    (o : 0 < d) (l : d ≤ h) (u : 1 < 2^(h-d)*r) :
    ¬First P (2^h*r-1) := by
  intro f
  have w:=Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : h-d < h)) p
  exact f.missing ((g.agree i l p).mpr (f.earlier _ (by omega) (by omega)))

theorem Contact.pay (g : Contact h r d) (s : Start P x) (e : 2^h*r=27*x+1)
    (p : 0 < r) (m : 9 ≤ d) (l : d ≤ h) (u : 1 < 2^(h-d)*r) : P (27*x) := by
  rw [show 27*x=2^h*r-1 by omega]
  apply (g.agree s.inv l p).mpr
  refine s.all m ?_ u
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l,e]

#print axioms even
#print axioms Neighbors.agree
#print axioms shifted
#print axioms Match.compare
#print axioms Contact.agree
#print axioms Contact.smaller
#print axioms Contact.pay
end CollatzConjecture.PowerShiftContact
