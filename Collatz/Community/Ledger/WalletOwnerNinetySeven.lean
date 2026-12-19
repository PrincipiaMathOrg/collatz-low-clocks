import Collatz.Community.Ledger.WalletGlobalFloorCore
namespace CollatzConjecture.WalletOwnerNinetySeven
open WalletGlobalFloorFamily (candidate)
open WalletPortPumpWords (arm shape rhs Arm)
open WalletChartNaturalPorts (forward)
open WalletLadderWords (up)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def owner (n : ℕ) := 370+2592*n
def pole (n : ℕ) := 2339+16384*n
def site (n : ℕ) := 3142+24576*n
theorem identities (n : ℕ) :
    16*owner (site n)+2 = 9*WalletGlobalFloorFamily.B (50274+393216*n) ∧
    512*owner n+19=81*pole n ∧
    pole (site n)=WalletGlobalFloorFamily.U (50274+393216*n) := by
  unfold owner pole site WalletGlobalFloorFamily.B WalletGlobalFloorFamily.U
  constructor
  · ring
  constructor <;> ring

theorem receiver (n : ℕ) : shortcutStep^[4] (owner n)=209+1458*n ∧
    shortcutStep^[5] (up (owner n))=2810+19683*n := by
  have lo : owner n=370+2^4*(162*n) := by unfold owner; ring
  have hi : up (owner n)=3329+2^5*(729*n) := by unfold owner up; omega
  rw [hi,lo,WalletDifferentSeeds.lift (z:=209) (by decide +kernel) (o:=2) (by decide +kernel),
      WalletDifferentSeeds.lift (z:=2810) (by decide +kernel) (o:=3) (by decide +kernel)]
  constructor <;> ring

private def loA : Arm := ⟨46,5,189459⟩
private def hiA : Arm := ⟨41,5,7017⟩
theorem contact {e n u : ℕ} (reg : pole n=3^(44+e)*u) :
    shortcutStep^[112+e] (candidate e u)=shortcutStep^[5] (up (owner n)) ∧
    shortcutStep^[111+e] (up (candidate e u))=shortcutStep^[4] (owner n) := by
  have pos : 0<u := by apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.mul_zero] at reg; unfold pole at reg; omega
  have L : shape 98 14 loA (1-980269262) 2811=true := by decide +kernel
  have H : shape 98 13 hiA (-9*980269262) 210=true := by decide +kernel
  have r : (candidate e u:ℤ)+980269262=9*2^(98+e)*(u:ℤ) := by exact_mod_cast (WalletGlobalFloorFamily.start e pos).2
  have lo := arm L (m:=e) (u:=u) (R:=n) (α:=9) (S:=19683) (X:=(candidate e u:ℤ)+1)
    (by linear_combination r) (by change 3^(e+46+5)*9*u=3^5*189459+2^14*19683*n
                                  unfold pole at reg
                                  symm; linear_combination (3:ℕ)^9*reg)
  have pp : 0<candidate e u := (WalletGlobalFloorFamily.start e pos).1
  have hi := arm H (m:=e) (u:=u) (R:=n) (α:=81) (S:=1458) (X:=(up (candidate e u):ℤ)+1)
    (by unfold up; rw [Nat.cast_sub (by omega : 1≤9*candidate e u)]; push_cast; linear_combination 9*r)
    (by change 3^(e+41+5)*81*u=3^5*7017+2^13*1458*n
        unfold pole at reg; symm; linear_combination (3:ℕ)^6*reg)
  obtain ⟨a,b⟩ := receiver n
  rw [a,b]
  have el := forward lo
  have eh := forward hi
  rw [show 98+e+14=112+e by omega] at el
  rw [show 98+e+13=111+e by omega] at eh
  constructor <;> omega

private theorem seven (n : ℕ) : pole n ≤ 7*owner n := by
  unfold pole owner
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right n (by decide))

theorem budget {w g e n u : ℕ} (base : 7*9*2^(98+g) ≤ w*3^(44+g))
    (depth : g≤e) (reg : pole n=3^(44+e)*u) : candidate e u<w*owner n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le depth
  have scale : 7*9*2^(98+(g+k)) ≤ w*3^(44+(g+k)) := by
    calc
      _=(7*9*2^(98+g))*2^k := by ring
      _≤(w*3^(44+g))*3^k := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) _)
      _=_ := by ring
  have pu : 0<u := by apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.mul_zero] at reg; unfold pole at reg; omega
  have start := (WalletGlobalFloorFamily.start (g+k) pu).2
  have cheap : 7*(candidate (g+k) u+980269262) ≤ w*pole n := by
    rw [start,reg]
    convert Nat.mul_le_mul_right u scale using 1 <;> ring
  have fin : w*pole n ≤ 7*(w*owner n) := by
    rw [show 7*(w*owner n)=w*(7*owner n) by ring]
    exact Nat.mul_le_mul_left w (seven n)
  apply (Nat.mul_lt_mul_left (by decide : 0<7)).mp
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right (by decide : 0<980269262)) (by decide : 0<7)).trans_le (cheap.trans fin)

theorem middle {e n u : ℕ} (reg : pole n=3^(44+e)*u) : candidate e u<2^65*owner n :=
  budget (g:=0) (by decide +kernel) (by omega) reg

theorem unit {e n u : ℕ} (dep : 59≤e) (reg : pole n=3^(44+e)*u) : candidate e u<owner n := by
  simpa using budget (w:=1) (g:=59) (by decide +kernel) dep reg

theorem native {O e u : ℕ} (cls : O%32=18) (reg : 512*O+19=3^(48+e)*u) :
    shortcutStep^[112+e] (candidate e u)=shortcutStep^[5] (up O) ∧
    shortcutStep^[111+e] (up (candidate e u))=shortcutStep^[4] O ∧
    candidate e u<2^65*O ∧ (59≤e → candidate e u<O) := by
  have div : 512*O+19=81*(3^(44+e)*u) := by rw [reg];ring
  have mod : O%2592=370 := by omega
  let n := O/2592
  have eq : O=owner n := by unfold owner n; omega
  have h : pole n=3^(44+e)*u := by
    have phys := (identities n).2.1
    rw [←eq] at phys
    omega
  rw [eq]
  obtain ⟨lo,hi⟩ := contact h
  exact ⟨lo,hi,middle h,fun dep=>unit dep h⟩

#print axioms native
#print axioms contact
#print axioms middle
#print axioms unit
end CollatzConjecture.WalletOwnerNinetySeven
