import Collatz.Community.Ledger.OriginalRowZeroTemplateBlock

/-! # Physical blocks with a variable-length binary address

The fixed wide stride leaves 1000m+109 dyadic digits to allocate
between a prescribed source prefix and its later odd run. The prefix
length may grow linearly with the scale. -/
namespace CollatzConjecture.OriginalVariableBinaryTerminalBlock

open Function FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private block_bound from Collatz.Community.Ledger.OriginalRowZeroTemplateBlock
local notation "T" => shortcutStep
set_option Elab.async false

theorem arrange (f b a m : ℕ) (bp : 0<b) (small : b<2^f) (scale : 10 ≤ m) (room : f ≤ 1000*m+109) :
    ∃ A, 2^(1000*m) ≤ A ∧ A ≡ a [MOD 3^(10*m-1)] ∧
    ∀ t<count m, let Z:=A+stride m*t
      Z<2^(1251*m) ∧ Z ≡ b [MOD 2^f] ∧ Z ≡ a [MOD 3^(10*m-1)] ∧
      2^(1000*m+109-f)∣T^[f+2] (rowSource Z)+1 := by
  let M:=3^(10*m-1)
  let L:=1000*m+109-f
  let q:=2^(f+2)*M
  have mp : 0<M := by dsimp only [M];positivity
  have lp : f+L=1000*m+109 := by dsimp only [L];omega
  have cop : M.Coprime (2^f) := (by decide : Nat.Coprime 3 2).pow ..
  obtain ⟨r,rs,sel⟩:=linear_class (b:=b) (t:=a) mp cop
  have near:=(sel r).mpr (Nat.ModEq.refl _)
  let B (s : ℕ):=b+2^f*(r+M*s)
  let N:=rowSource (B 0)
  have line (s : ℕ) : B s=B 0+(2^f*M)*s := by dsimp only [B];ring
  have src (s : ℕ) : rowSource (B s)=N+q*s := by
    dsimp only [N,q];rw [line]
    have base : 0<4*B 0 := by dsimp only [B];positivity
    have ord : 4*((2^f*M)*s)=2^(f+2)*M*s := by rw [pow_add];ring
    unfold rowSource;rw [Nat.mul_add,ord];omega
  have start : N<2*q := by
    have one : B 0<2^f*M := calc
      _ = b+2^f*r := by simp [B]
      _ < 2^f+2^f*r := Nat.add_lt_add_right small _
      _ = 2^f*(r+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rs
    have lim : 4*(2^f*M)=q := by dsimp only [q];rw [pow_add];ring
    have less:=Nat.mul_lt_mul_of_pos_left one (by decide : 0<4)
    rw [lim] at less;dsimp only [N,rowSource];omega
  obtain ⟨l,lo,hi,tail⟩:=bounded_odd_lift N q (f+2) M L rfl (by dsimp only [M];exact (by decide : Odd (3:ℕ)).pow)
  have large : 2^(1000*m) ≤ B l := calc
    _ ≤ 2^(f+L) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^f*2^L := pow_add ..
    _ ≤ 2^f*l := Nat.mul_le_mul_left _ lo
    _ ≤ 2^f*(M*l) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ mp)
    _ ≤ B l := by rw [line,←Nat.mul_assoc];exact Nat.le_add_left ..
  have address (s : ℕ) : B s ≡ a [MOD M] := by
    rw [line,show 2^f*M*s=M*(2^f*s) by ring]
    apply (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).trans
    simpa [B] using near
  have shift : (2^f*M)*2^L=stride m := by unfold stride;rw [←lp,pow_add];dsimp only [M];ring
  have period : q*2^L=4*stride m := by rw [←shift];dsimp only [q];rw [pow_add];ring
  refine ⟨B l,large,address l,?_⟩
  intro t ht
  let s:=l+2^L*t
  have phys : B l+stride m*t=B s := by dsimp only [s];rw [line,line,←shift];ring
  rw [phys]
  have maxval : rowSource (B s)<2^(1251*m) := (src s).trans_lt (block_bound (by omega) start period hi ht)
  refine ⟨(by unfold rowSource at maxval;omega),Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl,address s,?_⟩
  rw [src]
  have split : N+q*s=(N+q*l)+2^(f+2)*(2^L*(M*t)) := by dsimp only [s,q];ring
  rw [split,shortcutIterate_add_pow]
  have div : 2^L∣shortcutSlope (f+2) (N+q*l)*(2^L*(M*t)) := (dvd_mul_right ..).mul_left _
  rw [show T^[f+2] (N+q*l)+shortcutSlope (f+2) (N+q*l)*(2^L*(M*t))+1=
      (T^[f+2] (N+q*l)+1)+shortcutSlope (f+2) (N+q*l)*(2^L*(M*t)) by omega]
  exact dvd_add tail div

#print axioms arrange
end CollatzConjecture.OriginalVariableBinaryTerminalBlock
