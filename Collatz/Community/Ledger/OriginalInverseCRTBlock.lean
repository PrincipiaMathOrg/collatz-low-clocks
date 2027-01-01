import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
namespace CollatzConjecture.OriginalInverseCRTBlock
open Finset
private theorem cop (H : ℕ) : (2^H).Coprime (3^H) :=
  ((by decide : (2:ℕ).Coprime 3).pow_left H).pow_right H
def sample (H lo a t : ℕ) := lo+((Nat.chineseRemainder (cop H) a t).val+6^H-lo%6^H)%6^H

theorem entry (H lo a t : ℕ) : lo≤sample H lo a t ∧ sample H lo a t<lo+6^H ∧
    sample H lo a t ≡ a [MOD 2^H] ∧ sample H lo a t ≡ t [MOD 3^H] :=by
  let z:=Nat.chineseRemainder (cop H) a t
  let M:=6^H
  have pos : 0<M :=by dsimp [M];positivity
  have h:=Nat.mod_lt lo pos
  have cancel : lo%M+(z.val+M-lo%M)=z.val+M :=by omega
  have same : sample H lo a t ≡ z.val [MOD M] :=by
    change (lo+(z.val+M-lo%M)%M)%M=z.val%M
    calc
      _ = (lo%M+(z.val+M-lo%M))%M :=by simp [Nat.add_mod]
      _ = _ :=by rw [cancel,Nat.add_mod_right]
  have dv2 : 2^H∣M :=⟨3^H,by dsimp [M];rw [←mul_pow];rfl⟩
  have dv3 : 3^H∣M :=⟨2^H,by dsimp [M];rw [←mul_pow];rfl⟩
  refine ⟨by unfold sample;omega,?_,(same.of_dvd dv2).trans z.prop.1,(same.of_dvd dv3).trans z.prop.2⟩
  exact Nat.add_lt_add_left (Nat.mod_lt _ pos) _

theorem population {H : ℕ} (lo a : ℕ) (phases : Finset ℕ) (bounded : ∀ t∈phases,t<3^H) :
    ∃ block : Finset ℕ,block.card=phases.card ∧
      ∀ v∈block,lo≤v ∧ v<lo+6^H ∧ v ≡ a [MOD 2^H] ∧ v%3^H∈phases :=by
  refine ⟨phases.image (sample H lo a),?_,?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy eq
    have tx:=(entry H lo a x).2.2.2
    have ty:=(entry H lo a y).2.2.2
    rw [eq] at tx
    have t : x%3^H=y%3^H :=tx.symm.trans ty
    simpa only [Nat.mod_eq_of_lt (bounded _ hx),Nat.mod_eq_of_lt (bounded _ hy)] using t
  · intro v hv
    obtain ⟨r,has,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨l,h,b,t⟩:=entry H lo a r
    have eq : sample H lo a r%3^H=r%3^H:=t
    rw [Nat.mod_eq_of_lt (bounded _ has)] at eq
    exact ⟨l,h,b,by rw [eq];exact has⟩
#print axioms population
end CollatzConjecture.OriginalInverseCRTBlock
