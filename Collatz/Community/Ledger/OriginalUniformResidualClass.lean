import Collatz.Community.Ledger.OriginalExactClockRealization
import Collatz.Community.Ledger.OriginalSparseBlockResidues

/-! # A fourth-residual index in every fixed class, uniformly in the intercept

The binary cofactor needed after a live prefix may depend on the scale,
the affine offset and the prefix itself. Only the modulus is fixed.
-/
namespace CollatzConjecture.OriginalUniformResidualClass

open Finset Filter
open OriginalTwelveJointResidual (NoUpper)
open OriginalRowZeroTwelveShortPath (accepts)
open OriginalRowZeroLateCount (bad)
open WidePaidProgression (stride)
open WidePaidEnumeration (count)
open WidePaidDiophantine (CZRational23)
open private transient free from Collatz.Community.Ledger.OriginalRepeatingMeetingResidual
set_option Elab.async false

def Good (d m : ℕ) : Prop := ∀ A,2^(1000*m)≤A → A ≡ 10 [MOD 3^(10*m-1)] →
  ∀ a<d,∃ t<count m,t%d=a ∧ NoUpper (A+stride m*t) (2000*m)

theorem uniform (cz : CZRational23) (d : ℕ) (dp : 0<d) : ∀ᶠ m in atTop, Good d m := by
  classical
  filter_upwards [eventually_ge_atTop (33+d),OriginalTransientShortPath.scaled 10 89 (4*d)
    (by decide) (by decide) (by decide) transient free,OriginalRowZeroLateCount.scaled cz (4*d)] with m late short long
  intro A high near a small
  have ap : 0<A := (by positivity : 0<(2:ℕ)^(1000*m)).trans_le high
  have left:=short A high near
  have right:=long A ap
  let excluded:=accepts m A ∪ bad m A (count m)
  let good:=range (count m) \ excluded
  have sub : good⊆range (count m) := sdiff_subset
  have many : d≤count m := calc
    d ≤ m := by omega
    m ≤ 2^m := Nat.lt_two_pow_self.le
    _ ≤ 2^(200*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := WidePaidEnumeration.count_lower (by omega)
  have lost : count m-good.card≤(accepts m A).card+(bad m A (count m)).card := by
    have least:=le_card_sdiff excluded (range (count m))
    rw [card_range] at least
    change count m-excluded.card≤good.card at least
    have cap:=card_union_le (accepts m A) (bad m A (count m))
    change excluded.card≤_ at cap
    omega
  have loss : (2*d)*(count m-good.card)≤count m := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    calc 2*((2*d)*(count m-good.card))=(4*d)*(count m-good.card) := by ring
         _ ≤ (4*d)*((accepts m A).card+(bad m A (count m)).card) := Nat.mul_le_mul_left _ lost
         _ = (4*d)*(accepts m A).card+(4*d)*(bad m A (count m)).card := Nat.mul_add ..
         _ ≤ count m+count m := Nat.add_le_add left right
         _ = _ := by ring
  obtain ⟨t,row,phase⟩:=OriginalSparseBlockResidues.hit dp many small sub loss
  obtain ⟨inside,outside⟩:=mem_sdiff.mp row
  have rangeT:=mem_range.mp inside
  exact ⟨t,rangeT,phase,OriginalUpperWindowDensity.success_of_avoids (A:=fun _=>A) (by omega) rangeT
    (high.trans (Nat.le_add_right ..)) (fun h=>outside (mem_union_left _ h)) (fun h=>outside (mem_union_right _ h))⟩

#print axioms uniform
end CollatzConjecture.OriginalUniformResidualClass
