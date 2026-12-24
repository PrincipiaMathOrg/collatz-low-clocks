import Collatz.Community.Ledger.Row314Raw53WindowReceipt
import Collatz.Community.Ledger.Row314Raw53WindowWallet000
import Collatz.Community.Ledger.HeightOneE4TensorPort

namespace CollatzConjecture.Row314SuffixUnitReceipt
open Function Row314Raw53WindowReceipt
open Row314RegisteredCarryCharts (source buyer)
open Row314DirectAffineCoupons (val)
open Row314SignedCarryBuyer (Sign Crest)

structure Coupon where
  residue : ℕ
  depth : ℕ
  donorIndex : ℕ
  donorStride : ℕ
  clock : ℕ
  crossed : Bool

def entry (c : Coupon) : Entry :=
  let d := (797778226+3057647616*c.donorIndex,3057647616*c.donorStride)
  .floor c.residue (3^c.depth) d c.clock c.crossed .minus
    (subray d 797778226 3057647616 c.donorIndex c.donorStride rfl rfl Row314Raw53WindowStock.wallet1)

def verified (c : Coupon) : Bool := decide (c.residue < 3^c.depth) && checked (entry c)

def reads (c : Coupon) (s : ℕ) : Prop :=
  padicValRat 3 (HeightOneE4TensorPort.charge (3^c.depth+s-c.residue) c.depth) ≤ 0

theorem reads_iff (c : Coupon) (ok : verified c = true) (s : ℕ) :
    reads c s ↔ ∃ k : ℕ, s=c.residue+3^c.depth*k := by
  have hr : c.residue < 3^c.depth := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  unfold reads
  rw [HeightOneE4TensorPort.charge_selects _ _ (by omega)]
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => rw [Nat.mul_zero] at h; omega
    | succ k => rw [Nat.mul_succ] at h; exact ⟨k,by omega⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k+1,?_⟩
    rw [Nat.mul_succ]
    omega

theorem original (c : Coupon) (ok : verified c = true) (s : ℕ) (readout : reads c s)
    (crest : Crest (shortcutStep^[24] (9*val source s-1)) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) := by
  obtain ⟨k,h⟩ := (reads_iff c ok s).mp readout
  exact selected (entry c) (Bool.and_eq_true_iff.mp ok).2 s ⟨k,h,crest⟩ inv prior

/-- Seven disjoint raw classes modulo sixteen license the upper-minus purchase. -/
theorem physical (s : ℕ) (phase : s%4=1 ∨ s%8=4 ∨ s%16=14) :
    Crest (shortcutStep^[24] (9*val source s-1)) 1 := by
  have addr : 9*val source s-1 = 2463641338049+8916100448256*s := by unfold val source; omega
  rw [addr, Row314AffineWordReplay.sound 24 2463641338049 8916100448256
      234117510857 847288609443 (by decide +kernel) s]
  rcases phase with h | h | h
  · have eqn : 1+4*(s/4)=s := by simpa only [h] using Nat.mod_add_div s 4
    rw [← eqn]
    exact Crest.of_progression (x:=234117510857) (y:=847288609443) (k₀:=1) (e:=0) (m:=1081406120301)
      (by decide +kernel) (by decide) (by decide) (s/4)
  · have eqn : 4+8*(s/8)=s := by simpa only [h] using Nat.mod_add_div s 8
    rw [← eqn]
    exact Crest.of_progression (x:=234117510857) (y:=847288609443) (k₀:=4) (e:=1) (m:=1811635974315)
      (by decide +kernel) (by decide) (by decide) (s/8)
  · have eqn : 14+16*(s/16)=s := by simpa only [h] using Nat.mod_add_div s 16
    rw [← eqn]
    exact Crest.of_progression (x:=234117510857) (y:=847288609443) (k₀:=14) (e:=2) (m:=3024039510765)
      (by decide +kernel) (by decide) (by decide) (s/16)

#print axioms reads_iff
#print axioms original
#print axioms physical
end CollatzConjecture.Row314SuffixUnitReceipt
