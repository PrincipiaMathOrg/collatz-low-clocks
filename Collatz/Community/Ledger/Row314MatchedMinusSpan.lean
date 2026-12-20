import Collatz.Community.Ledger.Row314SharedTritIntervals
import Collatz.Community.Ledger.Row314MinusSpan

namespace CollatzConjecture.Row314MatchedMinusSpan
open Row314CriticalOriginal (old)
open Row314AffineWordReplay (run sound)
open private labels odd_prefix from Collatz.Community.Ledger.Row314SharedTritIntervals
open private price_floor from Collatz.Community.Ledger.Row314OriginalPriceWindow
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

structure Port where
  raw : ℕ
  suffix : ℕ
  odds : ℕ
  shift : ℕ

structure Chart where
  depth : ℕ
  residue : ℕ
  first : ℕ
  unitStride : ℕ
  left : Port
  right : Port

def base (c : Chart) := 82+576*c.residue
def stride (c : Chart) := 576*3^c.depth
def buyer (c : Chart) (j : ℕ) := 82+576*(c.residue+3^c.depth*j)
private abbrev rate := Row314CostedPointed.K * 2^30 * 36864

private def Good (c : Chart) (p : Port) (a s : ℕ) : Prop :=
  let h := p.odds+p.shift
  let first := 2^p.shift*c.first
  let add := 2^p.shift*c.unitStride
  let output := (run p.raw a s).getD (0,0)
  0<c.first ∧ 116≤h ∧ rate*(2^h*c.first) ≤ base c ∧ rate*(2^h*c.unitStride) ≤ stride c ∧
    run p.raw a s=some output ∧ run p.suffix (3^p.odds*first-1) (3^p.odds*add)=some output
private instance (c p a s) : Decidable (Good c p a s) := by unfold Good; infer_instance

def valid (c : Chart) : Bool := decide (Good c c.left (base c) (stride c) ∧
    Good c c.right (9*base c-1) (9*stride c))

private theorem on_port {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (c : Chart) (p : Port) (a s : ℕ) (ok : Good c p a s) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer c j)) :
    P (a+s*j) ↔ P (2^86*(c.first+c.unitStride*j)-1) := by
  obtain ⟨pos,large,initial,next,receiver,sender⟩ := ok
  let h := p.odds+p.shift
  let u := c.first+c.unitStride*j
  have up : 0<u := Nat.add_pos_left pos _
  have B : buyer c j=base c+stride c*j := by unfold buyer base stride; ring
  have cash : rate*(2^h*u)≤old (buyer c j) := by
    calc
      _ = rate*(2^h*c.first)+(rate*(2^h*c.unitStride))*j := by dsimp [u]; ring
      _ ≤ base c+stride c*j := Nat.add_le_add initial (Nat.mul_le_mul_right j next)
      _ = buyer c j := B.symm
      _ ≤ _ := price_floor _
  have hold := Row314MinusSpan.long inv below up large (by
    simpa only [rate,Nat.mul_assoc] using cash)
  have pp : 0<2^p.shift*u := Nat.mul_pos (by positivity) up
  have pref := labels inv p.odds (2^p.odds*(2^p.shift*u)-1)
  rw [odd_prefix p.odds (2^p.shift*u) pp] at pref
  have full : 2^p.odds*(2^p.shift*u)=2^h*u := by dsimp [h]; rw [pow_add,Nat.mul_assoc]
  rw [full] at pref
  have first : 0<3^p.odds*(2^p.shift*c.first) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) pos)
  have land : 3^p.odds*(2^p.shift*u)-1=
    (3^p.odds*(2^p.shift*c.first)-1)+(3^p.odds*(2^p.shift*c.unitStride))*j := by
    dsimp [u]; rw [Nat.mul_add,Nat.mul_add]; rw [←Nat.mul_assoc (2^p.shift) c.unitStride j,
      ←Nat.mul_assoc (3^p.odds) (2^p.shift*c.unitStride) j]; omega
  rw [land] at pref
  have left := labels inv p.raw (a+s*j)
  rw [sound _ _ _ _ _ receiver j] at left
  have right := labels inv p.suffix ((3^p.odds*(2^p.shift*c.first)-1)+(3^p.odds*(2^p.shift*c.unitStride))*j)
  rw [sound _ _ _ _ _ sender j] at right
  exact left.trans (right.symm.trans (pref.symm.trans hold))

theorem original (c : Chart) (ok : valid c=true) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer c j)) : ThreeLowPairRank.Q P (buyer c j) := by
  unfold valid at ok
  obtain ⟨l,r⟩ := of_decide_eq_true ok
  have low := on_port inv c c.left _ _ l j below
  have high := on_port inv c c.right _ _ r j below
  have B : buyer c j=base c+stride c*j := by unfold buyer base stride; ring
  have pos : 0<base c := by unfold base; omega
  change P (buyer c j) ↔ P (9*buyer c j-1)
  rw [B,Nat.mul_add,←Nat.mul_assoc, show 9*base c+9*stride c*j-1=9*base c-1+9*stride c*j by omega]
  exact low.trans high.symm

def first : Chart := ⟨646,7379755764166219074963151242246563593903915329192909909624898142115425982772717490460586498194790357558010525863761444437842102418265519101720894943692708017569233393973841268075348479404421567723278702759233320615709022608325434804002095632493484906302248075450263250104840506026295104763103613256130709901,91,2048,⟨0,5,646,0⟩,⟨0,5,648,0⟩⟩

theorem first_original {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer first j)) : ThreeLowPairRank.Q P (buyer first j) :=
  original first (by decide +kernel) inv j below

#print axioms original
#print axioms first_original
end CollatzConjecture.Row314MatchedMinusSpan
