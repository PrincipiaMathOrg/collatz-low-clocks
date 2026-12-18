import Collatz.Community.Ledger.MixedOriginalWallPurchase
namespace CollatzConjecture.MixedTerminalCriterion
open Function MixedNamedEvenHelper MersenneFiveWords
open private ok follow lab from Collatz.Community.Ledger.MersenneFiveWords
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def g (s : ℕ) := (761+54*s)/11
def r (s : ℕ) := (761+54*s)%11
def z (s : ℕ) := (3:ℕ)^(7*g s+3)
def term (s : ℕ) := 2^(r s)*z s

theorem reduced_at {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (n h q : ℕ)
    (split_exp : n=11*h+q+9) :
    (P (27*2^(n-5)-17) ↔ P (729*2^(n-9)-17)) ↔
    (P (16*(2^q*3^(7*h+3))-17) ↔ P (27*(2^q*3^(7*h+3))-17)) := by
  let t:=(2:ℕ)^q
  have pos : 0<t := Nat.two_pow_pos _
  have low : n-5=11*h+(q+4) := by omega
  have high : n-9=11*h+q := by omega
  have l : 27*2^(n-5)=2^(11*h)*(432*t) := by rw [low,pow_add,pow_add];unfold t;ring
  have hiShape : 729*2^(n-9)=2^(11*h)*(729*t) := by rw [high,pow_add];unfold t;ring
  have pwr : (2187:ℕ)^h=3^(7*h) := by rw [show (2187:ℕ)=3^7 by decide,←pow_mul]
  have zz : (3:ℕ)^(7*h+3)=3^(7*h)*27 := by rw [pow_add];rfl
  have one:=lab inv (11*h) (2^(11*h)*(432*t)-17)
  have two:=lab inv (11*h) (2^(11*h)*(729*t)-17)
  rw [blocks _ _ (by omega),pwr,show 3^(7*h)*(432*t)=16*(2^q*3^(7*h+3)) by unfold t;rw [zz];ring] at one
  rw [blocks _ _ (by omega),pwr,show 3^(7*h)*(729*t)=27*(2^q*3^(7*h+3)) by unfold t;rw [zz];ring] at two
  rw [l,hiShape]
  exact ⟨fun old=>one.symm.trans (old.trans two),fun buy=>one.trans (buy.trans two.symm)⟩

theorem reduced {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ) :
    (P (27*2^(a (9*s)-5)-17) ↔ P (729*2^(a (9*s)-9)-17)) ↔
    (P (16*term s-17) ↔ P (27*term s-17)) := by
  apply reduced_at inv
  unfold a r g;omega

def coef (c r z : ℕ) : Form := (c*(2^r*(16384+z))-17,c*2^r*16384)
def address (s : ℕ) := Nat.powMod 3 (7*g s+3) 16384
def test (s : ℕ) := ok (coef 16 (r s) (address s)) (coef 27 (r s) (address s))
                       (4+(14+r s)) (14+r s)

private theorem periodic (s : ℕ) : r s=r (s%22528) ∧ address s=address (s%22528) := by
  have sp:=Nat.mod_add_div s 22528
  have rg : r s=r (s%22528) := by unfold r;omega
  have gg : g s=g (s%22528)+110592*(s/22528) := by unfold g;omega
  have idx : 7*g s+3=(7*g (s%22528)+3)+774144*(s/22528) := by rw [gg];omega
  have one : 3^774144 ≡ 1 [MOD 16384] := by
    change 3^774144%16384=1%16384
    rw [←Nat.powMod_def];decide +kernel
  have congr : (3:ℕ)^(7*g s+3) ≡ 3^(7*g (s%22528)+3) [MOD 16384] := by
    rw [idx,pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (3^(7*g (s%22528)+3))).mul (one.pow (s/22528))
  change 3^(7*g s+3)%16384=3^(7*g (s%22528)+3)%16384 at congr
  exact ⟨rg,by simpa only [address,Nat.powMod_def] using congr⟩

theorem affine_pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (R Z addr c d i j : ℕ)
    (pc : 0<c) (pd : 0<d) (big : 32768≤Z) (ph : Z%16384=addr)
    (valid : ok (coef c R addr) (coef d R addr) i j=true) :
    P (c*(2^R*Z)-17) ↔ P (d*(2^R*Z)-17) := by
  let k:=Z/16384-1
  have form : Z=(16384+addr)+16384*k := by
    have h:=Nat.mod_add_div (Z) 16384;rw [ph] at h;dsimp [k];omega
  have eqn (c : ℕ) (pos : 0<c) : c*(2^R*Z)-17=val k (coef c R (addr)) := by
    have p:=Nat.two_pow_pos R
    have cap : 17≤c*(2^R*(16384+addr)) := by
      apply (show 17≤16384+addr by omega).trans
      exact (Nat.le_mul_of_pos_left _ p).trans (Nat.le_mul_of_pos_left _ pos)
    rw [form]
    dsimp only [val,coef]
    have e : c*(2^R*((16384+addr)+16384*k))=
        c*(2^R*(16384+addr))+(c*2^R*16384)*k := by ring
    rw [e];omega
  rw [eqn c pc,eqn d pd]
  exact follow inv k _ _ _ _ valid

theorem apply_test {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (R Z addr : ℕ)
    (big : 32768≤Z) (ph : Z%16384=addr)
    (valid : ok (coef 16 R addr) (coef 27 R addr) (4+(14+R)) (14+R)=true) :
    P (16*(2^R*Z)-17) ↔ P (27*(2^R*Z)-17) :=
  affine_pay inv R Z addr _ _ _ _ (by decide) (by decide) big ph valid

theorem terminal {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (cell : test (s%22528)=true) : P (16*term s-17) ↔ P (27*term s-17) := by
  obtain ⟨same,hp⟩:=periodic s
  have valid : test s=true := by unfold test;rw [same,hp];exact cell
  have big : 32768≤z s := by
    have exp : 10≤7*g s+3 := by unfold g;omega
    exact (by decide : 32768≤(3:ℕ)^10).trans (Nat.pow_le_pow_right (by decide) exp)
  have ph : z s%16384=address s := (Nat.powMod_def ..).symm
  exact apply_test inv (r s) (z s) (address s) big ph valid

#print axioms reduced
#print axioms terminal
end CollatzConjecture.MixedTerminalCriterion
