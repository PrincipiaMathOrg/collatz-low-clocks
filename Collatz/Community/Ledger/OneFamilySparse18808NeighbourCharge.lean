import Collatz.Community.Ledger.OneFamilySparse18808TwoLess
import Collatz.Community.Ledger.OneFamilySparseDyadicOwnerOne

namespace CollatzConjecture.OneFamilySparse18808NeighbourCharge
open Function OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open private binary_address from Collatz.Community.Ledger.OneFamilySparseDyadicOwnerOne
open private replay row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

def shift (p r : ℕ) : ℕ := 2^(32+p)-((326743752981898+253613523861504*r)%2^(32+p))

def selected (p r t : ℕ) : Prop :=
  padicValRat 2 (HeightOneE4DyadicPort.charge (326743752981898+253613523861504*t+shift p r) (32+p))≤0

theorem selects (p r t : ℕ) : selected p r t ↔ t ≡ r [MOD 2^p] := by
  unfold selected
  rw [HeightOneE4DyadicPort.charge_selects _ _ (by omega)]
  have align : 2^(32+p) ∣ 326743752981898+253613523861504*r+shift p r := by
    let m : ℕ := 2 ^ (32 + p)
    let b : ℕ := 326743752981898+253613523861504*r
    have pos : 0 < m := by dsimp [m]; positivity
    have smaller := Nat.mod_lt b pos
    have eqn := Nat.mod_add_div b m
    refine ⟨b/m+1,?_⟩
    change b+(m-b%m)=m*(b/m+1)
    rw [Nat.mul_add,Nat.mul_one]; omega
  exact binary_address 326743752981898 59049 32 t r p (shift p r) (by decide) align

/-- Literal equalities of the full affine output at the same clock on the given original leaf. -/
def checked (p r z dz : ℕ) : Prop :=
  replay p (13476627791+10460353203*r) (10460353203*2^p)=some (z,dz) ∧
    (replay p (121289650118+94143178827*r) (94143178827*2^p)=some (z,dz) ∨
     replay p (40429883366+31381059609*r) (31381059609*2^p)=some (z,dz))

theorem selected_original (p r z dz t : ℕ) (canon : r<2^p) (verified : checked p r z dz)
    (reading : selected p r t) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*t)) :
    Q P (326743752981898+253613523861504*t) := by
  let j:=t/2^p
  have eqr : t%2^p=r%2^p := (selects p r t).mp reading
  have span : t=r+2^p*j := by simpa only [eqr,Nat.mod_eq_of_lt canon,j] using (Nat.mod_add_div t (2^p)).symm
  obtain ⟨centre,left | right⟩ := verified
  · apply OneFamilySparse18808TwoLess.original_of_meeting t p p inv below
    left
    rw [span,show 9*(13476627791+10460353203*(r+2^p*j))-1=(121289650118+94143178827*r)+(94143178827*2^p)*j by
      have a : 9*(13476627791+10460353203*(r+2^p*j))=((121289650118+94143178827*r)+(94143178827*2^p)*j)+1 := by ring
      omega,
      show 13476627791+10460353203*(r+2^p*j)=(13476627791+10460353203*r)+(10460353203*2^p)*j by ring]
    exact (row _ _ _ z dz j (dvd_mul_left _ _) left).trans (row _ _ _ z dz j (dvd_mul_left _ _) centre).symm
  · apply OneFamilySparse18808TwoLess.original_of_meeting t p p inv below
    right
    rw [span,show 3*(13476627791+10460353203*(r+2^p*j))-7=(40429883366+31381059609*r)+(31381059609*2^p)*j by
      have a : 3*(13476627791+10460353203*(r+2^p*j))=((40429883366+31381059609*r)+(31381059609*2^p)*j)+7 := by ring
      omega,
      show 13476627791+10460353203*(r+2^p*j)=(13476627791+10460353203*r)+(10460353203*2^p)*j by ring]
    exact (row _ _ _ z dz j (dvd_mul_left _ _) right).trans (row _ _ _ z dz j (dvd_mul_left _ _) centre).symm

#print axioms selects
#print axioms selected_original
end CollatzConjecture.OneFamilySparse18808NeighbourCharge
