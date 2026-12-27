import Collatz.Community.Ledger.OneFamilySparseDyadicOwnerOne

namespace CollatzConjecture.OneFamilySparseRelativeCylinders
open TriplingOneFamilySparseRequests
open private binary_address from Collatz.Community.Ledger.OneFamilySparseDyadicOwnerOne
open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

/-- Test both coefficients of the original positive affine ports at the last licensed clock. -/
def meeting (e r : ℕ) : Bool :=
  decide (coeff (10+144*r) (144*2^e) (e+4) = coeff (89+1296*r) (1296*2^e) (e+4))

def shift (e r : ℕ) : ℕ := 2^(e+4)-((10+144*r)%2^(e+4))

def selected (e r v : ℕ) : Prop :=
  padicValRat 2 (HeightOneE4DyadicPort.charge (10+144*v+shift e r) (e+4))≤0

theorem selects (e r v : ℕ) : selected e r v ↔ v ≡ r [MOD 2^e] := by
  unfold selected
  rw [HeightOneE4DyadicPort.charge_selects _ _ (by omega)]
  have align : 2^(e+4)∣10+144*r+shift e r := by
    let m:=2^(e+4)
    let b:=10+144*r
    have pos : 0 < m := by dsimp [m];positivity
    have smaller := Nat.mod_lt b pos
    have eqn := Nat.mod_add_div b m
    refine ⟨b/m+1,?_⟩
    change b + (m-b%m)=m*(b/m+1)
    rw [Nat.mul_add,Nat.mul_one];omega
  rw [Nat.add_comm e 4] at align ⊢
  exact binary_address 10 9 4 v r e (shift e r) (by decide) align

/-- A single original E4 reading dispatches every certified two-rail binary congruence. -/
theorem original (e r v : ℕ) (canonical : r<2^e) (physical : meeting e r=true) (tag : selected e r v)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) : Q P (10+144*v) := by
  have eqr := (selects e r v).mp tag
  let j:=v/2^e
  have congr : v%2^e=r%2^e := eqr
  have resid : v=r+2^e*j := by
    simpa only [congr,Nat.mod_eq_of_lt canonical,j] using (Nat.mod_add_div v (2^e)).symm
  let pair:=coeff (10+144*r) (144*2^e) (e+4)
  have hi : coeff (89+1296*r) (1296*2^e) (e+4)=pair := (of_decide_eq_true physical).symm
  have dlo : 2^(e+4)∣144*2^e := by rw [pow_add];exact ⟨9,by ring⟩
  have dhi : 2^(e+4)∣1296*2^e := by rw [pow_add];exact ⟨81,by ring⟩
  have same := (row (10+144*r) (144*2^e) (e+4) pair.1 pair.2 j dlo (by simp [pair])).trans
    (row (89+1296*r) (1296*2^e) (e+4) pair.1 pair.2 j dhi (by simpa using hi)).symm
  have l : 10+144*v=(10+144*r)+(144*2^e)*j := by rw [resid];ring
  have u : 9*(10+144*v)-1=(89+1296*r)+(1296*2^e)*j := by
    rw [resid];have h : 9*(10+144*(r+2^e*j))=90+1296*r+(1296*2^e)*j := by ring
    omega
  change P (10+144*v) ↔ P (9*(10+144*v)-1)
  rw [u,l]
  exact move inv same

def fullCells : List (ℕ × ℕ) := [(12,2775),(14,9016),(16,16952),(16,44407),
  (18,21304),(19,86840),(19,169335),(19,398068),(20,562551),(20,594004),
  (20,1004344),(21,217912),(21,960500),(21,1612392),(22,3185256),(24,14590520)]

theorem full_checks : fullCells.all (fun c => decide (c.2<2^c.1) && meeting c.1 c.2)=true := by
  decide +kernel

/-- Each reading from the 16 original families pays its complete original buyer. -/
theorem original_full {v : ℕ} (pick : ∃ c∈fullCells,selected c.1 c.2 v)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) : Q P (10+144*v) := by
  obtain ⟨c,mem,readout⟩ := pick
  have both := List.all_eq_true.mp full_checks c mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at both
  exact original _ _ _ both.1 both.2 readout inv

#print axioms selects
#print axioms original
#print axioms original_full
end CollatzConjecture.OneFamilySparseRelativeCylinders
