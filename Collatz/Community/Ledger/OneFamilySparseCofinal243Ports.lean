import Collatz.Community.Ledger.OneFamilySparse15063Direct

namespace CollatzConjecture.OneFamilySparseCofinal243Ports
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row move top from Collatz.Community.Ledger.OneFamilySparse15063Direct

structure Arm where
  first : ℕ
  stride : ℕ
  clock : ℕ
deriving DecidableEq

structure Chart where
  residue : ℕ
  depth : ℕ
  shift : ℕ
  lower : Arm
  upper : Arm
deriving DecidableEq

def armOK (a : Arm) (b d x s : ℕ) : Bool :=
  decide (0<a.first ∧ 196609*a.first≤b ∧ 196609*a.stride≤d ∧
    2^a.clock∣a.stride ∧ coeff a.first a.stride a.clock=(x,s))

def valid (c : Chart) : Bool :=
  let m := 3^c.depth
  let r := c.residue
  let b := 10+144*r
  let d := 144*m
  decide (5≤c.depth ∧ r < m ∧ 3^(2+c.depth)∣b+c.shift) &&
    armOK c.lower b d (2+27*r) (27*m) && armOK c.upper b d (152+2187*r) (2187*m)

theorem facts {c : Chart} (ok : valid c=true) :
    5≤c.depth ∧ c.residue<3^c.depth ∧ 3^(2+c.depth) ∣ (10+144*c.residue+c.shift) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1

private theorem funded {a : Arm} {b d x s : ℕ} (ok : armOK a b d x s=true)
    (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (b+d*j)) : P (x+s*j) ↔ P 1 := by
  obtain ⟨p,fee0,fee1,dl,physical⟩ : 0<a.first ∧ 196609*a.first≤b ∧ 196609*a.stride≤d ∧
      2^a.clock∣a.stride ∧ coeff a.first a.stride a.clock=(x,s) :=
    of_decide_eq_true ok
  have paid : 196609*(a.first+a.stride*j)≤V (b+d*j) := calc
    _ = 196609*a.first+(196609*a.stride)*j := by ring
    _ ≤ b+d*j := Nat.add_le_add fee0 (Nat.mul_le_mul_right _ fee1)
    _ ≤ _ := by unfold V rank;split <;> omega
  have source := row a.first a.stride a.clock x s j dl physical
  have label := label_iterate inv a.clock (a.first+a.stride*j)
  rw [source] at label
  exact label.symm.trans (interval OneFamilyPaperSourceRule.sourceRule_paperRequests
        OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by omega) paid)

/-- Each accepted pair of entries prices both original physical ports on every cofactor. -/
theorem original {c : Chart} (ok : valid c=true) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (10+144*(c.residue+3^c.depth*j))) :
    Q P (10+144*(c.residue+3^c.depth*j)) := by
  let m := 3^c.depth
  let v := c.residue+m*j
  let b := 10+144*c.residue
  let d := 144*m
  have eqn : 10+144*v=b+d*j := by dsimp [v,b,d];ring
  change TriplingAgreementBelowWith V P (10+144*v) at below
  rw [eqn] at below
  have checks := ok
  simp only [valid,Bool.and_eq_true] at checks
  have lo := funded checks.1.2 j inv below
  have hi := funded checks.2 j inv below
  have raw := row 10 144 4 2 27 v (by decide) (by decide +kernel)
  have upper := row 89 1296 4 152 2187 v (by decide) (by decide +kernel)
  have lp := label_iterate inv 4 (10+144*v)
  have up := label_iterate inv 4 (89+1296*v)
  rw [raw] at lp; rw [upper] at up
  rw [show 2+27*v=2+27*c.residue+27*m*j by dsimp [v];ring] at lp
  rw [show 152+2187*v=152+2187*c.residue+2187*m*j by dsimp [v];ring] at up
  change P (10+144*v) ↔ P (9*(10+144*v)-1)
  rw [show 9*(10+144*v)-1=89+1296*v by omega]
  exact (lp.trans lo).trans (up.trans hi).symm

#print axioms original
end CollatzConjecture.OneFamilySparseCofinal243Ports
