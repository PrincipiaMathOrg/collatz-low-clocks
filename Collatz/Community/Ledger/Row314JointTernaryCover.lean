import Collatz.Community.Ledger.Row314JointPriceDescent
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314JointTernaryCover
open Row314JointPriceDescent (Joint Attached)
open Row314CriticalOriginal (old)
open Row314RepriceLower (DirectImages)
open Row314SmallerTransfers (Meets)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

abbrev B (t : ℕ) := 82+576*t

def side (u : Bool) (b : ℕ) : ℕ := if u then 9*b-1 else b

def Goal (u : Bool) (t : ℕ) : Prop :=
  ∃ d, DirectImages d ∧ d<2^98*B t ∧ Attached (side u (B t)) d

abbrev Covers (u : Bool) (a s : ℕ) := ∀ n, Goal u (a+s*n)

private def arm (u : Bool) (f : Form) : Form := if u then upper f else f
private def buyer (a s : ℕ) : Form := ⟨B a,576*s⟩
private def donor (ray : Form) (j0 js : ℕ) : Form := ⟨value ray j0,ray.slope*js⟩

/-- One Boolean calculation checks both strict physical price at the origin and
the weak slope bound, as well as dyadic precision and the entire affine contact. -/
def check (u v : Bool) (a s : ℕ) (ray : Form) (j0 js clock : ℕ) : Bool :=
  let b := buyer a s
  let d := donor ray j0 js
  decide (0<d.constant ∧ d.constant<2^98*b.constant ∧ d.slope≤2^98*b.slope ∧
    2^6 ∣ (arm u b).slope ∧ 2^clock ∣ (arm v d).slope ∧
    endpoint (arm u b) 6 = endpoint (arm v d) clock)

private theorem value_arm (u : Bool) (f : Form) (n : ℕ) (pos : 0<f.constant) :
    value (arm u f) n=side u (value f n) := by
  cases u
  · rfl
  · exact upper_value f n pos

theorem leaf {u : Bool} {a s : ℕ} (v : Bool) (ray : Form) (j0 js clock : ℕ)
    (member : ∀ j, DirectImages (value ray j))
    (ok : check u v a s ray j0 js clock = true) : Covers u a s := by
  intro n
  let b := buyer a s
  let d := donor ray j0 js
  change decide (0<d.constant ∧ d.constant<2^98*b.constant ∧ d.slope≤2^98*b.slope ∧
    2^6 ∣ (arm u b).slope ∧ 2^clock ∣ (arm v d).slope ∧
    endpoint (arm u b) 6=endpoint (arm v d) clock)=true at ok
  obtain ⟨pos,lt,le,db,dd,e⟩ := of_decide_eq_true ok
  have vb : value b n=B (a+s*n) := by unfold b buyer value B; dsimp only; ring
  have vd : value d n=value ray (j0+js*n) := by unfold d donor value; dsimp only; ring
  have bp : 0<b.constant := Nat.add_pos_left (by decide : 0<82) _
  have cost : value d n<2^98*value b n := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right n le)
  have hit : Meets (side u (value b n)) (side v (value d n)) := by
    refine ⟨6,clock,?_⟩
    rw [←value_arm u b n bp,←value_arm v d n pos,endpoint_value _ _ _ db,
      endpoint_value _ _ _ dd,e]
  refine ⟨value d n,vd ▸ member (j0+js*n),vb ▸ cost,?_⟩
  rw [←vb]
  cases v
  · exact Or.inl hit
  · exact Or.inr hit

/-- Join independently proved pages indexed by the residue of the remaining cofactor. -/
theorem split_mod {u : Bool} {a s m : ℕ} (pos : 0 < m)
    (pages : ∀ i : Fin m, Covers u (a+s*i.val) (s*m)) : Covers u a s := by
  intro n
  let i : Fin m := ⟨n%m,Nat.mod_lt _ pos⟩
  have q := pages i (n/m)
  have addr : (a+s*i.val)+(s*m)*(n/m)=a+s*n := by
    change (a+s*(n%m))+(s*m)*(n/m)=a+s*n
    rw [Nat.mul_assoc, Nat.add_assoc,← Nat.mul_add,Nat.mod_add_div]
  rw [addr] at q
  exact q

theorem fork {u : Bool} {a s : ℕ}
    (zero : Covers u a (3*s)) (one : Covers u (a+s) (3*s))
    (two : Covers u (a+2*s) (3*s)) : Covers u a s := by
  intro n
  let k := n/3
  have rem : n=3*k+n%3 := by dsimp [k]; omega
  have pick : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases pick with p|p|p
  · have x : n=3*k := by omega
    have atn : a+s*n=a+(3*s)*k := by rw [x]; ring
    rw [atn]; exact zero k
  · have x : n=3*k+1 := by omega
    have atn : a+s*n=(a+s)+(3*s)*k := by rw [x]; ring
    rw [atn]; exact one k
  · have x : n=3*k+2 := by omega
    have atn : a+s*n=(a+2*s)+(3*s)*k := by rw [x]; ring
    rw [atn]; exact two k

/-- A complete cover at both arms gives an earlier failure at the original Batch price. -/
theorem whole (low : Covers false 0 1) (high : Covers true 0 1) (t : ℕ)
    (unmarked : ¬Discounted (B t)) (off : ¬Shield (B t)) (failure : ¬Joint (B t)) :
    ∃ d, DirectImages d ∧ d%576=82 ∧ old d<old (B t) ∧ ¬Joint d := by
  obtain ⟨dL,lo,sl,al⟩ : Goal false t := by simpa using low t
  obtain ⟨dU,hi,su,au⟩ : Goal true t := by simpa using high t
  have row : (B t)%576=82 := by unfold B; omega
  obtain ⟨d,_,mem,dr,cheap,bad⟩ :=
    Row314JointPriceDescent.earlier row unmarked off lo hi sl su al au failure
  exact ⟨d,mem,dr,cheap,bad⟩

#print axioms leaf
#print axioms split_mod
#print axioms fork
#print axioms whole
end CollatzConjecture.Row314JointTernaryCover
