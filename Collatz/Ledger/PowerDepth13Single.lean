import Collatz.Ledger.PowerDepth13Mask

/-!
# A single helper at the actual companion-five owner

The terminal and its owner are different inputs. To disqualify the owner
it is enough to prove one strict comparison in the stock rank. The two
arm meetings may be straight or exchanged. This works for any number of
subdivisions encoded as ternary congruences of the owner parameter.
-/
namespace CollatzConjecture.PowerDepth13Single
open PowerDepth13Mask (ownerA ownerB buyerA buyerB Risk)
open PowerGate504Price (Pair)
open PowerThreadTernary (Token sub sub_value)
open PowerThreadProof (Book)
open PowerGate504Fast (fast eval)
open ThreeHeightSixGateCertificates (Form value upper Avoids)
open Row314CommonRank (parent)
open Row314OwnerFloorDiscount (Floor)
open Row314BatchRetainedShield (stock)
open Row314NestedSiblingRule (Base)
open Row314SmallerTransfers (Meets)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private mod_val avoids_at upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 8192

variable {h b u t z k : ℕ} {f g : Form}

def Cheaper (u : ℕ) : Prop := ∃ c, 0<c ∧ c%9=1 ∧ stock c<2^65*u ∧ Pair u c

theorem block (base : Base Extra h) (five : h%8=7) (high : ¬Floor (parent h)) :
    ¬Cheaper (parent h) := by
  rintro ⟨c,pos,unit,budget,arms⟩
  have side : parent h%2304=2098 := by unfold parent;omega
  have large : 2^65*parent h ≤ stock (parent h) := by
    rcases PowerGate504Sparse.classify (parent h) with big|ordinary|lo
    · exact big
    · have one:=ordinary.1
      omega
    obtain ⟨_,_,_,_,_,floor,_⟩:=lo
    exact (high floor).elim
  have lt := budget.trans_le large
  rcases arms with normal|cross
  · exact base.2.2.2.1 (.inr (.inr (.inl ⟨c,pos,unit,lt,normal⟩)))
  exact base.2.2.2.2 (.inr (.inr ⟨c,pos,unit,lt,cross⟩))

def Valid (f : Form) (k : ℕ) (r : Token) : Prop :=
  let g:=r.hop.form
  let j:=r.hop.inClock
  0<f.constant ∧ 2^k ∣ f.slope ∧ 0<g.constant ∧ 2^j ∣ g.slope ∧
  g.constant%2304=2098 ∧ g.slope%2304=0 ∧ Avoids g.constant g.slope 9437184 6010930 ∧
  g.constant<2^65*f.constant ∧ g.slope≤2^65*f.slope ∧
  if r.hop.backwards then
    fast f k = fast (upper g) j ∧ fast (upper f) k = fast g j
  else
    fast f k = fast g j ∧ fast (upper f) k = fast (upper g) j

instance (f : Form) (k : ℕ) (r : Token) : Decidable (Valid f k r) := by
  unfold Valid
  dsimp only
  infer_instance

theorem meet {j : ℕ} (p : 2^k ∣ f.slope) (q : 2^j ∣ g.slope)
    (id : fast f k=fast g j) (t : ℕ) : Meets (value f t) (value g t) := by
  refine ⟨k,j,?_⟩
  rw [←eval f k p,←eval g j q,id]

theorem cheaper {r : Token} (ok : Valid f k r) (t : ℕ) : Cheaper (value f t) := by
  obtain ⟨p,div,pos,dvd,a,m,avoids,lt,le,eq⟩ := ok
  have five:=mod_val _ t _ _ a m
  have unit:=PowerThreadTernary.floor five (r.duty t) (avoids_at avoids t)
  refine ⟨value r.hop.form t,pos.trans_le (Nat.le_add_right ..),by omega,?_,?_⟩
  · rw [unit]
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le)
  have up : 2^k ∣ (upper f).slope := dvd_mul_of_dvd_right div _
  have ug : 2^r.hop.inClock ∣ (upper r.hop.form).slope := dvd_mul_of_dvd_right dvd _
  unfold Pair
  rw [←upper_value _ _ p,←upper_value _ _ pos]
  split at eq
  · exact .inr ⟨meet div ug eq.1 t,meet up dvd eq.2 t⟩
  exact .inl ⟨meet div dvd eq.1 t,meet up ug eq.2 t⟩

def rayA : Form := ⟨113053134898,587068342272⟩
def rayB : Form := ⟨2818661570866,7044820107264⟩

abbrev residue (z : ℕ) := (z/2^5)%2^32
abbrev period (z : ℕ) := 3^(z%32)

def check (f : Form) (k : ℕ) (book : Book) (z : ℕ) : Bool :=
  let g:=sub f ⟨residue z,period z⟩
  decide (Valid g k (PowerThreadProof.item book (z/2^37)))

theorem discharge {book : Book} (ok : check f k book z=true)
    (onRow : t%period z=residue z) : Cheaper (value f t) := by
  have eq : t=value ⟨residue z,period z⟩ (t/period z) := by
    conv_lhs => rw [←Nat.mod_add_div t (period z),onRow]
    rfl
  rw [eq,←sub_value]
  exact cheaper (of_decide_eq_true ok) _

def Hits (xs : List ℕ) (t : ℕ) : Prop := ∃ z∈xs, t%period z=residue z
def Sound (f : Form) (S : ℕ → Prop) : Prop := ∀ t, S t → Cheaper (value f t)

theorem verify {xs : List ℕ} {book : Book} (ok : xs.all (check f k book)=true) :
    Sound f (Hits xs) := by
  rintro t ⟨z,mem,eq⟩
  exact discharge (List.all_eq_true.mp ok z mem) eq

theorem join {S T : ℕ → Prop} (a : Sound f S) (b : Sound f T) :
    Sound f (fun n => S n ∨ T n) := by
  intro t h
  exact h.elim (a t) (b t)

#print axioms block
#print axioms meet
#print axioms cheaper
#print axioms discharge
#print axioms verify
#print axioms join
end CollatzConjecture.PowerDepth13Single
