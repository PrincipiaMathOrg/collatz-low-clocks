import Collatz.Community.Ledger.Row314Physical224

namespace CollatzConjecture.PowerPrice224
open Row314Physical224 (Inv Supply)
open Row224HeightThreeComplete (headers)
open Row224HeightThreeDAG (Node)
open Row224HeightFourCover (cap deny)
open LowRowAffineCover (Leaf)
open ThreeHeightSixGateCertificates (Form Gate value connects Avoids)
open ThreeLowPairRank (Q)
open private book checked accepts covers from Collatz.Community.Ledger.Row224HeightFourCover
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 85000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H b : ℕ}

/-- Only five of the 1059 headers exceed the first bound. -/
def Header (n : Node) : Prop :=
  n.fee ≤ 2^64 ∨
  (8 ∣ n.period ∧ n.seed%8=3 ∧ n.fee ≤ 2^77) ∨
  (16 ∣ n.period ∧ n.seed%16=4 ∧ n.fee ≤ 2^70) ∨
  (8 ∣ n.period ∧ n.seed%8=7 ∧ n.fee ≤ 2^67)

instance (n : Node) : Decidable (Header n) := by unfold Header;infer_instance

theorem all_headers : (headers.toList.all fun n => decide (Header n))=true := by
  decide +kernel

def third (c : ℕ) :=
  if c%4608=1972 then (2:ℕ)^77 else if c%9216=2548 then 2^70
  else if c%4608=4276 then 2^67 else 2^64

theorem lower (c : ℕ) : 2^64 ≤ third c := by
  unfold third
  split_ifs <;> decide +kernel

theorem priced {i t : ℕ} {n : Node} (index : headers[i]?=some n)
    (phase : t%n.period=n.seed) : n.fee ≤ third (244+576*t) := by
  have mem : n ∈ headers.toList := List.mem_of_getElem? (i:=i) (by
    rw [Array.getElem?_toList];exact index)
  have valid : Header n := of_decide_eq_true (List.all_eq_true.mp all_headers n mem)
  rcases valid with h|⟨a,b,h⟩|⟨a,b,h⟩|⟨a,b,h⟩
  · exact h.trans (lower _)
  · have z : t%8=3 := by rw [←Nat.mod_mod_of_dvd t a,phase,b]
    rwa [third,ite_eq_left (show (244+576*t)%4608=1972 by omega)]
  · have z : t%16=4 := by rw [←Nat.mod_mod_of_dvd t a,phase,b]
    rwa [third,ite_eq_right (show (244+576*t)%4608≠1972 by omega),
      ite_eq_left (show (244+576*t)%9216=2548 by omega)]
  have z : t%8=7 := by rw [←Nat.mod_mod_of_dvd t a,phase,b]
  rwa [third,ite_eq_right (show (244+576*t)%4608≠1972 by omega),
    ite_eq_right (show (244+576*t)%9216≠2548 by omega),ite_eq_left (show (244+576*t)%4608=4276 by omega)]

theorem three (inv : Inv P) (stock : Supply P H) (row : b%576=244)
    (room : third b*b < H) : Q P b := by
  obtain ⟨t,rfl⟩ : ∃ t, b=244+576*t := ⟨b/576,by omega⟩
  obtain ⟨i,n,index,phase,-⟩:=Row224HeightThreeComplete.select t
  apply Row224HeightThreeDAG.Node.pay (Row224HeightThreeTable.table_paid inv i n index) phase
  intro c cheap tag _ _ le
  exact stock c (ThreeRow224Price.live_of_cheap cheap (.inr tag)) tag
    ((le.trans (Nat.mul_le_mul_right _ (priced index phase))).trans_lt room)

def fourth (c : ℕ) := if c%2304=1108 then (2:ℕ)^93 else 2^97

def budget (f : Form) :=
  if Avoids f.constant f.slope 2304 1108 then (2:ℕ)^97 else 2^93

def peak (f : Form) :=
  if f.constant%288=82 then 1 else
  if Avoids f.constant f.slope 4608 1972 then
    if Avoids f.constant f.slope 9216 2548 then
      if Avoids f.constant f.slope 4608 4276 then (2:ℕ)^64 else 2^67
    else 2^70
  else 2^77

theorem budget_ok (f : Form) (u : ℕ) : budget f ≤ fourth (value f u) := by
  unfold budget
  split
  next h => rw [fourth,value,ite_eq_right (avoids_at h u)]
  unfold fourth
  split <;> decide +kernel

theorem peak_ok (f : Form) (u : ℕ) (row : f.constant%576=244) :
    third (value f u) ≤ peak f := by
  rw [peak,ite_eq_right (show f.constant%288≠82 by omega)]
  by_cases a : Avoids f.constant f.slope 4608 1972
  · rw [ite_eq_left a,third,value,ite_eq_right (avoids_at a u)]
    by_cases b : Avoids f.constant f.slope 9216 2548
    · rw [ite_eq_left b,ite_eq_right (avoids_at b u)]
      by_cases c : Avoids f.constant f.slope 4608 4276
      · rw [ite_eq_left c,ite_eq_right (avoids_at c u)]
      rw [ite_eq_right c]
      split <;> decide +kernel
    rw [ite_eq_right b]
    split_ifs <;> decide +kernel
  rw [ite_eq_right a,third]
  split_ifs <;> decide +kernel

def Rated (f : Form) (g : Gate) : Prop :=
  0< g.form.constant ∧ 2^g.clocks ∣ g.form.slope ∧
    ((g.form.constant%576=244 ∧ g.form.slope%576=0) ∨
     (g.form.constant%288=82 ∧ g.form.slope%288=0 ∧ ThreeHeightSixGateCertificates.Safe g.form)) ∧
    peak g.form*g.form.constant ≤ budget f*f.constant ∧
    peak g.form*g.form.slope ≤ budget f*f.slope

instance (f : Form) (g : Gate) : Decidable (Rated f g) := by
  unfold Rated
  infer_instance

def Priced (l : Leaf) : Bool :=
  l.gates.all (fun g => decide (Rated (l.source 1108 1152) g))

theorem all_leaves : book.all Priced=true := by decide +kernel

variable {f x y : Form} {g : Gate} {gs : List Gate}

theorem gate (inv : Inv P) (stock : Supply P H) (ok : Rated f g) (u : ℕ)
    (cash : fourth (value f u)*value f u < H) : P (value g.entry u) ↔ P (value g.exit u) := by
  obtain ⟨pos,precise,row,base,rate⟩:=ok
  have paid : peak g.form*value g.form u < H := by
    apply lt_of_le_of_lt _ cash
    apply le_trans _ (Nat.mul_le_mul_right _ (budget_ok f u))
    rw [value,value,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc _ g.form.slope,←Nat.mul_assoc _ f.slope]
    exact Nat.add_le_add base (Nat.mul_le_mul_right _ rate)
  have q : Q P (value g.form u) := by
    rcases row with ⟨r,k⟩|⟨r,k,s⟩
    · exact three inv stock (mod_val g.form u 576 244 r k)
        ((Nat.mul_le_mul_right _ (peak_ok _ u r)).trans_lt paid)
    have h := mod_val g.form u 288 82 r k
    rw [peak,ite_eq_left r,one_mul] at paid
    exact stock _ (ThreeRow224Price.live_of_cheap
      (ThreeHeightSixGateCertificates.safe_at s u).1 (.inr h)) h paid
  obtain ⟨low,high⟩:=endpoints_labels inv (k:=u) pos precise
  have e:=low.symm.trans (q.trans high)
  cases side : g.backwards
  · simpa [Gate.entry,Gate.exit,side] using e
  · simpa [Gate.entry,Gate.exit,side] using e.symm

theorem path (inv : Inv P) (stock : Supply P H)
    (costs : gs.all (fun g => decide (Rated f g))=true)
    (wire : connects x gs y=true) (u : ℕ) (cash : fourth (value f u)*value f u < H) :
    P (value x u) ↔ P (value y u) := by
  induction gs generalizing x with
  | nil => rw [show x=y from of_decide_eq_true wire]
  | cons g gs ih =>
    obtain ⟨price,tail⟩:=Bool.and_eq_true_iff.mp costs
    obtain ⟨left,rest⟩:=Bool.and_eq_true_iff.mp wire
    rw [show x=g.entry from of_decide_eq_true left]
    exact (gate inv stock (of_decide_eq_true price) u cash).trans (ih tail rest)

theorem four (inv : Inv P) (stock : Supply P H) (row : b%1152=1108)
    (room : fourth b*b < H) : Q P b := by
  obtain ⟨t,rfl⟩ : ∃ t, b=1108+1152*t := ⟨b/1152,by omega⟩
  have mem : t%1296 ∈ List.range 1296 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hit : accepts (t%1296)=true := List.all_eq_true.mp covers _ mem
  obtain ⟨l,inBook,phase⟩:=List.any_eq_true.mp hit
  obtain ⟨valid,dvd⟩:=of_decide_eq_true (List.all_eq_true.mp checked l inBook)
  have costs:=List.all_eq_true.mp all_leaves l inBook
  have ph : (t%1296)%l.period=l.seed := of_decide_eq_true phase
  rw [Nat.mod_mod_of_dvd t dvd] at ph
  let u:=t/l.period
  have sum : l.seed+l.period*u=t := by simpa only [u,ph] using Nat.mod_add_div t l.period
  have formula : value (l.source 1108 1152) u=1108+1152*t := by
    change 1108+1152*l.seed+(1152*l.period)*u=_
    rw [←sum]
    ring
  obtain ⟨p,k,_,wire⟩:=valid
  rw [←formula] at room ⊢
  obtain ⟨low,high⟩:=endpoints_labels inv (k:=u) p k
  exact low.trans ((path inv stock costs wire u room).trans high.symm)

#print axioms all_headers
#print axioms lower
#print axioms priced
#print axioms three
#print axioms budget_ok
#print axioms peak_ok
#print axioms all_leaves
#print axioms gate
#print axioms path
#print axioms four
end CollatzConjecture.PowerPrice224
