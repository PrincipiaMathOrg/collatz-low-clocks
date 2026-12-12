import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.HeightThreeNormalForm
import Collatz.Community.Ledger.MersenneAdjacentPrice

namespace CollatzConjecture.Row224Original303Transfers
open Function
open EvenCoverActualParent (W)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private label endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def caller (t : ℕ) : ℕ := 244 + 576*t
abbrev Q (P : ℕ → Prop) (b : ℕ) := P b ↔ P (9*b-1)

structure Receipt where
  seed : ℕ
  period : ℕ
  helper : Form
  lowClock : ℕ
  entryClock : ℕ
  highClock : ℕ
  exitClock : ℕ
  crossed : Bool

def Receipt.source (r : Receipt) : Form := ⟨caller r.seed,576*r.period⟩
def Receipt.entry (r : Receipt) : Form := if r.crossed then upper r.helper else r.helper
def Receipt.exit (r : Receipt) : Form := if r.crossed then r.helper else upper r.helper

def Receipt.Valid (r : Receipt) : Prop :=
  r.seed < r.period ∧ 0 < r.helper.constant ∧ r.helper.constant % 144 = 91 ∧
    1152 ∣ r.helper.slope ∧ (r.helper.constant / 144) % 8 ≠ 5 ∧
    (3*r.helper.constant-1) % 128 ≠ 0 ∧
    r.helper.constant < r.source.constant ∧ r.helper.slope ≤ r.source.slope ∧
    2^r.lowClock ∣ r.source.slope ∧ 2^r.highClock ∣ (upper r.source).slope ∧
    2^r.entryClock ∣ r.entry.slope ∧ 2^r.exitClock ∣ r.exit.slope ∧
    endpoint r.source r.lowClock = endpoint r.entry r.entryClock ∧
    endpoint (upper r.source) r.highClock = endpoint r.exit r.exitClock

instance (r : Receipt) : Decidable r.Valid := by
  unfold Receipt.Valid
  infer_instance

def book : List Receipt := [
  ⟨26,27,⟨9019,9216⟩,4,8,4,8,false⟩,
  ⟨33,81,⟨15211,36864⟩,3,9,4,10,false⟩,
  ⟨155,729,⟨62875,294912⟩,3,12,4,13,false⟩,
  ⟨47,2187,⟨25579,1179648⟩,3,14,4,15,false⟩,
  ⟨2057,2187,⟨1109755,1179648⟩,3,14,4,15,false⟩,
  ⟨2175,2187,⟨1173403,1179648⟩,3,14,4,15,false⟩,
  ⟨383,19683,⟨183835,9437184⟩,3,17,4,18,false⟩,
  ⟨10490,19683,⟨5029723,9437184⟩,3,17,4,18,false⟩,
  ⟨13682,19683,⟨6560155,9437184⟩,3,17,4,18,false⟩,
  ⟨758,177147,⟨323227,75497472⟩,5,22,4,21,true⟩,
  ⟨12596,177147,⟨5368411,75497472⟩,5,22,4,21,false⟩,
  ⟨16187,177147,⟨6898843,75497472⟩,5,22,4,21,false⟩,
  ⟨23369,177147,⟨9959707,75497472⟩,5,22,4,21,false⟩,
  ⟨84623,177147,⟨18032635,37748736⟩,6,22,4,20,false⟩,
  ⟨146255,177147,⟨62331931,75497472⟩,5,22,4,21,false⟩,
  ⟨174314,177147,⟨74290267,75497472⟩,5,22,4,21,true⟩]

theorem certified : book.all (fun r => decide r.Valid) = true := by decide +kernel

def covered (t : ℕ) : Bool := book.any (fun r => decide (t % r.period = r.seed))

private theorem helper_normal {r : Receipt} (h : r.Valid) (u : ℕ) :
    let c := value r.helper u
    c % 144 = 91 ∧ ¬2^23 ∣ 3*c-1 ∧ (c/144) % 8 ≠ 5 := by
  obtain ⟨_,_,row,⟨z,hz⟩,phase,low,_⟩ := h
  have shape : value r.helper u = r.helper.constant + 1152*(z*u) := by
    unfold value
    rw [hz]
    ring
  dsimp only
  rw [shape]
  refine ⟨by omega, ?_, by omega⟩
  intro div
  have hit := Nat.dvd_iff_mod_eq_zero.mp ((by decide : (128:ℕ) ∣ 2^23).trans div)
  exact low (by omega)

private theorem caller_price (t : ℕ) : W (caller t) = 81000*caller t :=
  HeightThreeNormalForm.price t

private theorem form_contact {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f g : Form} {i j : ℕ} (df : 2^i ∣ f.slope) (dg : 2^j ∣ g.slope)
    (same : endpoint f i = endpoint g j) (u : ℕ) : P (value f u) ↔ P (value g u) := by
  have a := label inv i (value f u)
  have b := label inv j (value g u)
  rw [endpoint_value _ _ _ df, same] at a
  rw [endpoint_value _ _ _ dg] at b
  exact a.trans b.symm

theorem receipt_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r : Receipt} (h : r.Valid) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (caller (r.seed+r.period*u))) :
    Q P (caller (r.seed+r.period*u)) := by
  have source : value r.source u = caller (r.seed+r.period*u) := by
    unfold Receipt.source value caller
    ring
  have srcPos : 0 < r.source.constant := by
    change 0 < 244 + 576*r.seed
    omega
  have row := helper_normal h u
  obtain ⟨_,hp,_,_,_,_,lc,ls,lprec,hprec,eprec,xprec,left,right⟩ := h
  have cheaper : value r.helper u < value r.source u :=
    Nat.add_lt_add_of_lt_of_le lc (Nat.mul_le_mul_right u ls)
  have normal : MersenneFiveWords.normal (value r.helper u) := Or.inr row
  have paid : Q P (value r.helper u) := by
    apply below _ (by unfold value; omega) (by have := row.1; omega)
    rw [MersenneAdjacentPrice.exact_fee normal,caller_price,←source]
    exact Nat.mul_lt_mul_of_pos_left cheaper (by decide)
  have lo := form_contact inv lprec eprec left u
  have hi := form_contact inv hprec xprec right u
  rw [source] at lo
  rw [upper_value _ _ srcPos,source] at hi
  have upperHelper := upper_value r.helper u hp
  cases flip : r.crossed with
  | false =>
      simp only [Receipt.entry,Receipt.exit,flip,Bool.false_eq_true,ite_false,upperHelper] at lo hi
      exact lo.trans (paid.trans hi.symm)
  | true =>
      simp only [Receipt.entry,Receipt.exit,flip,ite_true,upperHelper] at lo hi
      exact lo.trans (paid.symm.trans hi.symm)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (hit : covered t = true) (below : TriplingAgreementBelowWith W P (caller t)) :
    Q P (caller t) := by
  obtain ⟨r,mem,hr⟩ := List.any_eq_true.mp hit
  have phase : t % r.period = r.seed := of_decide_eq_true hr
  have eq : r.seed + r.period*(t/r.period) = t := by rw [←phase,Nat.mod_add_div]
  rw [←eq] at below ⊢
  exact receipt_paid inv (of_decide_eq_true (List.all_eq_true.mp certified r mem)) _ below

#print axioms certified
#print axioms paid
end CollatzConjecture.Row224Original303Transfers
