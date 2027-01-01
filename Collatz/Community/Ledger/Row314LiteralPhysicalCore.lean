import Collatz.Community.Ledger.Row314PhysicalTariff

namespace CollatzConjecture.Row314LiteralPhysicalTariff
open ThreeHeightSixGateCertificates
open Row314CriticalTransfer (Inv)
open Row314Local314 (Stock)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private mod_val avoids_at endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 8192

structure Rule where
  modulus : ℕ
  residue : ℕ
  fee : ℕ
deriving DecidableEq

def rules : List Rule :=
  [⟨9216,2674,2^515⟩, ⟨9437184,6010930,2^496⟩, ⟨4608,370,2^493⟩,
   ⟨2304,1522,13*2^468⟩, ⟨2304,2098,2^448⟩]

def amount (p : Rule → Prop) [DecidablePred p] : List Rule → ℕ
  | [] => 2^416
  | r::rs => if p r then max r.fee (amount p rs) else amount p rs

private theorem mono {p q : Rule → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ r, p r → q r) (rs : List Rule) : amount p rs ≤ amount q rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [amount]
    by_cases a : p r
    · rw [ite_eq_left a, ite_eq_left (h r a)]
      exact max_le_max le_rfl ih
    · rw [ite_eq_right a]
      by_cases b : q r
      · rw [ite_eq_left b]
        exact ih.trans (le_max_right _ _)
      · rwa [ite_eq_right b]

def charge (b : ℕ) := amount (fun r => b % r.modulus = r.residue) rules
def lower (f : Form) := amount (fun r => f.constant % r.modulus = r.residue ∧
    f.slope % r.modulus = 0) rules
def upperFee (f : Form) := amount (fun r => ¬Avoids f.constant f.slope r.modulus r.residue) rules

theorem high (b : ℕ) : charge b ≤ 2^515 :=
  (mono (p:=fun r => b % r.modulus = r.residue) (q:=fun _ => True)
    (fun _ _ => trivial) rules).trans (by decide +kernel)

private theorem upper_ok (f : Form) (t : ℕ) : charge (value f t) ≤ upperFee f :=
  mono (p:=fun r => value f t % r.modulus = r.residue)
    (q:=fun r => ¬Avoids f.constant f.slope r.modulus r.residue)
    (fun _ actual skip => avoids_at skip t actual) rules

private theorem lower_ok (f : Form) (t : ℕ) : lower f ≤ charge (value f t) :=
  mono (fun r h => mod_val f t r.modulus r.residue h.1 h.2) rules

theorem base_rate {b : ℕ} (off : ¬Row314OwnThreeFourFive.Raised b) :
    Row314PhysicalTariff.charge b ≤ charge b := by
  have h := off
  unfold Row314OwnThreeFourFive.Raised at h
  obtain ⟨a,c,d,e⟩ : b%2304≠1522 ∧ b%4608≠370 ∧ b%9216≠2674 ∧ b%9437184≠6010930 := by tauto
  by_cases t : b%2304=2098
  · simp [Row314PhysicalTariff.charge,off,charge,rules,amount,c,d,e,t]
  · simp [Row314PhysicalTariff.charge,off,charge,rules,amount,a,c,d,e,t]

abbrev PaidAt (P : ℕ → Prop) (b : ℕ) := Stock charge P b → Q P b
def RowForm (f : Form) : Prop := Safe f ∧ f.constant%288=82 ∧ f.slope%288=0
instance (f : Form) : Decidable (RowForm f) := by unfold RowForm; infer_instance

def Allowed (f : Form) (g : Gate) : Prop :=
  RowForm g.form ∧ 2^g.clocks ∣ g.form.slope ∧
  upperFee g.form * g.form.constant < lower f * f.constant ∧
  upperFee g.form * g.form.slope ≤ lower f * f.slope
instance (f : Form) (g : Gate) : Decidable (Allowed f g) := by unfold Allowed; infer_instance

def Book (f : Form) (j : ℕ) (gs : List Gate) : Prop :=
  RowForm f ∧ 2^j ∣ f.slope ∧ gs.all (fun g => decide (Allowed f g)) = true ∧
  connects (endpoint f j) gs (endpoint (upper f) j) = true
instance (f : Form) (j : ℕ) (gs : List Gate) : Decidable (Book f j gs) := by unfold Book; infer_instance

private theorem path {P : ℕ → Prop} (inv : Inv P) {f x y : Form} {gs : List Gate}
    (ok : gs.all (fun g => decide (Allowed f g)) = true) (link : connects x gs y = true)
    (t : ℕ) (stock : Stock charge P (value f t)) : P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil => rw [show x=y from of_decide_eq_true link]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨entry,rest⟩ := Bool.and_eq_true_iff.mp link
    rw [show x=g.entry from of_decide_eq_true entry]
    obtain ⟨rg,prec,small,sl⟩ := of_decide_eq_true head
    have row := mod_val g.form t _ _ rg.2.1 rg.2.2
    have live := ThreeRow224Price.live_of_cheap (safe_at rg.1 t).1 (Or.inr row)
    have size : upperFee g.form*value g.form t < lower f*value f t := by
      unfold value
      rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right _ sl)
    have paid := stock _ live row ((Nat.mul_le_mul_right _ (upper_ok g.form t)).trans_lt
      (size.trans_le (Nat.mul_le_mul_right _ (lower_ok f t))))
    have pos : 0<g.form.constant := by have := rg.2.1; omega
    obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=t) pos prec
    have forward := lo.symm.trans (paid.trans hi)
    have labels : P (value g.entry t) ↔ P (value g.exit t) := by
      cases h : g.backwards
      · simpa [Gate.entry,Gate.exit,h] using forward
      · simpa [Gate.entry,Gate.exit,h] using forward.symm
    exact labels.trans (ih tail rest)

theorem leaf {P : ℕ → Prop} (inv : Inv P) {f : Form} {clock : ℕ} {gs : List Gate}
    (ok : Book f clock gs) (t : ℕ) : PaidAt P (value f t) := by
  intro stock
  obtain ⟨rf,prec,allowed,links⟩ := ok
  have pos : 0<f.constant := by have := rf.2.1; omega
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=t) pos prec
  exact lo.trans ((path inv allowed links t stock).trans hi.symm)

private theorem label {P : ℕ → Prop} (inv : Inv P) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)

theorem meet {P : ℕ → Prop} (inv : Inv P) {n i j : ℕ}
    (ends : shortcutStep^[i] n=shortcutStep^[j] (9*n-1)) : PaidAt P n := by
  intro _
  exact (label inv i n).trans ((Iff.of_eq (congrArg P ends)).trans (label inv j (9*n-1)).symm)

abbrev Cell := ℕ × ℕ
def hits (rows : List Cell) (n : ℕ) := rows.any (fun r => decide (n % r.2 = r.1))

theorem cover {P : ℕ → Prop} {base step period : ℕ} {rows : List Cell}
    (pos : 0 < period) (checked : (List.range period).all (hits rows) = true)
    (divs : rows.all (fun r => decide (r.2 ∣ period)) = true)
    (all : ∀ r ∈ rows, ∀ u, PaidAt P (base+step*(r.1+r.2*u))) (t : ℕ) :
    PaidAt P (base+step*t) := by
  have h := List.all_eq_true.mp checked (t%period) (List.mem_range.mpr (Nat.mod_lt _ pos))
  obtain ⟨r,mem,phase⟩ := List.any_eq_true.mp h
  have dvd : r.2 ∣ period := of_decide_eq_true (List.all_eq_true.mp divs r mem)
  have eq : (t%period)%r.2=r.1 := of_decide_eq_true phase
  rw [Nat.mod_mod_of_dvd _ dvd] at eq
  have decomp : r.1+r.2*(t/r.2)=t := by simpa [eq] using Nat.mod_add_div t r.2
  simpa only [decomp] using all r mem (t/r.2)

end CollatzConjecture.Row314LiteralPhysicalTariff
