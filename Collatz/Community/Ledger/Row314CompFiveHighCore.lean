import Collatz.Community.Ledger.ThreeRow314Price
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314CompFiveHigh
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def unit : ℕ := 2^32
def Ordinary (b : ℕ) : Prop := b%2304≠1522 ∧ b%4608≠370 ∧ b%9216≠2674 ∧ b%9437184≠6010930

/-- A companion-five caller can pay all ordinary helpers at this tariff.
Helpers outside companion five can be up to 2^32 times larger in physical size. -/
structure Tariff (fee : ℕ → ℕ) (base : ℕ) : Prop where
  positive : 0<base
  ordinary : ∀ b, Ordinary b → fee b ≤ base*unit
  off : ∀ b, Ordinary b → b%2304≠2098 → fee b ≤ base

private def RowForm (f : Form) : Prop := Safe f ∧ f.constant%288=82 ∧ f.slope%288=0
private instance (f : Form) : Decidable (RowForm f) := by unfold RowForm; infer_instance
private def Clear (f : Form) : Prop :=
  Avoids f.constant f.slope 2304 1522 ∧ Avoids f.constant f.slope 4608 370 ∧
    Avoids f.constant f.slope 9216 2674 ∧ Avoids f.constant f.slope 9437184 6010930
private instance (f : Form) : Decidable (Clear f) := by unfold Clear; infer_instance
private def tag (f : Form) : ℕ := if Avoids f.constant f.slope 2304 2098 then 1 else unit

private theorem tag_bound {fee : ℕ → ℕ} {base : ℕ} (tar : Tariff fee base)
    {f : Form} (clear : Clear f) (t : ℕ) : fee (value f t) ≤ base*tag f := by
  obtain ⟨a,b,c,d⟩ := clear
  have good : Ordinary (value f t) := ⟨avoids_at a t,avoids_at b t,avoids_at c t,avoids_at d t⟩
  unfold tag
  split
  · rename_i av
    simpa using tar.off _ good (avoids_at av t)
  · exact tar.ordinary _ good

private def Allowed (f : Form) (g : Gate) : Prop :=
  RowForm g.form ∧ Clear g.form ∧ 2^g.clocks ∣ g.form.slope ∧
  tag g.form*g.form.constant < unit*f.constant ∧
  tag g.form*g.form.slope ≤ unit*f.slope
private instance (f : Form) (g : Gate) : Decidable (Allowed f g) := by unfold Allowed; infer_instance
private def Book (f : Form) (j : ℕ) (gs : List Gate) : Prop :=
  (f.constant%288=82 ∧ f.slope%288=0) ∧ 2^j∣f.slope ∧ gs.all (fun g => decide (Allowed f g))=true ∧
  connects (endpoint f j) gs (endpoint (upper f) j)=true
private instance (f : Form) (j : ℕ) (gs : List Gate) : Decidable (Book f j gs) := by
  unfold Book; infer_instance

private theorem live {f : Form} (ok : RowForm f) (t : ℕ) : Live (value f t) ∧ value f t%288=82 := by
  have row := mod_val f t _ _ ok.2.1 ok.2.2
  exact ⟨ThreeRow224Price.live_of_cheap (safe_at ok.1 t).1 (Or.inr row),row⟩

private theorem path {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {gs : List Gate} {x y : Form}
    (rf : f.constant%288=82 ∧ f.slope%288=0) (ok : gs.all (fun g => decide (Allowed f g))=true)
    (links : connects x gs y=true) (t : ℕ)
    (sourceLive : Live (value f t)) (large : base*unit≤fee (value f t))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (value f t)) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true links
    rw [eq]
  | cons g gs ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ent,tail⟩ := Bool.and_eq_true_iff.mp links
    have e : x=g.entry := of_decide_eq_true ent
    rw [e]
    obtain ⟨rg,clear,prec,small,slope⟩ := of_decide_eq_true head
    obtain ⟨cl,cr⟩ := live rg t
    have br := mod_val f t _ _ rf.1 rf.2
    have pos : 0<g.form.constant := by have := rg.2.1; omega
    have size : tag g.form * value g.form t < unit * value f t := by
      unfold value
      rw [Nat.mul_add,Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
    have paid : Q P (value g.form t) := by
      apply below _ (by omega) (by omega)
      rw [ThreeRow314Price.at_open314 cl cr,ThreeRow314Price.at_open314 sourceLive br]
      calc
        fee (value g.form t) * value g.form t ≤ (base*tag g.form)*value g.form t :=
          Nat.mul_le_mul_right _ (tag_bound tar clear t)
        _ = base*(tag g.form*value g.form t) := Nat.mul_assoc _ _ _
        _ < base*(unit*value f t) := Nat.mul_lt_mul_of_pos_left size tar.positive
        _ = (base*unit)*value f t := (Nat.mul_assoc _ _ _).symm
        _ ≤ fee (value f t)*value f t := Nat.mul_le_mul_right _ large
    obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
    have forward := (left.symm.trans paid).trans right
    have labels : P (value g.entry t) ↔ P (value g.exit t) := by
      cases h : g.backwards
      · simpa [Gate.entry,Gate.exit,h] using forward
      · simpa [Gate.entry,Gate.exit,h] using forward.symm
    exact labels.trans (ih rest tail)

private theorem leaf {fee : ℕ → ℕ} {base ceiling : ℕ} (tar : Tariff fee base) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {gs : List Gate} (ok : Book f clock gs) (t : ℕ)
    (sourceLive : Live (value f t)) (large : base*unit≤fee (value f t))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (value f t)) : Q P (value f t) := by
  obtain ⟨rf,prec,allowed,links⟩ := ok
  have pos : 0<f.constant := by have := rf.1; omega
  obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
  exact left.trans ((path tar inv rf allowed links t sourceLive large below).trans right.symm)

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

private theorem meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {n i j : ℕ}
    (ends : shortcutStep^[i] n=shortcutStep^[j] (9*n-1)) : Q P n :=
  (label inv i n).trans ((Iff.of_eq (congrArg P ends)).trans (label inv j (9*n-1)).symm)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000




end CollatzConjecture.Row314CompFiveHigh
