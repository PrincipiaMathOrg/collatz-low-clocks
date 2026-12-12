import Collatz.Community.Ledger.ThreeRow314Price

namespace CollatzConjecture.Row314SpecialGraded

open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Exactly the former special stopped-arm class. -/
def price (b : ℕ) : ℕ := if b % 9437184 = 6010930 then 2917 else 1
noncomputable abbrev weight (L : ℕ) := ThreeRow314Price.weight L price 2917

private theorem bounded (b : ℕ) : price b ≤ 2917 := by unfold price; split <;> decide

private def RowForm (f : Form) : Prop :=
  Safe f ∧ f.constant%288 = 82 ∧ f.slope%288=0
private instance (f : Form) : Decidable (RowForm f) := by unfold RowForm; infer_instance

private def Allowed (f : Form) (g : Gate) : Prop :=
  RowForm g.form ∧ 2^g.clocks ∣ g.form.slope ∧
    Avoids g.form.constant g.form.slope 9437184 6010930 ∧
    g.form.constant < 2917 * f.constant ∧ g.form.slope ≤ 2917 * f.slope
private instance (f : Form) (g : Gate) : Decidable (Allowed f g) := by unfold Allowed; infer_instance

private def Book (f : Form) (j : ℕ) (gs : List Gate) : Prop :=
  RowForm f ∧ f.constant%9437184=6010930 ∧ f.slope%9437184=0 ∧
  2^j ∣ f.slope ∧ gs.all (fun g => decide (Allowed f g))=true ∧
  connects (endpoint f j) gs (endpoint (upper f) j)=true
private instance (f : Form) (j : ℕ) (gs : List Gate) : Decidable (Book f j gs) := by
  unfold Book; infer_instance

private theorem live {f : Form} (ok : RowForm f) (t : ℕ) :
    Live (value f t) ∧ value f t%288=82 := by
  have row := mod_val f t _ _ ok.2.1 ok.2.2
  exact ⟨ThreeRow224Price.live_of_cheap (safe_at ok.1 t).1 (Or.inr row),row⟩

private theorem path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {gs : List Gate} {x y : Form}
    (ok : gs.all (fun g => decide (Allowed f g))=true) (links : connects x gs y=true)
    (t : ℕ) (buy : ∀ c, Live c → c%288=82 → c%9437184≠6010930 → c<2917*value f t → Q P c) :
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
    obtain ⟨rf,prec,avoid,small,slope⟩ := of_decide_eq_true head
    obtain ⟨cl,cr⟩ := live rf t
    have pos : 0<g.form.constant := by have := rf.2.1; omega
    have size : value g.form t < 2917 * value f t := by
      unfold value
      rw [Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
    have paid := buy (value g.form t) cl cr (avoids_at avoid t) size
    obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
    have forward := (left.symm.trans paid).trans right
    have labels : P (value g.entry t) ↔ P (value g.exit t) := by
      cases h : g.backwards
      · simpa [Gate.entry,Gate.exit,h] using forward
      · simpa [Gate.entry,Gate.exit,h] using forward.symm
    exact labels.trans (ih rest tail)

private theorem leaf {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {gs : List Gate} (ok : Book f clock gs) (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (value f t)) : Q P (value f t) := by
  obtain ⟨rf,constant,slope,prec,allowed,links⟩ := ok
  have pos : 0<f.constant := by have := rf.2.1; omega
  obtain ⟨bl,br⟩ := live rf t
  have special := mod_val f t _ _ constant slope
  obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
  apply left.trans ((path inv allowed links t ?_).trans right.symm)
  intro c cl cr cv low
  apply below c (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 cl cr,ThreeRow314Price.at_open314 bl br]
  simpa [price,special,cv] using low

private theorem class0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (15448114+18874368*t)) : Q P (15448114+18874368*t) := by
  apply leaf inv (f:=⟨15448114,18874368⟩) (clock:=21)
    (gs:=[⟨⟨5498866,6718464⟩,10,false⟩,⟨⟨5630838706,6879707136⟩,20,false⟩,⟨⟨45046709650,55037657088⟩,23,false⟩,⟨⟨15015569842,18345885696⟩,23,false⟩]) (t:=t) (by decide +kernel) below

private theorem class1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (6010930+37748736*t)) : Q P (6010930+37748736*t) := by
  apply leaf inv (f:=⟨6010930,37748736⟩) (clock:=22)
    (gs:=[⟨⟨40573810,254803968⟩,20,false⟩,⟨⟨17117074,107495424⟩,14,false⟩,⟨⟨649180882,4076863488⟩,24,true⟩]) (t:=t) (by decide +kernel) below

private theorem class2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (24885298+37748736*t)) : Q P (24885298+37748736*t) := by
  apply leaf inv (f:=⟨24885298,37748736⟩) (clock:=22)
    (gs:=[⟨⟨8858098,13436928⟩,11,false⟩,⟨⟨24188512690,36691771392⟩,24,true⟩,⟨⟨2388988882,3623878656⟩,27,true⟩,⟨⟨41993938,63700992⟩,18,false⟩,⟨⟨335951506,509607936⟩,21,true⟩]) (t:=t) (by decide +kernel) below

/-- Three exact stopped comparison chains cover every cofactor of the special class. -/
theorem special_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (special : h%32768=20871) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) :
    Q P (82+288*h) := by
  by_cases odd : (h/32768)%2=1
  · have e : 82+288*h=15448114+18874368*(h/65536) := by omega
    rw [e] at below ⊢
    exact class0 inv _ below
  by_cases zero : (h/32768)%4=0
  · have e : 82+288*h=6010930+37748736*(h/131072) := by omega
    rw [e] at below ⊢
    exact class1 inv _ below
  have e : 82+288*h=24885298+37748736*(h/131072) := by omega
  rw [e] at below ⊢
  exact class2 inv _ below

def Row314 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    h%32768 ≠ 20871 → TriplingAgreementBelowWith (weight L) P (82+288*h) → Q P (82+288*h)

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) ∧ Row314 L P

theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2^30<L) : (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Remaining L P := by
  constructor
  · intro all
    exact ⟨fun t _ => all _ (by omega) (by omega), fun h _ _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨three,other⟩
  have lp : 0<L := by omega
  have cap (c : ℕ) : ThreeRow314Price.coefficient L price 2917 c ≤ 2917*L^4 := by
    unfold ThreeRow314Price.coefficient
    split
    · exact (bounded c).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Row224FourHeights.grade_le c))
  apply (ThreeRow224Price.criterion inv (Nat.mul_pos (by decide) (Nat.pow_pos lp)) cap).mpr
  intro b liveB below
  rcases liveB.1 with ⟨k,rfl,lo⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,need⟩
  · by_cases a : k%2=0
    · have e : 244+288*k = 244+576*(k/2) := by omega
      rw [e] at below ⊢
      exact three _ below
    have old := ThreeRow314Price.below_preserved (by decide : 0<2917) bounded
      (by rintro ⟨_,bad⟩; omega : ¬(Live (244+288*k) ∧ (244+288*k)%288=82)) below
    by_cases d : k%4=3
    · have e : 244+288*k = 1108+1152*(k/4) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.four inv big _ old
    by_cases f : k%8=5
    · have e : 244+288*k = 1684+2304*(k/8) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.five inv big _ old
    by_cases s : k%16=9
    · have e : 244+288*k = 2836+4608*(k/16) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.six inv big _ old
    have e : 244+288*k = 532+9216*(k/32) := by omega
    rw [e] at old ⊢
    exact Row224FourHeights.seven inv big _ old
  · rcases liveB.2 with r|r <;> omega
  · by_cases eq : h % 32768 = 20871
    · exact special_paid inv eq below
    exact other h need eq below

theorem collatz_iff_remaining {L : ℕ} (big : 2^30<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  ⟨fun all => (residue_agreement_iff_remaining invariant big).mp
    (fun n pos _ => ⟨fun _ => all (9*n-1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (residue_agreement_iff_remaining invariant big).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^30<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  ⟨fun h => (collatz_iff_remaining big).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_remaining big).mpr h)⟩

#print axioms special_paid
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314SpecialGraded
