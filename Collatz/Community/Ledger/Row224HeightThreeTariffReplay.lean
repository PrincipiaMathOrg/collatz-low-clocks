import Collatz.Community.Ledger.CollatzSingleHeightReduction
import Collatz.Community.Ledger.Row224HeightThreeDirectMerge
import Collatz.Community.Ledger.Row224HeightThreeSignedTransfer
import Collatz.Community.Ledger.Row224GradeZeroTariffReceipt

namespace CollatzConjecture.Row224HeightThreeTariffReplay
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open CollatzSingleHeightReduction (grade_le)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private live224 from Collatz.Community.Ledger.CollatzSingleHeightReduction

abbrev K : ℕ := 169
abbrev seed : ℕ := 64388984
abbrev period : ℕ := 408146688

def raised (t : ℕ) : Bool := decide (t % period = seed)

def coefficient (L b : ℕ) : ℕ :=
  if b % 576 = 244 ∧ raised (b / 576) = false then 1 else K * L ^ CollatzSingleHeightReduction.grade b

noncomputable def weight (L : ℕ) : ℕ → ℕ :=
  ThreeRow224Price.W (coefficient L) (K * L ^ 40)

private theorem coefficient_bound {L : ℕ} (lp : 0 < L) (b : ℕ) :
    coefficient L b ≤ K * L ^ 40 := by
  unfold coefficient
  split_ifs
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · exact Nat.mul_le_mul_left K (Nat.pow_le_pow_right lp (grade_le b))

theorem weight_bound {L : ℕ} (lp : 0 < L) (b : ℕ) :
    weight L b ≤ K * CollatzSingleHeightReduction.weight L b := by
  classical
  unfold weight CollatzSingleHeightReduction.weight ThreeRow224Price.W
  split_ifs with h
  · rw [←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    unfold coefficient
    split_ifs
    · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · exact le_rfl
  · simp only [Nat.mul_assoc,le_refl]

theorem weight_eq_scale {L b : ℕ} (off : b % 576 ≠ 244) :
    weight L b = K * CollatzSingleHeightReduction.weight L b := by
  classical
  unfold weight CollatzSingleHeightReduction.weight ThreeRow224Price.W
  split_ifs
  · simp only [coefficient,off,false_and,ite_false,Nat.mul_assoc]
  · exact Nat.mul_assoc ..

private theorem inherits {L b : ℕ} (lp : 0 < L) (off : b % 576 ≠ 244) {P : ℕ → Prop}
    (below : TriplingAgreementBelowWith (weight L) P b) :
    TriplingAgreementBelowWith (CollatzSingleHeightReduction.weight L) P b := by
  intro c cp unit lt
  apply below c cp unit
  rw [weight_eq_scale off]
  exact (weight_bound lp c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < K))

private theorem height_three (L t : ℕ) :
    weight L (244+576*t) = if raised t then K * (244+576*t) else 244+576*t := by
  let b := 244+576*t
  have row : b % 576 = 244 := by dsimp [b]; omega
  have mod64 : b % 64 = 52 := by dsimp [b]; omega
  have live : Live b := live224 (by omega) (by omega)
  have idx : b / 576 = t := by dsimp [b]; omega
  have g : CollatzSingleHeightReduction.grade b = 0 := by
    unfold CollatzSingleHeightReduction.grade
    rw [ite_eq_left (by omega : b%288=244), ite_eq_left (by omega : b%64≠20)]
  change weight L b = if raised t then K*b else b
  rw [weight,ThreeRow224Price.at_live live]
  simp only [coefficient,row,idx,g, Nat.pow_zero, Nat.mul_one, true_and]
  cases raised t <;> simp

private theorem mark_phase {t : ℕ} (h : raised t = true) : t % 256 = 120 := by
  have hit : t % period = seed := of_decide_eq_true h
  rw [←Nat.mod_mod_of_dvd t (by decide : 256 ∣ period), hit]
  decide

private theorem pay_raised {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L t : ℕ) (h : raised t = true)
    (below : TriplingAgreementBelowWith (weight L) P (244+576*t)) : Q P (244+576*t) := by
  let u := t / period
  have addr : seed + period*u = t := by
    have hit : t % period = seed := of_decide_eq_true h
    rw [←hit, Nat.mod_add_div]
  let D := value Row224GradeZeroTariffReceipt.helper u
  have shape : D = 244+576*(10841144733+68719476736*u) :=
    Row224GradeZeroTariffReceipt.helper_class u
  have off : raised (10841144733+68719476736*u) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have phase := mark_phase hit
    omega
  have cheap : weight L D = D := by
    rw [shape,height_three,off]
    rfl
  have bp : weight L (244+576*t) = K * (244+576*t) := by
    rw [height_three,h]
    rfl
  have source : value Row224GradeZeroTariffReceipt.parent u = 244+576*t := by
    rw [Row224GradeZeroTariffReceipt.parent_class]
    change 244+576*(seed+period*u) = 244+576*t
    rw [addr]
  have payment : Q P D := by
    apply below D (by rw [shape]; omega) (by rw [shape]; omega)
    rw [cheap,bp,←source]
    exact Row224GradeZeroTariffReceipt.cost u
  rw [←source]
  exact Row224GradeZeroTariffReceipt.comparison inv u payment

open Row224HeightThreeSignedTransfer (Receipt Centre old centres)

private def AvoidsPhase (f : Form) : Prop := f.constant % 147456 ≠ 69364 ∧ 147456 ∣ f.slope

private def Preserved (r : Receipt) : Prop := AvoidsPhase r.source ∧ AvoidsPhase r.helper

private instance (r : Receipt) : Decidable (Preserved r) := by
  unfold Preserved AvoidsPhase
  infer_instance

private theorem centres_preserved : centres.all (fun c => decide (Preserved c.receipt)) = true := by
  decide +kernel

private theorem not_raised_of_avoids {f : Form} (h : AvoidsPhase f) (u : ℕ)
    (row : value f u % 576 = 244) : raised (value f u / 576) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have phase := mark_phase hit
  have shape : value f u % 147456 = 69364 := by omega
  obtain ⟨miss,⟨v,eq⟩⟩ := h
  unfold value at shape
  rw [eq,Nat.mul_assoc,Nat.add_mul_mod_self_left] at shape
  exact miss shape

private theorem pays_signed_receipt {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r : Receipt} (h : r.Valid) (keep : Preserved r) (L u : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (244+576*(r.seed+r.period*u))) :
    Q P (244+576*(r.seed+r.period*u)) := by
  have source : value r.source u = 244+576*(r.seed+r.period*u) := by
    unfold Receipt.source Row224HeightThreeSignedTransfer.caller value
    ring
  have rowB : value r.source u % 576 = 244 := by rw [source]; omega
  have rowD : value r.helper u % 576 = 244 := by
    obtain ⟨a,ha⟩ := h.2.2.2.1
    unfold value
    rw [ha,Nat.mul_assoc,Nat.add_mul_mod_self_left,h.2.2.1]
  have offB := not_raised_of_avoids keep.1 u rowB
  have offD := not_raised_of_avoids keep.2 u rowD
  have fee (b : ℕ) (row : b % 576 = 244) (off : raised (b / 576) = false) : weight L b = b := by
    have f : b = 244+576*(b/576) := by omega
    have h := height_three L (b/576)
    rw [←f,off] at h
    exact h
  obtain ⟨_,hp,_,_,small,step,pB,pD,lo,hi⟩ := h
  have buy : Q P (value r.helper u) := by
    apply below _ (by unfold value; omega) (by omega)
    rw [←source,fee _ rowB offB,fee _ rowD offD]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right u step)
  have bp : 0 < r.source.constant := by change 0 < 244+576*r.seed; omega
  have ⟨bl,bh⟩ := endpoints_labels inv (j:=51) (k:=u) bp pB
  have ⟨cl,ch⟩ := endpoints_labels inv (j:=r.helperClock) (k:=u) hp pD
  rw [lo,source] at bl
  rw [hi,source] at bh
  exact bl.trans (cl.symm.trans (buy.trans (ch.trans bh.symm)))

private theorem pays_signed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L t : ℕ) (hit : Row224HeightThreeSignedTransfer.covered t = true)
    (below : TriplingAgreementBelowWith (weight L) P (244+576*t)) : Q P (244+576*t) := by
  have apply_receipt {r : Receipt} (valid : r.Valid) (preserved : Preserved r)
      (hr : r.matches t = true) : Q P (244+576*t) := by
    have phase : t % r.period = r.seed := of_decide_eq_true hr
    have shape : r.seed+r.period*(t/r.period) = t := by rw [←phase,Nat.mod_add_div]
    rw [←shape] at below ⊢
    exact pays_signed_receipt inv valid preserved L _ below
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · exact apply_receipt Row224HeightThreeSignedTransfer.old_valid (by decide +kernel) h
  · obtain ⟨c,mem,h⟩ := List.any_eq_true.mp h
    exact apply_receipt (Centre.valid mem) (of_decide_eq_true (List.all_eq_true.mp centres_preserved c mem)) h

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t, Row224HeightThreeDirectMerge.covered 26 t = false →
    Row224HeightThreeSignedTransfer.covered t = false → raised t = false →
    TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2^31 < L) : (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔ Remaining L P := by
  constructor
  · intro all t _ _ _ _
    exact all _ (by omega) (by omega)
  intro residual
  have lp : 0 < L := by omega
  have cp : 0 < K*L^40 := by positivity
  apply (ThreeRow224Price.criterion inv cp (coefficient_bound lp)).mpr
  intro b live below
  rcases live.1 with ⟨k,rfl,lo⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,need⟩
  · by_cases a : k % 2 = 0
    · have eq : 244+288*k=244+576*(k/2) := by omega
      rw [eq] at below ⊢
      cases raisedHit : raised (k/2) with
      | true => exact pay_raised inv L _ raisedHit below
      | false =>
          cases signed : Row224HeightThreeSignedTransfer.covered (k/2) with
          | true => exact pays_signed inv L _ signed below
          | false =>
              cases free : Row224HeightThreeDirectMerge.covered 26 (k/2) with
              | true => exact Row224HeightThreeDirectMerge.paid inv free
              | false => exact residual _ free signed raisedHit below
    have prev := inherits lp (by omega : (244+288*k)%576≠244) below
    by_cases d : k % 4 = 3
    · have eq : 244+288*k=1108+1152*(k/4) := by omega
      rw [eq] at prev ⊢
      exact CollatzSingleHeightReduction.four inv big _ prev
    by_cases f : k % 8 = 5
    · have eq : 244+288*k=1684+2304*(k/8) := by omega
      rw [eq] at prev ⊢
      exact CollatzSingleHeightReduction.five inv big _ prev
    by_cases s : k % 16 = 9
    · have eq : 244+288*k=2836+4608*(k/16) := by omega
      rw [eq] at prev ⊢
      exact CollatzSingleHeightReduction.six inv big _ prev
    have h256 : (56+72*k)%256≠0 := fun hz => lo (Nat.dvd_of_mod_eq_zero hz)
    have eq : 244+288*k=532+9216*(k/32) := by omega
    rw [eq] at prev ⊢
    exact CollatzSingleHeightReduction.seven inv big _ prev
  · rcases live.2 with r | r <;> omega
  · exact CollatzSingleHeightReduction.row314 inv big h need
      (inherits lp (by omega : (82+288*h)%576≠244) below)

theorem collatz_iff_remaining {L : ℕ} (big : 2^31 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining L ReachesOne :=
  ⟨fun all => (criterion invariant big).mp
    (fun n pos _=>⟨fun _=>all (9*n-1) (by omega),fun _=>all n pos⟩),
   fun h=>EvenCoverCert.collatz_iff_low0.mpr fun k=>
    (criterion invariant big).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  ⟨fun h=>(collatz_iff_remaining big).mp (collatz_of_open_steps h.1 h.2),
   fun h=>open_steps_of_collatz ((collatz_iff_remaining big).mpr h)⟩

theorem strictly_new : raised seed = true ∧
    Row224HeightThreeDirectMerge.covered 26 seed = false ∧
    Row224HeightThreeSignedTransfer.covered seed = false := by
  decide +kernel

#print axioms weight_bound
#print axioms weight_eq_scale
#print axioms criterion
#print axioms open_steps_iff_remaining
#print axioms strictly_new
end CollatzConjecture.Row224HeightThreeTariffReplay
