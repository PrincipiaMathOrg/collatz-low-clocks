import Collatz.Community.Ledger.Row224Phase22BankA
import Collatz.Community.Ledger.Row224Phase22BankB
import Collatz.Community.Ledger.Row224Phase22BankC
import Collatz.Community.Ledger.Row224Phase22BankD
import Collatz.Community.Ledger.Row224Phase22BankE

namespace CollatzConjecture.Row224Phase22Bank

open EvenCoverActualParent (W)

def bank : List Chart :=
    ShardA.charts ++
    ShardB.charts ++
    ShardC.charts ++
    ShardD.charts ++
    ShardE.charts

theorem bank_checked : bank.all Chart.checked = true := by
  simp only [bank, List.all_append, ShardA.charts_checked, ShardB.charts_checked, ShardC.charts_checked, ShardD.charts_checked, ShardE.charts_checked, Bool.and_self]

theorem bank_length : bank.length = 3633 := by
  simp only [bank, List.length_append, ShardA.charts_length, ShardB.charts_length, ShardC.charts_length, ShardD.charts_length, ShardE.charts_length]

theorem weighted_count : (bank.map Chart.weight).sum = 23308 := by
  simp only [bank, List.map_append, List.sum_append, ShardA.weighted_count, ShardB.weighted_count, ShardC.weighted_count, ShardD.weighted_count, ShardE.weighted_count]

def Selected (t : ℕ) : Prop := ∃ c ∈ bank, t%c.modulus=c.address

instance (t : ℕ) : Decidable (Selected t) := by unfold Selected; infer_instance

def SelectedIndex (k : ℕ) : Prop := k%256=241 ∧ Selected (k/256)

instance (k : ℕ) : Decidable (SelectedIndex k) := by unfold SelectedIndex; infer_instance

theorem phase {t : ℕ} (selected : Selected t) : t%27=22 := by
  obtain ⟨c, mem, res⟩ := selected
  have ok := List.all_eq_true.mp bank_checked c mem
  have checked := (Bool.and_eq_true_iff.mp ok).1
  have address := (of_decide_eq_true checked).2.1
  have h := Nat.mod_mod_of_dvd t (dvd_mul_right 27 (2^c.depth))
  change (t%c.modulus)%27=t%27 at h
  rw [res] at h
  exact h.symm.trans address

theorem callback {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (selected : Selected t)
    (below : TriplingAgreementBelowWith W P (69652+73728*t)) :
    P (69652+73728*t) ↔ P (9*(69652+73728*t)-1) := by
  obtain ⟨c, mem, res⟩ := selected
  let q := t/c.modulus
  have tform : t=c.address+2^c.depth*27*q := by
    have form := (Nat.mod_add_div t c.modulus).symm
    rw [res] at form
    simpa only [q,Chart.modulus,Nat.mul_comm 27 (2^c.depth)] using form
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bank_checked c mem)).2
  have base : (Row224AffineRelay.parentRay c.address c.depth 27).eval q=69652+73728*t := by
    simpa only [Row224Height10SingleGate.B,←tform] using
      Row224AffineRelay.parent_eval c.address c.depth 27 q
  rw [←base] at below ⊢
  exact Row224AffineRelay.pay_checked hp Row224AffineTariff.bound
    Row224AffineTariff.bound_spec c.address c.depth 27 c.gates ok q below

theorem callback_index {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (selected : SelectedIndex k)
    (below : TriplingAgreementBelowWith W P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  have form : 244+288*k=69652+73728*(k/256) := by
    have eq := Nat.mod_add_div k 256
    rw [selected.1] at eq
    omega
  rw [form] at below ⊢
  exact callback hp (k/256) selected.2 below

#print axioms bank_checked
#print axioms bank_length
#print axioms weighted_count
#print axioms callback_index

def Hit (B : ℕ) : Prop := B%288=244 ∧ SelectedIndex (B/288)

instance (B : ℕ) : Decidable (Hit B) := by unfold Hit; infer_instance

theorem hit_iff_index (k : ℕ) : Hit (244+288*k) ↔ SelectedIndex k := by
  have imod : (244+288*k)%288=244 := by omega
  have idiv : (244+288*k)/288=k := by omega
  simp only [Hit,imod,idiv,true_and]

private theorem step_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

theorem collatz_iff_remaining (depth cutoff : ℕ) :
    (∀ n, 0<n → ReachesOne n) ↔
      Row224LearnedIndependentCriterion.Remaining depth cutoff Hit ReachesOne :=
  Row224LearnedIndependentCriterion.collatz_iff_remaining depth cutoff Hit
    (fun k hit => callback_index step_inv k ((hit_iff_index k).mp hit))

def HitWithSigned (B : ℕ) : Prop := Hit B ∨ Row224SignedCycleDonor.Hit B

instance (B : ℕ) : Decidable (HitWithSigned B) := by unfold HitWithSigned; infer_instance

theorem collatz_iff_remaining_with_signed (depth cutoff : ℕ) :
    (∀ n, 0<n → ReachesOne n) ↔
      Row224LearnedIndependentCriterion.Remaining depth cutoff HitWithSigned ReachesOne :=
  Row224LearnedIndependentCriterion.collatz_iff_remaining depth cutoff HitWithSigned
    (fun k hit below => hit.elim
      (fun h => callback_index step_inv k ((hit_iff_index k).mp h) below)
      (fun h => Row224SignedCycleDonor.pay step_inv h below))

#print axioms collatz_iff_remaining
#print axioms collatz_iff_remaining_with_signed

end CollatzConjecture.Row224Phase22Bank
