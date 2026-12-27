import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Collatz.Community.Ledger.FifthDirectInteriorBook
import Collatz.Community.Ledger.FifthUniversalPrice
namespace CollatzConjecture.FifthDirectInteriorPay
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Function
open FifthDirectInteriorBook (row index helper)
open FifthCarryAxis (b d h)
open FifthUniversalPrice (W)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

theorem unit (E : ℕ→Prop) (L : ℕ) (i : Fin 18) (u : ℕ) : W E L (helper i u)=helper i u := by
  let c:=helper i u
  obtain ⟨_,five,nr,_,_⟩ := FifthDirectInteriorBook.bounds i u
  have low : LowDonors c := Or.inr (Or.inl (FifthDirectInteriorBook.interior i u))
  have floor : Row314StratifiedPrice.Floor LowDonors c := Or.inl low
  have price : Row314MiddleRaise.price E c=1 := by
    rw [Row314MiddleRaise.at_floor floor]
    unfold Row314MiddleRaise.old
    rw [Row314TwoFamilyPrice.off_six grade (by change helper i u%4608≠946;omega),
      Row314FlexiblePrice.at_not_one grade (by change helper i u%576≠82;omega)]
    exact Row314StratifiedPrice.of_A grade five nr low
  have eq : c=2098+2304*(c/2304) := by change helper i u=2098+2304*(helper i u/2304);omega
  have live : ThreeRow224Price.Live c := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight L (Row314MiddleRaise.price E) _ c=c
  rw [ThreeRow314Price.at_open314 live (by change helper i u%288=82;omega),price,Nat.one_mul]

theorem cheaper (E : ℕ→Prop) (L : ℕ) (i : Fin 18) (u : ℕ) :
    W E L (helper i u)<W E L (b (index i u)) ∧
    ((row i).lowerDonor=true → W E L (helper i u)<W E L (d (index i u))) := by
  obtain ⟨_,_,_,small,tiny⟩:=FifthDirectInteriorBook.bounds i u
  obtain ⟨bp,dp,_,_⟩:=FifthUniversalPrice.prices E L (index i u)
  rw [unit,bp,dp]
  exact ⟨small,tiny⟩

theorem cheaper_donor_iff (E : ℕ→Prop) (L : ℕ) (i : Fin 18) (u : ℕ) :
    W E L (helper i u)<W E L (d (index i u)) ↔ (row i).lowerDonor=true := by
  obtain ⟨_,dp,_,_⟩:=FifthUniversalPrice.prices E L (index i u)
  rw [unit,dp]
  unfold d
  fin_cases i <;> simp [helper,index,row] <;> omega

theorem original_paid (E : ℕ→Prop) (L : ℕ) (i : Fin 18) (u : ℕ) :
    Row314CommonRank.Paid (W E L) (h (index i u)) := by
  obtain ⟨pos,five,_⟩:=FifthDirectInteriorBook.bounds i u
  obtain ⟨lo,hi⟩:=FifthDirectInteriorBook.meet i u
  apply Or.inr;apply Or.inr;apply Or.inl
  have source : Row314TariffBottom.parent (h (index i u))=b (index i u) :=
    (FifthCarryAxis.source _).1.symm
  change ∃ c,0<c ∧ c%9=1 ∧ W E L c<W E L (Row314TariffBottom.parent (h (index i u))) ∧
    Row314SmallerTransfers.Meets (Row314TariffBottom.parent (h (index i u))) c ∧
    Row314SmallerTransfers.Meets (9*Row314TariffBottom.parent (h (index i u))-1) (9*c-1)
  rw [source]
  exact ⟨_,pos,by omega,(cheaper E L i u).1,lo,hi⟩

theorem both_at {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop) (L x : ℕ)
    (i : Fin 18) (u : ℕ) (fits : helper i u<W E L x)
    (below : TriplingAgreementBelowWith (W E L) P x) : Q P (b (index i u)) ∧ Q P (d (index i u)) := by
  obtain ⟨pos,five,_⟩:=FifthDirectInteriorBook.bounds i u
  obtain ⟨lo,hi⟩:=FifthDirectInteriorBook.meet i u
  have paid:=below (helper i u) pos (by omega) (by rw [unit];exact fits)
  have qb : Q P (b (index i u)) := (meet_labels inv lo).trans (paid.trans (meet_labels inv hi).symm)
  have dl:=OriginalGate54Contacts.labels inv 42 (b (index i u))
  have du:=OriginalGate54Contacts.labels inv 42 (9*b (index i u)-1)
  rw [FifthCarryAxis.lower] at dl
  rw [FifthCarryAxis.upper] at du
  exact ⟨qb,du.symm.trans (qb.symm.trans dl)⟩

private theorem shift_contact {f : ℕ → ℕ} {a y i j : ℕ}
    (hit : f^[i] a=f^[j] y) (k : ℕ) : f^[i] (f^[k] a)=f^[k+j] y := by
  rw [← Function.iterate_add_apply, Nat.add_comm i k, Function.iterate_add_apply, hit,
    ← Function.iterate_add_apply]

theorem donor_swapped (E : ℕ→Prop) (L : ℕ) (i : Fin 18) (u : ℕ)
    (win : (row i).lowerDonor=true) :
    Original54CrossedRank.Swapped (W E L) (d (index i u)) := by
  obtain ⟨pos,five,_⟩:=FifthDirectInteriorBook.bounds i u
  obtain ⟨lo,hi⟩:=FifthDirectInteriorBook.contacts i u
  refine ⟨helper i u,(row i).bi,42+(row i).ei,(row i).bu,42+(row i).eu,pos,by omega,
    (cheaper E L i u).2 win,?_,?_⟩
  · simpa only [FifthCarryAxis.lower] using shift_contact lo 42
  · simpa only [FifthCarryAxis.upper] using shift_contact hi 42

theorem lower_donor {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop) (L : ℕ)
    (i : Fin 18) (u : ℕ) (win : (row i).lowerDonor=true)
    (below : TriplingAgreementBelowWith (W E L) P (d (index i u))) : Q P (d (index i u)) := by
  have cap:=(cheaper E L i u).2 win
  rw [unit] at cap
  exact (both_at inv E L _ i u cap below).2

def N : ℕ := 1162261467

private theorem separated (i j : Fin 18) (ne : i≠j) :
    RebookedCrossedCuts.separated (row i).start (row i).period (row j).start (row j).period := by
  revert i j;decide +kernel

theorem disjoint {i j : Fin 18} (ne : i≠j) (u v : ℕ) : index i u≠index j v := by
  intro same
  have ex:=RebookedCrossedCuts.excludes (separated i j ne) u
  change (index i u)%(row j).period≠(row j).start%(row j).period at ex
  apply ex
  rw [same]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem size (i : Fin 18) : (row i).start<(row i).period ∧ (row i).period ∣ N := by
  revert i;decide +kernel
def extent (m : Fin 18→Bool) (i : Fin 18) := if m i then N/(row i).period else 0
def Includes (m : Fin 18→Bool) (t : ℕ) := ∃ i : Fin 18, ∃ u : ℕ, m i=true ∧ t=index i u


theorem membership (m : Fin 18→Bool) (t : ℕ) :
    Includes m t ↔ ∃ i : Fin 18, m i=true ∧ t%(row i).period=(row i).start := by
  constructor
  · rintro ⟨i,u,g,rfl⟩
    refine ⟨i,g,?_⟩
    unfold index
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (size i).1]
  · rintro ⟨i,g,eq⟩
    refine ⟨i,t/(row i).period,g,?_⟩
    unfold index
    rw [←eq]
    exact (Nat.mod_add_div _ _).symm

def covered (m : Fin 18→Bool) (t : ℕ) : Bool :=
  decide (∃ i : Fin 18, m i=true ∧ t%(row i).period=(row i).start)

theorem covered_iff (m : Fin 18→Bool) (t : ℕ) : covered m t=true ↔ Includes m t := by
  simp only [covered, decide_eq_true_eq, membership]

theorem paid_of_covered (E : ℕ→Prop) (L t : ℕ) (hit : covered (fun _=>true) t=true) :
    Row314CommonRank.Paid (W E L) (h t) := by
  obtain ⟨i,u,_,rfl⟩:=(covered_iff _ _).1 hit
  exact original_paid E L i u

theorem lower_of_covered {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop) (L t : ℕ)
    (hit : covered (fun i=>(row i).lowerDonor) t=true)
    (below : TriplingAgreementBelowWith (W E L) P (d t)) : Q P (d t) := by
  obtain ⟨i,u,win,rfl⟩:=(covered_iff _ _).1 hit
  exact lower_donor inv E L i u win below

theorem periodic (m : Fin 18→Bool) (t n : ℕ) : Includes m (t+N*n) ↔ Includes m t := by
  have rem (i : Fin 18) : (t+N*n)%(row i).period=t%(row i).period := by
    have div : (row i).period ∣ N*n := dvd_mul_of_dvd_left (size i).2 n
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod]
  simp only [membership,rem]

#print axioms periodic

theorem cardinality (m : Fin 18→Bool) :
    Nat.card {t : Fin N // Includes m t.val}= ∑ i : Fin 18,extent m i := by
  classical
  let dom := (i : Fin 18) × Fin (extent m i)
  have yes (z : dom) : m z.1=true := by
    by_contra h
    have hz : z.2.val<extent m z.1 := z.2.isLt
    simp [extent,h] at hz
  let f (z : dom) : {t : Fin N // Includes m t.val} := by
    have size_z : extent m z.1=N/(row z.1).period := ite_eq_left (yes z)
    have small : z.2.val<N/(row z.1).period := lt_of_lt_of_eq z.2.isLt size_z
    have bound : index z.1 z.2.val<N := calc
      (row z.1).start+(row z.1).period*z.2.val <
         (row z.1).period+(row z.1).period*z.2.val := Nat.add_lt_add_right (size z.1).1 _
      _ = (row z.1).period*(z.2.val+1) := by ring
      _ ≤ (row z.1).period*(N/(row z.1).period) := Nat.mul_le_mul_left _ small
      _ = N := Nat.mul_div_cancel' (size z.1).2
    exact ⟨⟨index z.1 z.2.val,bound⟩,z.1,z.2.val,yes z,rfl⟩
  have onto : Function.Surjective f := by
    intro t
    obtain ⟨i,u,ok,eq⟩:=t.property
    have bound:=t.val.isLt
    rw [eq] at bound
    have room : u<N/(row i).period := by
      by_contra! big
      have bad := Nat.mul_le_mul_left (row i).period big
      rw [Nat.mul_div_cancel' (size i).2] at bad
      unfold index at bound
      omega
    have h : u<extent m i := by rw [extent,ite_eq_left ok];exact room
    refine ⟨⟨i,⟨u,h⟩⟩,?_⟩
    apply Subtype.ext;apply Fin.ext;exact eq.symm
  have inj : Function.Injective f := by
    rintro ⟨i,⟨u,hu⟩⟩ ⟨j,⟨v,hv⟩⟩ eq
    have ev : index i u=index j v := congrArg (fun z=>z.val.val) eq
    obtain rfl : i=j := by by_contra ne;exact disjoint ne u v ev
    change (row i).start+(row i).period*u=(row i).start+(row i).period*v at ev
    have pos : 0<(row i).period := by have := (size i).1;omega
    obtain rfl : u=v := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel ev)
    rfl
  calc
    Nat.card {t : Fin N // Includes m t.val}=Nat.card dom :=
      Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩).symm
    _ = _ := by simp [dom,Nat.card_eq_fintype_card,Fintype.card_sigma]

theorem exact_count : Nat.card {t : Fin N // Includes (fun _=>true) t.val}=1744 := by
  rw [cardinality];decide +kernel
theorem donor_count : Nat.card {t : Fin N // Includes (fun i=>(row i).lowerDonor) t.val}=1694 := by
  rw [cardinality];decide +kernel

#print axioms disjoint
#print axioms exact_count
#print axioms donor_count

#print axioms unit
#print axioms cheaper_donor_iff
#print axioms original_paid
#print axioms both_at
#print axioms donor_swapped
#print axioms lower_donor
end CollatzConjecture.FifthDirectInteriorPay
