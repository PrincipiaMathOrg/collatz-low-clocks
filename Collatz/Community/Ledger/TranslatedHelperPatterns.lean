import Collatz.Community.Ledger.TranslatedParentSaving

namespace CollatzConjecture.TranslatedHelperPatterns
open Function Finset TranslatedParentSaving WholeParentPowerBlocks
open EvenCoverParentDensity TriplingNineStackedThree EvenCoverActualParent CommonRankParentTail

/-- All prescribed original callbacks pass at the same index. Each callback can
have its own intercept, ternary address, odd stride and bottom-row type. -/
def together {m : ℕ} (a H u : Fin m → ℕ) (A Y : ℕ) : Finset ℕ :=
  (Ioc A (A+Y)).filter fun k => ∀ i, Accepted (a i+H i*u i*k)=true

theorem many {m D A Y : ℕ} {a H u : Fin m → ℕ}
    (physical : ∀ i k, Bottom (a i+H i*u i*k))
    (stride : ∀ i, 0<H i ∧ H i≤D ∧ Odd (u i))
    (large : max cutoff ((2*m)^20*(constant*D^19))≤Y) :
    Y ≤ 2*(together a H u A Y).card := by
  classical
  let failed:=fun i : Fin m => row (a i) (H i*u i) A Y
  let lost:=univ.biUnion failed
  have each (i : Fin m) : (2*m)*(failed i).card≤Y := by
    obtain ⟨hp,cap,odd⟩:=stride i
    apply uniform_zero hp odd
    apply le_trans _ large
    gcongr
  have sum_bound : (2*m)*lost.card ≤ m*Y := by
    have bound:=card_biUnion_le (s:=univ) (t:=failed)
    have mul:=Nat.mul_le_mul_left (2*m) bound
    calc
      _ ≤ (2*m)*∑ i : Fin m, (failed i).card := mul
      _ = ∑ i : Fin m, (2*m)*(failed i).card := Finset.mul_sum ..
      _ ≤ ∑ _i : Fin m, Y := sum_le_sum (fun i _ => each i)
      _ = _ := by simp
  have cover : Ioc A (A+Y) ⊆ together a H u A Y ∪ lost := by
    intro k hk
    by_cases yes : ∀ i, Accepted (a i+H i*u i*k)=true
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,yes⟩)
    · push Not at yes
      obtain ⟨i,off⟩:=yes
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨hk,physical i k,off⟩⟩)
  have total:= (card_le_card cover).trans (card_union_le ..)
  simp only [Nat.card_Ioc,Nat.add_sub_cancel_left] at total
  by_cases pos : 0 < m
  · have h : m*(2*lost.card) ≤ m*Y := by nlinarith only [sum_bound]
    have h':=Nat.le_of_mul_le_mul_left h pos
    omega
  · have empty : IsEmpty (Fin m) := ⟨fun i => by have := i.isLt;omega⟩
    have zero : lost=∅ := by simp [lost]
    rw [zero,card_empty] at total
    omega

/-- A successful callback c can be bought at an outer parent's rank with
c ≤ W(B)+1. Its own rank W(c) does not enter the price comparison. -/
theorem spend {c B : ℕ} {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (accepted : Accepted c=true) (room : c≤W B+1)
    (below : TriplingAgreementBelowWith W P B) : P c ↔ P (9*c-1) := by
  rcases Bool.or_eq_true_iff.mp accepted with paid|hit
  · obtain ⟨j,_,ok⟩:=List.any_eq_true.mp paid
    obtain ⟨lp,rp,lo,hi⟩:=of_decide_eq_true ok
    have eq : cost=budget := by decide +kernel
    have l : cost*shortcutStep^[j] c ≤ W B := by rw [eq];omega
    have r : cost*shortcutStep^[j] (9*c-1) ≤ W B := by rw [eq];omega
    have label (n k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
    exact ((label c j).trans (small_label inv below lp l)).trans
      ((label (9*c-1) j).trans (small_label inv below rp r)).symm
  obtain ⟨_,_,ok⟩:=List.any_eq_true.mp hit
  exact direct inv ok

/-- A positive-length interval contains a simultaneous successful choice, with
the invariant comparison at every specified caller, using its exact rank. -/
theorem comparisons {m D A Y : ℕ} {a H u : Fin m → ℕ}
    (physical : ∀ i k, Bottom (a i+H i*u i*k))
    (stride : ∀ i, 0<H i ∧ H i≤D ∧ Odd (u i))
    (large : max cutoff ((2*m)^20*(constant*D^19))≤Y)
    {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∃ k∈Ioc A (A+Y), ∀ i : Fin m, let b:=a i+H i*u i*k
      Accepted b=true ∧ (∀ B, b≤W B+1 → TriplingAgreementBelowWith W P B → (P b ↔ P (9*b-1))) := by
  have bound:=many (A:=A) physical stride large
  have base : 0<cutoff := by unfold cutoff;exact Nat.pow_pos (Nat.two_pow_pos _)
  have pos := base.trans_le ((le_max_left _ _).trans large)
  obtain ⟨k,hk⟩:=card_pos.mp (show 0<(together a H u A Y).card by omega)
  obtain ⟨within,all⟩:=mem_filter.mp hk
  exact ⟨k,within,fun i => ⟨all i,fun _ room below=>spend inv (all i) room below⟩⟩

#print axioms spend
#print axioms many
#print axioms comparisons
end CollatzConjecture.TranslatedHelperPatterns
