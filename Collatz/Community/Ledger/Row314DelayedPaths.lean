import Collatz.Community.Ledger.Row314Spectrum
import Collatz.Community.Ledger.Row314PathErasure

/-! Characterize arbitrary retained sets of comparisons that reproduce the
original connectivity at every budget with a one-unit delay in residual rank.
One representative per successor rank suffices, with no ordinary contact
assumption on the representative. -/
namespace CollatzConjecture.Row314DelayedPaths
open Relation (EqvGen)
open TriplingReceiverUnionGraph (Edge)
open Row314FundedBasin (Path supports_iff_path)
open Row314PathErasure (Avoid)
open Row314PrepaidFrontier (old)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Live Source rank)
open Row314RankSpectrum (threshold live_iff odd_iff pair_iff external_gap)
open Row314ExternalPartners (original_wall rank_eq source_partner)
open ThreeLowPairRank (Q)
open private price from Collatz.Community.Ledger.Row314FundedBasin
open private pair_labels from Collatz.Community.Ledger.Row314Spectrum

variable {D : ℕ → Prop} {k t x y : ℕ}

def Covers (D : ℕ → Prop) : Prop :=
  ∀ h, Source h → ∃ c, ¬D c ∧ 0<c ∧ c%9=1 ∧ rank c = rank (parent h)+1

def Delayed (D : ℕ → Prop) : Prop :=
  ∀ k x y, Avoid rank D (k+1) x y ↔ Path old (k/2) x y

private theorem bound
    (cap : ∀ c, ¬D c → 0<c → c%9=1 → rank c ≤ k → rank c ≤ 2*t)
    (path : Avoid rank D (k+1) x y) : Path old t x y := by
  unfold Avoid at path
  induction path with
  | rel a b e =>
    rcases e with step|⟨keep,p,u,cost,rfl⟩
    · exact EqvGen.rel _ _ (Or.inl step)
    · have le : rank a < k+1 := by simpa [price,p.ne'] using cost
      exact (Row314RankSpectrum.path_iff p u t).mpr (cap a keep p u (by omega))
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ h₁ h₂ => exact EqvGen.trans _ _ _ h₁ h₂

private theorem expand (cover : Covers D) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (ask : ∀ c, ¬D c → 0<c → c%9=1 → rank c ≤ k → Q P c) :
    ∀ c, 0<c → c%9=1 → old c < k/2 → Q P c := by
  classical
  have main (n : ℕ) : ∀ c, old c=n → 0<c → c%9=1 → old c < k/2 → Q P c := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c eq p u lt
      have cheaper : ∀ a, 0<a → a%9=1 → old a < old c → Q P a :=
        fun a ap au fee => ih (old a) (fee.trans_eq eq) a rfl ap au (fee.trans lt)
      by_cases live : Live c
      · obtain ⟨h,rfl,src⟩ := live
        obtain ⟨a,keep,ap,au,cost⟩ := cover h src
        have pair := (pair_iff src ap au).mp (Or.inr cost)
        rw [rank_eq src] at cost
        exact (pair_labels pair inv cheaper).mpr (ask a keep ap au (by omega))
      · have paid : Row314CertifiedBudgetRank.Supports old c (old c) := by
          by_contra no
          exact live ((live_iff p u).mpr no)
        exact paid P inv cheaper
  exact fun c => main (old c) c rfl

theorem sufficient (drop : ∀ c, Live c → D c) (cover : Covers D) : Delayed D := by
  intro k x y
  constructor
  · apply bound
    intro c keep p u le
    have even := mt (odd_iff p u).mp (fun live => keep (drop c live))
    omega
  · intro path
    let E := Edge (price rank (k+1)) 0 (fun c => ¬D c)
    let P := EqvGen E x
    have move {a b : ℕ} (e : E a b) : P a ↔ P b := by
      have go := EqvGen.rel _ _ e
      exact ⟨fun p => EqvGen.trans _ _ _ p go,fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ go)⟩
    have inv : ∀ n, P n ↔ P (shortcutStep n) := fun _ => move (Or.inl rfl)
    have ask : ∀ c, ¬D c → 0<c → c%9=1 → rank c ≤ k → Q P c := by
      intro c keep p u le
      have lt : rank c < k+1 := by omega
      exact move (Or.inr ⟨keep,p,u,by simpa [price,p.ne'] using lt,rfl⟩)
    exact (Row314FundedBasin.label inv (expand cover inv ask) path).mp (EqvGen.refl x)

theorem must_drop (delay : Delayed D) : ∀ c, Live c → D c := by
  rintro _ ⟨h,rfl,src⟩
  by_contra keep
  have p : 0<parent h := by unfold parent; omega
  have u : parent h%9=1 := by unfold parent; omega
  have edge : Avoid rank D (rank (parent h)+1) (parent h) (9*parent h-1) :=
    EqvGen.rel _ _ (Or.inr ⟨keep,p,u,by simp [price,p.ne'],rfl⟩)
  have path := (delay _ _ _).mp edge
  rw [show rank (parent h)/2 = old (parent h) by rw [rank_eq src]; omega] at path
  exact original_wall src ((supports_iff_path ..).mpr path)

theorem must_cover (delay : Delayed D) : Covers D := by
  intro h src
  by_contra miss
  have p : 0<parent h := by unfold parent; omega
  have u : parent h%9=1 := by unfold parent; omega
  have path : Avoid rank D (rank (parent h)+1+1) (parent h) (9*parent h-1) := by
    apply (delay _ _ _).mpr
    rw [Row314RankSpectrum.path_iff p u,rank_eq src]
    omega
  apply original_wall src
  apply (supports_iff_path ..).mpr
  refine bound ?_ path
  intro c keep cp cu le
  have ne : rank c ≠ rank (parent h)+1 := fun eq => miss ⟨c,keep,cp,cu,eq⟩
  have even := mt (odd_iff cp cu).mp (fun live => keep (must_drop delay c live))
  rw [rank_eq src] at ne le
  omega

theorem delayed_iff : Delayed D ↔ (∀ c, Live c → D c) ∧ Covers D :=
  ⟨fun d => ⟨must_drop d,must_cover d⟩,fun h => sufficient h.1 h.2⟩

theorem external : Delayed (fun c => c%576=82) := by
  apply sufficient (fun _ live => (Row314ResidualBuyerRank.live_facts live).1)
  intro h src
  obtain ⟨c,p,u,out,arms⟩ := source_partner src
  exact ⟨c,out,p,u,external_gap src p u out arms⟩

#print axioms delayed_iff
#print axioms external
end CollatzConjecture.Row314DelayedPaths
