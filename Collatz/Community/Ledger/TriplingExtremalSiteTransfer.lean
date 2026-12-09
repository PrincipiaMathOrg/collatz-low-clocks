import Collatz.Ledger.TriplingChargedMinusOneReturn

/-! Transfer a solver uniform in compatible weights to a parent at an arbitrary
rank. The auxiliary weight uses the existing maximal compatible weight away
from the selected site, where it uses the intrinsic minimum. -/
namespace CollatzConjecture.TriplingExtremalSiteTransfer

/-- The three hypotheses of the protected-price clause of compatibility. -/
abbrev ForcedRaw (a : ℕ) : Prop :=
  extendedTriplingWeight a = a ∧
    (a % 4 ≠ 1 ∨ (3*a+1) % 512 = 128) ∧ a % 262144 ≠ 194543

def donor (c a : ℕ) : ℕ :=
  if a=c then extendedTriplingWeight c else triplingMaximalRaisedWeight a

theorem compatible (c : ℕ) : TriplingRaisedWeightCompatible (donor c) := by
  have hm := triplingMaximalRaisedWeight_compatible
  refine ⟨?_, ?_, ?_⟩
  · intro a
    by_cases h : a=c
    · subst a; simp [donor]
    · simpa [donor, h] using hm.1 a
  · intro a
    by_cases h : a=c
    · subst a; simpa [donor] using (hm.1 c).trans (hm.2.1 c)
    · simpa [donor, h] using hm.2.1 a
  · intro a raw classes reserve
    by_cases h : a=c
    · subst a; simp [donor,raw]
    · simpa [donor, h] using hm.2.2 a raw classes reserve

/-- This auxiliary weight realizes simultaneously the strict predecessors
that occur for every compatible weight. -/
theorem predecessor_iff {a c : ℕ} :
    donor c a < donor c c ↔ ∀ V : ℕ→ℕ, TriplingRaisedWeightCompatible V → V a<V c := by
  constructor
  · intro cheaper V hv
    have ne : a≠c := by rintro rfl; exact Nat.lt_irrefl _ cheaper
    have strict : triplingMaximalRaisedWeight a < extendedTriplingWeight c := by
      simpa [donor, ne] using cheaper
    exact ((triplingMaximalRaisedWeight_ge hv a).trans_lt strict).trans_le (hv.1 c)
  · intro all
    exact all (donor c) (compatible c)

/-- The original parent rank R can be arbitrary. Only unavoidable admitted
predecessors must fit its strict induction budget. -/
theorem of_unavoidable {R : ℕ→ℕ} {P : ℕ→Prop} {B c : ℕ} {result : Prop}
    (below : TriplingAgreementBelowWith R P B)
    (fence : ∀ a, 0<a → a%9=1 →
      (∀ V : ℕ→ℕ, TriplingRaisedWeightCompatible V → V a<V c) → R a<R B)
    (solve : ∀ V : ℕ→ℕ, TriplingRaisedWeightCompatible V →
      TriplingAgreementBelowWith V P c → result) : result := by
  apply solve (donor c) (compatible c)
  intro a positive admitted cheaper
  exact below a positive admitted (fence a positive admitted (predecessor_iff.mp cheaper))

private theorem full_ceiling_of_not_forced {a : ℕ} (off : ¬ForcedRaw a) :
    triplingMaximalRaisedWeight a = 1048576*a := by
  unfold triplingMaximalRaisedWeight
  split_ifs with covered
  · have cases : extendedTriplingWeight a = a ∨ extendedTriplingWeight a=1048576*a := by
      unfold extendedTriplingWeight; split_ifs <;> simp
    exact cases.resolve_left (fun raw => off ⟨raw,covered.1,covered.2⟩)
  · rfl

/-- If R obeys the numerical global cap, only admitted mandatory-raw
sites below the selected intrinsic price need a separate comparison. -/
theorem of_forced_raw {R : ℕ→ℕ} {P : ℕ→Prop} {B c : ℕ} {result : Prop}
    (cap : ∀ a, R a ≤ 1048576*a) (room : extendedTriplingWeight c ≤ R B)
    (below : TriplingAgreementBelowWith R P B)
    (fence : ∀ a, 0<a → a%9=1 → a≠c → ForcedRaw a →
      a<extendedTriplingWeight c → R a<R B)
    (solve : ∀ V : ℕ→ℕ, TriplingRaisedWeightCompatible V →
      TriplingAgreementBelowWith V P c → result) : result := by
  apply solve (donor c) (compatible c)
  intro a positive admitted cheaper
  have ne : a≠c := by rintro rfl; exact Nat.lt_irrefl _ cheaper
  have strict : triplingMaximalRaisedWeight a < extendedTriplingWeight c := by
    simpa [donor, ne] using cheaper
  apply below a positive admitted
  by_cases h : ForcedRaw a
  · apply fence a positive admitted ne h
    have ha := (triplingMaximalRaisedWeight_compatible.1 a).trans_lt strict
    simpa only [h.1] using ha
  · rw [full_ceiling_of_not_forced h] at strict
    exact ((cap a).trans_lt strict).trans_le room

#print axioms compatible
#print axioms predecessor_iff
#print axioms of_unavoidable
#print axioms of_forced_raw
end CollatzConjecture.TriplingExtremalSiteTransfer
