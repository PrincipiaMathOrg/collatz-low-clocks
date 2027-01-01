import Collatz.Community.Ledger.TriplingOneFamilyTariffFaces
import Collatz.Community.Ledger.TriplingOneFamilyWitnessRecord

namespace CollatzConjecture.TriplingOneFamilyTariffApplications
open TriplingOneFamilyTariffFaces TriplingOneFamilySourceExcision TriplingOneFamilyWitnessRecord
open private native quarter from Collatz.Community.Ledger.TriplingOneFamilyTariffFaces

/-- This family belongs to cell 6 of the original eight-cell retained-word selector. -/
theorem retained12068_phase (t m u : ℕ)
    (shape : 3*head12068 t+20=2^(m+6)*u) : t%8=6 := by
  rw [show 2^(m+6)*u=64*(2^m*u) by ring] at shape
  unfold head12068 at shape
  omega

/-- At the centre -20/3 the two ordinary physical words again reach the common towers. -/
theorem direct12068_retained {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t m u : ℕ) (hu : 0<u)
    (shape : 3*head12068 t+20=2^(m+6)*u)
    (meeting : P (3*(3^(m+1)*u)-1) ↔ P (3^(m+1)*u-1)) : Gate P (parent12068 t) := by
  let x:=2^m*u
  let k:=head12068 t/64
  have hx : 3*head12068 t+20=64*x := by rw [shape]; dsimp [x]; ring
  have lk : head12068 t=36+64*k := by dsimp [k]; omega
  have rk : 3*head12068 t-2=106+192*k := by omega
  have ul : 9*x-1=17+27*k := by omega
  have ur : 3*x-1=5+9*k := by omega
  have l : P (head12068 t) ↔ P (9*x-1) := by
    rw [lk,ul]
    exact native hp k (36,64) (17,27) "HHOHOO" (by decide +kernel)
  have r : P (3*head12068 t-2) ↔ P (3*x-1) := by
    rw [rk,ur]
    exact native hp k (106,192) (5,9) "HOHHHH" (by decide +kernel)
  exact (faces12068 hp t).mpr (l.trans ((common_towers hp m u hu meeting).trans r.symm))

theorem direct12068_retained_mod4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t m u : ℕ) (hu : 0<u) (shape : 3*head12068 t+20=2^(m+6)*u)
    (phase : (3^(m+1)*u)%4=3) : Gate P (parent12068 t) :=
  direct12068_retained hp t m u hu shape (quarter hp phase)

theorem paid12068_retained {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (small : SmallSegment P (149218997321098+338151365148672*v)) : Gate P (149218997321098+338151365148672*v) := by
  have l : P (149218997321098+338151365148672*v) ↔ P (607859245+1377495072*v) :=
    native hp v (149218997321098,338151365148672) (607859245,1377495072) "HOHHHOHHHOHHHHHOHHHOHHHHOOHHH" (by decide +kernel)
  have r : P (9*(149218997321098+338151365148672*v)-1) ↔ P (512881238+1162261467*v) := by
    rw [show 9*(149218997321098+338151365148672*v)-1=1342970975889881+3043362286338048*v by omega]
    exact native hp v (1342970975889881,3043362286338048) (512881238,1162261467) "OHOOHHHHHOHHHHOHHOHHHHHHHHHHOHHOHH" (by decide +kernel)
  have ly := small (607859245+1377495072*v) (by omega) (by omega)
  have rz := small (512881238+1162261467*v) (by omega) (by omega)
  exact l.trans (ly.trans (rz.symm.trans r.symm))

section SourceRecord
variable {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt)
    (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
include step replacement budget retained

/-- Produce the exact segment used by both paid physical comparisons at their original B. -/
theorem source_segment {B : ℕ}
    (below : TriplingAgreementBelowWith (supportRank keep) P B) : SmallSegment P B := by
  classical
  have cap : B ≤ supportRank keep B := by
    by_cases h : keep B <;> simp [supportRank,h] <;> omega
  intro x positive price
  have fit : 196609*x ≤ supportRank keep B := (Nat.le_of_lt price).trans cap
  exact initial_interval step replacement budget retained below fit x positive (Nat.le_refl x)

theorem source_paid12068 (hp : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : TriplingAgreementBelowWith (supportRank keep) P (22412235390346+84537841287168*v)) :
    Gate P (22412235390346+84537841287168*v) :=
  paid12068 hp v (source_segment step replacement budget retained below)

theorem source_paid12176 (hp : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : TriplingAgreementBelowWith (supportRank keep) P (2862878991596938+8115632763568128*v)) :
    Gate P (2862878991596938+8115632763568128*v) :=
  paid12176 hp v (source_segment step replacement budget retained below)
theorem source_paid12068_retained (hp : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : TriplingAgreementBelowWith (supportRank keep) P (149218997321098+338151365148672*v)) :
    Gate P (149218997321098+338151365148672*v) :=
  paid12068_retained hp v (source_segment step replacement budget retained below)
end SourceRecord

#print axioms retained12068_phase
#print axioms direct12068_retained
#print axioms direct12068_retained_mod4
#print axioms paid12068_retained
#print axioms source_segment
#print axioms source_paid12068
#print axioms source_paid12176
#print axioms source_paid12068_retained
end CollatzConjecture.TriplingOneFamilyTariffApplications
