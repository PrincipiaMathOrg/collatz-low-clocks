import Mathlib

namespace CollatzConjecture.GuardCatalogueHit

/- Abstract conditional core for lean-514eabb25656
(Guard automatic catalogue-hit owner lines).

`Hit w line` is an abstract catalogue hit, `OwnerEligible line`
abstract owner eligibility, `SixOrSpecial line` the abstract
Six/special criterion, and `Guard w` the abstract Guard
predicate. The catalogue, the actual Six/special criteria, and
the identification of Guard with the Marked Remaining guard are
explicit unproved links; nothing here proves them. Proved from
the stated criterion hypothesis alone:
(1) Guard holds for every `w` having an owner-eligible
    Six/special catalogue hit;
(2) contrapositive: failure of Guard excludes such a hit;
(3) line-wise: every owner line that is hit and Six/special
    witnesses Guard;
(4) if every owner-eligible line is Six/special, any
    owner-eligible hit gives Guard. -/

variable {Line : Type*} {Hit : ℕ → Line → Prop}
  {OwnerEligible SixOrSpecial : Line → Prop} {Guard : ℕ → Prop}

/-- The Six/special criterion, as an explicit hypothesis. -/
def Criterion (Hit : ℕ → Line → Prop)
    (OwnerEligible SixOrSpecial : Line → Prop) (Guard : ℕ → Prop) : Prop :=
  ∀ w : ℕ, ∀ line : Line,
    Hit w line → OwnerEligible line → SixOrSpecial line → Guard w

theorem guard_of_hit (hcrit : Criterion Hit OwnerEligible SixOrSpecial Guard)
    {w : ℕ} {line : Line} (hhit : Hit w line)
    (hown : OwnerEligible line) (hsix : SixOrSpecial line) :
    Guard w :=
  hcrit w line hhit hown hsix

theorem guard_all_w (hcrit : Criterion Hit OwnerEligible SixOrSpecial Guard)
    (hexists : ∀ w : ℕ, ∃ line : Line,
      Hit w line ∧ OwnerEligible line ∧ SixOrSpecial line) :
    ∀ w : ℕ, Guard w := by
  intro w
  obtain ⟨line, hhit, hown, hsix⟩ := hexists w
  exact hcrit w line hhit hown hsix

theorem no_hit_of_not_guard
    (hcrit : Criterion Hit OwnerEligible SixOrSpecial Guard)
    {w : ℕ} (hguard : ¬ Guard w) :
    ∀ line : Line, Hit w line → OwnerEligible line → ¬ SixOrSpecial line := by
  intro line hhit hown hsix
  exact hguard (hcrit w line hhit hown hsix)

theorem guard_of_owner_hit_all_six
    (hcrit : Criterion Hit OwnerEligible SixOrSpecial Guard)
    (hall : ∀ line : Line, OwnerEligible line → SixOrSpecial line)
    {w : ℕ} {line : Line} (hhit : Hit w line)
    (hown : OwnerEligible line) :
    Guard w :=
  hcrit w line hhit hown (hall line hown)

theorem guard_of_finset_hit
    (hcrit : Criterion Hit OwnerEligible SixOrSpecial Guard)
    {w : ℕ} {lines : Finset Line}
    (hexists : ∃ line ∈ lines,
      Hit w line ∧ OwnerEligible line ∧ SixOrSpecial line) :
    Guard w := by
  obtain ⟨line, -, hhit, hown, hsix⟩ := hexists
  exact hcrit w line hhit hown hsix

theorem not_guard_imp_no_eligible_six_hit
    (hcrit : Criterion Hit OwnerEligible SixOrSpecial Guard)
    {w : ℕ} (hguard : ¬ Guard w) :
    ¬ ∃ line : Line,
      Hit w line ∧ OwnerEligible line ∧ SixOrSpecial line := by
  rintro ⟨line, hhit, hown, hsix⟩
  exact hguard (hcrit w line hhit hown hsix)

end CollatzConjecture.GuardCatalogueHit
