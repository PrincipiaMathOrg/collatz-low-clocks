import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified B15: the two positive full ternary lines

Formalizes the two `t ≡ 1, 2 (mod 9)` progressions of tile (2,15) from
n-6252401ee3 at every Unified rank `WalletUnifiedResidual.V J`.
The first line is a four-helper `AffineHelperChain`; the second is two
helper branches joined by `WalletBottomFork.fork`.  This closes two
positive congruences only: the other B15 classes, both callbacks, and
Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedB15TernaryLines
open WalletBottomFork
open AffineHelperChain (Chain Hop)
open ThreeHeightSixGateCertificates (Form value)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- The `t = 1 + 9z` helper chain of n-6252401ee3. -/
def route1 : Chain :=
  ⟨⟨25456402, 169869312⟩, 21,
    [⟨⟨707122, 4718592⟩, true, 19, 19⟩,
     ⟨⟨16971058, 113246208⟩, false, 22, 22⟩,
     ⟨⟨10739476, 71663616⟩, true, 15, 15⟩,
     ⟨⟨5656978, 37748736⟩, false, 22, 22⟩], 21⟩

theorem line_one (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25456402 169869312 :=
  path (face J) hinv route1 (by decide +kernel)

theorem line_two (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44330770 169869312 := by
  intro z below
  change TriplingAgreementBelowWith (WalletUnifiedResidual.V J) P
    (value ⟨44330770, 169869312⟩ z) at below
  change P (value ⟨44330770, 169869312⟩ z) ↔
    P (9 * value ⟨44330770, 169869312⟩ z - 1)
  have base : Joins ⟨44330770, 169869312⟩ 21
      ⟨1248212, 4782969⟩ ⟨11233898, 43046721⟩ := by decide +kernel
  obtain ⟨lo, hi⟩ := labels hinv base z
  have bb : OnFloor ⟨44330770, 169869312⟩ := by decide
  -- Branch A: buyer lower arm to `v - 1`.
  have l₁ := link (face J) hinv bb below ⟨3506635, 13436928⟩ 11
    ⟨416071, 1594323⟩ ⟨1248212, 4782969⟩ (by decide) (by decide +kernel)
  have l₂ := link (face J) hinv bb below ⟨5541355, 21233664⟩ 18
    ⟨11233919, 43046721⟩ ⟨416071, 1594323⟩ (by decide) (by decide +kernel)
  have l₃ := link (face J) hinv bb below ⟨22165426, 84934656⟩ 20
    ⟨138692, 531441⟩ ⟨11233919, 43046721⟩ (by decide) (by decide +kernel)
  have l₄ := link (face J) hinv bb below ⟨18702100, 71663616⟩ 15
    ⟨138692, 531441⟩ ⟨416072, 1594323⟩ (by decide) (by decide +kernel)
  have l₅ := link (face J) hinv bb below ⟨9851275, 37748736⟩ 22
    ⟨3744632, 14348907⟩ ⟨416072, 1594323⟩ (by decide) (by decide +kernel)
  have branchA : P (value ⟨1248212, 4782969⟩ z) ↔
      P (value ⟨3744632, 14348907⟩ z) :=
    l₁.symm.trans (l₂.symm.trans (l₃.symm.trans (l₄.trans l₅.symm)))
  -- Branch B: buyer lower arm to `9v - 1`.
  have l₆ := link (face J) hinv bb below ⟨37404082, 143327232⟩ 16
    ⟨1248212, 4782969⟩ ⟨1248211, 4782969⟩ (by decide) (by decide +kernel)
  have l₇ := link (face J) hinv bb below ⟨37404091, 143327232⟩ 16
    ⟨1248211, 4782969⟩ ⟨33701696, 129140163⟩ (by decide) (by decide +kernel)
  have branchB : P (value ⟨1248212, 4782969⟩ z) ↔
      P (value ⟨33701696, 129140163⟩ z) :=
    l₆.trans l₇
  -- The buyer upper arm is `3v - 1`; the fork joins it to a branch.
  have f := fork hinv (w := value ⟨3744633, 14348907⟩ z)
    (by unfold value; dsimp; omega)
  unfold EitherSide at f
  rw [show 3 * value ⟨3744633, 14348907⟩ z - 1 =
        value ⟨11233898, 43046721⟩ z by unfold value; dsimp; omega,
      show value ⟨3744633, 14348907⟩ z - 1 =
        value ⟨3744632, 14348907⟩ z by unfold value; dsimp; omega,
      show 9 * value ⟨3744633, 14348907⟩ z - 1 =
        value ⟨33701696, 129140163⟩ z by unfold value; dsimp; omega] at f
  refine lo.trans (Iff.trans ?_ hi.symm)
  rcases f with h | h
  · exact branchA.trans h.symm
  · exact branchB.trans h.symm

end CollatzConjecture.UnifiedB15TernaryLines
