import Collatz.Community.Ledger.Row224FourHeights
import Collatz.Community.Ledger.ThreeRow314StoppedArms

namespace CollatzConjecture.Row314AffineMeeting

open TriplingNineStackedThree ThreeGradeLadder ThreeOriginalPrices
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

abbrev parent (h : ℕ) := 82 + 288 * h

/-- The two shortcut iterates have the same intercept and the same slope
after extending the seed to its entire binary cylinder. -/
def Match (clock b : ℕ) : Prop :=
  shortcutStep^[clock] b = shortcutStep^[clock] (9*b-1) ∧
    oddc clock b = oddc clock (9*b-1) + 2

instance (clock b : ℕ) : Decidable (Match clock b) := by
  unfold Match
  infer_instance

theorem cylinder {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {clock b : ℕ} (bp : 0 < b) (hit : Match clock b) (t : ℕ) :
    Q P (b + 2^clock * t) := by
  have left := affine_run inv clock b t
  have right := affine_run inv clock (9*b-1) (9*t)
  have eq : 9*b-1 + 2^clock*(9*t) = 9*(b+2^clock*t)-1 := by
    rw [show 2^clock*(9*t) = 9*(2^clock*t) by ring]
    omega
  rw [eq] at right
  rw [hit.1, hit.2] at left
  have slope : 3^(oddc clock (9*b-1)+2)*t = 3^(oddc clock (9*b-1))*(9*t) := by
    rw [pow_add]
    ring
  rw [slope] at left
  exact left.trans right.symm

/-- A proposed depth is checked by two finite shortcut runs. -/
def HitAt (depth h : ℕ) : Prop :=
  Match (depth+5) (parent (h % 2^depth))

instance (depth h : ℕ) : Decidable (HitAt depth h) := by
  unfold HitAt
  infer_instance

def Hit (h : ℕ) : Prop := ∃ depth, HitAt depth h

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (hHit : Hit h) : Q P (parent h) := by
  obtain ⟨d, hit⟩ := hHit
  have eq : parent h = parent (h % 2^d) + 2^(d+5)*(9*(h / 2^d)) := by
    calc
      parent h = parent (h % 2^d + 2^d*(h / 2^d)) := by rw [Nat.mod_add_div]
      _ = _ := by unfold parent; rw [pow_add]; ring
  rw [eq]
  exact cylinder inv (b := parent (h % 2^d)) (by unfold parent; omega) hit _

/-- The row-314 guard common to the four-height rank and its caller-price successors. -/
def Live314 (h : ℕ) : Prop :=
  ¬ (2^6 ∣ 46+162*h ∨ 2^7 ∣ 56+216*h ∨
    ∃ g w : ℕ, 3*(parent h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)

/-- This cut applies without a comparison between the two ranks. -/
theorem cut_at_rank {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) :
    (∀ h, Live314 h → TriplingAgreementBelowWith W P (parent h) → Q P (parent h)) ↔
    (∀ h, Live314 h → ¬ Hit h → TriplingAgreementBelowWith W P (parent h) → Q P (parent h)) := by
  constructor
  · intro all h live _ below
    exact all h live below
  · intro residual h live below
    by_cases hit : Hit h
    · exact pay inv hit
    · exact residual h live hit below

def Residual (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (Row224FourHeights.weight L) P (244+576*t) →
      Q P (244+576*t)) ∧
  (∀ h, Live314 h → ¬ Hit h → TriplingAgreementBelowWith (Row224FourHeights.weight L)
      P (parent h) → Q P (parent h))

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row224FourHeights.Remaining L P ↔ Residual L P := by
  exact and_congr_right fun _ => cut_at_rank inv (Row224FourHeights.weight L)

theorem open_steps_iff {L : ℕ} (big : 2^30 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Residual L ReachesOne := by
  exact (Row224FourHeights.open_steps_iff_remaining big).trans (remaining_iff invariant L)

/-- Explicit cylinders in all five otherwise open own heights, in height order. -/
theorem five_cylinders (h : ℕ) :
    (h%2048=70 ∨ h%1024=979 ∨ h%8192=6229 ∨ h%4096=3345 ∨ h%32768=30825) →
    Hit h := by
  rintro (r|r|r|r|r)
  · refine ⟨11, ?_⟩
    change Match 16 (parent (h % 2048))
    rw [r]
    decide +kernel
  · refine ⟨10, ?_⟩
    change Match 15 (parent (h % 1024))
    rw [r]
    decide +kernel
  · refine ⟨13, ?_⟩
    change Match 18 (parent (h % 8192))
    rw [r]
    decide +kernel
  · refine ⟨12, ?_⟩
    change Match 17 (parent (h % 4096))
    rw [r]
    decide +kernel
  · refine ⟨15, ?_⟩
    change Match 20 (parent (h % 32768))
    rw [r]
    decide +kernel

/-- The displayed cylinders lie entirely in the prior guard. -/
theorem five_live (h : ℕ)
    (cell : h%2048=70 ∨ h%1024=979 ∨ h%8192=6229 ∨ h%4096=3345 ∨ h%32768=30825) :
    Live314 h := by
  rintro (own|comp|⟨g,w,eq,_⟩)
  · norm_num at own
    omega
  · norm_num at comp
    omega
  · have dvd : (4194304:ℕ) ∣ 4^(g+11)*w := by
      apply dvd_mul_of_dvd_left _ w
      change (4:ℕ)^11 ∣ 4^(g+11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨k,hk⟩ := dvd
    rw [hk] at eq
    unfold parent at eq
    omega

#print axioms cylinder
#print axioms pay
#print axioms cut_at_rank
#print axioms open_steps_iff
#print axioms five_cylinders
#print axioms five_live

end CollatzConjecture.Row314AffineMeeting
