import Collatz.Community.Ledger.ThreeLevelFunctionRank
import Collatz.Community.Ledger.Row224HeightSixOwnRow
import Collatz.Community.Ledger.Row314ThreeClassBooks
import Collatz.Community.Ledger.Row314MoreOwnRowBooks
import Collatz.Community.Ledger.Row314NearEightyTwo

/-!
Row 314 is paid.

Paid: every caller `1522+2304*t`, `370+4608*t`, `82+576*t`, `2098+2304*t`, `2674+9216*t`, and
every caller `946+4608*t` outside `t % 8192 = 7585`.  With the landed low guards these are all
residue classes of row 314, and the left-out family `b % 37748736 = 34952626` is exactly
`4^11 ∣ 3*b-278`, the landed seed guard.  So no open caller of row 314 is left at this rank.

Level order of the bottom callers: cheap callers of row 224 (heights 3, 4, 5, 7) at level 0;
row 224 at exact height six at level 1 (it buys only its own row); the first three classes of
row 314 at level 2 (they buy only row 224); the other three at level 3 (they buy row 224 and
level 2); row 303 at height five at level 4 and everything else at level 5.  Rows 303 and 224
height six stay closed at this rank.
-/
namespace CollatzConjecture.Row314Closed
open TriplingNineStackedThree
open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Height6)
open ThreeFourLevelRank (Open budget)
open ThreeLevelFunctionRank (Levels)
open MenuGateCertificates (Cls Other)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

/-- The classes of row 314 paid by row 224 alone. -/
def Low314 (b : ℕ) : Prop :=
  b%2304=1522 ∨ b%4608=370 ∨ b%576=82

/-- The classes of row 314 paid by row 224 and the classes above. -/
def Class314 (b : ℕ) : Prop :=
  b%2304=2098 ∨ b%9216=2674 ∨ (b%4608=946 ∧ b%37748736≠34952626)

instance (b : ℕ) : Decidable (Low314 b) := by
  unfold Low314
  infer_instance

instance (b : ℕ) : Decidable (Class314 b) := by
  unfold Class314
  infer_instance

open Classical in
/-- The level of a caller. -/
noncomputable def level (b : ℕ) : ℕ :=
  if ¬Cheap7 b ∨ Height6 b then 5 else
  if b%288=91 then 5 else
  if b%576=523 then 4 else
  if Class314 b then 3 else
  if Low314 b then 2 else
  if b%4608=2836 then 1 else 0

noncomputable def levels : Levels where
  top := 5
  lvl := level
  le_top := by
    intro b
    unfold level
    split_ifs <;> omega
  full := by
    intro b h
    unfold level
    rw [if_pos h]

/-- The rank: the landed weight times `step ^ level`. -/
noncomputable abbrev weight := ThreeLevelFunctionRank.W levels budget

private theorem buy {b c : ℕ} {P : ℕ → Prop} (hb : Bottom b) (bp : 0<b)
    (lower : level c < level b) (cheap : Cheap7 c) (six : ¬Height6 c) (pos : 0<c)
    (unit : c%9=1) (size : c ≤ 2^34*b) (below : TriplingAgreementBelowWith weight P b) :
    Q P c :=
  ThreeLevelFunctionRank.buy levels hb bp lower cheap six pos unit size below

private theorem level_cheap {c : ℕ} (cheap : Cheap7 c) (six : ¬Height6 c) :
    level c =
      if c%288=91 then 5 else if c%576=523 then 4 else if Class314 c then 3 else
      if Low314 c then 2 else if c%4608=2836 then 1 else 0 := by
  unfold level
  rw [if_neg (by tauto)]

private theorem level_ge {b n : ℕ}
    (h : n ≤ (if b%288=91 then 5 else if b%576=523 then 4 else if Class314 b then 3 else
      if Low314 b then 2 else if b%4608=2836 then 1 else 0)) (top : n ≤ 5) : n ≤ level b := by
  unfold level
  split_ifs at h ⊢ <;> omega

/-- Row 224 at exact height six at this rank. -/
theorem six {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (2836+4608*t)) : Q P (2836+4608*t) := by
  apply Row224HeightSixOwnRow.pay inv t
  intro c cheap own pos unit size
  obtain ⟨row, other⟩ := own
  have six : ¬Height6 c := fun ⟨r, _⟩ => by omega
  refine buy (Or.inl (by omega)) (by omega) ?_ cheap six pos unit size below
  have up : 1 ≤ level (2836+4608*t) := by
    apply level_ge _ (by omega)
    unfold Class314 Low314
    split_ifs <;> omega
  have low : level c = 0 := by
    rw [level_cheap cheap six]
    unfold Class314 Low314
    split_ifs <;> omega
  omega

/-- A helper of row 224 sits at level at most 1. -/
private theorem own_low {c : ℕ} (cheap : Cheap7 c) (six : ¬Height6 c)
    (other : Other [⟨576,244,576,245⟩,⟨1152,1108,1152,1109⟩,⟨2304,1684,2304,1685⟩,
      ⟨2304,532,512,20⟩,⟨4608,532,1024,20⟩] c) : level c ≤ 1 := by
  rw [level_cheap cheap six]
  obtain ⟨x, mem, a, s⟩ := other
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  unfold Class314 Low314
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp only [] at a s <;>
    split_ifs <;> omega

private theorem low_up {b : ℕ} (row : b%288=82) (cls : Low314 b) : 2 ≤ level b := by
  by_cases high : Class314 b
  · have e : (if b%288=91 then 5 else if b%576=523 then 4 else if Class314 b then 3 else
        if Low314 b then 2 else if b%4608=2836 then 1 else 0) = 3 := by
      rw [if_neg (by omega), if_neg (by omega), if_pos high]
    exact level_ge (by rw [e]; omega) (by omega)
  · have e : (if b%288=91 then 5 else if b%576=523 then 4 else if Class314 b then 3 else
        if Low314 b then 2 else if b%4608=2836 then 1 else 0) = 2 := by
      rw [if_neg (by omega), if_neg (by omega), if_neg high, if_pos cls]
    exact level_ge (le_of_eq e.symm) (by omega)

/-- Row 314 on the class `1522 mod 2304`. -/
theorem classD {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (1522+2304*t)) : Q P (1522+2304*t) := by
  apply Row314OwnRowBooks.J2.pay inv t
  intro c cheap six other pos unit size
  refine buy (Or.inr (Or.inr (by omega))) (by omega) ?_ cheap six pos unit size below
  have up := low_up (b := 1522+2304*t) (by omega) (Or.inl (by omega))
  have low := own_low cheap six other
  omega

/-- Row 314 on the class `370 mod 4608`. -/
theorem classE {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (370+4608*t)) : Q P (370+4608*t) := by
  apply Row314MoreOwnRowBooks.J3.pay inv t
  intro c cheap six other pos unit size
  refine buy (Or.inr (Or.inr (by omega))) (by omega) ?_ cheap six pos unit size below
  have up := low_up (b := 370+4608*t) (by omega) (Or.inr (Or.inl (by omega)))
  have low := own_low cheap six other
  omega

/-- Row 314 on the class `82 mod 576`. -/
theorem classF {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (82+576*t)) : Q P (82+576*t) := by
  have up := low_up (b := 82+576*t) (by omega) (Or.inr (Or.inr (by omega)))
  by_cases off : t%524288 = 0
  · have shape : 82+576*t = 82+301989888*(t/524288) := by omega
    rw [shape] at below up ⊢
    apply Row314NearEightyTwo.Ball.pay inv (t/524288)
    intro c cheap six other pos unit size
    refine buy (Or.inr (Or.inr (by omega))) (by omega) ?_ cheap six pos unit size below
    have low := own_low cheap six other
    omega
  · apply Row314MoreOwnRowBooks.E.pay inv t off
    intro c cheap six other pos unit size
    refine buy (Or.inr (Or.inr (by omega))) (by omega) ?_ cheap six pos unit size below
    have low := own_low cheap six other
    omega

/-- A helper of the common menu of the upper three books sits at level at most 2. -/
private theorem menu_low {c : ℕ} (cheap : Cheap7 c) (six : ¬Height6 c)
    (other : Other [⟨576,244,576,245⟩,⟨1152,1108,1152,1109⟩,⟨2304,1684,2304,1685⟩,
      ⟨4608,532,1024,20⟩,⟨576,82,576,83⟩,⟨2304,1522,2304,1523⟩,⟨4608,370,4608,371⟩] c) : level c ≤ 2 := by
  rw [level_cheap cheap six]
  obtain ⟨x, mem, a, s⟩ := other
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  unfold Class314 Low314
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [] at a s <;>
    split_ifs <;> omega

private theorem class_up {b : ℕ} (row : b%288=82) (cls : Class314 b) : 3 ≤ level b := by
  have e : (if b%288=91 then 5 else if b%576=523 then 4 else if Class314 b then 3 else
      if Low314 b then 2 else if b%4608=2836 then 1 else 0) = 3 := by
    rw [if_neg (by omega), if_neg (by omega), if_pos cls]
  exact level_ge (le_of_eq e.symm) (by omega)

/-- Row 314 on the class `2098 mod 2304`. -/
theorem classA {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (2098+2304*t)) : Q P (2098+2304*t) := by
  apply Row314ThreeClassBooks.I2.pay inv t
  intro c cheap six other pos unit size
  refine buy (Or.inr (Or.inr (by omega))) (by omega) ?_ cheap six pos unit size below
  have up := class_up (b := 2098+2304*t) (by omega) (Or.inl (by omega))
  have low := menu_low cheap six other
  omega

/-- Row 314 on the class `2674 mod 9216`. -/
theorem classB {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (2674+9216*t)) : Q P (2674+9216*t) := by
  apply Row314ThreeClassBooks.J4.pay inv t
  intro c cheap six other pos unit size
  refine buy (Or.inr (Or.inr (by omega))) (by omega) ?_ cheap six pos unit size below
  have up := class_up (b := 2674+9216*t) (by omega) (Or.inr (Or.inl (by omega)))
  have low := menu_low cheap six other
  omega

/-- Row 314 on the class `946 mod 4608` outside the entrance of the seed tower. -/
theorem classC {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (off : t%8192 ≠ 7585)
    (below : TriplingAgreementBelowWith weight P (946+4608*t)) : Q P (946+4608*t) := by
  apply Row314ThreeClassBooks.I3.pay inv t off
  intro c cheap six other pos unit size
  refine buy (Or.inr (Or.inr (by omega))) (by omega) ?_ cheap six pos unit size below
  have up := class_up (b := 946+4608*t) (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have low := menu_low cheap six other
  omega

private theorem four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (91+288*t)) : Q P (91+288*t) := by
  apply ThreeHeightFourFullCoverage.pay_all inv t
  intro c cheap six four pos unit size
  refine buy (Or.inr (Or.inl (by omega))) (by omega) ?_ cheap six pos unit size below
  have up : 5 ≤ level (91+288*t) := level_ge (by split_ifs <;> omega) (by omega)
  have low : level c ≤ 4 := by
    rw [level_cheap cheap six]
    split_ifs <;> omega
  omega

private theorem five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith weight P (523+576*k)) : Q P (523+576*k) := by
  apply Row303HeightFiveFullCover.pay inv k
  intro c cheap other pos unit size
  have six : ¬Height6 c := fun ⟨r, _⟩ => by rcases other with h|h <;> omega
  refine buy (Or.inr (Or.inl (by omega))) (by omega) ?_ cheap six pos unit size below
  have up : 4 ≤ level (523+576*k) := level_ge (by split_ifs <;> omega) (by omega)
  have r4 : c%288 ≠ 91 := by rcases other with h|h <;> omega
  have r5 : ¬ c%576 = 523 := by rcases other with h|h <;> omega
  have low : level c ≤ 3 := by
    rw [level_cheap cheap six]
    split_ifs <;> omega
  omega

/-- The callers paid at this rank: row 303, row 224 at height six, the six classes of
row 314. -/
def Paid (b : ℕ) : Prop := b%144=91 ∨ b%4608=2836 ∨ Class314 b ∨ Low314 b

private theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (b : ℕ)
    (op : Open b) (cut : Paid b) (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  unfold Paid Class314 Low314 at cut
  rcases cut with r|r|(r|r|⟨r, off⟩)|r|r|r
  · rcases op with ⟨k,rfl,_⟩ | ⟨i,rfl,low,_⟩ | ⟨h,rfl,_⟩
    · omega
    · change ¬64 ∣ 272+432*i at low
      by_cases even : i%2=0
      · have shape : 91+144*i=91+288*(i/2) := by omega
        rw [shape] at below ⊢
        exact four inv _ below
      · have shape : 91+144*i=523+576*(i/4) := by omega
        rw [shape] at below ⊢
        exact five inv _ below
    · omega
  · have shape : b=2836+4608*(b/4608) := by omega
    rw [shape] at below ⊢
    exact six inv _ below
  · have shape : b=2098+2304*(b/2304) := by omega
    rw [shape] at below ⊢
    exact classA inv _ below
  · have shape : b=2674+9216*(b/9216) := by omega
    rw [shape] at below ⊢
    exact classB inv _ below
  · have shape : b=946+4608*(b/4608) := by omega
    have away : (b/4608)%8192 ≠ 7585 := by omega
    rw [shape] at below ⊢
    exact classC inv _ away below
  · have shape : b=1522+2304*(b/2304) := by omega
    rw [shape] at below ⊢
    exact classD inv _ below
  · have shape : b=370+4608*(b/4608) := by omega
    rw [shape] at below ⊢
    exact classE inv _ below
  · have shape : b=82+576*(b/576) := by omega
    rw [shape] at below ⊢
    exact classF inv _ below

/-- Collatz is equivalent to the open callers of row 224 at heights 3, 4, 5, 7 (the only open
callers outside `Paid`), each with every comparison of lower rank. -/
theorem collatz_iff_rest :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔
    (∀ b, Open b → ¬Paid b → TriplingAgreementBelowWith weight ReachesOne b →
      Q ReachesOne b) :=
  ThreeLevelFunctionRank.collatz_iff_rest levels budget Paid
    (fun b op cut below => paid (fun n => (reachesOne_iff_shortcut n).trans
      ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)) b op cut below)

/-- What is left outside `Paid`: row 224, and callers of row 314 with `4^11 ∣ 3*b-278`. -/
theorem rest_shape {b : ℕ} (op : Open b) (out : ¬Paid b) :
    b%288=244 ∨ b%37748736=34952626 := by
  unfold Paid Class314 Low314 at out
  rcases op with ⟨k,rfl,_⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,g⟩
  · omega
  · omega
  · have g1 : ¬64 ∣ 46+162*h := fun d => g (Or.inl d)
    have g2 : ¬128 ∣ 56+216*h := fun d => g (Or.inr (Or.inl d))
    obtain ⟨q, r, rfl, hr⟩ : ∃ q r, h = 32*q+r ∧ r < 32 := ⟨h/32, h%32, by omega, by omega⟩
    interval_cases r <;> omega

#print axioms rest_shape
#print axioms six
#print axioms classA
#print axioms classB
#print axioms classC
#print axioms classD
#print axioms classE
#print axioms classF
#print axioms collatz_iff_rest
end CollatzConjecture.Row314Closed
