import Collatz.Community.Ledger.Row314LevelRemainder

/-! Insert two levels into the row-224 bottom of the level rank.

The three leaves are the J1 selection in @mali's n-e4520b2e99, §4.
The uniform bound on the change of rank transports all earlier payments,
including the entire former row-314 exception, to this single rank.
-/
namespace CollatzConjecture.Row224InsertedLevels

open ThreeLowPairRank (step Q)
open ThreeLevelFunctionRank (Levels W)
open ThreeFourLevelRank (Open budget)
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Height6)
open MenuGateCertificates (Cls Leaf Other Buy)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- If a buyer rises by the maximum number of extra levels, all of its
old strict comparisons are still available, including non-menu comparisons. -/
theorem transport_below {L M : Levels} {D d b : ℕ} {P : ℕ → Prop}
    (cap : ∀ c, M.lvl c ≤ d + L.lvl c)
    (up : M.lvl b = d + L.lvl b)
    (below : TriplingAgreementBelowWith (W M D) P b) :
    TriplingAgreementBelowWith (W L D) P b := by
  have sp : 0 < step D := Nat.succ_pos _
  intro c pos unit lt
  apply below c pos unit
  calc
    W M D c ≤ step D ^ (d + L.lvl c) * ThreeHeightSixRank.W c :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right sp (cap c))
    _ = step D ^ d * W L D c := by rw [pow_add, Nat.mul_assoc]; rfl
    _ < step D ^ d * W L D b := Nat.mul_lt_mul_of_pos_left lt (pow_pos sp _)
    _ = W M D b := by unfold W; rw [up, pow_add, Nat.mul_assoc]

def insert (b : ℕ) : ℕ :=
  if b % 62208 = 18388 then 1 else
  if b % 20736 = 17812 ∨ b % 27648 = 18964 then 2 else 0

noncomputable def level (b : ℕ) : ℕ :=
  if Row314Closed.level b = 0 then insert b else 2 + Row314Closed.level b

theorem increase (b : ℕ) : level b ≤ 2 + Row314Closed.level b := by
  unfold level insert
  split_ifs <;> omega

noncomputable def levels : Levels where
  top := 7
  lvl := level
  le_top := by
    intro b
    exact (increase b).trans (Nat.add_le_add_left (Row314Closed.levels.le_top b) 2)
  full := by
    intro b h
    have high : Row314Closed.level b = 5 := Row314Closed.levels.full b h
    unfold level
    rw [high]
    rfl

noncomputable abbrev weight := W levels budget

private theorem raised {b : ℕ} (op : Open b) (cut : Row314LevelRemainder.Paid b) :
    Row314Closed.level b ≠ 0 := by
  rcases cut with old | addr
  · have phase : b % 144 = 91 → b % 288 = 91 ∨ b % 576 = 523 := by
      intro r
      rcases op with ⟨k,rfl,_⟩ | ⟨i,rfl,low,_⟩ | ⟨h,rfl,_⟩
      · omega
      · change ¬64 ∣ 272+432*i at low
        omega
      · omega
    unfold Row314Closed.Paid at old
    unfold Row314Closed.level
    split_ifs <;> try decide
    rcases old with r | r | r | r
    · rcases phase r with h | h <;> contradiction
    all_goals contradiction
  · rw [Row314LevelRemainder.top addr]
    decide

theorem retained {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : ℕ) (op : Open b) (cut : Row314LevelRemainder.Paid b)
    (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  apply Row314LevelRemainder.pay inv b op cut
  refine transport_below (L := Row314Closed.levels) (M := levels) (d := 2)
    (fun c => increase c) ?_ below
  change level b = 2 + Row314Closed.level b
  exact ite_eq_right (raised op cut)

/-- Exact weight exponent on the four old remaining families. -/
theorem bottom {b : ℕ} (r : Row314LevelRemainder.Rest b) : level b = insert b := by
  have op := (Row314LevelRemainder.rest_iff.mpr r).1
  unfold Row314LevelRemainder.Rest at r
  have cheap : Cheap7 b := by
    rcases op with ⟨k,rfl,h⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,_⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · omega
    · omega
  have six : ¬Height6 b := by rintro ⟨row,_⟩; omega
  have base : Row314Closed.level b = 0 := by
    unfold Row314Closed.level
    rw [ite_eq_right (by tauto)]
    unfold Row314Closed.Class314 Row314Closed.Low314
    split_ifs <;> omega
  exact ite_eq_left base

def menu3 : List Cls := [⟨576,244,576,245⟩]
def menu34 : List Cls := [⟨576,244,576,245⟩, ⟨1152,1108,1152,1109⟩]

def four : Leaf := ⟨1108,1152,15,54,8,
  [⟨⟨22316212,75497472⟩,23,false⟩, ⟨⟨602537716,2038431744⟩,23,false⟩,
   ⟨⟨68555401588,231928233984⟩,33,true⟩, ⟨⟨2856478132,9663676416⟩,30,false⟩,
   ⟨⟨1606768948,5435817984⟩,26,true⟩]⟩
def five : Leaf := ⟨1684,2304,7,9,8,
  [⟨⟨32425300,37748736⟩,22,false⟩, ⟨⟨18676975924,21743271936⟩,28,true⟩,
   ⟨⟨49805269300,57982058496⟩,31,true⟩]⟩
def seven : Leaf := ⟨532,9216,2,3,10,
  [⟨⟨6473044,9437184⟩,20,false⟩, ⟨⟨2485643572,3623878656⟩,27,false⟩,
   ⟨⟨4854772,7077888⟩,18,true⟩, ⟨⟨1657100404,2415919104⟩,28,true⟩]⟩

theorem valid : four.Valid menu3 ∧ five.Valid menu34 ∧ seven.Valid menu34 := by
  decide +kernel

theorem height_three {c : ℕ} (h : c % 576 = 244) : level c = 0 := by
  rw [bottom (Or.inl h)]
  unfold insert
  split_ifs <;> omega

private theorem lower3 {c : ℕ} (h : Other menu3 c) : level c < 1 := by
  simp [Other, menu3, Cls.Has] at h
  rw [height_three h.1]
  decide

private theorem lower34 {c : ℕ} (h : Other menu34 c) : level c < 2 := by
  simp [Other, menu34, Cls.Has] at h
  rcases h with ⟨a,_⟩ | ⟨a,_⟩
  · rw [height_three a]
    decide
  · rw [bottom (Or.inr (Or.inl a))]
    unfold insert
    split_ifs <;> omega

private theorem fresh {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (row : b % 288 = 244) (below : TriplingAgreementBelowWith weight P b)
    {l : Leaf} {menu : List Cls} (ok : l.Valid menu) (k : ℕ)
    (addr : l.base + l.step * (l.seed + l.period*k) = b)
    {n : ℕ} (low : ∀ {c}, Other menu c → level c < n) (up : level b = n) : Q P b := by
  have fund : Buy P menu b := by
    intro c cheap six oth pos phase size
    have lt : level c < level b := by rw [up]; exact low oth
    exact ThreeLevelFunctionRank.buy levels (.inl row) (by omega) lt cheap six pos phase size below
  have h := Leaf.pays inv ok k (by rw [addr]; exact fund)
  rw [addr] at h
  exact h

def Added (b : ℕ) : Prop :=
  b % 62208 = 18388 ∨ b % 20736 = 17812 ∨ b % 27648 = 18964

theorem added_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (h : Added b) (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  have r : Row314LevelRemainder.Rest b := by unfold Row314LevelRemainder.Rest; unfold Added at h; omega
  rcases h with h | h | h
  · refine fresh inv (by omega) below valid.1 (b / 62208) ?_ lower3 ?_
    · change 1108+1152*(15+54*(b/62208)) = b
      omega
    · rw [bottom r, insert, ite_eq_left h]
  · refine fresh inv (by omega) below valid.2.1 (b / 20736) ?_ lower34 ?_
    · change 1684+2304*(7+9*(b/20736)) = b
      omega
    · rw [bottom r]
      unfold insert
      split_ifs <;> omega
  · refine fresh inv (by omega) below valid.2.2 (b / 27648) ?_ lower34 ?_
    · change 532+9216*(2+3*(b/27648)) = b
      omega
    · rw [bottom r]
      unfold insert
      split_ifs <;> omega

def Paid (b : ℕ) : Prop := Row314LevelRemainder.Paid b ∨ Added b

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : ℕ) (op : Open b) (h : Paid b) (below : TriplingAgreementBelowWith weight P b) :
    Q P b := by
  rcases h with old | new
  · exact retained inv b op old below
  · exact added_pay inv new below

def Rest (b : ℕ) : Prop :=
  b % 576 = 244 ∨
  (b % 1152 = 1108 ∧ b % 62208 ≠ 18388) ∨
  (b % 2304 = 1684 ∧ b % 20736 ≠ 17812) ∨
  (b % 9216 = 532 ∧ b % 27648 ≠ 18964)

theorem rest_iff {b : ℕ} : (Open b ∧ ¬Paid b) ↔ Rest b := by
  rw [Paid, not_or, ← and_assoc, Row314LevelRemainder.rest_iff]
  unfold Rest Row314LevelRemainder.Rest Added
  omega

theorem rest_shape {b : ℕ} (op : Open b) (out : ¬Paid b) : Rest b :=
  rest_iff.mp ⟨op, out⟩

private theorem invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem collatz_iff_rest :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.collatz_iff_rest levels budget Paid (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

theorem open_steps_iff_rest :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.open_steps_iff_rest levels budget Paid (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

#print axioms valid
#print axioms transport_below
#print axioms rest_iff
#print axioms collatz_iff_rest
#print axioms open_steps_iff_rest
end CollatzConjecture.Row224InsertedLevels
