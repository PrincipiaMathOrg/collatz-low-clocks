import Collatz.Community.Ledger.Row224IntervalRecipeBank
import Collatz.Community.Ledger.ThreeRow314Height41Classes

/-! Kernel audit of the recipe decoder, with one evaluation of each walk and
an accumulator for the shortcut clock and odd count. -/

namespace CollatzConjecture.Row224OptimizedIntervalAudit

open Function Row224IndependentIntervalWalks Row224PaidCofactorClasses ThreeRow314Height41
open private decodeEntry makePath from Collatz.Community.Ledger.Row224IntervalRecipeBank

def fastArm : ℕ → ℕ → ℕ → ℕ × ℕ
  | c, 0, e => (c, e)
  | c, s + 1, e =>
    if c % 2 = 0 then fastArm (c / 2) s e
    else fastArm ((3*c + 1) / 2) s (e + 1)

private theorem fastArm_eq (c s e : ℕ) : fastArm c s e = arm c s e := by
  induction s generalizing c e with
  | zero => rfl
  | succ s ih =>
    by_cases h : c % 2 = 0
    · simp [fastArm, h, ih, arm, iterate_succ_apply, shortcutStep,
        Nat.even_iff, ThreeGradeLadder.oddc]
    · have h1 : c % 2 = 1 := by omega
      simp [fastArm, h1, ih, arm, iterate_succ_apply, shortcutStep,
        Nat.even_iff, ThreeGradeLadder.oddc, Nat.add_assoc]

def fastWalk : ℕ × ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | cur, [] => some cur
  | cur, (c, s, e) :: rest =>
    let lo := fastArm c s e
    let hi := fastArm (9*c-1) s (e+2)
    if cur = lo then fastWalk hi rest
    else if cur = hi then fastWalk lo rest
    else none

private theorem fastWalk_eq (cur : ℕ × ℕ) (cert : List (ℕ × ℕ × ℕ)) :
    fastWalk cur cert = walk cur cert := by
  induction cert generalizing cur with
  | nil => rfl
  | cons h rest ih =>
    rcases h with ⟨c, s, e⟩
    simp [fastWalk, walk, fastArm_eq, ih]

def fastPath (b stride : ℕ) (start : ℕ × ℕ) (helpers : List (ℕ × ℕ × ℕ)) : Bool :=
  helpers.all (okH b stride) &&
    match fastWalk start helpers with
    | none => false
    | some finish =>
      decide (0 < finish.1) && decide (1024*finish.1 < b) &&
        decide (1024*3^finish.2 ≤ stride)

private theorem fastPath_eq (b stride : ℕ) (start : ℕ × ℕ)
    (helpers : List (ℕ × ℕ × ℕ)) :
    fastPath b stride start helpers =
      (Row224IndependentIntervalWalks.Path.mk ((walk start helpers).getD (0,0)) helpers).check
        b stride start := by
  cases hw : walk start helpers <;> simp [fastPath, Path.check, fastWalk_eq, hw, Bool.and_assoc]

/-- The path fields used here are the helpers. The final node is taken from the
same optimized walk that checks the path. -/
def fastEntry (j d root code : ℕ) : Bool :=
  let entry := decodeEntry j d root code
  let b := entry.base j
  let s := entry.depth j
  let e := entry.grade
  let stride := 2^s*3^e
  decide (0 < b) &&
    fastPath b stride (fastArm b s e) entry.lower.helpers &&
    fastPath b stride (fastArm (9*b-1) s (e+2)) entry.upper.helpers

theorem fastEntry_eq (j d root code : ℕ) :
    fastEntry j d root code = (decodeEntry j d root code).check j := by
  simp only [fastEntry, Entry.check, fastArm_eq, fastPath_eq]
  unfold decodeEntry makePath
  rfl

def fastSlices (j d : ℕ) (row : ℕ × ℕ × List ℕ) : Bool :=
  row.2.2.all (fastEntry j d row.1)

theorem fastSlices_eq (j d : ℕ) (row : ℕ × ℕ × List ℕ) :
    fastSlices j d row = (decodeWhole j d row).children.all (Entry.check j) := by
  have eq : fastEntry j d row.1 = fun code => (decodeEntry j d row.1 code).check j :=
    funext (fastEntry_eq j d row.1)
  simp only [fastSlices, decodeWhole, List.all_map, Function.comp_def, eq]

def fastWhole (j d period : ℕ) (row : ℕ × ℕ × List ℕ) : Bool :=
  let children := (decodeWhole j d row).children
  decide (0 < row.2.1) &&
    fastSlices j d row &&
    (List.range row.2.1).all (fun q =>
      children.any (fun entry =>
        decide (entry.period ∣ period*row.2.1) &&
          decide ((row.1+period*q) % entry.period = entry.residue)))

theorem fastWhole_eq (j d period : ℕ) (row : ℕ × ℕ × List ℕ) :
    fastWhole j d period row = (decodeWhole j d row).check j period := by
  simp only [fastWhole, Whole.check, fastSlices_eq, decodeWhole]
  rfl

end CollatzConjecture.Row224OptimizedIntervalAudit
