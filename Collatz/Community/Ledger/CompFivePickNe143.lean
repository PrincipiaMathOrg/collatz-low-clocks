import Collatz.Community.Ledger.Row314CompFiveLocate

/-!
# The composite-five selector never returns node 143

Part lean-832a80dfbbc9 (n-604be2d3b9, n-a8678ab03b).  None of the 47 frozen residue trees
`tree0 … tree46` of `Row314CompFiveSelectorChapter0/1` has a leaf `143`, and the selector
`Row314CompFiveLocate.pick = take46` only returns leaves of these trees or values of earlier
`take` functions.  Hence `(pick t).index ≠ 143` for every `t`.
-/

namespace CollatzConjecture.CompFivePickNe143
open Row314EnvelopeLocate (Contact Directory locate)
open Row314EnvelopeSelector (Tree)
open Row314CompFiveLocate

/-- Every leaf index of the tree differs from `bad`. -/
def noLeaf (bad : ℕ) : Tree → Bool
  | .leaf i => i != bad
  | .prior _ => true
  | .two a b => noLeaf bad a && noLeaf bad b
  | .three a b c => noLeaf bad a && noLeaf bad b && noLeaf bad c

/-- A selector function never returns index `bad`. -/
def Avoid (bad : ℕ) (f : ℕ → Option Contact) : Prop := ∀ u z, f u = some z → z.index ≠ bad

def DirAvoid (bad : ℕ) (e : Directory) : Prop := ∀ (i : ℕ) f, e[i]? = some f → Avoid bad f

theorem dir_empty (bad : ℕ) : DirAvoid bad #[] := by
  intro i f h; simp at h

theorem dir_push {bad : ℕ} {e : Directory} {f : ℕ → Option Contact}
    (he : DirAvoid bad e) (hf : Avoid bad f) : DirAvoid bad (e.push f) := by
  intro i g hg
  rw [Array.getElem?_push] at hg
  split at hg
  · cases hg; exact hf
  · exact he i g hg

theorem locate_avoid {header : Row314EnvelopeSelector.Header}
    {prior : Array Row314EnvelopePaths.Claim} {early : Directory} {bad : ℕ}
    (hd : DirAvoid bad early) (tree : Tree) :
    ∀ n u z, noLeaf bad tree = true → locate header prior early tree n u = some z → z.index ≠ bad := by
  induction tree with
  | leaf i =>
    intro n u z ok hz
    simp only [locate, Option.map_eq_some_iff] at hz
    obtain ⟨d, _, rfl⟩ := hz
    simpa [noLeaf] using ok
  | prior i =>
    intro n u z _ hz
    simp only [locate] at hz
    cases hp : prior[i]? with
    | none => simp [hp] at hz
    | some d =>
      cases he : early[i]? with
      | none => simp [hp, he] at hz
      | some f =>
        simp only [hp, he] at hz
        exact hd i f he _ _ hz
  | two lo hi ihl ihh =>
    intro n u z ok hz
    simp only [noLeaf, Bool.and_eq_true] at ok
    simp only [locate] at hz
    split at hz
    · exact ihl _ _ _ ok.1 hz
    · exact ihh _ _ _ ok.2 hz
  | three lo mid hi ihl ihm ihh =>
    intro n u z ok hz
    simp only [noLeaf, Bool.and_eq_true] at ok
    simp only [locate] at hz
    split at hz
    · exact ihl _ _ _ ok.1.1 hz
    · split at hz
      · exact ihm _ _ _ ok.1.2 hz
      · exact ihh _ _ _ ok.2 hz

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open private tree0 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices0 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a0 : Avoid 143 take0 := by
  intro u z h
  have hd : DirAvoid 143 choices0 := dir_empty 143
  exact locate_avoid hd tree0 _ u z (by decide +kernel) h

open private tree1 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices1 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a1 : Avoid 143 take1 := by
  intro u z h
  have hd : DirAvoid 143 choices1 := dir_empty 143
  exact locate_avoid hd tree1 _ u z (by decide +kernel) h

open private tree2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices2 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a2 : Avoid 143 take2 := by
  intro u z h
  have hd : DirAvoid 143 choices2 := dir_push (dir_empty 143) a0
  exact locate_avoid hd tree2 _ u z (by decide +kernel) h

open private tree3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices3 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a3 : Avoid 143 take3 := by
  intro u z h
  have hd : DirAvoid 143 choices3 := dir_empty 143
  exact locate_avoid hd tree3 _ u z (by decide +kernel) h

open private tree4 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices4 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a4 : Avoid 143 take4 := by
  intro u z h
  have hd : DirAvoid 143 choices4 := dir_empty 143
  exact locate_avoid hd tree4 _ u z (by decide +kernel) h

open private tree5 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices5 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a5 : Avoid 143 take5 := by
  intro u z h
  have hd : DirAvoid 143 choices5 := dir_empty 143
  exact locate_avoid hd tree5 _ u z (by decide +kernel) h

open private tree6 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices6 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a6 : Avoid 143 take6 := by
  intro u z h
  have hd : DirAvoid 143 choices6 := dir_empty 143
  exact locate_avoid hd tree6 _ u z (by decide +kernel) h

open private tree7 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices7 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a7 : Avoid 143 take7 := by
  intro u z h
  have hd : DirAvoid 143 choices7 := dir_empty 143
  exact locate_avoid hd tree7 _ u z (by decide +kernel) h

open private tree8 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices8 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a8 : Avoid 143 take8 := by
  intro u z h
  have hd : DirAvoid 143 choices8 := dir_push (dir_empty 143) a7
  exact locate_avoid hd tree8 _ u z (by decide +kernel) h

open private tree9 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices9 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a9 : Avoid 143 take9 := by
  intro u z h
  have hd : DirAvoid 143 choices9 := dir_push (dir_empty 143) a4
  exact locate_avoid hd tree9 _ u z (by decide +kernel) h

open private tree10 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices10 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a10 : Avoid 143 take10 := by
  intro u z h
  have hd : DirAvoid 143 choices10 := dir_push (dir_empty 143) a8
  exact locate_avoid hd tree10 _ u z (by decide +kernel) h

open private tree11 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices11 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a11 : Avoid 143 take11 := by
  intro u z h
  have hd : DirAvoid 143 choices11 := dir_empty 143
  exact locate_avoid hd tree11 _ u z (by decide +kernel) h

open private tree12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices12 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a12 : Avoid 143 take12 := by
  intro u z h
  have hd : DirAvoid 143 choices12 := dir_empty 143
  exact locate_avoid hd tree12 _ u z (by decide +kernel) h

open private tree13 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices13 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a13 : Avoid 143 take13 := by
  intro u z h
  have hd : DirAvoid 143 choices13 := dir_empty 143
  exact locate_avoid hd tree13 _ u z (by decide +kernel) h

open private tree14 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices14 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a14 : Avoid 143 take14 := by
  intro u z h
  have hd : DirAvoid 143 choices14 := dir_empty 143
  exact locate_avoid hd tree14 _ u z (by decide +kernel) h

open private tree15 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices15 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a15 : Avoid 143 take15 := by
  intro u z h
  have hd : DirAvoid 143 choices15 := dir_push (dir_empty 143) a13
  exact locate_avoid hd tree15 _ u z (by decide +kernel) h

open private tree16 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices16 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a16 : Avoid 143 take16 := by
  intro u z h
  have hd : DirAvoid 143 choices16 := dir_empty 143
  exact locate_avoid hd tree16 _ u z (by decide +kernel) h

open private tree17 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices17 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a17 : Avoid 143 take17 := by
  intro u z h
  have hd : DirAvoid 143 choices17 := dir_empty 143
  exact locate_avoid hd tree17 _ u z (by decide +kernel) h

open private tree18 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices18 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a18 : Avoid 143 take18 := by
  intro u z h
  have hd : DirAvoid 143 choices18 := dir_push (dir_empty 143) a17
  exact locate_avoid hd tree18 _ u z (by decide +kernel) h

open private tree19 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices19 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a19 : Avoid 143 take19 := by
  intro u z h
  have hd : DirAvoid 143 choices19 := dir_empty 143
  exact locate_avoid hd tree19 _ u z (by decide +kernel) h

open private tree20 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices20 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a20 : Avoid 143 take20 := by
  intro u z h
  have hd : DirAvoid 143 choices20 := dir_empty 143
  exact locate_avoid hd tree20 _ u z (by decide +kernel) h

open private tree21 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices21 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a21 : Avoid 143 take21 := by
  intro u z h
  have hd : DirAvoid 143 choices21 := dir_empty 143
  exact locate_avoid hd tree21 _ u z (by decide +kernel) h

open private tree22 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices22 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a22 : Avoid 143 take22 := by
  intro u z h
  have hd : DirAvoid 143 choices22 := dir_empty 143
  exact locate_avoid hd tree22 _ u z (by decide +kernel) h

open private tree23 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices23 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a23 : Avoid 143 take23 := by
  intro u z h
  have hd : DirAvoid 143 choices23 := dir_push (dir_empty 143) a22
  exact locate_avoid hd tree23 _ u z (by decide +kernel) h

open private tree24 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices24 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a24 : Avoid 143 take24 := by
  intro u z h
  have hd : DirAvoid 143 choices24 := dir_push (dir_push (dir_push (dir_empty 143) a16) a18) a19
  exact locate_avoid hd tree24 _ u z (by decide +kernel) h

open private tree25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices25 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a25 : Avoid 143 take25 := by
  intro u z h
  have hd : DirAvoid 143 choices25 := dir_push (dir_push (dir_push (dir_push (dir_empty 143) a11) a12) a15) a14
  exact locate_avoid hd tree25 _ u z (by decide +kernel) h

open private tree26 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices26 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a26 : Avoid 143 take26 := by
  intro u z h
  have hd : DirAvoid 143 choices26 := dir_push (dir_push (dir_push (dir_push (dir_empty 143) a9) a6) a5) a10
  exact locate_avoid hd tree26 _ u z (by decide +kernel) h

open private tree27 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices27 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
theorem a27 : Avoid 143 take27 := by
  intro u z h
  have hd : DirAvoid 143 choices27 := dir_empty 143
  exact locate_avoid hd tree27 _ u z (by decide +kernel) h

open private tree28 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices28 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a28 : Avoid 143 take28 := by
  intro u z h
  have hd : DirAvoid 143 choices28 := dir_empty 143
  exact locate_avoid hd tree28 _ u z (by decide +kernel) h

open private tree29 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices29 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a29 : Avoid 143 take29 := by
  intro u z h
  have hd : DirAvoid 143 choices29 := dir_empty 143
  exact locate_avoid hd tree29 _ u z (by decide +kernel) h

open private tree30 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices30 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a30 : Avoid 143 take30 := by
  intro u z h
  have hd : DirAvoid 143 choices30 := dir_push (dir_empty 143) a27
  exact locate_avoid hd tree30 _ u z (by decide +kernel) h

open private tree31 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices31 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a31 : Avoid 143 take31 := by
  intro u z h
  have hd : DirAvoid 143 choices31 := dir_empty 143
  exact locate_avoid hd tree31 _ u z (by decide +kernel) h

open private tree32 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices32 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a32 : Avoid 143 take32 := by
  intro u z h
  have hd : DirAvoid 143 choices32 := dir_empty 143
  exact locate_avoid hd tree32 _ u z (by decide +kernel) h

open private tree33 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices33 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a33 : Avoid 143 take33 := by
  intro u z h
  have hd : DirAvoid 143 choices33 := dir_empty 143
  exact locate_avoid hd tree33 _ u z (by decide +kernel) h

open private tree34 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices34 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a34 : Avoid 143 take34 := by
  intro u z h
  have hd : DirAvoid 143 choices34 := dir_empty 143
  exact locate_avoid hd tree34 _ u z (by decide +kernel) h

open private tree35 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices35 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a35 : Avoid 143 take35 := by
  intro u z h
  have hd : DirAvoid 143 choices35 := dir_empty 143
  exact locate_avoid hd tree35 _ u z (by decide +kernel) h

open private tree36 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices36 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a36 : Avoid 143 take36 := by
  intro u z h
  have hd : DirAvoid 143 choices36 := dir_empty 143
  exact locate_avoid hd tree36 _ u z (by decide +kernel) h

open private tree37 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices37 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a37 : Avoid 143 take37 := by
  intro u z h
  have hd : DirAvoid 143 choices37 := dir_push (dir_empty 143) a36
  exact locate_avoid hd tree37 _ u z (by decide +kernel) h

open private tree38 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices38 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a38 : Avoid 143 take38 := by
  intro u z h
  have hd : DirAvoid 143 choices38 := dir_push (dir_empty 143) a32
  exact locate_avoid hd tree38 _ u z (by decide +kernel) h

open private tree39 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices39 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a39 : Avoid 143 take39 := by
  intro u z h
  have hd : DirAvoid 143 choices39 := dir_empty 143
  exact locate_avoid hd tree39 _ u z (by decide +kernel) h

open private tree40 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices40 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a40 : Avoid 143 take40 := by
  intro u z h
  have hd : DirAvoid 143 choices40 := dir_empty 143
  exact locate_avoid hd tree40 _ u z (by decide +kernel) h

open private tree41 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices41 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a41 : Avoid 143 take41 := by
  intro u z h
  have hd : DirAvoid 143 choices41 := dir_push (dir_empty 143) a39
  exact locate_avoid hd tree41 _ u z (by decide +kernel) h

open private tree42 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices42 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a42 : Avoid 143 take42 := by
  intro u z h
  have hd : DirAvoid 143 choices42 := dir_push (dir_push (dir_empty 143) a41) a40
  exact locate_avoid hd tree42 _ u z (by decide +kernel) h

open private tree43 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices43 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a43 : Avoid 143 take43 := by
  intro u z h
  have hd : DirAvoid 143 choices43 := dir_push (dir_push (dir_push (dir_push (dir_empty 143) a30) a31) a28) a29
  exact locate_avoid hd tree43 _ u z (by decide +kernel) h

open private tree44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices44 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a44 : Avoid 143 take44 := by
  intro u z h
  have hd : DirAvoid 143 choices44 := dir_push (dir_push (dir_push (dir_empty 143) a2) a1) a3
  exact locate_avoid hd tree44 _ u z (by decide +kernel) h

open private tree45 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices45 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a45 : Avoid 143 take45 := by
  intro u z h
  have hd : DirAvoid 143 choices45 := dir_push (dir_push (dir_push (dir_push (dir_push (dir_push (dir_push (dir_empty 143) a43) a38) a33) a35) a34) a37) a42
  exact locate_avoid hd tree45 _ u z (by decide +kernel) h

open private tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices46 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
theorem a46 : Avoid 143 take46 := by
  intro u z h
  have hd : DirAvoid 143 choices46 := dir_push (dir_push (dir_push (dir_push (dir_push (dir_push (dir_push (dir_push (dir_empty 143) a44) a26) a25) a24) a21) a20) a23) a45
  exact locate_avoid hd tree46 _ u z (by decide +kernel) h

/-- **Selector.** The composite-five selector never returns node `143`. -/
theorem pick_ne_143 (t : ℕ) (z : Contact) (h : pick t = some z) : z.index ≠ 143 := a46 t z h

#print axioms pick_ne_143
end CollatzConjecture.CompFivePickNe143
