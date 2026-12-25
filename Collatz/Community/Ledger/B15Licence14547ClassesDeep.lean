import Collatz.Community.Ledger.B15Licence14547Classes

/-!
# B15 licence 14547 complement: the 35 depth-10/11 certificate classes

Continues `B15Licence14547Classes` (part `lean-f90ac4ab692a`, note n-0e96d9190a §3).
With `a v = 14547 + 262144 v`:

* lower18, `v mod 1024 ∈ {97,128,552,557,864,884}`: clocks `(55,54)`;
* lower18, `v mod 2048 ∈ {96,144,808,1325,1460,1605,1652,1816,1889,1905,1920}`: `(56,55)`;
* lower19, `v mod 1024 ∈ {63,112,241,272,332,599}`: `(55,56)`;
* lower19, `v mod 2048 ∈ {368,412,481,1036,1040,1184,1303,1343,1521,1612,1879,1965}`: `(56,57)`.

Together with the nine residues mod 512 of `B15Licence14547Classes`, this pays 83 disjoint
residues mod 2048 (`83/2048` of `v`) for `ThreeLowPairRank.Q P (B26 (a v))` under
`Row314CommonRank.Below old P (B26 (a v))`.
-/

namespace CollatzConjecture.B15Licence14547ClassesDeep

open GuardedB15ShieldAnchors (iter_of_runWord B26)
open Row314B15LicensedParent (lower18 lower19)

set_option maxRecDepth 20000

private def wB_v97_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, false, true, true, false, false, true, false, false]

private def wL_v97_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, true, false, false, true, false, true, false, false, false, true]

theorem meet_v97_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (97 + 1024 * w))) = shortcutStep^[54] (lower18 (14547 + 262144 * (97 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v97_1024
    (a := 2489416033008643858) (b := 26264993026824732672)
    (a' := 6504839410736) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v97_1024
    (a := 46100296907567506) (b := 486388759756013568)
    (a' := 6504839410736) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (97 + 1024 * w)) = 2489416033008643858 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (97 + 1024 * w)) = 46100296907567506 + 486388759756013568 * w := by
    dsimp [lower18]; omega
  simp only [wB_v97_1024, wL_v97_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v97_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (97 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (97 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨55, 54, meet_v97_1024 w⟩)

private def wB_v128_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, true, true, true, true, false, false]

private def wL_v128_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, false, false, false, true, true, false, true]

theorem meet_v128_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (128 + 1024 * w))) = shortcutStep^[54] (lower18 (14547 + 262144 * (128 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v128_1024
    (a := 3284547657844158226) (b := 26264993026824732672)
    (a' := 8582516850494) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v128_1024
    (a := 60824956626743698) (b := 486388759756013568)
    (a' := 8582516850494) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (128 + 1024 * w)) = 3284547657844158226 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (128 + 1024 * w)) = 60824956626743698 + 486388759756013568 * w := by
    dsimp [lower18]; omega
  simp only [wB_v128_1024, wL_v128_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v128_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (128 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (128 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨55, 54, meet_v128_1024 w⟩)

private def wB_v552_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, true, false, false, true, true, false, false]

private def wL_v552_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, true, false, false, false, false, false, true]

theorem meet_v552_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (552 + 1024 * w))) = shortcutStep^[54] (lower18 (14547 + 262144 * (552 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v552_1024
    (a := 14159896333013774098) (b := 26264993026824732672)
    (a' := 12333260826047) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v552_1024
    (a := 262220302463218066) (b := 486388759756013568)
    (a' := 12333260826047) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (552 + 1024 * w)) = 14159896333013774098 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (552 + 1024 * w)) = 262220302463218066 + 486388759756013568 * w := by
    dsimp [lower18]; omega
  simp only [wB_v552_1024, wL_v552_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v552_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (552 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (552 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨55, 54, meet_v552_1024 w⟩)

private def wB_v557_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, true, false, true, false, false, true, false, false]

private def wL_v557_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, true, false, true, false, false, true, false, false, false, true]

theorem meet_v557_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (557 + 1024 * w))) = shortcutStep^[54] (lower18 (14547 + 262144 * (557 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v557_1024
    (a := 14288143369277566738) (b := 26264993026824732672)
    (a' := 37334891742617) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v557_1024
    (a := 264595247579214226) (b := 486388759756013568)
    (a' := 37334891742617) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (557 + 1024 * w)) = 14288143369277566738 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (557 + 1024 * w)) = 264595247579214226 + 486388759756013568 * w := by
    dsimp [lower18]; omega
  simp only [wB_v557_1024, wL_v557_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v557_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (557 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (557 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨55, 54, meet_v557_1024 w⟩)

private def wB_v864_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, true, false, true, true, false, false]

private def wL_v864_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, false, false, true, false, false, false, true]

theorem meet_v864_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (864 + 1024 * w))) = shortcutStep^[54] (lower18 (14547 + 262144 * (864 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v864_1024
    (a := 22162511395874434834) (b := 26264993026824732672)
    (a' := 19303533527168) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v864_1024
    (a := 410416877701378450) (b := 486388759756013568)
    (a' := 19303533527168) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (864 + 1024 * w)) = 22162511395874434834 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (864 + 1024 * w)) = 410416877701378450 + 486388759756013568 * w := by
    dsimp [lower18]; omega
  simp only [wB_v864_1024, wL_v864_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v864_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (864 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (864 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨55, 54, meet_v864_1024 w⟩)

private def wB_v884_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, true, false, false, true, true, false, false]

private def wL_v884_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, true, false, false, false, false, true, false, true]

theorem meet_v884_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (884 + 1024 * w))) = shortcutStep^[54] (lower18 (14547 + 262144 * (884 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v884_1024
    (a := 22675499540929605394) (b := 26264993026824732672)
    (a' := 59251037639411) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v884_1024
    (a := 419916658165363090) (b := 486388759756013568)
    (a' := 59251037639411) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (884 + 1024 * w)) = 22675499540929605394 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (884 + 1024 * w)) = 419916658165363090 + 486388759756013568 * w := by
    dsimp [lower18]; omega
  simp only [wB_v884_1024, wL_v884_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v884_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (884 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (884 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨55, 54, meet_v884_1024 w⟩)

private def wB_v96_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, true, false, true, true, true, false,
   false]

private def wL_v96_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, false, false, true, false, false, true, false, true]

theorem meet_v96_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (96 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (96 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v96_2048
    (a := 2463766625755885330) (b := 52529986053649465344)
    (a' := 3218908778921) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v96_2048
    (a := 45625307884368274) (b := 972777519512027136)
    (a' := 3218908778921) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (96 + 2048 * w)) = 2463766625755885330 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (96 + 2048 * w)) = 45625307884368274 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v96_2048, wL_v96_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v96_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (96 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (96 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v96_2048 w⟩)

private def wB_v144_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, false, true, false, true, true, false,
   false]

private def wL_v144_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, false, true, false, false, false, false, false, true]

theorem meet_v144_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (144 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (144 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v144_2048
    (a := 3694938173888294674) (b := 52529986053649465344)
    (a' := 1609144416137) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v144_2048
    (a := 68424780997931410) (b := 972777519512027136)
    (a' := 1609144416137) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (144 + 2048 * w)) = 3694938173888294674 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (144 + 2048 * w)) = 68424780997931410 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v144_2048, wL_v144_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v144_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (144 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (144 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v144_2048 w⟩)

private def wB_v808_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, true, false, false, true, true, true, false,
   false]

private def wL_v808_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, true, false, false, false, false, true, false, true]

theorem meet_v808_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (808 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (808 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v808_2048
    (a := 20726144589719957266) (b := 52529986053649465344)
    (a' := 27078688409681) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v808_2048
    (a := 383817492402221458) (b := 972777519512027136)
    (a' := 27078688409681) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (808 + 2048 * w)) = 20726144589719957266 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (808 + 2048 * w)) = 383817492402221458 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v808_2048, wL_v808_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v808_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (808 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (808 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v808_2048 w⟩)

private def wB_v1325_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, true, false, true, false, false, true, true, false,
   false]

private def wL_v1325_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, true, false, true, false, false, true, false, false, true, false, true]

theorem meet_v1325_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1325 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (1325 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1325_2048
    (a := 33986888139396116242) (b := 52529986053649465344)
    (a' := 133211512149419) (b' := 205891132094649) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1325_2048
    (a := 629386817396224402) (b := 972777519512027136)
    (a' := 133211512149419) (b' := 205891132094649) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1325 + 2048 * w)) = 33986888139396116242 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (1325 + 2048 * w)) = 629386817396224402 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v1325_2048, wL_v1325_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1325_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1325 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1325 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v1325_2048 w⟩)

private def wB_v1460_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, true, false, false, false, true, true, false,
   false]

private def wL_v1460_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, true, false, false, false, true, false, false, false, true]

theorem meet_v1460_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1460 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (1460 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1460_2048
    (a := 37449558118518517522) (b := 52529986053649465344)
    (a' := 48927812453579) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1460_2048
    (a := 693510335528120722) (b := 972777519512027136)
    (a' := 48927812453579) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1460 + 2048 * w)) = 37449558118518517522 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (1460 + 2048 * w)) = 693510335528120722 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v1460_2048, wL_v1460_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1460_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1460 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1460 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v1460_2048 w⟩)

private def wB_v1605_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, true, true, true, false, true, false, false, false,
   false]

private def wL_v1605_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, true, false, true, true, false, false, false, true, false, false, true]

theorem meet_v1605_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1605 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (1605 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1605_2048
    (a := 41168722170168504082) (b := 52529986053649465344)
    (a' := 161360690365484) (b' := 205891132094649) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1605_2048
    (a := 762383743892009362) (b := 972777519512027136)
    (a' := 161360690365484) (b' := 205891132094649) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1605 + 2048 * w)) = 41168722170168504082 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (1605 + 2048 * w)) = 762383743892009362 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v1605_2048, wL_v1605_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1605_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1605 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1605 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v1605_2048 w⟩)

private def wB_v1652_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, true, false, false, true, true, true, false,
   false]

private def wL_v1652_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, true, false, false, false, false, true, true, false, true]

theorem meet_v1652_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1652 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (1652 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1652_2048
    (a := 42374244311048154898) (b := 52529986053649465344)
    (a' := 166085730994610) (b' := 205891132094649) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1652_2048
    (a := 784708227982373266) (b := 972777519512027136)
    (a' := 166085730994610) (b' := 205891132094649) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1652 + 2048 * w)) = 42374244311048154898 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (1652 + 2048 * w)) = 784708227982373266 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v1652_2048, wL_v1652_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1652_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1652 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1652 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v1652_2048 w⟩)

private def wB_v1816_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, true, true, true, false, false, true, false,
   false]

private def wL_v1816_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, true, true, false, false, false, false, false, true]

theorem meet_v1816_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1816 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (1816 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1816_2048
    (a := 46580747100500553490) (b := 52529986053649465344)
    (a' := 60857702268959) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1816_2048
    (a := 862606427787047314) (b := 972777519512027136)
    (a' := 60857702268959) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1816 + 2048 * w)) = 46580747100500553490 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (1816 + 2048 * w)) = 862606427787047314 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v1816_2048, wL_v1816_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1816_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1816 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1816 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v1816_2048 w⟩)

private def wB_v1889_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, false, true, true, false, false, true, true, false,
   false]

private def wL_v1889_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, true, false, false, true, false, true, false, false, true, false, true]

theorem meet_v1889_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1889 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (1889 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1889_2048
    (a := 48453153829951926034) (b := 52529986053649465344)
    (a' := 189911999698922) (b' := 205891132094649) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1889_2048
    (a := 897280626480591250) (b := 972777519512027136)
    (a' := 189911999698922) (b' := 205891132094649) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1889 + 2048 * w)) = 48453153829951926034 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (1889 + 2048 * w)) = 897280626480591250 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v1889_2048, wL_v1889_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1889_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1889 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1889 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v1889_2048 w⟩)

private def wB_v1905_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, false, true, false, false, false, true, true, false,
   false]

private def wL_v1905_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, true, false, false, true, true, false, false, false, false, false, true]

theorem meet_v1905_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1905 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (1905 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1905_2048
    (a := 48863544345996062482) (b := 52529986053649465344)
    (a' := 63840174722804) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1905_2048
    (a := 904880450851778962) (b := 972777519512027136)
    (a' := 63840174722804) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1905 + 2048 * w)) = 48863544345996062482 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (1905 + 2048 * w)) = 904880450851778962 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v1905_2048, wL_v1905_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1905_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1905 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1905 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v1905_2048 w⟩)

private def wB_v1920_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, true, true, true, true, true, false,
   false]

private def wL_v1920_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, false, false, false, true, true, true, false, true]

theorem meet_v1920_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1920 + 2048 * w))) = shortcutStep^[55] (lower18 (14547 + 262144 * (1920 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1920_2048
    (a := 49248285454787440402) (b := 52529986053649465344)
    (a' := 193028515858559) (b' := 205891132094649) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1920_2048
    (a := 912005286199767442) (b := 972777519512027136)
    (a' := 193028515858559) (b' := 205891132094649) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1920 + 2048 * w)) = 49248285454787440402 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (1920 + 2048 * w)) = 912005286199767442 + 972777519512027136 * w := by
    dsimp [lower18]; omega
  simp only [wB_v1920_2048, wL_v1920_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1920_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1920 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1920 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inl ⟨56, 55, meet_v1920_2048 w⟩)

private def wB_v63_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, false, true, true, false, false, false, false, false, true]

private def wL_v63_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, false, false, true, true, false, true, true,
   false, false]

theorem meet_v63_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (63 + 1024 * w))) = shortcutStep^[56] (lower19 (14547 + 262144 * (63 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v63_1024
    (a := 1617336186414853906) (b := 26264993026824732672)
    (a' := 1408698804098) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v63_1024
    (a := 359408041425523090) (b := 5836665117072162816)
    (a' := 1408698804098) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (63 + 1024 * w)) = 1617336186414853906 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (63 + 1024 * w)) = 359408041425523090 + 5836665117072162816 * w := by
    dsimp [lower19]; omega
  simp only [wB_v63_1024, wL_v63_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v63_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (63 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (63 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨55, 56, meet_v63_1024 w⟩)

private def wB_v112_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, false, false, true, true, false, true]

private def wL_v112_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, false, true, true, true, true, true,
   false, false]

theorem meet_v112_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (112 + 1024 * w))) = shortcutStep^[56] (lower19 (14547 + 262144 * (112 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v112_1024
    (a := 2874157141800021778) (b := 26264993026824732672)
    (a' := 2503389068057) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v112_1024
    (a := 638701587066671506) (b := 5836665117072162816)
    (a' := 2503389068057) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (112 + 1024 * w)) = 2874157141800021778 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (112 + 1024 * w)) = 638701587066671506 + 5836665117072162816 * w := by
    dsimp [lower19]; omega
  simp only [wB_v112_1024, wL_v112_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v112_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (112 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (112 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨55, 56, meet_v112_1024 w⟩)

private def wB_v241_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, false, true, false, false, false, false, false, true]

private def wL_v241_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, true, false, false, false, true, true, true,
   false, false]

theorem meet_v241_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (241 + 1024 * w))) = shortcutStep^[56] (lower19 (14547 + 262144 * (241 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v241_1024
    (a := 6182930677405871890) (b := 26264993026824732672)
    (a' := 5385328742558) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v241_1024
    (a := 1373984594979082642) (b := 5836665117072162816)
    (a' := 5385328742558) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (241 + 1024 * w)) = 6182930677405871890 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (241 + 1024 * w)) = 1373984594979082642 + 5836665117072162816 * w := by
    dsimp [lower19]; omega
  simp only [wB_v241_1024, wL_v241_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v241_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (241 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (241 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨55, 56, meet_v241_1024 w⟩)

private def wB_v272_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, false, true, false, false, false, true]

private def wL_v272_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, false, true, true, false, true, true,
   false, false]

theorem meet_v272_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (272 + 1024 * w))) = shortcutStep^[56] (lower19 (14547 + 262144 * (272 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v272_1024
    (a := 6978062302241386258) (b := 26264993026824732672)
    (a' := 2025962629715) (b' := 7625597484987) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v272_1024
    (a := 1550680511609196946) (b := 5836665117072162816)
    (a' := 2025962629715) (b' := 7625597484987) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (272 + 1024 * w)) = 6978062302241386258 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (272 + 1024 * w)) = 1550680511609196946 + 5836665117072162816 * w := by
    dsimp [lower19]; omega
  simp only [wB_v272_1024, wL_v272_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v272_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (272 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (272 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨55, 56, meet_v272_1024 w⟩)

private def wB_v332_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, false, false, false, false, true, false, true]

private def wL_v332_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, true, true, false, true, true, true,
   false, false]

theorem meet_v332_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (332 + 1024 * w))) = shortcutStep^[56] (lower19 (14547 + 262144 * (332 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v332_1024
    (a := 8517026737406897938) (b := 26264993026824732672)
    (a' := 7418324947052) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v332_1024
    (a := 1892672608312643986) (b := 5836665117072162816)
    (a' := 7418324947052) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (332 + 1024 * w)) = 8517026737406897938 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (332 + 1024 * w)) = 1892672608312643986 + 5836665117072162816 * w := by
    dsimp [lower19]; omega
  simp only [wB_v332_1024, wL_v332_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v332_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (332 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (332 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨55, 56, meet_v332_1024 w⟩)

private def wB_v599_1024 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, false, true, false, false, false, false, true, false, true]

private def wL_v599_1024 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, false, false, false, true, true, true, true,
   false, false]

theorem meet_v599_1024 (w : ℕ) :
    shortcutStep^[55] (B26 (14547 + 262144 * (599 + 1024 * w))) = shortcutStep^[56] (lower19 (14547 + 262144 * (599 + 1024 * w))) := by
  have h1 := iter_of_runWord wB_v599_1024
    (a := 15365418473893424914) (b := 26264993026824732672)
    (a' := 13383269854742) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v599_1024
    (a := 3414537438642983314) (b := 5836665117072162816)
    (a' := 13383269854742) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (599 + 1024 * w)) = 15365418473893424914 + 26264993026824732672 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (599 + 1024 * w)) = 3414537438642983314 + 5836665117072162816 * w := by
    dsimp [lower19]; omega
  simp only [wB_v599_1024, wL_v599_1024, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v599_1024 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (599 + 1024 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (599 + 1024 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨55, 56, meet_v599_1024 w⟩)

private def wB_v368_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, false, false, true, true, true, false,
   true]

private def wL_v368_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, false, true, true, true, true, true, true,
   false, false]

theorem meet_v368_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (368 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (368 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v368_2048
    (a := 9440405398506204946) (b := 52529986053649465344)
    (a' := 12333880772696) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v368_2048
    (a := 2097867866334712210) (b := 11673330234144325632)
    (a' := 12333880772696) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (368 + 2048 * w)) = 9440405398506204946 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (368 + 2048 * w)) = 2097867866334712210 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v368_2048, wL_v368_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v368_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (368 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (368 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v368_2048 w⟩)

private def wB_v412_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, false, true, false, false, false, false, false,
   true]

private def wL_v412_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, true, true, true, false, false, true,
   true, false, false]

theorem meet_v412_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (412 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (412 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v412_2048
    (a := 10568979317627580178) (b := 52529986053649465344)
    (a' := 4602787178798) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v412_2048
    (a := 2348662070583906706) (b := 11673330234144325632)
    (a' := 4602787178798) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (412 + 2048 * w)) = 10568979317627580178 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (412 + 2048 * w)) = 2348662070583906706 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v412_2048, wL_v412_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v412_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (412 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (412 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v412_2048 w⟩)

private def wB_v481_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, false, true, true, false, false, false, false, false,
   true]

private def wL_v481_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, true, false, false, true, true, false, true, true,
   false, false]

theorem meet_v481_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (481 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (481 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v481_2048
    (a := 12338788418067918610) (b := 52529986053649465344)
    (a' := 16120615461284) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v481_2048
    (a := 2741952981792870802) (b := 11673330234144325632)
    (a' := 16120615461284) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (481 + 2048 * w)) = 12338788418067918610 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (481 + 2048 * w)) = 2741952981792870802 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v481_2048, wL_v481_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v481_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (481 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (481 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v481_2048 w⟩)

private def wB_v1036_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, false, false, false, true, false, false, false,
   true]

private def wL_v1036_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, true, true, false, true, false, true,
   true, false, false]

theorem meet_v1036_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1036 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1036 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1036_2048
    (a := 26574209443348901650) (b := 52529986053649465344)
    (a' := 11573059879919) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1036_2048
    (a := 5905379876299755922) (b := 11673330234144325632)
    (a' := 11573059879919) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1036 + 2048 * w)) = 26574209443348901650 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1036 + 2048 * w)) = 5905379876299755922 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1036_2048, wL_v1036_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1036_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1036 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1036 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1036_2048 w⟩)

private def wB_v1040_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, false, true, false, false, true, false,
   true]

private def wL_v1040_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, false, true, true, false, true, true,
   true, false, false]

theorem meet_v1040_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1040 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1040 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1040_2048
    (a := 26676807072359935762) (b := 52529986053649465344)
    (a' := 11617741115183) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1040_2048
    (a := 5928179349413319058) (b := 11673330234144325632)
    (a' := 11617741115183) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1040 + 2048 * w)) = 26676807072359935762 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1040 + 2048 * w)) = 5928179349413319058 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1040_2048, wL_v1040_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1040_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1040 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1040 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1040_2048 w⟩)

private def wB_v1184_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, true, false, false, false, false,
   false, true]

private def wL_v1184_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, false, true, false, true, false, true,
   true, false, false]

theorem meet_v1184_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1184 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1184 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1184_2048
    (a := 30370321716757163794) (b := 52529986053649465344)
    (a' := 4408755194891) (b' := 7625597484987) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1184_2048
    (a := 6748960381501591954) (b := 11673330234144325632)
    (a' := 4408755194891) (b' := 7625597484987) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1184 + 2048 * w)) = 30370321716757163794 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1184 + 2048 * w)) = 6748960381501591954 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1184_2048, wL_v1184_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1184_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1184 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1184 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1184_2048 w⟩)

private def wB_v1303_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, false, true, false, false, false, true, false, false, false,
   true]

private def wL_v1303_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, false, false, false, true, true, false, true,
   true, false, false]

theorem meet_v1303_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1303 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1303 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1303_2048
    (a := 33422601179835428626) (b := 52529986053649465344)
    (a' := 14555532333764) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1303_2048
    (a := 7427244706630095250) (b := 11673330234144325632)
    (a' := 14555532333764) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1303 + 2048 * w)) = 33422601179835428626 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1303 + 2048 * w)) = 7427244706630095250 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1303_2048, wL_v1303_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1303_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1303 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1303 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1303_2048 w⟩)

private def wB_v1343_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, false, true, true, false, false, false, false, true, false,
   true]

private def wL_v1343_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, false, false, true, true, false, true, true, true,
   false, false]

theorem meet_v1343_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1343 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1343 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1343_2048
    (a := 34448577469945769746) (b := 52529986053649465344)
    (a' := 45007034059199) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1343_2048
    (a := 7655239437765726610) (b := 11673330234144325632)
    (a' := 45007034059199) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1343 + 2048 * w)) = 34448577469945769746 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1343 + 2048 * w)) = 7655239437765726610 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1343_2048, wL_v1343_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1343_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1343 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1343 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1343_2048 w⟩)

private def wB_v1521_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, false, true, false, false, false, false, true, false,
   true]

private def wL_v1521_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, true, false, false, false, true, true, true, true,
   false, false]

theorem meet_v1521_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1521 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1521 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1521_2048
    (a := 39014171960936787730) (b := 52529986053649465344)
    (a' := 50971978966889) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1521_2048
    (a := 8669815991319286162) (b := 11673330234144325632)
    (a' := 50971978966889) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1521 + 2048 * w)) = 39014171960936787730 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1521 + 2048 * w)) = 8669815991319286162 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1521_2048, wL_v1521_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1521_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1521 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1521 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1521_2048 w⟩)

private def wB_v1612_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, false, false, false, false, true, true, false,
   true]

private def wL_v1612_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, true, true, false, true, true, true, true,
   false, false]

theorem meet_v1612_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1612 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1612 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1612_2048
    (a := 41348268020937813778) (b := 52529986053649465344)
    (a' := 54021473273630) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1612_2048
    (a := 9188504004652847506) (b := 11673330234144325632)
    (a' := 54021473273630) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1612 + 2048 * w)) = 41348268020937813778 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1612 + 2048 * w)) = 9188504004652847506 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1612_2048, wL_v1612_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1612_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1612 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1612 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1612_2048 w⟩)

private def wB_v1879_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, false, true, false, false, false, false, true, true, false,
   true]

private def wL_v1879_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, false, false, false, true, true, true, true, true,
   false, false]

theorem meet_v1879_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1879 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1879 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1879_2048
    (a := 48196659757424340754) (b := 52529986053649465344)
    (a' := 62968890635165) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1879_2048
    (a := 10710368834983186834) (b := 11673330234144325632)
    (a' := 62968890635165) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1879 + 2048 * w)) = 48196659757424340754 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1879 + 2048 * w)) = 10710368834983186834 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1879_2048, wL_v1879_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1879_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1879 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1879 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1879_2048 w⟩)

private def wB_v1965_2048 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, true, true, false, true, false, false, false, false, false,
   true]

private def wL_v1965_2048 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, true, true, false, false, false, true, true, true,
   false, false]

theorem meet_v1965_2048 (w : ℕ) :
    shortcutStep^[56] (B26 (14547 + 262144 * (1965 + 2048 * w))) = shortcutStep^[57] (lower19 (14547 + 262144 * (1965 + 2048 * w))) := by
  have h1 := iter_of_runWord wB_v1965_2048
    (a := 50402508781161574162) (b := 52529986053649465344)
    (a' := 65850830309666) (b' := 68630377364883) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v1965_2048
    (a := 11200557506924794258) (b := 11673330234144325632)
    (a' := 65850830309666) (b' := 68630377364883) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (1965 + 2048 * w)) = 50402508781161574162 + 52529986053649465344 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (1965 + 2048 * w)) = 11200557506924794258 + 11673330234144325632 * w := by
    dsimp [lower19]; omega
  simp only [wB_v1965_2048, wL_v1965_2048, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

theorem q_v1965_2048 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * (1965 + 2048 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (1965 + 2048 * w))) :=
  B15Licence14547Classes.q_of_meet _ inv below (Or.inr ⟨56, 57, meet_v1965_2048 w⟩)

/-- The 35 deep classes: each pays `Q` under `Below old`. -/
theorem q_of_mod {P : ℕ → Prop} (v : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hv : v % 1024 = 97 ∨
      v % 1024 = 128 ∨
      v % 1024 = 552 ∨
      v % 1024 = 557 ∨
      v % 1024 = 864 ∨
      v % 1024 = 884 ∨
      v % 2048 = 96 ∨
      v % 2048 = 144 ∨
      v % 2048 = 808 ∨
      v % 2048 = 1325 ∨
      v % 2048 = 1460 ∨
      v % 2048 = 1605 ∨
      v % 2048 = 1652 ∨
      v % 2048 = 1816 ∨
      v % 2048 = 1889 ∨
      v % 2048 = 1905 ∨
      v % 2048 = 1920 ∨
      v % 1024 = 63 ∨
      v % 1024 = 112 ∨
      v % 1024 = 241 ∨
      v % 1024 = 272 ∨
      v % 1024 = 332 ∨
      v % 1024 = 599 ∨
      v % 2048 = 368 ∨
      v % 2048 = 412 ∨
      v % 2048 = 481 ∨
      v % 2048 = 1036 ∨
      v % 2048 = 1040 ∨
      v % 2048 = 1184 ∨
      v % 2048 = 1303 ∨
      v % 2048 = 1343 ∨
      v % 2048 = 1521 ∨
      v % 2048 = 1612 ∨
      v % 2048 = 1879 ∨
      v % 2048 = 1965)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * v))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * v)) := by
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨w, rfl⟩ : ∃ w, v = 97 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v97_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 128 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v128_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 552 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v552_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 557 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v557_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 864 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v864_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 884 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v884_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 96 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v96_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 144 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v144_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 808 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v808_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1325 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1325_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1460 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1460_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1605 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1605_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1652 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1652_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1816 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1816_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1889 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1889_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1905 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1905_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1920 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1920_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 63 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v63_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 112 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v112_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 241 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v241_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 272 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v272_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 332 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v332_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 599 + 1024 * w := ⟨v / 1024, by omega⟩
    exact q_v599_1024 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 368 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v368_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 412 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v412_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 481 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v481_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1036 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1036_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1040 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1040_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1184 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1184_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1303 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1303_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1343 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1343_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1521 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1521_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1612 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1612_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1879 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1879_2048 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 1965 + 2048 * w := ⟨v / 2048, by omega⟩
    exact q_v1965_2048 w inv below

end CollatzConjecture.B15Licence14547ClassesDeep
