import Collatz.Community.Ledger.GuardedB15LicensedComposition

/-!
# B15 licence 14547 complement: seven certificate classes (9/512 of `v`)

Part `lean-f90ac4ab692a`, classes and clocks from note n-0e96d9190a.  Write
`a v = 14547 + 262144 * v`.  On each class below, `B26 (a v)` meets `lower18 (a v)` or
`lower19 (a v)` at fixed clocks, for every `w`, by branch-free affine words
(`GuardedB15ShieldAnchors.iter_of_runWord`, kernel-checked):

* `v = 64 + 256 w`            : `T^[53] B26 = T^[52] lower18`
* `v = 0 + 512 w`, `244 + 512 w` : `T^[54] B26 = T^[53] lower18`
* `v = 176 + 256 w`           : `T^[53] B26 = T^[54] lower19`
* `v = 215, 240, 460 + 512 w` : `T^[54] B26 = T^[55] lower19`

These are 9 residues mod 512 (`64, 320, 0, 244, 176, 432, 215, 240, 460`), i.e. `9/512` of
`v` (the part title's 7 counts classes, not residues).  Through
`GuardedB15LicensedComposition.b26_of_any_arm_meet` with `Row314B15FinalLicences.cheap14547`,
each gives `ThreeLowPairRank.Q P (B26 (a v))` from `Row314CommonRank.Below old P (B26 (a v))`
for every shortcut-invariant `P`: `q_of_mod`.
-/

namespace CollatzConjecture.B15Licence14547Classes

open GuardedB15ShieldAnchors (iter_of_runWord B26)
open Row314B15LicensedParent (lower18 lower19)

set_option maxRecDepth 20000

private def wB_v64_256 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, true, true, false, false]

private def wL_v64_256 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, false, false, false, false, true]

/-- `v = 64 + 256 w`: `B26` meets `lower18` at clocks `(53, 52)`. -/
theorem meet_v64_256 (w : ℕ) :
    shortcutStep^[53] (B26 (14547 + 262144 * (64 + 256 * w))) = shortcutStep^[52] (lower18 (14547 + 262144 * (64 + 256 * w))) := by
  have h1 := iter_of_runWord wB_v64_256
    (a := 1642985593667612434) (b := 6566248256706183168)
    (a' := 1908052562306) (b' := 7625597484987) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v64_256
    (a := 30425659141992850) (b := 121597189939003392)
    (a' := 1908052562306) (b' := 7625597484987) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (64 + 256 * w)) = 1642985593667612434 + 6566248256706183168 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (64 + 256 * w)) = 30425659141992850 + 121597189939003392 * w := by
    dsimp [lower18]; omega
  simp only [wB_v64_256, wL_v64_256, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

private def wB_v0_512 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, true, true, true, false, false]

private def wL_v0_512 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, false, false, false, false, true, false, true]

/-- `v = 0 + 512 w`: `B26` meets `lower18` at clocks `(54, 53)`. -/
theorem meet_v0_512 (w : ℕ) :
    shortcutStep^[54] (B26 (14547 + 262144 * (0 + 512 * w))) = shortcutStep^[53] (lower18 (14547 + 262144 * (0 + 512 * w))) := by
  have h1 := iter_of_runWord wB_v0_512
    (a := 1423529491066642) (b := 13132496513412366336)
    (a' := 2479786589) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v0_512
    (a := 26361657242002) (b := 243194379878006784)
    (a' := 2479786589) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (0 + 512 * w)) = 1423529491066642 + 13132496513412366336 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (0 + 512 * w)) = 26361657242002 + 243194379878006784 * w := by
    dsimp [lower18]; omega
  simp only [wB_v0_512, wL_v0_512, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

private def wB_v244_512 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, true, false, false, true, false, false]

private def wL_v244_512 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, false, true,
   true, false, false, true, true, false, true, true, true, true, false, false, true, true,
   false, false, false, true, true, false, false, false, false, false, true]

/-- `v = 244 + 512 w`: `B26` meets `lower18` at clocks `(54, 53)`. -/
theorem meet_v244_512 (w : ℕ) :
    shortcutStep^[54] (B26 (14547 + 262144 * (244 + 512 * w))) = shortcutStep^[53] (lower18 (14547 + 262144 * (244 + 512 * w))) := by
  have h1 := iter_of_runWord wB_v244_512
    (a := 6259878899164147474) (b := 13132496513412366336)
    (a' := 10904701190906) (b' := 22876792454961) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v244_512
    (a := 115923683317854610) (b := 243194379878006784)
    (a' := 10904701190906) (b' := 22876792454961) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (244 + 512 * w)) = 6259878899164147474 + 13132496513412366336 * w := by
    unfold B26; omega
  have e2 : lower18 (14547 + 262144 * (244 + 512 * w)) = 115923683317854610 + 243194379878006784 * w := by
    dsimp [lower18]; omega
  simp only [wB_v244_512, wL_v244_512, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

private def wB_v176_256 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, false, false, false, true]

private def wL_v176_256 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, false, true, true, true, false, false]

/-- `v = 176 + 256 w`: `B26` meets `lower19` at clocks `(53, 54)`. -/
theorem meet_v176_256 (w : ℕ) :
    shortcutStep^[53] (B26 (14547 + 262144 * (176 + 256 * w))) = shortcutStep^[54] (lower19 (14547 + 262144 * (176 + 256 * w))) := by
  have h1 := iter_of_runWord wB_v176_256
    (a := 4515719205976567570) (b := 6566248256706183168)
    (a' := 1748083820663) (b' := 2541865828329) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v176_256
    (a := 1003493156883681682) (b := 1459166279268040704)
    (a' := 1748083820663) (b' := 2541865828329) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (176 + 256 * w)) = 4515719205976567570 + 6566248256706183168 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (176 + 256 * w)) = 1003493156883681682 + 1459166279268040704 * w := by
    dsimp [lower19]; omega
  simp only [wB_v176_256, wL_v176_256, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

private def wB_v215_512 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, true, false, true, false, false, false, false, false, true]

private def wL_v215_512 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, true, false, false, false, true, true, true, false,
   false]

/-- `v = 215 + 512 w`: `B26` meets `lower19` at clocks `(54, 55)`. -/
theorem meet_v215_512 (w : ℕ) :
    shortcutStep^[54] (B26 (14547 + 262144 * (215 + 512 * w))) = shortcutStep^[55] (lower19 (14547 + 262144 * (215 + 512 * w))) := by
  have h1 := iter_of_runWord wB_v215_512
    (a := 5516046088834150162) (b := 13132496513412366336)
    (a' := 3202981789421) (b' := 7625597484987) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v215_512
    (a := 1225788019740922258) (b := 2918332558536081408)
    (a' := 3202981789421) (b' := 7625597484987) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (215 + 512 * w)) = 5516046088834150162 + 13132496513412366336 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (215 + 512 * w)) = 1225788019740922258 + 2918332558536081408 * w := by
    dsimp [lower19]; omega
  simp only [wB_v215_512, wL_v215_512, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

private def wB_v240_512 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, false, false, false, false, true, false, true]

private def wL_v240_512 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, false, true, true, true, true, false,
   false]

/-- `v = 240 + 512 w`: `B26` meets `lower19` at clocks `(54, 55)`. -/
theorem meet_v240_512 (w : ℕ) :
    shortcutStep^[54] (B26 (14547 + 262144 * (240 + 512 * w))) = shortcutStep^[55] (lower19 (14547 + 262144 * (240 + 512 * w))) := by
  have h1 := iter_of_runWord wB_v240_512
    (a := 6157281270153113362) (b := 13132496513412366336)
    (a' := 3575325416618) (b' := 7625597484987) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v240_512
    (a := 1368284726700691858) (b := 2918332558536081408)
    (a' := 3575325416618) (b' := 7625597484987) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (240 + 512 * w)) = 6157281270153113362 + 13132496513412366336 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (240 + 512 * w)) = 1368284726700691858 + 2918332558536081408 * w := by
    dsimp [lower19]; omega
  simp only [wB_v240_512, wL_v240_512, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

private def wB_v460_512 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false,
   true, false, true, true, false, true, true, false, false, false, false, false, true]

private def wL_v460_512 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true,
   true, true, true, false, true, false, false, false, true, false, true, false, false, false,
   false, false, false, false, false, false, false, true, true, false, true, true, false,
   false]

/-- `v = 460 + 512 w`: `B26` meets `lower19` at clocks `(54, 55)`. -/
theorem meet_v460_512 (w : ℕ) :
    shortcutStep^[54] (B26 (14547 + 262144 * (460 + 512 * w))) = shortcutStep^[55] (lower19 (14547 + 262144 * (460 + 512 * w))) := by
  have h1 := iter_of_runWord wB_v460_512
    (a := 11800150865759989522) (b := 13132496513412366336)
    (a' := 6851949335948) (b' := 7625597484987) (by decide +kernel) w
  have h2 := iter_of_runWord wL_v460_512
    (a := 2622255747946664338) (b := 2918332558536081408)
    (a' := 6851949335948) (b' := 7625597484987) (by decide +kernel) w
  have e1 : B26 (14547 + 262144 * (460 + 512 * w)) = 11800150865759989522 + 13132496513412366336 * w := by
    unfold B26; omega
  have e2 : lower19 (14547 + 262144 * (460 + 512 * w)) = 2622255747946664338 + 2918332558536081408 * w := by
    dsimp [lower19]; omega
  simp only [wB_v460_512, wL_v460_512, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

/-- Any meeting of `B26 (a v)` with `lower18` or `lower19` pays `Q` under `Below old`. -/
theorem q_of_meet {P : ℕ → Prop} (v : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * v)))
    (hm : Row314SmallerTransfers.Meets (B26 (14547 + 262144 * v)) (lower18 (14547 + 262144 * v)) ∨
      Row314SmallerTransfers.Meets (B26 (14547 + 262144 * v)) (lower19 (14547 + 262144 * v))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * v)) := by
  apply GuardedB15LicensedComposition.b26_of_any_arm_meet _ inv
    (Row314B15FinalLicences.cheap14547 v) below
  rcases hm with hm | hm
  · exact Or.inl hm
  · exact Or.inr (Or.inr (Or.inl hm))

theorem q_v64_256 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (B26 (14547 + 262144 * (64 + 256 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (64 + 256 * w))) :=
  q_of_meet _ inv below (Or.inl ⟨53, 52, meet_v64_256 w⟩)

theorem q_v0_512 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (B26 (14547 + 262144 * (0 + 512 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (0 + 512 * w))) :=
  q_of_meet _ inv below (Or.inl ⟨54, 53, meet_v0_512 w⟩)

theorem q_v244_512 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (B26 (14547 + 262144 * (244 + 512 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (244 + 512 * w))) :=
  q_of_meet _ inv below (Or.inl ⟨54, 53, meet_v244_512 w⟩)

theorem q_v176_256 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (B26 (14547 + 262144 * (176 + 256 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (176 + 256 * w))) :=
  q_of_meet _ inv below (Or.inr ⟨53, 54, meet_v176_256 w⟩)

theorem q_v215_512 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (B26 (14547 + 262144 * (215 + 512 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (215 + 512 * w))) :=
  q_of_meet _ inv below (Or.inr ⟨54, 55, meet_v215_512 w⟩)

theorem q_v240_512 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (B26 (14547 + 262144 * (240 + 512 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (240 + 512 * w))) :=
  q_of_meet _ inv below (Or.inr ⟨54, 55, meet_v240_512 w⟩)

theorem q_v460_512 {P : ℕ → Prop} (w : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (B26 (14547 + 262144 * (460 + 512 * w)))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * (460 + 512 * w))) :=
  q_of_meet _ inv below (Or.inr ⟨54, 55, meet_v460_512 w⟩)

/-- The 9/512 share: every `v` in the nine residues mod 512 is paid. -/
theorem q_of_mod {P : ℕ → Prop} (v : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hv : v % 256 = 64 ∨ v % 512 = 0 ∨ v % 512 = 244 ∨ v % 256 = 176 ∨ v % 512 = 215 ∨
      v % 512 = 240 ∨ v % 512 = 460)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (B26 (14547 + 262144 * v))) :
    ThreeLowPairRank.Q P (B26 (14547 + 262144 * v)) := by
  rcases hv with h | h | h | h | h | h | h

  · obtain ⟨w, rfl⟩ : ∃ w, v = 64 + 256 * w := ⟨v / 256, by omega⟩
    exact q_v64_256 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 0 + 512 * w := ⟨v / 512, by omega⟩
    exact q_v0_512 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 244 + 512 * w := ⟨v / 512, by omega⟩
    exact q_v244_512 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 176 + 256 * w := ⟨v / 256, by omega⟩
    exact q_v176_256 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 215 + 512 * w := ⟨v / 512, by omega⟩
    exact q_v215_512 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 240 + 512 * w := ⟨v / 512, by omega⟩
    exact q_v240_512 w inv below
  · obtain ⟨w, rfl⟩ : ∃ w, v = 460 + 512 * w := ⟨v / 512, by omega⟩
    exact q_v460_512 w inv below

end CollatzConjecture.B15Licence14547Classes
