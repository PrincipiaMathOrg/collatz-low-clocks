import Collatz.Community.Ledger.CrestResidual4Mechanism
import Collatz.Community.Ledger.CrestLadderShare

/-! # Crest parents on request ray 7: a positive share of `S`, in `Residual4` up to backward routes

Request ray 7 of the paper table is `⟨14527, 13824, 154954, 147456⟩`; its parent base `154954`
is the base of the crest-ladder row `(15, 154954, true)` of `CrestLadderFamily`, and the source is
five steps below the lower arm: `T^5 B = n`. On the class `t = 14 + 32 s` of the ray
(`m = 7 + 16 s` on the row) put

* `B = par7 s = 2219338 + 4718592 s = 10 + 144 (15412 + 32768 s)`,
* `n = src7 s = 208063 + 442368 s = 208063 + 2 ^ 14 * 27 * s`.

Then:

* `desc7`: `T^5 B = n`;
* `par7_height`: `B` is a crest-ladder parent of ladder height `2` (`a + 1 = 4 (37031 + 78732 s)`),
  so it meets `9B-1` at clock `19`;
* `par7_r4_or_route`: if `n` is live, `B ∈ Residual4` unless the lower arm `B` has a paid backward
  route (`CrestResidual4Mechanism.r4_or_route_of_live_descendant`);
* `class_share`: for `X ≥ 2 ^ 36`, `#{c ≤ X | S c} ≤ 18822 * 24 * 2 ^ 41 * #(classUpTo X)`, where
  `classUpTo X` are the sparse parents `par7 s ≤ X` with live `src7 s`. The proof is the
  `FullHorizonShare.class_window_lower` count of `CrestLadderShare` and `SparseShareDyadic`; the
  forced prefix of the class is checked directly (`forced7`, 14 steps). The class `m ≡ 7 mod 16`
  is the cheapest class of the row on which the forced prefix never contracts.

The remaining gap is stated as `RouteFreeShare`: a positive proportion of `classUpTo X` has no
paid backward route into `B`. `crest_r4_share_of_routeFree` shows that it gives a positive lower
share of `S` inside `S ∩ Residual4 ∩ InFam`. It is a sufficient condition, not an equivalent
one. The first-moment count over paid starts used on row 0 (Principia notes n-f2d9eb9796,
n-d3a749fc5f) applies with the lower arm in place of the upper arm, but it sees the class of `B`
(modulo `2 ^ 19 * 9`) only for routes of length at most `log2 B - 35`; computed, not proved, that
part is below `7e-5` of the class count for `log2 B ≤ 400`, while longer routes are not
controlled by that count. Measured, not proved: none of 560 sampled live parents of this class
at 60 to 120 bits has a paid backward route, and 100 of 100 at 100 bits lie in `Residual4`.

Connection to Collatz: `CrestResidual.collatz_iff_meet_on_r4_off_crest` and
`Residual4MergeForm.collatz_iff_meet_on_r4` reduce the conjecture (the content of
noDivergentOrbit and noNontrivialCycle along the one-family route) to meetings on
`S ∩ Residual4`. This file proves that a positive share of `S` consists of crest parents that are
either in `Residual4` or have a paid backward route, and reduces a positive share of crest
parents inside `S ∩ Residual4` to `RouteFreeShare`. It proves no Step. -/

namespace CollatzConjecture.CrestRay7Residual4

open Finset Function FullHorizonOccupancy FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds

set_option maxRecDepth 100000

/-! ### The class -/

/-- Request ray 7 of the paper table (chunk 0 of its encoding). -/
def ray7 : RequestRay := ⟨14527, 13824, 154954, 147456⟩

theorem ray7_mem : ray7 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 0) (by decide +kernel) (by decide +kernel)

/-- Parents of the class: ray 7 at `t = 14 + 32 s`, row `(15, 154954, true)` at `m = 7 + 16 s`. -/
def par7 (s : ℕ) : ℕ := 2219338 + 4718592 * s

/-- Sources of the class. -/
def src7 (s : ℕ) : ℕ := 208063 + 442368 * s

theorem par7_mod (s : ℕ) : par7 s = 10 + 144 * (15412 + 32768 * s) := by
  unfold par7; ring

/-- **The source is a descendant of the lower arm:** `T^5 B = n`. -/
theorem desc7 (s : ℕ) : shortcutStep^[5] (par7 s) = src7 s := by
  have e : par7 s = 2219338 + 2 ^ 5 * (147456 * s) := by unfold par7; ring
  have a : shortcutStep^[5] 2219338 = 208063 := by decide +kernel
  have b : shortcutSlope 5 2219338 = 3 := by decide +kernel
  rw [e, shortcutIterate_add_pow, a, b]
  unfold src7
  ring

theorem row15_mem : ((15 : ℕ), (154954 : ℕ), true) ∈ CrestLadderFamily.table := by
  decide +kernel

theorem arm_row15 (m : ℕ) : CrestLadderFamily.arm 15 154954 true m = 10342 + 19683 * m := by
  have e1 : shortcutStep^[15] (9 * 154954 - 1) = 10342 := by decide +kernel
  have e2 : CrestLadderFamily.oc 15 (9 * 154954 - 1) = 5 := by decide +kernel
  rw [CrestLadderFamily.arm, e1, e2]
  ring

/-- Every parent of the class is a crest-ladder parent of height `2`. -/
theorem par7_height (s : ℕ) : CrestLadderShare.InFamAt 2 (par7 s) := by
  refine ⟨(15, 154954, true), row15_mem, 7 + 16 * s, 37031 + 78732 * s, ?_, ?_, ?_⟩
  · show par7 s = 154954 + 9 * 2 ^ 15 * (7 + 16 * s)
    unfold par7
    ring
  · show CrestLadderFamily.arm 15 154954 true (7 + 16 * s) + 1 = 2 ^ 2 * (37031 + 78732 * s)
    rw [arm_row15]
    ring
  · rw [show (3 : ℕ) ^ (2 + 1) % 4 = 3 by norm_num]
    omega

theorem par7_fam (s : ℕ) : CrestLadderFamily.InFam (par7 s) := (par7_height s).fam

/-- A live source of the class puts its parent in the sparse set. -/
theorem par7_sparse {s : ℕ} (live : Live (src7 s)) :
    sparse Nat.size paperRequests (par7 s) = true := by
  have par : parent ray7 (14 + 32 * s) = par7 s := by
    change 154954 + 147456 * (14 + 32 * s) = 2219338 + 4718592 * s
    ring
  have src : source ray7 (14 + 32 * s) = src7 s := by
    change 14527 + 13824 * (14 + 32 * s) = 208063 + 442368 * s
    ring
  rw [← par]
  apply sparse_of_request ray7_mem (by decide : 0 < ray7.parentStride)
  · rw [par]; unfold par7; omega
  · rw [src]; exact SymmetricShare.live_no_drops live

/-! ### `Residual4` unless a paid backward route enters `B` -/

theorem early7 (s : ℕ) : ∀ i < 5, par7 s < 196609 * shortcutStep^[i] (par7 s) := by
  intro i hi
  have h := halving i (par7 s)
  have hp : 2 ^ i ≤ 16 := by
    calc 2 ^ i ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 := by norm_num
  have pos : 0 < par7 s := by unfold par7; omega
  have h2 : par7 s ≤ 16 * shortcutStep^[i] (par7 s) :=
    h.trans (Nat.mul_le_mul_right _ hp)
  omega

theorem cover7 (s : ℕ) : (par7 s).log2 + 1 ≤ 5 + ((src7 s).log2 + 1) := by
  have np : src7 s ≠ 0 := by unfold src7; omega
  have bp : par7 s ≠ 0 := by unfold par7; omega
  have h1 : src7 s < 2 ^ ((src7 s).log2 + 1) := by
    by_contra! h
    have := (Nat.le_log2 np).mpr h
    omega
  have h2 : par7 s < 16 * src7 s := by unfold par7 src7; omega
  have h3 : par7 s < 2 ^ ((src7 s).log2 + 5) := by
    rw [show (src7 s).log2 + 5 = 4 + ((src7 s).log2 + 1) by omega, pow_add]
    calc par7 s < 16 * src7 s := h2
      _ ≤ 16 * 2 ^ ((src7 s).log2 + 1) := Nat.mul_le_mul_left _ h1.le
      _ = 2 ^ 4 * 2 ^ ((src7 s).log2 + 1) := by norm_num
  have h4 := (Nat.log2_lt bp).mpr h3
  omega

/-- **Residual4 or a backward route.** A parent of the class with a live source lies in
`Residual4`, unless the lower arm `B` has a paid backward route (bank word or ancestor search
with fuel `log2 B + 1`). -/
theorem par7_r4_or_route {s : ℕ} (live : Live (src7 s)) :
    TriplingFullHorizonResidual.Residual4 (par7 s) ∨
      TriplingExactWordDecision.bank (par7 s) (par7 s) = true ∨
      TriplingShortAncestorResidual.search (par7 s) ((par7 s).log2 + 1) (par7 s) = true :=
  CrestResidual4Mechanism.r4_or_route_of_live_descendant (by rw [par7_mod]; omega)
    (desc7 s) live.2 (by unfold par7 src7; omega) (early7 s) (cover7 s)

/-- Without a paid backward route, a parent of the class with a live source lies in
`S ∩ Residual4 ∩ InFam`. -/
theorem par7_member {s : ℕ} (live : Live (src7 s))
    (noBank : TriplingExactWordDecision.bank (par7 s) (par7 s) = false)
    (noRoute : TriplingShortAncestorResidual.search (par7 s) ((par7 s).log2 + 1) (par7 s) = false) :
    sparse Nat.size paperRequests (par7 s) = true ∧ TriplingFullHorizonResidual.Residual4 (par7 s) ∧
      CrestLadderFamily.InFam (par7 s) := by
  refine ⟨par7_sparse live, ?_, par7_fam s⟩
  rcases par7_r4_or_route live with h | h | h
  · exact h
  · rw [noBank] at h; exact absurd h (by decide)
  · rw [noRoute] at h; exact absurd h (by decide)

/-! ### A positive share of `S` in the class -/

/-- Sparse parents up to `X` of the class with a live class source. -/
noncomputable def classUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
    ∃ s, c = par7 s ∧ Live (src7 s))

theorem mem_classUpTo {X c : ℕ} : c ∈ classUpTo X ↔
    c ∈ Finset.Icc 1 X ∧ (sparse Nat.size paperRequests c = true ∧
      ∃ s, c = par7 s ∧ Live (src7 s)) := by
  classical
  unfold classUpTo
  exact Finset.mem_filter

theorem forced7 : ∀ i, i ≤ 14 → 2 ^ i ≤ shortcutSlope i 208063 := by
  have all : ∀ i : Fin 15, 2 ^ (i : ℕ) ≤ shortcutSlope (i : ℕ) 208063 := by decide +kernel
  intro i hi
  exact all ⟨i, by omega⟩

private noncomputable def window7 (m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (208063 + 2 ^ 14 * (27 * 2 ^ (m + 11 + 1)))
             (208063 + 2 ^ 14 * (27 * (2 * 2 ^ (m + 11 + 1))))).filter
    (fun n => Nat.ModEq (2 ^ 14 * 27) n 208063 ∧ Live n)

private theorem window_lower (m : ℕ) : tot dyadicBarrier m ≤ 4 * (window7 m).card := by
  classical
  exact class_window_lower 208063 14 27 7 11 m ⟨13, by decide⟩ forced7
    (by decide +kernel) (by decide +kernel)

private theorem source_shape {m n : ℕ} (mem : n ∈ window7 m) :
    n = src7 (n / 442368) ∧ n < 208063 + 442368 * (2 * 2 ^ (m + 12)) ∧ Live n := by
  classical
  unfold window7 at mem
  obtain ⟨hI, hmod, live⟩ := Finset.mem_filter.mp mem
  have hi := (Finset.mem_Ico.mp hI).2
  change n % 442368 = 208063 % 442368 at hmod
  refine ⟨?_, ?_, live⟩
  · calc
      n = n % 442368 + 442368 * (n / 442368) := (Nat.mod_add_div ..).symm
      _ = src7 (n / 442368) := by rw [hmod]; rfl
  · have e : 2 ^ 14 * (27 * (2 * 2 ^ (m + 11 + 1))) = 442368 * (2 * 2 ^ (m + 12)) := by
      rw [show m + 11 + 1 = m + 12 by omega]; ring
    rw [e] at hi
    exact hi

private theorem count_window {m X : ℕ} (bound : 2 ^ (m + 36) ≤ X) :
    tot dyadicBarrier m ≤ 4 * (classUpTo X).card := by
  classical
  apply (window_lower m).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => par7 (n / 442368))
  · intro n mem
    obtain ⟨shape, high, live⟩ := source_shape mem
    have limit : par7 (n / 442368) ≤ X := by
      have exp : (2 : ℕ) ^ (m + 12) = 2 ^ m * 4096 := by rw [pow_add]; rfl
      have cap : (2 : ℕ) ^ (m + 36) = 2 ^ m * 68719476736 := by rw [pow_add]; rfl
      rw [exp] at high
      rw [cap] at bound
      unfold src7 at shape
      unfold par7
      omega
    rw [shape] at live
    change par7 (n / 442368) ∈ classUpTo X
    rw [mem_classUpTo]
    refine ⟨Finset.mem_Icc.mpr ⟨?_, limit⟩, par7_sparse live, n / 442368, rfl, live⟩
    unfold par7
    omega
  · intro a ha b hb eq
    have ea := (source_shape ha).1
    have eb := (source_shape hb).1
    change par7 (a / 442368) = par7 (b / 442368) at eq
    unfold par7 at eq
    unfold src7 at ea eb
    omega

/-- **Positive share of the class.** For `X ≥ 2 ^ 36`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 41` is a parent of the class with a live class source. -/
theorem class_share (X : ℕ) (large : 2 ^ 36 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ 41 * (classUpTo X).card := by
  classical
  have nx : X ≠ 0 := by
    have : 0 < 2 ^ 36 := by positivity
    omega
  have lx : 36 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2 - 36
  have em : m + 36 = X.log2 := by dsimp only [m]; omega
  have bound : 2 ^ (m + 36) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count_window bound
  have allS := SymmetricShare.sparse_le_tot X
    ((by decide +kernel : 51208120046 ≤ 2 ^ 36).trans large)
  have growth := tot_add_le dyadicBarrier m 41
  rw [show m + 41 = X.log2 + 5 by omega] at growth
  calc
    _ ≤ 18822 * (6 * (2 ^ 41 * (4 * (classUpTo X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (growth.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

/-! ### The remaining gap: route-free parents -/

/-- Parents of `classUpTo X` whose lower arm has no paid backward route. -/
noncomputable def freeUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (classUpTo X).filter (fun c => TriplingExactWordDecision.bank c c = false ∧
    TriplingShortAncestorResidual.search c (c.log2 + 1) c = false)

/-- Sparse crest parents in `Residual4` up to `X`. -/
noncomputable def crestR4UpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
    TriplingFullHorizonResidual.Residual4 c ∧ CrestLadderFamily.InFam c)

/-- **The gap, as a statement.** A positive proportion of the live parents of the class have
no paid backward route into the lower arm. -/
def RouteFreeShare : Prop :=
  ∃ D X0 : ℕ, ∀ X, X0 ≤ X → (classUpTo X).card ≤ D * (freeUpTo X).card

theorem free_sub_crestR4 (X : ℕ) : freeUpTo X ⊆ crestR4UpTo X := by
  classical
  intro c hc
  unfold freeUpTo at hc
  obtain ⟨hc, noBank, noRoute⟩ := Finset.mem_filter.mp hc
  obtain ⟨hI, -, s, rfl, live⟩ := mem_classUpTo.mp hc
  obtain ⟨a, b, f⟩ := par7_member live noBank noRoute
  unfold crestR4UpTo
  exact Finset.mem_filter.mpr ⟨hI, a, b, f⟩

/-- **Conditional share.** If `RouteFreeShare` holds, a positive lower share of the sparse set
lies in `S ∩ Residual4 ∩ InFam`. -/
theorem crest_r4_share_of_routeFree (h : RouteFreeShare) :
    ∃ K X0 : ℕ, ∀ X, X0 ≤ X →
      (SymmetricShare.sparseUpTo X).card ≤ K * (crestR4UpTo X).card := by
  obtain ⟨D, X0, hD⟩ := h
  refine ⟨18822 * 24 * 2 ^ 41 * D, max X0 (2 ^ 36), fun X hX => ?_⟩
  have s1 := class_share X (le_of_max_le_right hX)
  have s2 := hD X (le_of_max_le_left hX)
  have s3 := Finset.card_le_card (free_sub_crestR4 X)
  calc (SymmetricShare.sparseUpTo X).card
      ≤ 18822 * 24 * 2 ^ 41 * (classUpTo X).card := s1
    _ ≤ 18822 * 24 * 2 ^ 41 * (D * (freeUpTo X).card) := Nat.mul_le_mul_left _ s2
    _ ≤ 18822 * 24 * 2 ^ 41 * (D * (crestR4UpTo X).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s3)
    _ = 18822 * 24 * 2 ^ 41 * D * (crestR4UpTo X).card := by ring

#print axioms desc7
#print axioms par7_height
#print axioms par7_r4_or_route
#print axioms par7_member
#print axioms class_share
#print axioms crest_r4_share_of_routeFree

end CollatzConjecture.CrestRay7Residual4
