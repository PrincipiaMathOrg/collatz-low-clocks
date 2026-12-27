import Collatz.Community.Ledger.Row314OwnOneMeetCylinders

/-!
# Audit, overlap, and open-steps reduction for `Row314OwnOneMeetCylinders`

Complements `@ryanflynn`'s 7 landed modules (`Row314OwnOneMeetCells`, `Row314OwnOneMeetBookA..E`,
`Row314OwnOneMeetCylinders`, 2,700 cells through `k ≤ 16`) by certifying in Lean:

1. **Open-steps connection (`collatz_iff_remainingOff`, `open_steps_iff_remainingOff`):**
   `(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingOff ReachesOne`.
2. **Exact paid-cut & depth-55 disjointness (`even_off_paid_cuts`, `d314_not_covered`):**
   Every even `h = 2 * t` misses all three paid cuts of `RemainingOff` by parity, and the
   depth-55 cylinder `2^55 ∣ (82 + 576 * t + D314)` (`t ≡ 22408 mod 2^16`) misses all 2,700
   landed cells (`¬ Covered t`).
3. **Exact uniform overlap with `ExactEvenGateCriterion.accepts` (`gateFree_uniform_accepts`):**
   Every gate-free cell in `allCells` is a single equal-clock forward merger `[.F j] / [.F j]`
   with `j ≤ 768` (`all_gateFree_equalForward`), so `ExactEvenGateCriterion.accepts (82 + 576 * t) = true`
   holds uniformly for every `z : ℕ` on all 416 gate-free cells (`1246 / 65536`; 39 cells,
   `74 / 8192` for `k ≤ 13`).
4. **Kernel-certified pairwise disjointness & exact dyadic shares via a depth-16 binary trie:**
   - All 2,700 cells (`k ≤ 16`): pairwise disjoint, exact share `9451 / 65536` (`14.4211%`),
     splitting into `1246 / 65536` (416 gate-free uniform-`accepts` cells) and
     **`8205 / 65536` (`12.5198%`, 2,284 genuinely gated cells)**.
   - Depth `k ≤ 13` subset (228 cells): pairwise disjoint, exact share `685 / 8192` (`8.3618%`),
     splitting into `74 / 8192` (39 gate-free uniform-`accepts` cells) and
     **`611 / 8192` (`7.4585%`, 189 genuinely gated cells)**.
-/

namespace CollatzConjecture.Row314OwnOneMeetAudit

open Function Finset
open ExactGateMeetWord314 (Form Move execWord runF)
open Row314OwnOneMeetCells (Cell CoveredBy)
open Row314OwnOneMeetCylinders (Covered RemainingOff)
open private runF_sound from Collatz.Community.Ledger.ExactGateMeetWord314

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-! ### Section 1: Open-steps connection and paid-cut disjointness -/

private theorem reaches_inv (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n, reachesOne_iff_shortcut (shortcutStep n)]
  exact (shortcutReachesOne_step_iff n).symm

/-- Collatz is equivalent to `RemainingOff ReachesOne` at rank `EvenCoverActualParent.W`. -/
theorem collatz_iff_remainingOff :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ RemainingOff ReachesOne := by
  constructor
  · intro all
    exact (Row314OwnOneMeetCylinders.criterion_off reaches_inv).mp
      (fun n pos _ => ⟨fun _ => all (9 * n - 1) (by omega), fun _ => all n pos⟩)
  · intro rem
    exact EvenCoverCert.collatz_iff_low0.mpr fun k =>
      (Row314OwnOneMeetCylinders.criterion_off reaches_inv).mpr rem (10 + 288 * k)
        (by omega) (by omega)

/-- `NoNontrivialCycle ∧ NoDivergentOrbit` is equivalent to `RemainingOff ReachesOne`. -/
theorem open_steps_iff_remainingOff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingOff ReachesOne :=
  ⟨fun h => collatz_iff_remainingOff.mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz (collatz_iff_remainingOff.mpr h)⟩

/-- Every even `h = 2 * t` misses all three paid cuts of `RemainingOff` by parity. -/
theorem even_off_paid_cuts (t : ℕ) :
    ¬ ((2 ^ 22 ∣ 46 + 162 * (2 * t)) ∨
       (2 ^ 61 ∣ 56 + 216 * (2 * t)) ∨
       (∃ g w : ℕ, 3 * (82 + 288 * (2 * t)) = 278 + 4 ^ (g + 11) * w ∧
         (3 ^ (g + 8) * w) % 32 = 19)) := by
  rintro (h1 | h2 | ⟨g, w, h3, _⟩)
  · have h4 : 4 ∣ 46 + 162 * (2 * t) := (by norm_num : (4 : ℕ) ∣ 2 ^ 22).trans h1
    omega
  · have h16 : 16 ∣ 56 + 216 * (2 * t) := (by norm_num : (16 : ℕ) ∣ 2 ^ 61).trans h2
    omega
  · have h64 : 64 ∣ 4 ^ (g + 11) := by
      have hle : 3 ≤ g + 11 := by omega
      exact (by norm_num : (64 : ℕ) ∣ 4 ^ 3).trans (pow_dvd_pow 4 hle)
    obtain ⟨m, hm⟩ := h64
    rw [hm, Nat.mul_assoc] at h3
    omega

/-! ### Section 2: Pooled cell list, gate classification, and depth-55 disjointness -/

def allCells : List Cell :=
  Row314OwnOneMeetBookA.cells ++ Row314OwnOneMeetBookB.cells ++
  Row314OwnOneMeetBookC.cells ++ Row314OwnOneMeetBookD.cells ++
  Row314OwnOneMeetBookE.cells

def moveIsGate : Move → Bool
  | .U => true
  | .N => true
  | _ => false

def isGated (c : Cell) : Bool :=
  c.w0.any moveIsGate || c.w9.any moveIsGate

def isEqualForward (c : Cell) : Bool :=
  match c.w0, c.w9 with
  | [.F j0], [.F j9] => decide (j0 = j9 ∧ j0 ≤ 768)
  | _, _ => false

def cells13 : List Cell := allCells.filter (fun c => decide (c.k ≤ 13))
def cellsGated : List Cell := allCells.filter isGated
def cellsGateFree : List Cell := allCells.filter (fun c => !isGated c)
def cellsGated13 : List Cell := cells13.filter isGated
def cellsGateFree13 : List Cell := cells13.filter (fun c => !isGated c)

theorem covered_iff_allCells (t : ℕ) : Covered t ↔ CoveredBy allCells t := by
  simp only [Covered, allCells, CoveredBy, List.mem_append]
  constructor
  · rintro (⟨c, h, m⟩ | ⟨c, h, m⟩ | ⟨c, h, m⟩ | ⟨c, h, m⟩ | ⟨c, h, m⟩)
    · exact ⟨c, Or.inl (Or.inl (Or.inl (Or.inl h))), m⟩
    · exact ⟨c, Or.inl (Or.inl (Or.inl (Or.inr h))), m⟩
    · exact ⟨c, Or.inl (Or.inl (Or.inr h)), m⟩
    · exact ⟨c, Or.inl (Or.inr h), m⟩
    · exact ⟨c, Or.inr h, m⟩
  · rintro ⟨c, ((((h | h) | h) | h) | h), m⟩
    · exact Or.inl ⟨c, h, m⟩
    · exact Or.inr (Or.inl ⟨c, h, m⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, h, m⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, h, m⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, h, m⟩)))

theorem allCells_good : ∀ c ∈ allCells, c.good = true := by
  intro c hc
  simp only [allCells, List.mem_append] at hc
  rcases hc with (((h | h) | h) | h) | h
  · exact List.all_eq_true.mp Row314OwnOneMeetBookA.cells_good c h
  · exact List.all_eq_true.mp Row314OwnOneMeetBookB.cells_good c h
  · exact List.all_eq_true.mp Row314OwnOneMeetBookC.cells_good c h
  · exact List.all_eq_true.mp Row314OwnOneMeetBookD.cells_good c h
  · exact List.all_eq_true.mp Row314OwnOneMeetBookE.cells_good c h

private theorem allCells_k_le_16 : allCells.all (fun c => decide (c.k ≤ 16 ∧ c.r < 2 ^ c.k)) = true := by
  decide +kernel

private theorem allCells_gateFree_eqFwd :
    cellsGateFree.all isEqualForward = true := by
  decide +kernel

private theorem d314_22408_not_covered :
    allCells.any (fun c => decide (22408 % 2 ^ c.k = c.r)) = false := by
  decide +kernel

theorem covered_mod_65536 (t : ℕ) : Covered (t % 65536) ↔ Covered t := by
  rw [covered_iff_allCells, covered_iff_allCells]
  unfold CoveredBy
  constructor <;> rintro ⟨c, hc, hmod⟩ <;> refine ⟨c, hc, ?_⟩
  · have hkr := of_decide_eq_true (List.all_eq_true.mp allCells_k_le_16 c hc)
    have hdvd : 2 ^ c.k ∣ 65536 := by
      have : 65536 = 2 ^ 16 := by norm_num
      rw [this]
      exact pow_dvd_pow 2 hkr.1
    rw [Nat.mod_mod_of_dvd t hdvd] at hmod
    exact hmod
  · have hkr := of_decide_eq_true (List.all_eq_true.mp allCells_k_le_16 c hc)
    have hdvd : 2 ^ c.k ∣ 65536 := by
      have : 65536 = 2 ^ 16 := by norm_num
      rw [this]
      exact pow_dvd_pow 2 hkr.1
    rw [Nat.mod_mod_of_dvd t hdvd]
    exact hmod

/-- The depth-55 cylinder `2^55 ∣ (82 + 576 * t + D314)` lies in none of the 2,700 landed cells. -/
theorem d314_not_covered (t : ℕ)
    (hd : 2 ^ 55 ∣ (82 + 576 * t + ExactGateLowCylindersOrbit.D314)) : ¬ Covered t := by
  have hd22 : 2 ^ 22 ∣ (82 + 576 * t + ExactGateLowCylindersOrbit.D314) :=
    (pow_dvd_pow 2 (by decide : 22 ≤ 55)).trans hd
  obtain ⟨m, hm⟩ := hd22
  have hmod : t % 65536 = 22408 := by
    unfold ExactGateLowCylindersOrbit.D314 at hm
    omega
  intro hcov
  have hcov' := (covered_mod_65536 t).mpr hcov
  rw [hmod, covered_iff_allCells] at hcov'
  obtain ⟨c, hc, hcr⟩ := hcov'
  have hany : allCells.any (fun c => decide (22408 % 2 ^ c.k = c.r)) = true :=
    List.any_eq_true.mpr ⟨c, hc, decide_eq_true hcr⟩
  rw [d314_22408_not_covered] at hany
  contradiction

/-! ### Section 3: Exact uniform overlap with `ExactEvenGateCriterion.accepts` -/

/-- Any good cell whose two meet words are the same single forward move `[.F j]` (`j ≤ 768`)
satisfies `ExactEvenGateCriterion.accepts (82 + 576 * (c.r + 2^c.k * z)) = true` uniformly for all `z`. -/
theorem equalForward_accepts {c : Cell} (hgood : c.good = true) (heq : isEqualForward c = true)
    (z : ℕ) : ExactEvenGateCriterion.accepts (82 + 576 * (c.r + 2 ^ c.k * z)) = true := by
  unfold isEqualForward at heq
  split at heq
  · rename_i j0 j9 hw0 hw9
    obtain ⟨rfl, hj⟩ := of_decide_eq_true heq
    unfold Cell.good at hgood
    rw [Bool.and_eq_true, hw0, hw9] at hgood
    have hrun0 : runF j0 ⟨6 + c.k, 2, 82 + 576 * c.r⟩ = some c.g := by
      have h := of_decide_eq_true hgood.1
      simp only [execWord, ExactGateMeetWord314.execMove] at h
      cases hr : runF j0 ⟨6 + c.k, 2, 82 + 576 * c.r⟩ <;> simp [hr] at h ⊢
      exact h
    have hrun9 : runF j0 ⟨6 + c.k, 4, 9 * (82 + 576 * c.r) - 1⟩ = some c.g := by
      have h := of_decide_eq_true hgood.2
      simp only [execWord, ExactGateMeetWord314.execMove] at h
      cases hr : runF j0 ⟨6 + c.k, 4, 9 * (82 + 576 * c.r) - 1⟩ <;> simp [hr] at h ⊢
      exact h
    have hs0 := runF_sound j0 _ _ hrun0 z
    have hs9 := runF_sound j0 _ _ hrun9 z
    let B := 82 + 576 * (c.r + 2 ^ c.k * z)
    have hB0 : Form.eval ⟨6 + c.k, 2, 82 + 576 * c.r⟩ z = B := by
      dsimp only [Form.eval, B]; rw [pow_add]; ring
    have hB9 : Form.eval ⟨6 + c.k, 4, 9 * (82 + 576 * c.r) - 1⟩ z = 9 * B - 1 := by
      dsimp only [Form.eval, B]
      have hmul : 2 ^ (6 + c.k) * 3 ^ 4 * z = 9 * (576 * (2 ^ c.k * z)) := by rw [pow_add]; ring
      rw [hmul]
      omega
    rw [hB0] at hs0
    rw [hB9] at hs9
    have hcontact : EvenCoverParentDensity.contact B j0 = true := by
      unfold EvenCoverParentDensity.contact
      exact decide_eq_true (Or.inl (hs0.trans hs9.symm))
    have hmem : j0 ∈ List.range (max 768 B.log2 + 1) :=
      List.mem_range.mpr (by have := le_max_left 768 B.log2; omega)
    have hacc : EvenCoverParentDensity.Accepted B = true :=
      Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨j0, hmem, hcontact⟩))
    exact ExactEvenGateCriterion.before (SeparateWalletCriterion.before hacc)
  · simp at heq

/-- Every gate-free cell in `allCells` (416 cells, share `1246 / 65536`) is uniformly accepted
by `ExactEvenGateCriterion.accepts` for all `z : ℕ`. -/
theorem gateFree_uniform_accepts {c : Cell} (hc : c ∈ cellsGateFree) (z : ℕ) :
    ExactEvenGateCriterion.accepts (82 + 576 * (c.r + 2 ^ c.k * z)) = true := by
  have hall : c ∈ allCells := (List.mem_filter.mp hc).1
  have heq : isEqualForward c = true := List.all_eq_true.mp allCells_gateFree_eqFwd c hc
  exact equalForward_accepts (allCells_good c hall) heq z

/-! ### Section 4: Binary trie pairwise disjointness & exact dyadic share census -/

private inductive DyTrie where
  | empty
  | leaf
  | node (l r : DyTrie)
  deriving DecidableEq

private def DyTrie.mem (x : ℕ) : DyTrie → Bool
  | .empty => false
  | .leaf => true
  | .node l r => if x % 2 = 0 then l.mem (x / 2) else r.mem (x / 2)

private def DyTrie.depth : DyTrie → ℕ
  | .empty => 0
  | .leaf => 0
  | .node l r => max l.depth r.depth + 1

private def DyTrie.count (d : ℕ) : DyTrie → ℕ
  | .empty => 0
  | .leaf => 2 ^ d
  | .node l r => l.count (d - 1) + r.count (d - 1)

private def DyTrie.insert : ℕ → ℕ → DyTrie → Option DyTrie
  | 0, _, .empty => some .leaf
  | 0, _, _ => none
  | k + 1, r, .empty =>
    if r % 2 = 0 then (DyTrie.insert k (r / 2) .empty).map (fun l => .node l .empty)
    else (DyTrie.insert k (r / 2) .empty).map (fun rt => .node .empty rt)
  | _ + 1, _, .leaf => none
  | k + 1, r, .node l rt =>
    if r % 2 = 0 then (DyTrie.insert k (r / 2) l).map (fun l' => .node l' rt)
    else (DyTrie.insert k (r / 2) rt).map (fun rt' => .node l rt')

private def DyTrie.insertAll : List Cell → DyTrie → Option DyTrie
  | [], t => some t
  | c :: cs, t =>
    match DyTrie.insert c.k c.r t with
    | some t' => DyTrie.insertAll cs t'
    | none => none

private theorem mod_pow_succ_iff (k x r : ℕ) :
    x % 2 ^ (k + 1) = r % 2 ^ (k + 1) ↔
      x % 2 = r % 2 ∧ (x / 2) % 2 ^ k = (r / 2) % 2 ^ k := by
  rw [pow_succ', Nat.mod_mul, Nat.mod_mul]
  constructor
  · intro h
    have h1 : x % 2 = r % 2 := by
      have hm := congrArg (· % 2) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at hm
      exact hm
    rw [h1] at h
    exact ⟨h1, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel h)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

private theorem dyTrie_insert_spec :
    ∀ k r (t t' : DyTrie), DyTrie.insert k r t = some t' →
      t'.depth ≤ max t.depth k ∧
      (∀ x, t.mem x = true → x % 2 ^ k ≠ r % 2 ^ k) ∧
      (∀ x, t'.mem x = (t.mem x || decide (x % 2 ^ k = r % 2 ^ k)))
  | 0, r, .empty, t', h => by
    simp only [DyTrie.insert, Option.some.injEq] at h
    subst h
    refine ⟨by simp [DyTrie.depth], fun x hx => by simp [DyTrie.mem] at hx, fun x => ?_⟩
    simp [DyTrie.mem, Nat.mod_one]
  | 0, _, .leaf, _, h => by simp [DyTrie.insert] at h
  | 0, _, .node _ _, _, h => by simp [DyTrie.insert] at h
  | _ + 1, _, .leaf, _, h => by simp [DyTrie.insert] at h
  | k + 1, r, .empty, t', h => by
    unfold DyTrie.insert at h
    split_ifs at h with hr
    · cases hi : DyTrie.insert k (r / 2) .empty with
      | none => simp [hi] at h
      | some l' =>
        simp only [hi, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hd, _, hmem⟩ := dyTrie_insert_spec k (r / 2) .empty l' hi
        refine ⟨?_, fun x hx => by simp [DyTrie.mem] at hx, fun x => ?_⟩
        · simp only [DyTrie.depth] at hd ⊢; omega
        · simp only [DyTrie.mem, Bool.false_or, mod_pow_succ_iff]
          split_ifs with hx
          · rw [hmem (x / 2)]
            simp [DyTrie.mem, hx, hr]
          · simp [hx, hr]
    · cases hi : DyTrie.insert k (r / 2) .empty with
      | none => simp [hi] at h
      | some rt' =>
        simp only [hi, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hd, _, hmem⟩ := dyTrie_insert_spec k (r / 2) .empty rt' hi
        refine ⟨?_, fun x hx => by simp [DyTrie.mem] at hx, fun x => ?_⟩
        · simp only [DyTrie.depth] at hd ⊢; omega
        · simp only [DyTrie.mem, Bool.false_or, mod_pow_succ_iff]
          split_ifs with hx
          · have hne : x % 2 ≠ r % 2 := by omega
            simp [hne]
          · rw [hmem (x / 2)]
            have heq : x % 2 = r % 2 := by omega
            simp [DyTrie.mem, heq]
  | k + 1, r, .node l rt, t', h => by
    unfold DyTrie.insert at h
    split_ifs at h with hr
    · cases hi : DyTrie.insert k (r / 2) l with
      | none => simp [hi] at h
      | some l' =>
        simp only [hi, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hd, hdisj, hmem⟩ := dyTrie_insert_spec k (r / 2) l l' hi
        refine ⟨?_, fun x hx => ?_, fun x => ?_⟩
        · simp only [DyTrie.depth] at hd ⊢; omega
        · simp only [DyTrie.mem] at hx
          split_ifs at hx with hx2
          · intro heq
            have hpair := (mod_pow_succ_iff k x r).mp heq
            exact hdisj (x / 2) hx hpair.2
          · intro heq
            have hpair := (mod_pow_succ_iff k x r).mp heq
            omega
        · simp only [DyTrie.mem, mod_pow_succ_iff]
          split_ifs with hx2
          · rw [hmem (x / 2)]
            simp [hx2, hr]
          · simp [hx2, hr]
    · cases hi : DyTrie.insert k (r / 2) rt with
      | none => simp [hi] at h
      | some rt' =>
        simp only [hi, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hd, hdisj, hmem⟩ := dyTrie_insert_spec k (r / 2) rt rt' hi
        refine ⟨?_, fun x hx => ?_, fun x => ?_⟩
        · simp only [DyTrie.depth] at hd ⊢; omega
        · simp only [DyTrie.mem] at hx
          split_ifs at hx with hx2
          · intro heq
            have hpair := (mod_pow_succ_iff k x r).mp heq
            omega
          · intro heq
            have hpair := (mod_pow_succ_iff k x r).mp heq
            exact hdisj (x / 2) hx hpair.2
        · simp only [DyTrie.mem, mod_pow_succ_iff]
          split_ifs with hx2
          · have hne : x % 2 ≠ r % 2 := by omega
            simp [hne]
          · rw [hmem (x / 2)]
            have heq : x % 2 = r % 2 := by omega
            simp [heq]

private theorem dyTrie_insertAll_spec :
    ∀ (cs : List Cell) (t T : DyTrie), DyTrie.insertAll cs t = some T →
      (∀ c ∈ cs, c.r < 2 ^ c.k) →
      (∀ x, T.mem x = true ↔ t.mem x = true ∨ CoveredBy cs x) ∧
      cs.Pairwise (fun c1 c2 => ∀ x, ¬ (x % 2 ^ c1.k = c1.r ∧ x % 2 ^ c2.k = c2.r)) ∧
      (∀ c ∈ cs, ∀ x, t.mem x = true → x % 2 ^ c.k ≠ c.r) ∧
      (∀ d, t.depth ≤ d → (∀ c ∈ cs, c.k ≤ d) → T.depth ≤ d)
  | [], t, T, h, _ => by
    simp only [DyTrie.insertAll, Option.some.injEq] at h
    subst h
    refine ⟨fun x => by simp [CoveredBy], List.Pairwise.nil, fun _ hc => by simp at hc,
      fun _ hd _ => hd⟩
  | c :: cs, t, T, h, hkr => by
    unfold DyTrie.insertAll at h
    cases hi : DyTrie.insert c.k c.r t with
    | none => simp [hi] at h
    | some t' =>
      simp only [hi] at h
      obtain ⟨hd1, hdisj1, hmem1⟩ := dyTrie_insert_spec c.k c.r t t' hi
      have hcr : c.r < 2 ^ c.k := hkr c (List.mem_cons_self ..)
      have hmod_r : c.r % 2 ^ c.k = c.r := Nat.mod_eq_of_lt hcr
      obtain ⟨hmem2, hpw2, hdisj2, hd2⟩ :=
        dyTrie_insertAll_spec cs t' T h (fun c' hc' => hkr c' (List.mem_cons_of_mem _ hc'))
      refine ⟨fun x => ?_, ?_, ?_, ?_⟩
      · rw [hmem2 x, hmem1 x, hmod_r]
        simp only [Bool.or_eq_true, decide_eq_true_eq, CoveredBy, List.mem_cons]
        constructor
        · rintro ((ht | hc) | ⟨c', hc', hm⟩)
          · exact Or.inl ht
          · exact Or.inr ⟨c, Or.inl rfl, hc⟩
          · exact Or.inr ⟨c', Or.inr hc', hm⟩
        · rintro (ht | ⟨c', rfl | hc', hm⟩)
          · exact Or.inl (Or.inl ht)
          · exact Or.inl (Or.inr hm)
          · exact Or.inr ⟨c', hc', hm⟩
      · refine List.Pairwise.cons (fun c' hc' x ⟨hx1, hx2⟩ => ?_) hpw2
        have ht' : t'.mem x = true := by
          rw [hmem1 x, hmod_r, hx1]; simp
        exact hdisj2 c' hc' x ht' hx2
      · intro c' hc' x htx
        rcases List.mem_cons.mp hc' with rfl | hmem_cs
        · simpa [hmod_r] using hdisj1 x htx
        · have ht' : t'.mem x = true := by rw [hmem1 x, htx]; simp
          exact hdisj2 c' hmem_cs x ht'
      · intro d htd hkd
        apply hd2 d _ (fun c' hc' => hkd c' (List.mem_cons_of_mem _ hc'))
        have hck := hkd c (List.mem_cons_self ..)
        omega

private theorem card_filter_range_two_mul (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range (2 * m)).filter p).card =
      ((Finset.range m).filter (fun u => p (2 * u))).card +
      ((Finset.range m).filter (fun u => p (2 * u + 1))).card := by
  have hstep (q : ℕ → Prop) [DecidablePred q] (k : ℕ) :
      ((Finset.range (k + 1)).filter q).card =
      ((Finset.range k).filter q).card + if q k then 1 else 0 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      hstep p (2 * m + 1), hstep p (2 * m),
      hstep (fun u => p (2 * u)) m, hstep (fun u => p (2 * u + 1)) m, ih]
    omega

private theorem dyTrie_count_eq_card :
    ∀ (d : ℕ) (t : DyTrie), t.depth ≤ d →
      ((Finset.range (2 ^ d)).filter (fun x => t.mem x = true)).card = t.count d
  | 0, .empty, _ => by simp [DyTrie.mem, DyTrie.count]
  | 0, .leaf, _ => by simp [DyTrie.mem, DyTrie.count]
  | 0, .node _ _, h => by simp [DyTrie.depth] at h
  | d + 1, .empty, _ => by simp [DyTrie.mem, DyTrie.count]
  | d + 1, .leaf, _ => by simp [DyTrie.mem, DyTrie.count]
  | d + 1, .node l r, h => by
    have hld : l.depth ≤ d := by simp [DyTrie.depth] at h; omega
    have hrd : r.depth ≤ d := by simp [DyTrie.depth] at h; omega
    rw [pow_succ', card_filter_range_two_mul]
    have he : ((Finset.range (2 ^ d)).filter (fun u => (DyTrie.node l r).mem (2 * u) = true)) =
        (Finset.range (2 ^ d)).filter (fun u => l.mem u = true) := by
      ext u; simp [DyTrie.mem]
    have ho : ((Finset.range (2 ^ d)).filter (fun u => (DyTrie.node l r).mem (2 * u + 1) = true)) =
        (Finset.range (2 ^ d)).filter (fun u => r.mem u = true) := by
      ext u
      have hdiv : (2 * u + 1) / 2 = u := by omega
      simp [DyTrie.mem, hdiv]
    rw [he, ho, dyTrie_count_eq_card d l hld, dyTrie_count_eq_card d r hrd]
    simp [DyTrie.count]

private def trieCount (d : ℕ) (cs : List Cell) : Option ℕ :=
  (DyTrie.insertAll cs .empty).map (DyTrie.count d)

private theorem share_of_trieCount {d N : ℕ} {cs : List Cell}
    (hkr : cs.all (fun c => decide (c.k ≤ d ∧ c.r < 2 ^ c.k)) = true)
    (ht : trieCount d cs = some N) :
    cs.Pairwise (fun c1 c2 => ∀ x, ¬ (x % 2 ^ c1.k = c1.r ∧ x % 2 ^ c2.k = c2.r)) ∧
      ((Finset.range (2 ^ d)).filter (fun x => CoveredBy cs x)).card = N := by
  unfold trieCount at ht
  cases hi : DyTrie.insertAll cs .empty with
  | none => simp [hi] at ht
  | some T =>
    simp only [hi, Option.map_some, Option.some.injEq] at ht
    have hkr' : ∀ c ∈ cs, c.k ≤ d ∧ c.r < 2 ^ c.k := fun c hc =>
      of_decide_eq_true (List.all_eq_true.mp hkr c hc)
    obtain ⟨hmem, hpw, _, hd⟩ :=
      dyTrie_insertAll_spec cs .empty T hi (fun c hc => (hkr' c hc).2)
    refine ⟨hpw, ?_⟩
    have hfilt : (Finset.range (2 ^ d)).filter (fun x => CoveredBy cs x) =
        (Finset.range (2 ^ d)).filter (fun x => T.mem x = true) := by
      ext x
      simp only [Finset.mem_filter, hmem x, DyTrie.mem, Bool.false_eq_true, false_or]
    rw [hfilt, dyTrie_count_eq_card d T (hd d (by simp [DyTrie.depth]) (fun c hc => (hkr' c hc).1)), ht]

private theorem trieCount_all_16 : trieCount 16 allCells = some 9451 := by decide +kernel
private theorem trieCount_gated_16 : trieCount 16 cellsGated = some 8205 := by decide +kernel
private theorem trieCount_gateFree_16 : trieCount 16 cellsGateFree = some 1246 := by decide +kernel
private theorem trieCount_all_13 : trieCount 13 cells13 = some 685 := by decide +kernel
private theorem trieCount_gated_13 : trieCount 13 cellsGated13 = some 611 := by decide +kernel
private theorem trieCount_gateFree_13 : trieCount 13 cellsGateFree13 = some 74 := by decide +kernel

private theorem cells13_k_le_13 :
    cells13.all (fun c => decide (c.k ≤ 13 ∧ c.r < 2 ^ c.k)) = true := by decide +kernel
private theorem cellsGated_k_le_16 :
    cellsGated.all (fun c => decide (c.k ≤ 16 ∧ c.r < 2 ^ c.k)) = true := by decide +kernel
private theorem cellsGateFree_k_le_16 :
    cellsGateFree.all (fun c => decide (c.k ≤ 16 ∧ c.r < 2 ^ c.k)) = true := by decide +kernel
private theorem cellsGated13_k_le_13 :
    cellsGated13.all (fun c => decide (c.k ≤ 13 ∧ c.r < 2 ^ c.k)) = true := by decide +kernel
private theorem cellsGateFree13_k_le_13 :
    cellsGateFree13.all (fun c => decide (c.k ≤ 13 ∧ c.r < 2 ^ c.k)) = true := by decide +kernel

/-- Exact census of cell counts across all 2,700 cells (`k ≤ 16`) and the 228 cells (`k ≤ 13`). -/
theorem cell_counts :
    allCells.length = 2700 ∧ cellsGated.length = 2284 ∧ cellsGateFree.length = 416 ∧
    cells13.length = 228 ∧ cellsGated13.length = 189 ∧ cellsGateFree13.length = 39 := by
  decide +kernel

/-- All 2,700 landed cylinders are pairwise disjoint and cover exactly `9451 / 65536` of `ℕ`. -/
theorem allCells_disjoint_and_share :
    allCells.Pairwise (fun c1 c2 => ∀ x, ¬ (x % 2 ^ c1.k = c1.r ∧ x % 2 ^ c2.k = c2.r)) ∧
      ((Finset.range 65536).filter Covered).card = 9451 := by
  obtain ⟨hpw, hcard⟩ := share_of_trieCount allCells_k_le_16 trieCount_all_16
  refine ⟨hpw, ?_⟩
  have heq : (Finset.range 65536).filter Covered =
      (Finset.range (2 ^ 16)).filter (fun x => CoveredBy allCells x) := by
    ext x
    simp only [Finset.mem_filter, covered_iff_allCells]
    norm_num
  rw [heq, hcard]

/-- The 2,284 genuinely gated cylinders (`k ≤ 16`) are pairwise disjoint and cover `8205 / 65536`. -/
theorem gated_share_16 :
    ((Finset.range 65536).filter (fun x => CoveredBy cellsGated x)).card = 8205 :=
  (share_of_trieCount cellsGated_k_le_16 trieCount_gated_16).2

/-- The 416 gate-free uniform-`accepts` cylinders (`k ≤ 16`) cover `1246 / 65536`. -/
theorem gateFree_share_16 :
    ((Finset.range 65536).filter (fun x => CoveredBy cellsGateFree x)).card = 1246 :=
  (share_of_trieCount cellsGateFree_k_le_16 trieCount_gateFree_16).2

/-- The 228 cylinders with `k ≤ 13` are pairwise disjoint and cover `685 / 8192`. -/
theorem share_13 :
    cells13.Pairwise (fun c1 c2 => ∀ x, ¬ (x % 2 ^ c1.k = c1.r ∧ x % 2 ^ c2.k = c2.r)) ∧
      ((Finset.range 8192).filter (fun x => CoveredBy cells13 x)).card = 685 :=
  share_of_trieCount cells13_k_le_13 trieCount_all_13

/-- The 189 genuinely gated cylinders with `k ≤ 13` cover `611 / 8192` (net new uniform share). -/
theorem gated_share_13 :
    ((Finset.range 8192).filter (fun x => CoveredBy cellsGated13 x)).card = 611 :=
  (share_of_trieCount cellsGated13_k_le_13 trieCount_gated_13).2

/-- The 39 gate-free uniform-`accepts` cylinders with `k ≤ 13` cover `74 / 8192`. -/
theorem gateFree_share_13 :
    ((Finset.range 8192).filter (fun x => CoveredBy cellsGateFree13 x)).card = 74 :=
  (share_of_trieCount cellsGateFree13_k_le_13 trieCount_gateFree_13).2

#print axioms collatz_iff_remainingOff
#print axioms open_steps_iff_remainingOff
#print axioms even_off_paid_cuts
#print axioms d314_not_covered
#print axioms equalForward_accepts
#print axioms gateFree_uniform_accepts
#print axioms cell_counts
#print axioms allCells_disjoint_and_share
#print axioms gated_share_16
#print axioms gateFree_share_16
#print axioms share_13
#print axioms gated_share_13
#print axioms gateFree_share_13

end CollatzConjecture.Row314OwnOneMeetAudit
