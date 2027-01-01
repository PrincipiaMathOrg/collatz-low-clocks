import Collatz.Community.Ledger.BallotFreeBlockCount
import Collatz.Community.Ledger.RowZeroCycleRotation

/-! # Free block with an exact total (Principia note n-63cf59abf9, part lean-9362f8b21101)

From a ballot state `(t, c)` with `2 ^ t < 3 ^ c`, consider the completions of length `R` with
exactly `K` ones, `F = (comp R t c).filter (count true = K)`. If `12 ≤ R`, `K ≤ R`,
`R ≤ 2K` and `R ≤ 8 (R - K)`, then at least a `1/1024` share of `F` begins with `1110`
(`card_le_1024_1110`), hence with a free block (`card_le_1024_free`). The empty case is
included. This is the fixed-count replacement for `card_comp_le_64_free` / `N_le_64_free`,
which count all completions.

Proof.
* **Three ones** (`swap_count`, `head_true`). Swapping a leading zero with any later one keeps
  the ballot condition, and each image has at most (number of zeros) preimages. So
  `|F| · k ≤ |F starting 1| · r`. Three such steps cost at most a factor of 11.
* **Then a zero** (`phase2`). After `111` the state satisfies `2 ^ (T+1) < 3 ^ C`. Cut each
  completion at its last deficient prefix `d = max(8, last i ≥ 9 with 8 · zeros_i < i)`
  (`dcut`). The cut and the suffix depend only on the zero count before the cut (`dcut_transfer`),
  so every good rearrangement of the first `d` letters stays in the class (`cut_closure`).
  - If `d = 8`, the class has at most `C(8,z) ≤ 70` members. Moving the first zero to the
    front gives a member starting with `0`.
  - If `d ≥ 9`, then `8z < d ≤ 8z+7`. The members starting with `0` contain every `0`
    followed by a word whose `(+1,-2)` walk stays positive (`pos_good`), and
    `RowZeroCycleRotation.rotation_count` counts these, giving `(d-3z+2) · C(d-1,z-1)` up to the
    factor `d-1`. With `d · C(d-1,z-1) = z · C(d,z)` the class loses at most a factor of 70
    (`class_bound`).
* `11 · 70 = 770 ≤ 1024`.

Finite counting only, no measure theory. It supports the conditioned free-block step in
`DropBlockMajorant.norm_filter_sum_le_pow` with the filtered denominator. The asymptotic estimate
and the pointwise Collatz criterion are separate. -/

namespace CollatzConjecture.BallotFreeBlockCount

open Finset

/-- Completions of length `r` from `(t, c)` with exactly `k` ones. -/
def fixedComp (r t c k : ℕ) : Finset (List Bool) := (comp r t c).filter (fun w => w.count true = k)

theorem mem_fixedComp {r t c k : ℕ} {w : List Bool} :
    w ∈ fixedComp r t c k ↔ w.length = r ∧ good t c w = true ∧ w.count true = k := by
  simp only [fixedComp, mem_filter, mem_comp, and_assoc]

theorem count_tf : ∀ w : List Bool, w.count true + w.count false = w.length
  | [] => rfl
  | b :: w => by
    have := count_tf w
    cases b <;> simp [List.count_cons] <;> omega

/-- Completions with a prescribed good prefix `u` are completions from the state after `u`. -/
theorem card_prefix (u : List Bool) {r t c k : ℕ} (hu : good t c u = true)
    (hk : u.count true ≤ k) :
    ((fixedComp (r + u.length) t c k).filter (fun w => w.take u.length = u)).card =
      (fixedComp r (t + u.length) (c + u.count true) (k - u.count true)).card := by
  apply card_bij' (fun w _ => w.drop u.length) (fun v _ => u ++ v)
  · intro w hw
    rw [mem_filter, mem_fixedComp] at hw
    obtain ⟨⟨hl, hg, hc⟩, hp⟩ := hw
    have e : w = u ++ w.drop u.length := by
      conv_lhs => rw [← List.take_append_drop u.length w, hp]
    rw [e, good_append] at hg
    rw [e, List.count_append] at hc
    rw [mem_fixedComp]
    refine ⟨by simp [hl], hg.2, by omega⟩
  · intro v hv
    rw [mem_fixedComp] at hv
    rw [mem_filter, mem_fixedComp]
    refine ⟨⟨by simp [hv.1, Nat.add_comm], (good_append _ _ _ _).mpr ⟨hu, hv.2.1⟩, ?_⟩, List.take_left' rfl⟩
    rw [List.count_append, hv.2.2]
    omega
  · intro w hw
    rw [mem_filter] at hw
    conv_rhs => rw [← List.take_append_drop u.length w]
    rw [hw.2]
  · intro v _
    exact List.drop_left' rfl

theorem card_idx (b : Bool) : ∀ x : List Bool,
    ((range x.length).filter (fun i => x[i]? = some b)).card = x.count b
  | [] => by simp
  | a :: x => by
    have ih := card_idx b x
    rw [card_filter] at ih ⊢
    rw [List.length_cons, sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [ih, List.count_cons]
    cases a <;> cases b <;> simp

theorem split_at {x : List Bool} {i : ℕ} {b : Bool} (h : x[i]? = some b) (b' : Bool) :
    x = x.take i ++ b :: x.drop (i + 1) ∧ x.set i b' = x.take i ++ b' :: x.drop (i + 1) := by
  obtain ⟨hi, hb⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop i x, List.drop_eq_getElem_cons hi, hb]
  · rw [List.set_eq_take_append_cons_drop, if_pos hi]

/-- Moving a one earlier keeps the ballot condition. -/
theorem good_move {t c : ℕ} (p q : List Bool) (h : good t c (false :: (p ++ true :: q)) = true) :
    good t c (true :: (p ++ false :: q)) = true := by
  have h' : good t c ((false :: p) ++ (true :: q)) = true := h
  show good t c ((true :: p) ++ (false :: q)) = true
  rw [good_append] at h' ⊢
  obtain ⟨h1, h2⟩ := h'
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
  refine ⟨⟨h1.1, good_mono _ _ _ h1.2⟩, ?_⟩
  simp only [List.length_cons, List.count_cons, good, Bool.and_eq_true,
    decide_eq_true_eq] at h2 ⊢
  simp only [beq_self_eq_true, if_true, Bool.false_eq_true, beq_iff_eq, if_false,
    Nat.add_zero] at h2 ⊢
  refine ⟨lt_of_lt_of_le h2.1 (Nat.pow_le_pow_right (by norm_num) (by omega)), ?_⟩
  have e : c + (List.count true p + 1) = c + List.count true p + 1 := by omega
  rw [e]
  exact h2.2

open Classical in
/-- **Swap count.** Words starting with `0`, times the number of ones, are at most the words
starting with `1`, times the number of zeros. -/
theorem swap_count (r t c k : ℕ) :
    ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [false])).card * (k + 1) ≤
      ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true])).card * (r - k) := by
  apply card_mul_le_card_mul
    (fun w v => ∃ i ∈ range r, w.tail[i]? = some true ∧ v = true :: w.tail.set i false)
  · intro w hw
    rw [mem_filter, mem_fixedComp] at hw
    obtain ⟨⟨hl, hg, hc⟩, h1⟩ := hw
    obtain ⟨x, rfl⟩ : ∃ x, w = false :: x := by
      cases w with
      | nil => simp at h1
      | cons a x =>
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h1
        exact ⟨x, by rw [h1]⟩
    simp only [List.length_cons, add_left_inj] at hl
    have hcx : x.count true = k + 1 := by simpa [List.count_cons] using hc
    have hI : ((range x.length).filter (fun i => x[i]? = some true)).card = k + 1 := by
      rw [card_idx]; exact hcx
    refine le_trans hI.symm.le ?_
    apply card_le_card_of_injOn (fun i => true :: x.set i false)
    · intro i hi
      simp only [coe_filter, mem_range] at hi
      obtain ⟨e1, e2⟩ := split_at hi.2 false
      rw [mem_coe, mem_bipartiteAbove, mem_filter, mem_fixedComp]
      refine ⟨⟨⟨by simp [hl], ?_, ?_⟩, rfl⟩, i, mem_range.mpr (hl ▸ hi.1), hi.2, rfl⟩
      · show good t c (true :: x.set i false) = true
        rw [e2]
        apply good_move
        rw [← e1]
        exact hg
      · have c1 := congrArg (List.count true) e1
        have c2 := congrArg (List.count true) e2
        simp only [List.count_append, List.count_cons] at c1 c2 ⊢
        simp at c1 c2 ⊢
        omega
    · intro i hi j hj hij
      simp only [coe_filter, mem_range] at hi hj
      by_contra hne
      have h2 : (x.set i false)[i]? = (x.set j false)[i]? := by rw [(List.cons.inj hij).2]
      rw [List.getElem?_set_self hi.1, List.getElem?_set_ne (Ne.symm hne), hi.2] at h2
      exact absurd h2 (by simp)
  · intro v hv
    rw [mem_filter, mem_fixedComp] at hv
    obtain ⟨⟨hl, -, hc⟩, h1⟩ := hv
    obtain ⟨y, rfl⟩ : ∃ y, v = true :: y := by
      cases v with
      | nil => simp at h1
      | cons a y =>
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h1
        exact ⟨y, by rw [h1]⟩
    simp only [List.length_cons, add_left_inj] at hl
    have hcy : y.count true = k := by simpa [List.count_cons] using hc
    have hJ : ((range y.length).filter (fun i => y[i]? = some false)).card = r - k := by
      rw [card_idx]
      have := count_tf y
      omega
    refine le_trans (card_le_card (t := ((range y.length).filter (fun i => y[i]? = some false)).image
      (fun i => false :: y.set i true)) ?_) (card_image_le.trans hJ.le)
    intro w hw
    rw [mem_bipartiteBelow] at hw
    obtain ⟨hw0, i, hi, hx, hv⟩ := hw
    rw [mem_filter, mem_fixedComp] at hw0
    obtain ⟨⟨hl', -, -⟩, h1'⟩ := hw0
    obtain ⟨x, rfl⟩ : ∃ x, w = false :: x := by
      cases w with
      | nil => simp at h1'
      | cons a x =>
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h1'
        exact ⟨x, by rw [h1']⟩
    simp only [List.tail_cons] at hx hv
    have hy : y = x.set i false := (List.cons.inj hv).2
    obtain ⟨hix, hxi⟩ := List.getElem?_eq_some_iff.mp hx
    rw [mem_image]
    refine ⟨i, ?_, ?_⟩
    · rw [mem_filter, mem_range, hy, List.length_set]
      exact ⟨hix, List.getElem?_set_self hix⟩
    · rw [hy, List.set_set]
      have : x.set i true = x := by
        conv_lhs => rw [← hxi]
        exact List.set_getElem_self hix
      rw [this]


/-! ### Phase two: a zero right after the forced ones

Cut a completion at its last deficient prefix `d` (`8 * zeros < d`, or `d = 8`). The cut and
the suffix after it depend only on the zero count of the first `d` letters, so every rearrangement
of those letters that stays good stays in the same class. -/

/-- Zeros among the first `i` letters. -/
def zc (i : ℕ) (u : List Bool) : ℕ := (u.take i).count false

/-- The last deficient prefix length, at least `8`. -/
def dcut (n : ℕ) (u : List Bool) : ℕ :=
  max 8 (((Icc 9 n).filter (fun i => 8 * zc i u < i)).sup id)

/-- The class of a completion: its cut and the suffix after it. -/
def cutKey (n : ℕ) (u : List Bool) : ℕ × List Bool := (dcut n u, u.drop (dcut n u))

theorem dcut_ge (n : ℕ) (u : List Bool) : 8 ≤ dcut n u := le_max_left _ _

theorem dcut_le {n : ℕ} (hn : 8 ≤ n) (u : List Bool) : dcut n u ≤ n := by
  apply max_le hn
  apply Finset.sup_le
  intro i hi
  exact (mem_Icc.mp (mem_filter.mp hi).1).2

theorem dcut_def {n : ℕ} {u : List Bool} (h : 9 ≤ dcut n u) :
    8 * zc (dcut n u) u < dcut n u ∧ 9 ≤ dcut n u ∧ dcut n u ≤ n := by
  have hD : dcut n u = max 8 (((Icc 9 n).filter (fun i => 8 * zc i u < i)).sup id) := rfl
  have hs : 9 ≤ ((Icc 9 n).filter (fun i => 8 * zc i u < i)).sup id := by
    rw [hD] at h
    exact (le_max_iff.mp h).resolve_left (by norm_num)
  have hne : ((Icc 9 n).filter (fun i => 8 * zc i u < i)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rw [he, sup_empty] at hs
    simp at hs
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ hne id
  have hi' := mem_filter.mp hi
  have hi9 := (mem_Icc.mp hi'.1).1
  have hdi : dcut n u = i := by
    rw [hD, he]
    exact max_eq_right (by simp only [id]; omega)
  rw [hdi]
  exact ⟨hi'.2, hi9, (mem_Icc.mp hi'.1).2⟩

theorem dcut_max {n : ℕ} {u : List Bool} {i : ℕ} (h1 : dcut n u < i) (h2 : i ≤ n) :
    i ≤ 8 * zc i u := by
  by_contra hc
  push_neg at hc
  have h8 := dcut_ge n u
  have hmem : i ∈ (Icc 9 n).filter (fun i => 8 * zc i u < i) := by
    rw [mem_filter, mem_Icc]
    exact ⟨⟨by omega, h2⟩, hc⟩
  have : i ≤ dcut n u := le_trans (le_sup (f := id) hmem) (le_max_right _ _)
  omega

theorem dcut_transfer {n : ℕ} (hn : 8 ≤ n) {u u' : List Bool}
    (h : ∀ i, dcut n u ≤ i → i ≤ n → zc i u' = zc i u) : dcut n u' = dcut n u := by
  apply le_antisymm
  · apply max_le (dcut_ge n u)
    apply Finset.sup_le
    intro i hi
    show i ≤ dcut n u
    rw [mem_filter, mem_Icc] at hi
    by_contra hc
    push_neg at hc
    have := dcut_max (u := u) hc hi.1.2
    rw [h i hc.le hi.1.2] at hi
    omega
  · by_cases h9 : 9 ≤ dcut n u
    · obtain ⟨hz, h9', hle⟩ := dcut_def h9
      have hmem : dcut n u ∈ (Icc 9 n).filter (fun i => 8 * zc i u' < i) := by
        rw [mem_filter, mem_Icc, h _ le_rfl hle]
        exact ⟨⟨h9', hle⟩, hz⟩
      exact le_trans (le_sup (f := id) hmem) (le_max_right _ _)
    · push_neg at h9
      have h8 := dcut_ge n u
      have e : dcut n u = 8 := by omega
      rw [e]
      exact dcut_ge n u'

theorem zc_append {d i : ℕ} {pre sfx : List Bool} (hl : pre.length = d) (hi : d ≤ i) :
    zc i (pre ++ sfx) = pre.count false + zc (i - d) sfx := by
  unfold zc
  rw [List.take_append, List.take_of_length_le (by omega), List.count_append, hl]

theorem zc_succ (i : ℕ) (u : List Bool) : zc (i + 1) u ≤ zc i u + 1 := by
  unfold zc
  rw [List.take_succ, List.count_append]
  cases u[i]? with
  | none => simp
  | some b => cases b <;> simp

/-- Replacing the part before the cut by any good word with the same zero count keeps the
completion, its cut and its suffix. -/
theorem cut_closure {T C n k : ℕ} (hn : 8 ≤ n) {u pre : List Bool} (hu : u ∈ fixedComp n T C k)
    (hpl : pre.length = dcut n u) (hpc : pre.count false = zc (dcut n u) u)
    (hpg : good T C pre = true) :
    pre ++ u.drop (dcut n u) ∈ fixedComp n T C k ∧ cutKey n (pre ++ u.drop (dcut n u)) = cutKey n u := by
  rw [mem_fixedComp] at hu
  obtain ⟨hl, hg, hc⟩ := hu
  have hdn : dcut n u ≤ n := dcut_le hn u
  have htl : (u.take (dcut n u)).length = dcut n u := by
    rw [List.length_take, hl]
    omega
  have hsplit : u = u.take (dcut n u) ++ u.drop (dcut n u) := (List.take_append_drop _ u).symm
  have hct : pre.count true = (u.take (dcut n u)).count true := by
    have a1 := count_tf pre
    have a2 := count_tf (u.take (dcut n u))
    unfold zc at hpc
    omega
  have hg' := hg
  rw [hsplit, good_append, htl] at hg'
  have hc' := hc
  rw [hsplit, List.count_append] at hc'
  have hzc : ∀ i, dcut n u ≤ i → i ≤ n → zc i (pre ++ u.drop (dcut n u)) = zc i u := by
    intro i hi _
    conv_rhs => rw [hsplit]
    rw [zc_append hpl hi, zc_append htl hi, hpc]
    rfl
  have hkey : dcut n (pre ++ u.drop (dcut n u)) = dcut n u := dcut_transfer hn hzc
  refine ⟨?_, ?_⟩
  · rw [mem_fixedComp]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, List.length_drop, hpl, hl]
      omega
    · rw [good_append, hpl, hct]
      exact ⟨hpg, hg'.2⟩
    · rw [List.count_append, hct]
      omega
  · unfold cutKey
    rw [hkey, List.drop_left' hpl]

/-- Words of length `d` with `z` zeros. -/
theorem card_W : ∀ (d z : ℕ), ((allWords d).filter (fun l => l.count false = z)).card = d.choose z
  | 0, z => by
    cases z <;> simp [allWords] <;> decide
  | d + 1, z => by
    rw [allWords, filter_union,
      card_union_of_disjoint (disjoint_filter_filter (by rw [disjoint_left]; simp)),
      filter_image, filter_image, card_image_of_injective _ List.cons_injective,
      card_image_of_injective _ List.cons_injective]
    cases z with
    | zero =>
      have e1 : (allWords d).filter (fun a => (false :: a).count false = 0) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        rw [mem_filter] at ha
        simp [List.count_cons] at ha
      have e2 : (allWords d).filter (fun a => (true :: a).count false = 0) =
          (allWords d).filter (fun a => a.count false = 0) :=
        filter_congr (fun a _ => by simp [List.count_cons])
      rw [e1, e2, card_W d 0]
      simp
    | succ z =>
      have e1 : (allWords d).filter (fun a => (false :: a).count false = z + 1) =
          (allWords d).filter (fun a => a.count false = z) :=
        filter_congr (fun a _ => by simp [List.count_cons])
      have e2 : (allWords d).filter (fun a => (true :: a).count false = z + 1) =
          (allWords d).filter (fun a => a.count false = z + 1) :=
        filter_congr (fun a _ => by simp [List.count_cons])
      rw [e1, e2, card_W d z, card_W d (z + 1), Nat.choose_succ_succ]

theorem count_ofFn (b : Bool) : ∀ {m : ℕ} (f : Fin m → Bool),
    (List.ofFn f).count b = (univ.filter (fun i => f i = b)).card
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn b (fun i => f i.succ), card_filter,
      card_filter, Fin.sum_univ_succ]
    cases h : f 0 <;> cases b <;> simp [h, add_comm]

open Classical in
theorem card_fun (n' j : ℕ) :
    (univ.filter (fun w : Fin (n' + 1) → Bool => RowZeroCycleRotation.ones w = j)).card =
      (n' + 1).choose j := by
  calc (univ.filter (fun w : Fin (n' + 1) → Bool => RowZeroCycleRotation.ones w = j)).card
      = (powersetCard j (univ : Finset (Fin (n' + 1)))).card := by
        refine card_bij' (fun w _ => univ.filter (fun i => w i = true))
          (fun s _ => fun i => decide (i ∈ s)) ?_ ?_ ?_ ?_
        · intro w hw
          rw [mem_filter] at hw
          rw [mem_powersetCard]
          exact ⟨subset_univ _, hw.2⟩
        · intro s hs
          rw [mem_powersetCard] at hs
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          unfold RowZeroCycleRotation.ones
          rw [← hs.2]
          congr 1
          ext i
          simp
        · intro w _
          funext i
          simp
        · intro s _
          ext i
          simp
    _ = (n' + 1).choose j := by rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- Letter weights for the cycle lemma: `true` marks a zero letter (weight `-2`), `false` a one
letter (weight `+1`). -/
noncomputable def cycWeight (b : Bool) : ℝ := if b then -2 else 1

theorem sum_id (n' : ℕ) (g : Fin (n' + 1) → Bool) : ∀ j, j ≤ n' + 1 →
    ∑ i ∈ range j, cycWeight (g (RowZeroCycleRotation.idx n' i)) =
      (((List.ofFn (fun i => !g i)).take j).count true : ℝ) -
        2 * (((List.ofFn (fun i => !g i)).take j).count false : ℝ)
  | 0, _ => by simp
  | j + 1, hj => by
    rw [sum_range_succ, sum_id n' g j (by omega), List.take_succ]
    have hlt : j < n' + 1 := by omega
    have e1 : RowZeroCycleRotation.idx n' j = ⟨j, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
    have e2 : (List.ofFn (fun i => !g i))[j]? = some (!g ⟨j, hlt⟩) := by
      rw [List.getElem?_ofFn]
      simp [hlt]
    rw [e1, e2]
    cases g ⟨j, hlt⟩ <;> simp [List.count_append, cycWeight] <;> ring

theorem pow23 (a e : ℕ) : 2 ^ (3 * a + e) ≤ 3 ^ (2 * a + e) := by
  rw [pow_add, pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) a) (Nat.pow_le_pow_left (by norm_num) e)

/-- A word whose `(+1,-2)` walk stays positive is good after a leading zero. -/
theorem pos_good {T C n' : ℕ} (hTC : 2 ^ (T + 1) < 3 ^ C) (g : Fin (n' + 1) → Bool)
    (hg : RowZeroCycleRotation.PosWord cycWeight g) :
    good (T + 1) C (List.ofFn (fun i => !g i)) = true := by
  rw [good_iff]
  intro j hj
  rw [List.length_ofFn] at hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using hTC
  · have hp := hg j (mem_Icc.mpr ⟨hj0, hj⟩)
    rw [sum_id n' g j hj] at hp
    have hlen : ((List.ofFn (fun i => !g i)).take j).count true +
        ((List.ofFn (fun i => !g i)).take j).count false = j := by
      rw [count_tf, List.length_take, List.length_ofFn]
      omega
    generalize ((List.ofFn (fun i => !g i)).take j).count true = o at hp hlen ⊢
    generalize ((List.ofFn (fun i => !g i)).take j).count false = zz at hp hlen
    have hlt : 2 * zz < o := by
      have : ((2 * zz : ℕ) : ℝ) < (o : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨e, rfl⟩ : ∃ e, o = 2 * zz + e := ⟨o - 2 * zz, by omega⟩
    have hj' : j = 3 * zz + e := by omega
    have key : 2 ^ j ≤ 3 ^ (2 * zz + e) := by rw [hj']; exact pow23 zz e
    calc 2 ^ (T + 1 + j) = 2 ^ (T + 1) * 2 ^ j := pow_add _ _ _
      _ < 3 ^ C * 3 ^ (2 * zz + e) := Nat.mul_lt_mul_of_lt_of_le hTC key (by positivity)
      _ = 3 ^ (C + (2 * zz + e)) := (pow_add _ _ _).symm

open Classical in
/-- **One class.** Inside a class, completions starting with `0` are at least a `1/70` share. -/
theorem class_bound {T C n k : ℕ} (hTC : 2 ^ (T + 1) < 3 ^ C) (hn : 9 ≤ n)
    (h8 : n ≤ 8 * (n - k)) {u0 : List Bool} (hu0 : u0 ∈ fixedComp n T C k) :
    ((fixedComp n T C k).filter (fun u => cutKey n u = cutKey n u0)).card ≤
      70 * (((fixedComp n T C k).filter (fun w => w.take 1 = [false])).filter
        (fun u => cutKey n u = cutKey n u0)).card := by
  have hn8 : 8 ≤ n := by omega
  have h0 : 2 ^ T < 3 ^ C :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ T)) hTC
  obtain ⟨hl0, hg0, hc0⟩ := mem_fixedComp.mp hu0
  have hdn := dcut_le hn8 u0
  have hd8 := dcut_ge n u0
  -- upper bound by all words with the class zero count
  have hup : ((fixedComp n T C k).filter (fun u => cutKey n u = cutKey n u0)).card ≤
      ((allWords (dcut n u0)).filter (fun l => l.count false = zc (dcut n u0) u0)).card := by
    apply card_le_card_of_injOn (fun u => u.take (dcut n u0))
    · intro u hu
      beta_reduce
      rw [mem_coe, mem_filter, mem_fixedComp] at hu
      obtain ⟨⟨hl, -, hc⟩, hkey⟩ := hu
      simp only [cutKey, Prod.mk.injEq] at hkey
      obtain ⟨hd, hs⟩ := hkey
      rw [hd] at hs
      rw [mem_coe, mem_filter, mem_allWords]
      refine ⟨by rw [List.length_take, hl]; omega, ?_⟩
      unfold zc
      have e1 := count_tf u
      have e0 := count_tf u0
      have s1 : (u.take (dcut n u0)).count false + (u.drop (dcut n u0)).count false =
          u.count false := by rw [← List.count_append, List.take_append_drop]
      have s0 : (u0.take (dcut n u0)).count false + (u0.drop (dcut n u0)).count false =
          u0.count false := by rw [← List.count_append, List.take_append_drop]
      rw [hs] at s1
      omega
    · intro u hu u' hu' he
      rw [mem_coe, mem_filter] at hu hu'
      simp only [cutKey, Prod.mk.injEq] at hu hu'
      obtain ⟨-, hd, hs⟩ := hu
      obtain ⟨-, hd', hs'⟩ := hu'
      rw [hd] at hs
      rw [hd'] at hs'
      calc u = u.take (dcut n u0) ++ u.drop (dcut n u0) := (List.take_append_drop _ _).symm
        _ = u'.take (dcut n u0) ++ u'.drop (dcut n u0) := by
          simp only at he
          rw [he, hs, hs']
        _ = u' := List.take_append_drop _ _
  -- every good rearrangement starting with `0` lands in the class
  have hlow : ∀ pre : List Bool, pre.length = dcut n u0 →
      pre.count false = zc (dcut n u0) u0 → good T C pre = true → pre.take 1 = [false] →
      pre ++ u0.drop (dcut n u0) ∈ ((fixedComp n T C k).filter (fun w => w.take 1 = [false])).filter
        (fun u => cutKey n u = cutKey n u0) := by
    intro pre hpl hpc hpg hp1
    obtain ⟨hm, hkey⟩ := cut_closure hn8 hu0 hpl hpc hpg
    rw [mem_filter, mem_filter]
    refine ⟨⟨hm, ?_⟩, hkey⟩
    rw [List.take_append_of_le_length (by omega), hp1]
  rw [card_W] at hup
  by_cases h9 : 9 ≤ dcut n u0
  · -- deficient cut: the cycle lemma
    obtain ⟨hz, -, -⟩ := dcut_def h9
    have hlt : dcut n u0 < n := by
      by_contra hc
      have e : dcut n u0 = n := by omega
      have : zc n u0 = n - k := by
        unfold zc
        rw [List.take_of_length_le (by omega)]
        have := count_tf u0
        omega
      rw [e, this] at hz
      omega
    have hz2 := dcut_max (n := n) (u := u0) (i := dcut n u0 + 1) (by omega) (by omega)
    have hzs := zc_succ (dcut n u0) u0
    generalize hd : dcut n u0 = d at hz hz2 hzs hup hlow h9 hlt
    generalize hzz : zc d u0 = z at hz hz2 hzs hup hlow
    obtain ⟨n', rfl⟩ : ∃ n', d = n' + 2 := ⟨d - 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, z = j + 1 := ⟨z - 1, by omega⟩
    have hrot := RowZeroCycleRotation.rotation_count n' j cycWeight (by norm_num [cycWeight])
      (by norm_num [cycWeight])
    rw [card_fun] at hrot
    have hPos : (univ.filter (fun w : Fin (n' + 1) → Bool =>
        RowZeroCycleRotation.ones w = j ∧ RowZeroCycleRotation.PosWord cycWeight w)).card ≤
        (((fixedComp n T C k).filter (fun w => w.take 1 = [false])).filter
          (fun u => cutKey n u = cutKey n u0)).card := by
      apply card_le_card_of_injOn
        (fun g => (false :: List.ofFn (fun i => !g i)) ++ u0.drop (n' + 2))
      · intro g hg
        rw [mem_coe, mem_filter] at hg
        obtain ⟨-, hones, hpos⟩ := hg
        apply hlow
        · simp
        · rw [List.count_cons, count_ofFn]
          unfold RowZeroCycleRotation.ones at hones
          rw [← hones]
          simp only [beq_self_eq_true, if_true]
          congr 2
          ext i
          simp
        · simp only [good, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h0, pos_good hTC g hpos⟩
        · simp
      · intro g _ g' _ he
        have h1 : List.ofFn (fun i => !g i) = List.ofFn (fun i => !g' i) :=
          (List.cons.inj (List.append_cancel_right he)).2
        have h2 := List.ofFn_injective h1
        funext i
        have := congrFun h2 i
        simpa using this
    have hD : (((n' + 1 - 3 * j : ℕ) : ℝ)) =
        (j : ℝ) * cycWeight true + ((n' + 1 - j : ℕ) : ℝ) * cycWeight false := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp only [cycWeight, if_true, Bool.false_eq_true, if_false]
      push_cast
      ring
    have hN : (n' + 1 - 3 * j) * (n' + 1).choose j ≤ (n' + 1) *
        (univ.filter (fun w : Fin (n' + 1) → Bool =>
          RowZeroCycleRotation.ones w = j ∧ RowZeroCycleRotation.PosWord cycWeight w)).card := by
      rw [← hD] at hrot
      exact_mod_cast hrot
    have hbin : (n' + 2).choose (j + 1) * (j + 1) = (n' + 2) * (n' + 1).choose j :=
      (Nat.add_one_mul_choose_eq (n' + 1) j).symm
    have hpoly : (n' + 2) * (n' + 1) ≤ 70 * (j + 1) * (n' + 1 - 3 * j) := by
      have a1 : n' + 2 ≤ 8 * j + 15 := by omega
      have a2 : n' + 1 ≤ 8 * j + 14 := by omega
      have a3 : 5 * j + 8 ≤ n' + 1 - 3 * j := by omega
      calc (n' + 2) * (n' + 1) ≤ (8 * j + 15) * (8 * j + 14) := Nat.mul_le_mul a1 a2
        _ ≤ 70 * (j + 1) * (5 * j + 8) := by nlinarith
        _ ≤ 70 * (j + 1) * (n' + 1 - 3 * j) := Nat.mul_le_mul_left _ a3
    have hDpos : 0 < (j + 1) * (n' + 1 - 3 * j) := by
      apply Nat.mul_pos (by omega)
      omega
    generalize (univ.filter (fun w : Fin (n' + 1) → Bool =>
        RowZeroCycleRotation.ones w = j ∧ RowZeroCycleRotation.PosWord cycWeight w)).card = P
      at hPos hN
    generalize (n' + 1 - 3 * j) = D at hN hpoly hDpos
    have hmain : (n' + 2).choose (j + 1) * ((j + 1) * D) ≤ (70 * P) * ((j + 1) * D) := by
      calc (n' + 2).choose (j + 1) * ((j + 1) * D)
          = ((n' + 2).choose (j + 1) * (j + 1)) * D := by ring
        _ = (n' + 2) * (D * (n' + 1).choose j) := by rw [hbin]; ring
        _ ≤ (n' + 2) * ((n' + 1) * P) := Nat.mul_le_mul_left _ hN
        _ = ((n' + 2) * (n' + 1)) * P := by ring
        _ ≤ (70 * (j + 1) * D) * P := Nat.mul_le_mul_right _ hpoly
        _ = (70 * P) * ((j + 1) * D) := by ring
    have := Nat.le_of_mul_le_mul_right hmain hDpos
    omega
  · -- cut at `8`: one witness and `C(8,z) ≤ 70`
    push_neg at h9
    have hd8' : dcut n u0 = 8 := by omega
    have hz9 := dcut_max (n := n) (u := u0) (i := 9) (by omega) (by omega)
    have hzs : zc 9 u0 ≤ zc 8 u0 + 1 := zc_succ 8 u0
    rw [hd8'] at hup hlow
    have hz1 : 1 ≤ zc 8 u0 := by omega
    have hch : (8).choose (zc 8 u0) ≤ 70 :=
      (Nat.choose_le_middle _ 8).trans (by decide)
    -- the witness: move the first zero of the first eight letters to the front
    have hpre_len : (u0.take 8).length = 8 := by rw [List.length_take, hl0]; omega
    have hpre_good : good T C (u0.take 8) = true := by
      have := hg0
      rw [← List.take_append_drop 8 u0, good_append] at this
      exact this.1
    have hmem : false ∈ u0.take 8 := List.count_pos_iff.mp (by unfold zc at hz1; omega)
    obtain ⟨l1, l2, hn1, hsplit, -⟩ := List.exists_erase_eq hmem
    have hl1 : l1 = List.replicate l1.length true := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun b hb => ?_⟩
      cases b
      · exact absurd hb hn1
      · rfl
    have hw := hlow (false :: (l1 ++ l2)) ?_ ?_ ?_ (by simp)
    · have hpos : 0 < (((fixedComp n T C k).filter (fun w => w.take 1 = [false])).filter
          (fun u => cutKey n u = cutKey n u0)).card := card_pos.mpr ⟨_, hw⟩
      omega
    · have := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
    · unfold zc
      rw [hsplit]
      simp [List.count_append, List.count_cons]
      omega
    · show good T C ((false :: l1) ++ l2) = true
      rw [good_append]
      constructor
      · rw [hl1]
        simp only [good, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h0, good_ones _ _ _ hTC⟩
      · have hg2 := hpre_good
        rw [hsplit, show l1 ++ false :: l2 = (l1 ++ [false]) ++ l2 by simp, good_append] at hg2
        have e1 : (l1 ++ [false]).length = (false :: l1).length := by simp
        have e2 : (l1 ++ [false]).count true = (false :: l1).count true := by
          simp [List.count_append, List.count_cons]
        rw [← e1, ← e2]
        exact hg2.2

open Classical in
theorem phase2 {T C n k : ℕ} (hTC : 2 ^ (T + 1) < 3 ^ C) (hn : 9 ≤ n) (hk : k ≤ n)
    (h8 : n ≤ 8 * (n - k)) :
    (fixedComp n T C k).card ≤ 70 * ((fixedComp n T C k).filter (fun w => w.take 1 = [false])).card := by
  have H : ∀ x ∈ (fixedComp n T C k).filter (fun w => w.take 1 = [false]),
      cutKey n x ∈ (fixedComp n T C k).image (cutKey n) := by
    intro x hx
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  calc (fixedComp n T C k).card
      = ∑ b ∈ (fixedComp n T C k).image (cutKey n), ((fixedComp n T C k).filter (fun u => cutKey n u = b)).card :=
        card_eq_sum_card_image _ _
    _ ≤ ∑ b ∈ (fixedComp n T C k).image (cutKey n), 70 *
          (((fixedComp n T C k).filter (fun w => w.take 1 = [false])).filter
            (fun u => cutKey n u = b)).card := by
        apply sum_le_sum
        intro b hb
        obtain ⟨u0, hu0, rfl⟩ := mem_image.mp hb
        exact class_bound hTC hn h8 hu0
    _ = 70 * ((fixedComp n T C k).filter (fun w => w.take 1 = [false])).card := by
        rw [← mul_sum, ← card_eq_sum_card_fiberwise H]

/-- A share `(k+1)/(r+1)` of the completions with `k+1` ones starts with a one. -/
theorem head_true (r t c k : ℕ) :
    (fixedComp (r + 1) t c (k + 1)).card * (k + 1) ≤
      ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true])).card * (r + 1) := by
  by_cases hk : k ≤ r
  · have hsub : fixedComp (r + 1) t c (k + 1) ⊆
        (fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [false]) ∪
          (fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true]) := by
      intro w hw
      have hw' := hw
      rw [mem_fixedComp] at hw'
      rw [mem_union, mem_filter, mem_filter]
      cases w with
      | nil => simp at hw'
      | cons a x => cases a <;> simp [hw]
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h3 := swap_count r t c k
    have e : r - k + (k + 1) = r + 1 := by omega
    calc (fixedComp (r + 1) t c (k + 1)).card * (k + 1)
        ≤ (((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [false])).card +
            ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true])).card) * (k + 1) :=
          Nat.mul_le_mul_right _ h1
      _ = ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [false])).card * (k + 1) +
            ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true])).card * (k + 1) := by
          ring
      _ ≤ ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true])).card * (r - k) +
            ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true])).card * (k + 1) :=
          Nat.add_le_add_right h3 _
      _ = ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true])).card * (r + 1) := by
          rw [← Nat.mul_add, e]
  · have : fixedComp (r + 1) t c (k + 1) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      rw [mem_fixedComp] at hw
      have := List.count_le_length (a := true) (l := w)
      omega
    rw [this]
    simp

theorem head_true' {r t c k : ℕ} (h : 2 ^ t < 3 ^ c) :
    (fixedComp (r + 1) t c (k + 1)).card * (k + 1) ≤ (fixedComp r (t + 1) (c + 1) k).card * (r + 1) := by
  have hg : good t c [true] = true := by
    simp [good, h, lt_step h 1]
  have e : ((fixedComp (r + 1) t c (k + 1)).filter (fun w => w.take 1 = [true])).card =
      (fixedComp r (t + 1) (c + 1) k).card := card_prefix [true] hg (by simp)
  rw [← e]
  exact head_true r t c k

theorem head_false' {r T C k : ℕ} (hTC : 2 ^ (T + 1) < 3 ^ C) (hn : 8 ≤ r) (hk : k ≤ r + 1)
    (h8 : r + 1 ≤ 8 * (r + 1 - k)) :
    (fixedComp (r + 1) T C k).card ≤ 70 * (fixedComp r (T + 1) C k).card := by
  have h0 : 2 ^ T < 3 ^ C :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ T)) hTC
  have hg : good T C [false] = true := by
    simp [good, h0, hTC]
  have e : ((fixedComp (r + 1) T C k).filter (fun w => w.take 1 = [false])).card =
      (fixedComp r (T + 1) C k).card := card_prefix [false] hg (by simp)
  rw [← e]
  exact phase2 hTC (by omega) hk h8

/-- **Fixed-count free block.** Among the completions of length `R` with exactly `K` ones from a
ballot state, at least a `1/1024` share begins with `1110`. -/
theorem card_le_1024_1110 {t c R K : ℕ} (h : 2 ^ t < 3 ^ c) (hR : 12 ≤ R) (hKR : K ≤ R)
    (h2K : R ≤ 2 * K) (h8 : R ≤ 8 * (R - K)) :
    ((comp R t c).filter (fun w => w.count true = K)).card ≤
      1024 * (((comp R t c).filter (fun w => w.count true = K)).filter
        (fun w => w.take 4 = [true, true, true, false])).card := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 4 := ⟨R - 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 3 := ⟨K - 3, by omega⟩
  change (fixedComp (m + 4) t c (j + 3)).card ≤
    1024 * ((fixedComp (m + 4) t c (j + 3)).filter (fun w => w.take 4 = [true, true, true, false])).card
  have s1 : (fixedComp (m + 4) t c (j + 3)).card * (j + 3) ≤
      (fixedComp (m + 3) (t + 1) (c + 1) (j + 2)).card * (m + 4) := head_true' h
  have s2 : (fixedComp (m + 3) (t + 1) (c + 1) (j + 2)).card * (j + 2) ≤
      (fixedComp (m + 2) (t + 2) (c + 2) (j + 1)).card * (m + 3) := head_true' (lt_step h 1)
  have s3 : (fixedComp (m + 2) (t + 2) (c + 2) (j + 1)).card * (j + 1) ≤
      (fixedComp (m + 1) (t + 3) (c + 3) j).card * (m + 2) := head_true' (lt_step h 2)
  have s4 : (fixedComp (m + 1) (t + 3) (c + 3) j).card ≤ 70 * (fixedComp m (t + 4) (c + 3) j).card :=
    head_false' (lt_shift4 h) (by omega) (by omega) (by omega)
  have e : ((fixedComp (m + 4) t c (j + 3)).filter (fun w => w.take 4 = [true, true, true, false])).card =
      (fixedComp m (t + 4) (c + 3) j).card := card_prefix [true, true, true, false] (good_1110 h) (by simp)
  rw [e]
  have P : 70 * ((m + 4) * (m + 3) * (m + 2)) ≤ 1024 * ((j + 3) * (j + 2) * (j + 1)) := by
    have h1 : m + 4 ≤ 2 * (j + 3) := by omega
    have h2 : 5 * (m + 3) ≤ 11 * (j + 2) := by omega
    have h3 : 2 * (m + 2) ≤ 5 * (j + 1) := by omega
    have q := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have q2 : 10 * ((m + 4) * (m + 3) * (m + 2)) ≤ 110 * ((j + 3) * (j + 2) * (j + 1)) := by
      calc 10 * ((m + 4) * (m + 3) * (m + 2)) = (m + 4) * (5 * (m + 3)) * (2 * (m + 2)) := by ring
        _ ≤ 2 * (j + 3) * (11 * (j + 2)) * (5 * (j + 1)) := q
        _ = 110 * ((j + 3) * (j + 2) * (j + 1)) := by ring
    generalize (m + 4) * (m + 3) * (m + 2) = X at q2 ⊢
    generalize (j + 3) * (j + 2) * (j + 1) = Y at q2 ⊢
    omega
  generalize (fixedComp (m + 4) t c (j + 3)).card = a0 at s1 ⊢
  generalize (fixedComp (m + 3) (t + 1) (c + 1) (j + 2)).card = a1 at s1 s2
  generalize (fixedComp (m + 2) (t + 2) (c + 2) (j + 1)).card = a2 at s2 s3
  generalize (fixedComp (m + 1) (t + 3) (c + 3) j).card = a3 at s3 s4
  generalize (fixedComp m (t + 4) (c + 3) j).card = b at s4 ⊢
  have c1 : a0 * ((j + 3) * (j + 2) * (j + 1)) ≤ 1024 * b * ((j + 3) * (j + 2) * (j + 1)) := by
    calc a0 * ((j + 3) * (j + 2) * (j + 1)) = a0 * (j + 3) * ((j + 2) * (j + 1)) := by ring
      _ ≤ a1 * (m + 4) * ((j + 2) * (j + 1)) := Nat.mul_le_mul_right _ s1
      _ = a1 * (j + 2) * ((m + 4) * (j + 1)) := by ring
      _ ≤ a2 * (m + 3) * ((m + 4) * (j + 1)) := Nat.mul_le_mul_right _ s2
      _ = a2 * (j + 1) * ((m + 4) * (m + 3)) := by ring
      _ ≤ a3 * (m + 2) * ((m + 4) * (m + 3)) := Nat.mul_le_mul_right _ s3
      _ = a3 * ((m + 4) * (m + 3) * (m + 2)) := by ring
      _ ≤ (70 * b) * ((m + 4) * (m + 3) * (m + 2)) := Nat.mul_le_mul_right _ s4
      _ = b * (70 * ((m + 4) * (m + 3) * (m + 2))) := by ring
      _ ≤ b * (1024 * ((j + 3) * (j + 2) * (j + 1))) := Nat.mul_le_mul_left _ P
      _ = 1024 * b * ((j + 3) * (j + 2) * (j + 1)) := by ring
  exact Nat.le_of_mul_le_mul_right c1 (by positivity)


/-- The same bound with the free-block event `isFree (w.take 4)` (`1110` or `1101`). -/
theorem card_le_1024_free {t c R K : ℕ} (h : 2 ^ t < 3 ^ c) (hR : 12 ≤ R) (hKR : K ≤ R)
    (h2K : R ≤ 2 * K) (h8 : R ≤ 8 * (R - K)) :
    ((comp R t c).filter (fun w => w.count true = K)).card ≤
      1024 * (((comp R t c).filter (fun w => w.count true = K)).filter
        (fun w => isFree (w.take 4))).card := by
  refine (card_le_1024_1110 h hR hKR h2K h8).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro w hw
  rw [mem_filter] at hw ⊢
  exact ⟨hw.1, Or.inl hw.2⟩

end CollatzConjecture.BallotFreeBlockCount
