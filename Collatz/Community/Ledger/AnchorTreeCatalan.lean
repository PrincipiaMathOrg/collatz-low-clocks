/-
Anchor trees and the Catalan-type moment recursion (struct-reset bullet 4, critic-253 item 4).

Part 1 (counting).  Expanding `(κ_i + 1)^β` gives a sum over labelled binary trees: each run node
carries a weight `≤ a`, each slot not holding a child run holds a leaf of weight `≤ c`, and the
labels form a binary search tree on a subset of the earlier runs.  Splitting at the root gives the
recursion (`CatRec a c M`)
    M 0 ≤ c,   M (n+1) ≤ c + a · Σ_{(r, t) ∈ antidiagonal n} M r · M t,
whose extremal solution is `c · Σ_k C(n,k) Cat_k (ac)^k`.
* `conv_le` : truncated Cauchy product `Σ_{n<N} z^n Σ_{r+t=n} f r f t ≤ (Σ_{i<N} f i z^i)^2`;
* `partial_le`, `le_div_pow` : if `c/(1-z) + a z y^2 ≤ y` (0 ≤ z < 1, y ≥ 0) then
  `Σ_{n<N} M n z^n ≤ y` and `M n ≤ y / z^n` (generating-function bound);
* `catalan_growth` : `0 < a, 0 < c` ⇒ `M n ≤ (1 + 4ac)^(n+1) / (2a)` (take z = 1/(1+4ac),
  y = (1+4ac)/(2a), the double root);
* `catalan_growth_range` : the same for `M n ≤ c + a Σ_{j<n} M j M (n-1-j)`, in the form
  `M n ≤ C · R^n` with `R = 1 + 4ac`, `C = (1 + 4ac)/(2a)`.

Part 2 (deterministic anchors / nesting).  Runs are indexed by ℕ; `s l` is the start of run `l`
(strictly increasing), `w m` the left end of the clean window of run `m`.
* `InWin s w m j` : `j < m ∧ w m < s j` (run `j` in the window `W_m`);
* `IsAnchor s w l b` : `b` is the first run `> l` whose window reaches back past `s l`;
  `anchor_unique`, `exists_anchor`;
* `anchor_le_of_inWin` : `l ∈ W_v ⇒ anchor l ≤ v`;
* `window_after`, `anchor_mono` : every run `m ∈ (l, β l)` has `s l ≤ w m` and `β m ≤ β l`;
* `inWin_future` : the window of such an `m` consists of runs in `(l, m)`;
* `RTree`, `Valid` : labelled trees whose node `l` has a past child in `W_l` and a future child in
  `(l, β l)`; `labels_past`, `labels_future`, `bst_node` (past labels `< l`, future labels in
  `(l, β l)`), `labels_sorted` (in-order labels strictly increasing: a BST), `labels_nodup`,
  `labels_lt_top` (tree rooted in `W_i`: a BST on distinct runs `< i`).

Not formalised: disjointness of leaf (white-stretch) regions, the probabilistic peeling of the
`Z`'s (tower property), and the identification of the expanded moment with the tree sum.
-/
import Mathlib

open Finset

namespace CollatzConjecture.AnchorTreeCatalan

/-- the truncated Cauchy-product inequality. -/
theorem conv_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (z : ℝ) (hz : 0 ≤ z) (N : ℕ) :
    ∑ n ∈ range N, z ^ n * ∑ p ∈ antidiagonal n, f p.1 * f p.2 ≤
      (∑ i ∈ range N, f i * z ^ i) ^ 2 := by
  have lhs : ∑ n ∈ range N, z ^ n * ∑ p ∈ antidiagonal n, f p.1 * f p.2 =
      ∑ q ∈ (range N).sigma (fun n => antidiagonal n),
        (f q.2.1 * z ^ q.2.1) * (f q.2.2 * z ^ q.2.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]; ring
  rw [lhs, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_image (s := (range N).sigma (fun n => antidiagonal n))
      (g := fun q => q.2) (f := fun p : ℕ × ℕ => (f p.1 * z ^ p.1) * (f p.2 * z ^ p.2))]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hp
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · intro p _ _
      have := hf p.1; have := hf p.2
      positivity
  · intro q hq q' hq' h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hq hq'
    have h1 : q.1 = q'.1 := by rw [← hq.2, ← hq'.2]; simp only at h; rw [h]
    exact Sigma.ext h1 (heq_of_eq h)


/-- Catalan-type recursion: the tree sum `M` (leaf weight `≤ c`, node weight `a`). -/
def CatRec (a c : ℝ) (M : ℕ → ℝ) : Prop :=
  M 0 ≤ c ∧ ∀ n, M (n + 1) ≤ c + a * ∑ p ∈ antidiagonal n, M p.1 * M p.2

theorem partial_le {a c z y : ℝ} {M : ℕ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hM : ∀ n, 0 ≤ M n) (hz0 : 0 ≤ z) (hz1 : z < 1) (hy0 : 0 ≤ y)
    (hy : c / (1 - z) + a * z * y ^ 2 ≤ y) (hrec : CatRec a c M) :
    ∀ N, ∑ n ∈ range N, M n * z ^ n ≤ y := by
  intro N
  induction N with
  | zero => simpa using hy0
  | succ N ih =>
    have hS0 : 0 ≤ ∑ n ∈ range N, M n * z ^ n :=
      Finset.sum_nonneg (fun n _ => mul_nonneg (hM n) (pow_nonneg hz0 n))
    have hstep : ∀ n ∈ range N, M (n + 1) * z ^ (n + 1) ≤
        c * z ^ (n + 1) + a * z * (z ^ n * ∑ p ∈ antidiagonal n, M p.1 * M p.2) := by
      intro n _
      have h := mul_le_mul_of_nonneg_right (hrec.2 n) (pow_nonneg hz0 (n + 1))
      calc M (n + 1) * z ^ (n + 1)
          ≤ (c + a * ∑ p ∈ antidiagonal n, M p.1 * M p.2) * z ^ (n + 1) := h
        _ = _ := by ring
    have hgeom : ∑ n ∈ range (N + 1), z ^ n ≤ 1 / (1 - z) := by
      rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
      have : 0 ≤ z ^ (N + 1) := pow_nonneg hz0 _
      linarith
    have hconv := conv_le M hM z hz0 N
    calc ∑ n ∈ range (N + 1), M n * z ^ n
        = M 0 + ∑ n ∈ range N, M (n + 1) * z ^ (n + 1) := by
          rw [Finset.sum_range_succ']; simp; ring
      _ ≤ c + ∑ n ∈ range N, (c * z ^ (n + 1) +
            a * z * (z ^ n * ∑ p ∈ antidiagonal n, M p.1 * M p.2)) :=
          add_le_add hrec.1 (Finset.sum_le_sum hstep)
      _ = c * ∑ n ∈ range (N + 1), z ^ n +
            a * z * ∑ n ∈ range N, z ^ n * ∑ p ∈ antidiagonal n, M p.1 * M p.2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_range_succ' (fun n => z ^ n)]
          simp; ring
      _ ≤ c * (1 / (1 - z)) + a * z * y ^ 2 := by
          apply add_le_add (mul_le_mul_of_nonneg_left hgeom hc)
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hz0)
          exact hconv.trans (pow_le_pow_left₀ hS0 ih 2)
      _ ≤ y := by rw [mul_one_div]; exact hy

/-- Generating-function bound: `M n ≤ y / z ^ n`. -/
theorem le_div_pow {a c z y : ℝ} {M : ℕ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hM : ∀ n, 0 ≤ M n) (hz0 : 0 < z) (hz1 : z < 1) (hy0 : 0 ≤ y)
    (hy : c / (1 - z) + a * z * y ^ 2 ≤ y) (hrec : CatRec a c M) (n : ℕ) :
    M n ≤ y / z ^ n := by
  have h := partial_le ha hc hM hz0.le hz1 hy0 hy hrec (n + 1)
  have hle : M n * z ^ n ≤ ∑ k ∈ range (n + 1), M k * z ^ k :=
    Finset.single_le_sum (f := fun k => M k * z ^ k)
      (fun k _ => mul_nonneg (hM k) (pow_nonneg hz0.le k)) (Finset.self_mem_range_succ n)
  rw [le_div_iff₀ (pow_pos hz0 n)]
  linarith

/-- Explicit growth `1 + 4ac`: `M n ≤ (1 + 4ac)^(n+1) / (2a)`. -/
theorem catalan_growth {a c : ℝ} {M : ℕ → ℝ} (ha : 0 < a) (hc : 0 < c)
    (hM : ∀ n, 0 ≤ M n) (hrec : CatRec a c M) (n : ℕ) :
    M n ≤ (1 + 4 * a * c) ^ (n + 1) / (2 * a) := by
  set q := 1 + 4 * a * c with hq
  have hq1 : 1 < q := by rw [hq]; have := mul_pos ha hc; linarith
  have hq0 : 0 < q := by linarith
  have hz0 : 0 < 1 / q := by positivity
  have hz1 : 1 / q < 1 := by rw [div_lt_one hq0]; exact hq1
  have hy : c / (1 - 1 / q) + a * (1 / q) * (q / (2 * a)) ^ 2 ≤ q / (2 * a) := by
    have h1 : 1 - 1 / q = 4 * a * c / q := by field_simp; rw [hq]; ring
    rw [h1]
    apply le_of_eq
    field_simp
    ring
  have := le_div_pow ha.le hc.le hM hz0 hz1 (by positivity) hy hrec n
  calc M n ≤ q / (2 * a) / (1 / q) ^ n := this
    _ = q ^ (n + 1) / (2 * a) := by
      rw [one_div_pow, div_div_eq_mul_div, div_one, pow_succ]; ring


/-- Range form of the recursion: `M n ≤ c + a Σ_{j<n} M j · M (n-1-j)` gives growth `1 + 4ac`. -/
theorem catalan_growth_range {a c : ℝ} {M : ℕ → ℝ} (ha : 0 < a) (hc : 0 < c)
    (hM : ∀ n, 0 ≤ M n)
    (hrec : ∀ n, M n ≤ c + a * ∑ j ∈ range n, M j * M (n - 1 - j)) (n : ℕ) :
    M n ≤ (1 + 4 * a * c) / (2 * a) * (1 + 4 * a * c) ^ n := by
  have hcr : CatRec a c M := by
    refine ⟨by simpa using hrec 0, fun n => ?_⟩
    have h := hrec (n + 1)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => M i * M j) n]
    simpa using h
  have := catalan_growth ha hc hM hcr n
  rw [pow_succ] at this
  calc M n ≤ (1 + 4 * a * c) ^ n * (1 + 4 * a * c) / (2 * a) := this
    _ = _ := by ring


section Anchors

variable (s w : ℕ → ℝ)

/-- run `j` lies in the window of run `m`: an earlier run starting after the window start. -/
def InWin (m j : ℕ) : Prop := j < m ∧ w m < s j

/-- `b` is the anchor of run `l`: the first later run whose window reaches back past `s l`. -/
def IsAnchor (l b : ℕ) : Prop :=
  l < b ∧ w b < s l ∧ ∀ i, l < i → i < b → s l ≤ w i

variable {s w}

theorem anchor_unique {l b b' : ℕ} (h : IsAnchor s w l b) (h' : IsAnchor s w l b') : b = b' := by
  rcases lt_trichotomy b b' with hb | hb | hb
  · exact absurd (h'.2.2 b h.1 hb) (not_le.mpr h.2.1)
  · exact hb
  · exact absurd (h.2.2 b' h'.1 hb) (not_le.mpr h'.2.1)

theorem exists_anchor (l v : ℕ) (hv : l < v ∧ w v < s l) : ∃ b, IsAnchor s w l b ∧ b ≤ v := by
  classical
  have hex : ∃ i, l < i ∧ w i < s l := ⟨v, hv⟩
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩,
    Nat.find_min' hex hv⟩
  intro i hli hib
  have := Nat.find_min hex hib
  push Not at this
  exact this hli

/-- A run whose window contains `l` is a candidate: the anchor of `l` is `≤ v` for `l ∈ W_v`. -/
theorem anchor_le_of_inWin {l v b : ℕ} (hb : IsAnchor s w l b) (hv : InWin s w v l) : b ≤ v := by
  by_contra h
  push Not at h
  exact absurd (hb.2.2 v hv.1 h) (not_le.mpr hv.2)

/-- Nesting (i): a run strictly between `l` and its anchor has its window after `s l`. -/
theorem window_after {l b m : ℕ} (hb : IsAnchor s w l b) (h1 : l < m) (h2 : m < b) :
    s l ≤ w m := hb.2.2 m h1 h2

/-- Nesting (ii): ... and its own anchor is `≤` the anchor of `l`. -/
theorem anchor_mono (hs : StrictMono s) {l b m b' : ℕ} (hb : IsAnchor s w l b)
    (hb' : IsAnchor s w m b') (h1 : l < m) (h2 : m < b) : b' ≤ b := by
  by_contra h
  push Not at h
  have := hb'.2.2 b h2 h
  have := hs h1
  linarith [hb.2.1]

/-- The window of a run in the future of `l` consists of runs in `(l, m)`. -/
theorem inWin_future (hs : StrictMono s) {l b m j : ℕ} (hb : IsAnchor s w l b)
    (h1 : l < m) (h2 : m < b) (hj : InWin s w m j) : l < j ∧ j < m := by
  refine ⟨?_, hj.1⟩
  have := window_after hb h1 h2
  exact hs.lt_iff_lt.mp (lt_of_le_of_lt this hj.2)


/-- Labelled binary trees: each run node has a past slot and a future slot; `leaf` is a
white-stretch leaf. -/
inductive RTree
  | leaf : RTree
  | node (l : ℕ) (past fut : RTree) : RTree

namespace RTree

/-- the root label, if any. -/
def root : RTree → Option ℕ
  | leaf => none
  | node l _ _ => some l

/-- in-order list of labels (past subtree, node, future subtree). -/
def labels : RTree → List ℕ
  | leaf => []
  | node l p f => labels p ++ l :: labels f

/-- number of run nodes. -/
def size : RTree → ℕ
  | leaf => 0
  | node _ p f => size p + 1 + size f

end RTree

open RTree

variable (s w) in
/-- Validity: every node `l` has an anchor `b`; its past child is a run in the window `W_l`,
its future child a run in `(l, b)`. -/
def Valid : RTree → Prop
  | .leaf => True
  | .node l p f => (∃ b, IsAnchor s w l b ∧ (∀ j ∈ p.root, InWin s w l j) ∧
      (∀ m ∈ f.root, l < m ∧ m < b)) ∧ Valid p ∧ Valid f

/-- Future slot: every label of a valid tree whose root is in `(l, b)` lies in `(l, b)`. -/
theorem labels_future (hs : StrictMono s) {l b : ℕ} (hb : IsAnchor s w l b) :
    ∀ t : RTree, Valid s w t → (∀ r ∈ t.root, l < r ∧ r < b) →
      ∀ j ∈ t.labels, l < j ∧ j < b := by
  intro t
  induction t with
  | leaf => intro _ _ j hj; simp [labels] at hj
  | node m p f ihp ihf =>
    intro hv hr j hj
    obtain ⟨⟨bm, hbm, hp, hf⟩, hvp, hvf⟩ := hv
    have hm := hr m rfl
    have hbmb : bm ≤ b := anchor_mono hs hb hbm hm.1 hm.2
    simp only [labels, List.mem_append, List.mem_cons] at hj
    rcases hj with hj | hj | hj
    · refine ihp hvp (fun r hr' => ?_) j hj
      have := inWin_future hs hb hm.1 hm.2 (hp r hr')
      exact ⟨this.1, this.2.trans hm.2⟩
    · exact hj ▸ hm
    · refine ihf hvf (fun r hr' => ?_) j hj
      have := hf r hr'
      exact ⟨hm.1.trans this.1, lt_of_lt_of_le this.2 hbmb⟩

/-- Past slot: every label of a valid tree whose root is `< v` with anchor `≤ v` is `< v`. -/
theorem labels_past (hs : StrictMono s) (v : ℕ) :
    ∀ t : RTree, Valid s w t → (∀ r ∈ t.root, r < v ∧ ∀ b, IsAnchor s w r b → b ≤ v) →
      ∀ j ∈ t.labels, j < v := by
  intro t
  induction t with
  | leaf => intro _ _ j hj; simp [labels] at hj
  | node m p f ihp ihf =>
    intro hv hr j hj
    obtain ⟨⟨bm, hbm, hp, hf⟩, hvp, hvf⟩ := hv
    have hm := hr m rfl
    have hbmv : bm ≤ v := hm.2 bm hbm
    simp only [labels, List.mem_append, List.mem_cons] at hj
    rcases hj with hj | hj | hj
    · refine ihp hvp (fun r hr' => ?_) j hj
      have hw := hp r hr'
      exact ⟨hw.1.trans hm.1, fun b hb => (anchor_le_of_inWin hb hw).trans hm.1.le⟩
    · exact hj ▸ hm.1
    · refine ihf hvf (fun r hr' => ?_) j hj
      have := hf r hr'
      exact ⟨lt_of_lt_of_le this.2 hbmv,
        fun b hb => (anchor_mono hs hbm hb this.1 this.2).trans hbmv⟩

/-- BST property at a node: past labels `< l`, future labels in `(l, b)`. -/
theorem bst_node (hs : StrictMono s) {l b : ℕ} {p f : RTree} (hv : Valid s w (.node l p f))
    (hb : IsAnchor s w l b) :
    (∀ j ∈ p.labels, j < l) ∧ (∀ j ∈ f.labels, l < j ∧ j < b) := by
  obtain ⟨⟨b', hb', hp, hf⟩, hvp, hvf⟩ := hv
  obtain rfl := anchor_unique hb hb'
  refine ⟨labels_past hs l p hvp (fun r hr => ⟨(hp r hr).1,
      fun b'' hb'' => anchor_le_of_inWin hb'' (hp r hr)⟩),
    labels_future hs hb f hvf hf⟩

/-- The in-order labels of a valid tree are strictly increasing (a binary search tree). -/
theorem labels_sorted (hs : StrictMono s) :
    ∀ t : RTree, Valid s w t → t.labels.Pairwise (· < ·) := by
  intro t
  induction t with
  | leaf => intro _; simp [labels]
  | node l p f ihp ihf =>
    intro hv
    obtain ⟨_, hb, _, _⟩ := hv.1
    have hbst := bst_node hs hv hb
    simp only [labels, List.pairwise_append, List.pairwise_cons, List.mem_cons]
    refine ⟨ihp hv.2.1, ⟨fun j hj => (hbst.2 j hj).1, ihf hv.2.2⟩, ?_⟩
    rintro a ha c (rfl | hc)
    · exact hbst.1 a ha
    · exact (hbst.1 a ha).trans (hbst.2 c hc).1

/-- Distinct labels. -/
theorem labels_nodup (hs : StrictMono s) (t : RTree) (hv : Valid s w t) : t.labels.Nodup :=
  (labels_sorted hs t hv).imp (fun h => ne_of_lt h)

/-- Top level: a valid tree rooted at a run of the window `W_i` is a BST on distinct runs `< i`. -/
theorem labels_lt_top (hs : StrictMono s) {i : ℕ} (t : RTree) (hv : Valid s w t)
    (hr : ∀ r ∈ t.root, InWin s w i r) :
    (∀ j ∈ t.labels, j < i) ∧ t.labels.Nodup ∧ t.labels.Pairwise (· < ·) :=
  ⟨labels_past hs i t hv (fun r hr' => ⟨(hr r hr').1,
      fun _ hb => anchor_le_of_inWin hb (hr r hr')⟩),
    labels_nodup hs t hv, labels_sorted hs t hv⟩

end Anchors

end CollatzConjecture.AnchorTreeCatalan
