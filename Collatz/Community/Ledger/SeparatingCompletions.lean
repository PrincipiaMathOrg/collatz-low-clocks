import Mathlib

set_option maxHeartbeats 400000

/-!
# Separating mod-256 completions: `S4_next` is not a function of the mod-16 key

Formalization of thinking-b note `n-c361b5bb21` §1 (delegate
`lean-690de1cc700c`).  The Σ-mod tree of depth `L = 4` is defined
exactly as in `audit/verify_thinking_b_s4_completion.py`:

* a node carries `(db, g, ba, bh, xa, xh, da, dh, i)`; at step `i`
  residues are read mod `2^(r-i)` (`r = 8` for the mod-256 first
  block, `r = 4` for the mod-16 next block);
* child `c ∈ {0,1}` has bits `bita, bith` = parities of
  `xa + c*da`, `xh + c*dh` mod `2^(r-i)`, and is alive iff
  `ba + bita ≥ bmin (fa+T0+i+1)` and `bh + bith ≥ bmin (fh+T0+i+1)`,
  where `bmin L` is the least `b` with `2^L < 3^b`.  This is
  exactly `2^(fa+T0+i+1) < 3^(ba+bita)` (resp. `bh`), which is the
  form used here;
* `m(node) = ba - p*(fa+T0+i) + p` with `p = log 2 / log 3`
  (only explicit rational bounds `0.630 < p < 0.631` are used);
* the node weight telescopes the Python ratio recursion:
  `w = p^(ba-ba0) * (1-p)^(i-(ba-ba0)) * (m/m0) *
       (p/(1-p))^(min g 0 - min g0 0)`,
  since each step multiplies by
  `(p or 1-p) * (m'/m) * exp(λ*(min g' 0 - min g 0))` with
  `exp λ = p/(1-p)`;
* `S_t` sums `lf * w` over nodes with `db+1 = t` at which the two
  children differ in bits, where
  `lf = (2p-1)/m` if `g < 0`, `(2p-1)*(m+1-p)/m` if `g = 0`,
  else `0`;
* `S4_next` is the terminal-weight average of `S_4` of the next
  block (terminal key mod 16, `T0+4`, `fh' = bh - 14` for this key).

For the key `(g,ba,fa,d,ss,ra,rh,da16,dh16) = (0,22,12,4,8,4,11,15,7)`
at `T0 = 20`, the completions `(A,H) = (0,3)` (`xa=4, xh=59`) and
`(A,H) = (15,8)` (`xa=244, xh=139`) have identical mod-16 key,
identical current `S_t` for every `t` and identical survival, but
`S4_next = 0` for the first and `S4_next > 0.02` for the second
(float values `0.000000 / 0.025659`, survival `0.590556`).
Hence `S4_next` is not determined by the mod-16 key: carrying the
`F4` floor by mod-16/rectangle regeneration is impossible without
mod-256 correlation tracking.  Abstract keys only; census
realizability of the key is not claimed.  Nothing here proves a
uniform `F4` floor, `S` cover / StepOnS, pointwise `Q(B)`,
callbacks, or ChartAsk.
-/

namespace CollatzConjecture.SeparatingCompletions

/-- Integer state of a Σ-mod tree node. -/
structure Node where
  db : ℕ
  g : ℤ
  ba : ℕ
  bh : ℕ
  xa : ℕ
  xh : ℕ
  da : ℕ
  dh : ℕ
  i : ℕ
deriving DecidableEq, Repr

/-- Bits `(bita, bith)` of child `c` at modulus exponent `r`. -/
def bits (r : ℕ) (n : Node) (c : ℕ) : ℕ × ℕ :=
  ((n.xa + c * n.da) % 2 ^ r % 2, (n.xh + c * n.dh) % 2 ^ r % 2)

/-- Do the two children differ in bits at modulus exponent `r`? -/
def differ (r : ℕ) (n : Node) : Bool :=
  (bits r n 0).1 != (bits r n 0).2 || (bits r n 1).1 != (bits r n 1).2

/-- Child `c` is alive: exact form of the `bmin` thresholds. -/
def alive (T0 fa fh r : ℕ) (n : Node) (c : ℕ) : Bool :=
  decide (2 ^ (fa + T0 + n.i + 1) < 3 ^ (n.ba + (bits r n c).1)) &&
  decide (2 ^ (fh + T0 + n.i + 1) < 3 ^ (n.bh + (bits r n c).2))

/-- Child node `c` at modulus exponent `r`. -/
def child (r : ℕ) (n : Node) (c : ℕ) : Node where
  db := n.db + (if (bits r n c).1 = (bits r n c).2 then 0 else 1)
  g := n.g + (bits r n c).2 - (bits r n c).1
  ba := n.ba + (bits r n c).1
  bh := n.bh + (bits r n c).2
  xa := (if (bits r n c).1 = 1
          then (3 * ((n.xa + c * n.da) % 2 ^ r) + 1) / 2
          else ((n.xa + c * n.da) % 2 ^ r) / 2) % 2 ^ (r - 1)
  xh := (if (bits r n c).2 = 1
          then (3 * ((n.xh + c * n.dh) % 2 ^ r) + 1) / 2
          else ((n.xh + c * n.dh) % 2 ^ r) / 2) % 2 ^ (r - 1)
  da := n.da * (if (bits r n c).1 = 1 then 3 else 1) % 2 ^ (r - 1)
  dh := n.dh * (if (bits r n c).2 = 1 then 3 else 1) % 2 ^ (r - 1)
  i := n.i + 1

/-- Depth-`k` tree: `(internal nodes, terminals)`. -/
def tree (T0 fa fh : ℕ) : ℕ → ℕ → Node → List Node × List Node
  | _, 0, n => ([], [n])
  | r, k + 1, n =>
      let kids := [0, 1].filter (alive T0 fa fh r n)
      (n :: kids.flatMap (fun c => (tree T0 fa fh (r - 1) k (child r n c)).1),
       kids.flatMap (fun c => (tree T0 fa fh (r - 1) k (child r n c)).2))

/-- `m` at a node: `ba - p*(fa+T0+i) + p`. -/
def mOf (p : ℝ) (T0 fa : ℕ) (n : Node) : ℝ :=
  n.ba - p * (fa + T0 + n.i) + p

/-- Telescoped node weight relative to the block root. -/
noncomputable def wOf (p : ℝ) (T0 fa : ℕ) (root n : Node) : ℝ :=
  p ^ (n.ba - root.ba) * (1 - p) ^ (n.i - (n.ba - root.ba)) *
    (mOf p T0 fa n / mOf p T0 fa root) *
    (p / (1 - p)) ^ (min n.g 0 - min root.g 0)

/-- Loss fraction at a node with given `m` and `g`. -/
noncomputable def lfOf (p m : ℝ) (g : ℤ) : ℝ :=
  if g < 0 then (2 * p - 1) / m
  else if g = 0 then (2 * p - 1) * (m + 1 - p) / m
  else 0

/-- Contribution of a node to `S_t` (`r0` = initial modulus exponent). -/
noncomputable def contrib (p : ℝ) (T0 fa r0 : ℕ) (root : Node) (t : ℕ) (n : Node) : ℝ :=
  if n.db + 1 = t ∧ differ (r0 - n.i) n = true
  then lfOf p (mOf p T0 fa n) n.g * wOf p T0 fa root n
  else 0

/-- `S_t` over a node list. -/
noncomputable def sSum (p : ℝ) (T0 fa r0 : ℕ) (root : Node) (t : ℕ) (nodes : List Node) : ℝ :=
  (nodes.map (contrib p T0 fa r0 root t)).sum

/-- Survival: total terminal weight. -/
noncomputable def survival (p : ℝ) (T0 fa : ℕ) (root : Node) (terms : List Node) : ℝ :=
  (terms.map (wOf p T0 fa root)).sum

/-- Root of the next block from a terminal node. -/
def nextRoot (term : Node) : Node where
  db := 0
  g := term.g
  ba := term.ba
  bh := term.bh
  xa := term.xa
  xh := term.xh
  da := term.da
  dh := term.dh
  i := 0

/-- `S_4` of the next block of a terminal node (`fh' = bh - 14` here). -/
noncomputable def nextS4 (p : ℝ) (term : Node) : ℝ :=
  sSum p 24 12 4 (nextRoot term) 4
    (tree 24 12 (term.bh - 14) 4 4 (nextRoot term)).1

/-- First-block root for completion `(xa, xh)` of the key. -/
def rootOf (xa xh : ℕ) : Node where
  db := 0
  g := 0
  ba := 22
  bh := 18
  xa := xa
  xh := xh
  da := 15
  dh := 7
  i := 0

/-- `S4_next` for a completion, terminal-weight averaged. -/
noncomputable def s4next (p : ℝ) (xa xh : ℕ) : ℝ :=
  ((tree 20 12 4 8 4 (rootOf xa xh)).2.map
      (fun term => wOf p 20 12 (rootOf xa xh) term * nextS4 p term)).sum /
    survival p 20 12 (rootOf xa xh) (tree 20 12 4 8 4 (rootOf xa xh)).2

/-- Projection of a node to the data its contribution depends on. -/
def proj (r0 : ℕ) (n : Node) : ℕ × ℤ × ℕ × ℕ × Bool :=
  (n.db, n.g, n.ba, n.i, differ (r0 - n.i) n)

/-- Contribution as a function of the projection. -/
noncomputable def contribProj (p : ℝ) (T0 fa : ℕ) (root : Node) (t : ℕ)
    (q : ℕ × ℤ × ℕ × ℕ × Bool) : ℝ :=
  let m : ℝ := q.2.2.1 - p * (fa + T0 + q.2.2.2.1) + p
  let m0 : ℝ := root.ba - p * (fa + T0 + root.i) + p
  if q.1 + 1 = t ∧ q.2.2.2.2 = true
  then lfOf p m q.2.1 *
    (p ^ (q.2.2.1 - root.ba) * (1 - p) ^ (q.2.2.2.1 - (q.2.2.1 - root.ba)) *
      (m / m0) * (p / (1 - p)) ^ (min q.2.1 0 - min root.g 0))
  else 0

theorem contrib_eq_contribProj (p : ℝ) (T0 fa r0 : ℕ) (root : Node)
    (t : ℕ) (n : Node) :
    contrib p T0 fa r0 root t n = contribProj p T0 fa root t (proj r0 n) := by
  rfl

theorem sSum_eq_of_proj_eq (p : ℝ) (T0 fa r0 : ℕ) (root : Node) (t : ℕ)
    {l₁ l₂ : List Node} (h : l₁.map (proj r0) = l₂.map (proj r0)) :
    sSum p T0 fa r0 root t l₁ = sSum p T0 fa r0 root t l₂ := by
  have key : ∀ l : List Node, sSum p T0 fa r0 root t l =
      ((l.map (proj r0)).map (contribProj p T0 fa root t)).sum := by
    intro l
    unfold sSum
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro n _
    exact contrib_eq_contribProj p T0 fa r0 root t n
  rw [key, key, h]

/-- The two completions have identical projected node lists. -/
theorem proj_nodes_eq :
    ((tree 20 12 4 8 4 (rootOf 4 59)).1).map (proj 8) =
    ((tree 20 12 4 8 4 (rootOf 244 139)).1).map (proj 8) := by decide

/-- The two completions have identical projected terminal lists. -/
theorem proj_terms_eq :
    ((tree 20 12 4 8 4 (rootOf 4 59)).2).map (proj 8) =
    ((tree 20 12 4 8 4 (rootOf 244 139)).2).map (proj 8) := by decide

/-- Identical current `S_t` for every `t`. -/
theorem current_sSum_eq (p : ℝ) (t : ℕ) :
    sSum p 20 12 8 (rootOf 4 59) t (tree 20 12 4 8 4 (rootOf 4 59)).1 =
    sSum p 20 12 8 (rootOf 244 139) t (tree 20 12 4 8 4 (rootOf 244 139)).1 := by
  apply sSum_eq_of_proj_eq
  exact proj_nodes_eq

/-- Identical survival.  Weight depends only on `(ba, g, i)`, which the
projection determines; the roots agree on `ba, g, i`. -/
theorem survival_eq (p : ℝ) :
    survival p 20 12 (rootOf 4 59) (tree 20 12 4 8 4 (rootOf 4 59)).2 =
    survival p 20 12 (rootOf 244 139) (tree 20 12 4 8 4 (rootOf 244 139)).2 := by
  have key : ∀ (xa xh : ℕ) (l : List Node),
      (l.map (wOf p 20 12 (rootOf xa xh))).sum =
      ((l.map (proj 8)).map (fun q : ℕ × ℤ × ℕ × ℕ × Bool =>
        p ^ (q.2.2.1 - 22) * (1 - p) ^ (q.2.2.2.1 - (q.2.2.1 - 22)) *
          (((q.2.2.1 : ℝ) - p * (12 + 20 + q.2.2.2.1) + p) /
            ((22 : ℝ) - p * (12 + 20 + 0) + p)) *
          (p / (1 - p)) ^ (min q.2.1 0 - min (0 : ℤ) 0))).sum := by
    intro xa xh l
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro n _
    simp [wOf, mOf, proj, rootOf]
  unfold survival
  rw [key 4 59, key 244 139, proj_terms_eq]

/-! ## Bounds for `0.630 < p < 0.631` -/

theorem mul4_le {a b c d A B C D : ℝ} (ha : 0 ≤ a) (hA : a ≤ A)
    (hb : 0 ≤ b) (hB : b ≤ B) (hc : 0 ≤ c) (hC : c ≤ C)
    (hd : 0 ≤ d) (hD : d ≤ D) : a * b * c * d ≤ A * B * C * D := by
  have hAB : a * b ≤ A * B := mul_le_mul hA hB hb (le_trans ha hA)
  have hCD : c * d ≤ C * D := mul_le_mul hC hD hd (le_trans hc hC)
  calc a * b * c * d = (a * b) * (c * d) := by ring
    _ ≤ (A * B) * (C * D) :=
        mul_le_mul hAB hCD (mul_nonneg hc hd)
          (mul_nonneg (le_trans ha hA) (le_trans hb hB))
    _ = A * B * C * D := by ring

theorem mul4_ge {a b c d A B C D : ℝ} (hA : 0 ≤ A) (ha : A ≤ a)
    (hB : 0 ≤ B) (hb : B ≤ b) (hC : 0 ≤ C) (hc : C ≤ c)
    (hD : 0 ≤ D) (hd : D ≤ d) : A * B * C * D ≤ a * b * c * d := by
  have hAB : A * B ≤ a * b := mul_le_mul ha hb hB (le_trans hA ha)
  have hCD : C * D ≤ c * d := mul_le_mul hc hd hD (le_trans hC hc)
  calc A * B * C * D = (A * B) * (C * D) := by ring
    _ ≤ (a * b) * (c * d) :=
        mul_le_mul hAB hCD (mul_nonneg hC hD)
          (mul_nonneg (le_trans hA ha) (le_trans hB hb))
    _ = a * b * c * d := by ring

theorem div_le_of_le {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d)
    (hbpos : 0 < b) (hc : 0 ≤ c) : a / d ≤ c / b := by
  have hdpos : 0 < d := lt_of_lt_of_le hbpos hb
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul ha (by simpa [one_div] using one_div_le_one_div_of_le hbpos hb)
    (inv_nonneg.mpr hdpos.le) hc

theorem div_ge_of_ge {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d)
    (hbpos : 0 < b) (hc : 0 ≤ c) : c / d ≤ a / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul ha (by simpa [one_div] using one_div_le_one_div_of_le hbpos hb)
    (inv_nonneg.mpr (lt_of_lt_of_le hbpos hb).le) (le_trans hc ha)

theorem mOf_pos_of_check {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000)
    {T0 fa : ℕ} {n : Node}
    (h : 631 * (fa + T0 + n.i) < 1000 * n.ba + 630) :
    0 < mOf p T0 fa n := by
  have h' : (631 : ℝ) * (fa + T0 + n.i) < 1000 * n.ba + 630 := by
    exact_mod_cast h
  have hK : (0 : ℝ) ≤ fa + T0 + n.i := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpu.le hK
  unfold mOf
  push_cast
  push_cast at h'
  linarith

theorem mOf_le {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000)
    {T0 fa : ℕ} {n : Node} :
    mOf p T0 fa n ≤ n.ba - (63 / 100) * (fa + T0 + n.i) + 631 / 1000 := by
  have hK : (0 : ℝ) ≤ fa + T0 + n.i := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpl.le hK
  unfold mOf
  push_cast
  linarith

theorem mOf_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000)
    {T0 fa : ℕ} {n : Node} :
    (n.ba : ℝ) - (631 / 1000) * (fa + T0 + n.i) + 63 / 100 ≤ mOf p T0 fa n := by
  have hK : (0 : ℝ) ≤ fa + T0 + n.i := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpu.le hK
  unfold mOf
  push_cast
  linarith

theorem lfOf_nonneg {p m : ℝ} {g : ℤ} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1)
    (hm : 0 < m) : 0 ≤ lfOf p m g := by
  unfold lfOf
  split_ifs
  · exact div_nonneg (by linarith) hm.le
  · apply div_nonneg _ hm.le
    apply mul_nonneg (by linarith)
    linarith
  · exact le_refl 0

theorem wOf_nonneg {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000)
    {T0 fa : ℕ} {root n : Node} (hm : 0 ≤ mOf p T0 fa n)
    (hmroot : 0 < mOf p T0 fa root) : 0 ≤ wOf p T0 fa root n := by
  unfold wOf
  apply mul_nonneg (mul_nonneg (mul_nonneg _ _) _) _
  · exact pow_nonneg (by linarith) _
  · exact pow_nonneg (by linarith) _
  · exact div_nonneg hm hmroot.le
  · exact zpow_nonneg (div_nonneg (by linarith) (by linarith)) _

theorem contrib_nonneg {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000)
    {T0 fa r0 : ℕ} {root : Node} {t : ℕ} {n : Node}
    (hm : 0 < mOf p T0 fa n) (hmroot : 0 < mOf p T0 fa root) :
    0 ≤ contrib p T0 fa r0 root t n := by
  unfold contrib
  split_ifs
  · exact mul_nonneg (lfOf_nonneg (by linarith) (by linarith) hm)
      (wOf_nonneg hpl hpu hm.le hmroot)
  · exact le_refl 0

theorem nextS4_nonneg {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000)
    {term : Node}
    (hcheck : ∀ n ∈ (tree 24 12 (term.bh - 14) 4 4 (nextRoot term)).1,
      631 * (12 + 24 + n.i) < 1000 * n.ba + 630)
    (hroot : 0 < mOf p 24 12 (nextRoot term)) :
    0 ≤ nextS4 p term := by
  unfold nextS4 sSum
  apply List.sum_nonneg
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  exact contrib_nonneg hpl hpu
    (mOf_pos_of_check hpl hpu (hcheck n hn)) hroot

/-- Upper bound for a weight whose `g`-exponent is nonpositive. -/
theorem wOf_ub {p : ℝ} (hpl : 63 / 100 ≤ p) (hpu : p ≤ 631 / 1000)
    {T0 fa : ℕ} {root n : Node} {mU m0L : ℝ}
    (hmU : mOf p T0 fa n ≤ mU) (hm0L : m0L ≤ mOf p T0 fa root)
    (hm0Lpos : 0 < m0L) (hmpos : 0 ≤ mOf p T0 fa n) (hmUpos : 0 ≤ mU)
    (hexp : min n.g 0 - min root.g 0 =
      -((-(min n.g 0 - min root.g 0)).toNat : ℤ)) :
    wOf p T0 fa root n ≤ (631 / 1000) ^ (n.ba - root.ba) *
      (37 / 100) ^ (n.i - (n.ba - root.ba)) * (mU / m0L) *
      ((37 / 100) / (63 / 100)) ^ (-(min n.g 0 - min root.g 0)).toNat := by
  have hmroot : 0 < mOf p T0 fa root := lt_of_lt_of_le hm0Lpos hm0L
  have hw : wOf p T0 fa root n = p ^ (n.ba - root.ba) *
      (1 - p) ^ (n.i - (n.ba - root.ba)) * (mOf p T0 fa n / mOf p T0 fa root) *
      ((1 - p) / p) ^ (-(min n.g 0 - min root.g 0)).toNat := by
    unfold wOf
    conv_lhs => rw [hexp]
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  rw [hw]
  apply mul4_le
  · exact pow_nonneg (by linarith) _
  · exact pow_le_pow_left₀ (by linarith) hpu _
  · exact pow_nonneg (by linarith) _
  · exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · exact div_nonneg hmpos hmroot.le
  · exact div_le_of_le hmU hm0L hm0Lpos hmUpos
  · exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  · apply pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) _ _
    exact div_le_of_le (by linarith) hpl (by norm_num) (by norm_num)

/-- Lower bound for a weight whose `g`-exponent is nonpositive. -/
theorem wOf_lb_neg {p : ℝ} (hpl : 63 / 100 ≤ p) (hpu : p ≤ 631 / 1000)
    {T0 fa : ℕ} {root n : Node} {mL m0U : ℝ}
    (hmL : mL ≤ mOf p T0 fa n) (hm0U : mOf p T0 fa root ≤ m0U)
    (hm0Upos : 0 < m0U) (hmLpos : 0 ≤ mL) (hmrootpos : 0 < mOf p T0 fa root)
    (hexp : min n.g 0 - min root.g 0 =
      -((-(min n.g 0 - min root.g 0)).toNat : ℤ)) :
    (63 / 100) ^ (n.ba - root.ba) * (369 / 1000) ^ (n.i - (n.ba - root.ba)) *
      (mL / m0U) *
      ((369 / 1000) / (631 / 1000)) ^ (-(min n.g 0 - min root.g 0)).toNat ≤
    wOf p T0 fa root n := by
  have hmpos : 0 ≤ mOf p T0 fa n := le_trans hmLpos hmL
  have hw : wOf p T0 fa root n = p ^ (n.ba - root.ba) *
      (1 - p) ^ (n.i - (n.ba - root.ba)) * (mOf p T0 fa n / mOf p T0 fa root) *
      ((1 - p) / p) ^ (-(min n.g 0 - min root.g 0)).toNat := by
    unfold wOf
    conv_lhs => rw [hexp]
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  rw [hw]
  apply mul4_ge
  · exact pow_nonneg (by norm_num) _
  · exact pow_le_pow_left₀ (by norm_num) hpl _
  · exact pow_nonneg (by norm_num) _
  · exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  · exact div_nonneg hmLpos hm0Upos.le
  · exact div_ge_of_ge hmL hm0U hmrootpos hmLpos
  · exact pow_nonneg (by norm_num) _
  · apply pow_le_pow_left₀ (by norm_num) _ _
    exact div_ge_of_ge (by linarith) hpu (by linarith) (by norm_num)

/-- Lower bound for a weight whose `g`-exponent is nonnegative. -/
theorem wOf_lb_pos {p : ℝ} (hpl : 63 / 100 ≤ p) (hpu : p ≤ 631 / 1000)
    {T0 fa : ℕ} {root n : Node} {mL m0U : ℝ}
    (hmL : mL ≤ mOf p T0 fa n) (hm0U : mOf p T0 fa root ≤ m0U)
    (hm0Upos : 0 < m0U) (hmLpos : 0 ≤ mL) (hmrootpos : 0 < mOf p T0 fa root)
    (hexp : min n.g 0 - min root.g 0 =
      ((min n.g 0 - min root.g 0).toNat : ℤ)) :
    (63 / 100) ^ (n.ba - root.ba) * (369 / 1000) ^ (n.i - (n.ba - root.ba)) *
      (mL / m0U) *
      ((63 / 100) / (37 / 100)) ^ (min n.g 0 - min root.g 0).toNat ≤
    wOf p T0 fa root n := by
  have hw : wOf p T0 fa root n = p ^ (n.ba - root.ba) *
      (1 - p) ^ (n.i - (n.ba - root.ba)) * (mOf p T0 fa n / mOf p T0 fa root) *
      (p / (1 - p)) ^ (min n.g 0 - min root.g 0).toNat := by
    unfold wOf
    conv_lhs => rw [hexp]
    rw [zpow_natCast]
  rw [hw]
  apply mul4_ge
  · exact pow_nonneg (by norm_num) _
  · exact pow_le_pow_left₀ (by norm_num) hpl _
  · exact pow_nonneg (by norm_num) _
  · exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  · exact div_nonneg hmLpos hm0Upos.le
  · exact div_ge_of_ge hmL hm0U hmrootpos hmLpos
  · exact pow_nonneg (by norm_num) _
  · apply pow_le_pow_left₀ (by norm_num) _ _
    exact div_ge_of_ge hpl (by linarith) (by linarith) (by norm_num)

theorem lfOf_ge_neg {p m mU : ℝ} {g : ℤ} (hpl : 63 / 100 ≤ p)
    (hg : g < 0) (hmU : m ≤ mU) (hmpos : 0 < m) :
    (26 / 100) / mU ≤ lfOf p m g := by
  have hmUpos : 0 < mU := lt_of_lt_of_le hmpos hmU
  unfold lfOf
  rw [if_pos hg]
  exact div_ge_of_ge (by linarith) hmU hmpos (by norm_num)

theorem lfOf_ge_zero {p m mL mU : ℝ} (hpl : 63 / 100 ≤ p)
    (hpu : p ≤ 631 / 1000) (hmL : mL ≤ m) (hmU : m ≤ mU) (hmpos : 0 < m)
    (hmLpos : 0 ≤ mL) :
    (26 / 100) * (mL + 369 / 1000) / mU ≤ lfOf p m 0 := by
  have hmUpos : 0 < mU := lt_of_lt_of_le hmpos hmU
  have h1 : (26 / 100 : ℝ) ≤ 2 * p - 1 := by linarith
  have h2 : mL + 369 / 1000 ≤ m + 1 - p := by linarith
  have h3 : (0 : ℝ) ≤ mL + 369 / 1000 := by linarith
  unfold lfOf
  rw [if_neg (by norm_num), if_pos rfl]
  apply div_le_of_le _ hmU hmpos _
  · exact mul_le_mul h1 h2 h3 (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

/-! ## Specific rational bounds -/

theorem w_big_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    145 / 1000 ≤ wOf p 20 12 (rootOf 244 139) ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ := by
  refine le_trans ?_ (wOf_lb_neg hpl.le hpu.le (T0 := 20) (fa := 12)
    (root := rootOf 244 139) (n := ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩)
    (mL := 26 - (631 / 1000) * (12 + 20 + 4) + 63 / 100)
    (m0U := 22 - (63 / 100) * (12 + 20 + 0) + 631 / 1000)
    (by unfold mOf; norm_num; linarith [hpl, hpu]) (mOf_le hpl hpu) (by norm_num) (by norm_num)
    (mOf_pos_of_check hpl hpu (by decide)) (by decide))
  norm_num [rootOf]

theorem w_g1_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    418 / 10000 ≤ wOf p 20 12 (rootOf 244 139) ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ := by
  refine le_trans ?_ (wOf_lb_neg hpl.le hpu.le (T0 := 20) (fa := 12)
    (root := rootOf 244 139) (n := ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩)
    (mL := 24 - (631 / 1000) * (12 + 20 + 4) + 63 / 100)
    (m0U := 22 - (63 / 100) * (12 + 20 + 0) + 631 / 1000)
    (by unfold mOf; norm_num; linarith [hpl, hpu]) (mOf_le hpl hpu) (by norm_num) (by norm_num)
    (mOf_pos_of_check hpl hpu (by decide)) (by decide))
  norm_num [rootOf]

theorem contrib_nodeA_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    321 / 10000 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4
      ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩ := by
  have hw := wOf_lb_pos hpl.le hpu.le (T0 := 24) (fa := 12)
    (root := nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) (n := ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩)
    (mL := 27 - (631 / 1000) * (12 + 24 + 3) + 63 / 100)
    (m0U := 26 - (63 / 100) * (12 + 24 + 0) + 631 / 1000)
    (by unfold mOf; norm_num; linarith [hpl, hpu]) (mOf_le hpl hpu) (by norm_num) (by norm_num)
    (mOf_pos_of_check hpl hpu (by decide)) (by decide)
  have hlf := lfOf_ge_zero hpl.le hpu.le (m := mOf p 24 12 ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩)
    (mL := 27 - (631 / 1000) * (12 + 24 + 3) + 63 / 100)
    (mU := 27 - (63 / 100) * (12 + 24 + 3) + 631 / 1000)
    (by unfold mOf; norm_num; linarith [hpl, hpu]) (mOf_le hpl hpu)
    (mOf_pos_of_check hpl hpu (by decide)) (by norm_num)
  have hcontrib : contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4
        ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩ =
      lfOf p (mOf p 24 12 ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩) 0 *
        wOf p 24 12 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩)
          ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩ := by
    unfold contrib
    norm_num [differ, bits]
  rw [hcontrib]
  refine le_trans ?_ (mul_le_mul hlf hw (by norm_num [nextRoot])
    (lfOf_nonneg (by linarith) (by linarith)
      (mOf_pos_of_check hpl hpu (by decide))))
  norm_num [nextRoot]

theorem contrib_nodeB_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    55 / 10000 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4
      ⟨3, -2, 28, 22, 0, 1, 1, 1, 3⟩ := by
  have hw := wOf_lb_neg hpl.le hpu.le (T0 := 24) (fa := 12)
    (root := nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) (n := ⟨3, -2, 28, 22, 0, 1, 1, 1, 3⟩)
    (mL := 28 - (631 / 1000) * (12 + 24 + 3) + 63 / 100)
    (m0U := 26 - (63 / 100) * (12 + 24 + 0) + 631 / 1000)
    (by unfold mOf; norm_num; linarith [hpl, hpu]) (mOf_le hpl hpu) (by norm_num) (by norm_num)
    (mOf_pos_of_check hpl hpu (by decide)) (by decide)
  have hlf := lfOf_ge_neg hpl.le (g := (-2 : ℤ)) (m := mOf p 24 12 ⟨3, -2, 28, 22, 0, 1, 1, 1, 3⟩)
    (mU := 28 - (63 / 100) * (12 + 24 + 3) + 631 / 1000)
    (by norm_num) (mOf_le hpl hpu)
    (mOf_pos_of_check hpl hpu (by decide))
  have hcontrib : contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4
        ⟨3, -2, 28, 22, 0, 1, 1, 1, 3⟩ =
      lfOf p (mOf p 24 12 ⟨3, -2, 28, 22, 0, 1, 1, 1, 3⟩) (-2) *
        wOf p 24 12 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩)
          ⟨3, -2, 28, 22, 0, 1, 1, 1, 3⟩ := by
    unfold contrib
    norm_num [differ, bits]
  rw [hcontrib]
  refine le_trans ?_ (mul_le_mul hlf hw (by norm_num [nextRoot])
    (lfOf_nonneg (by linarith) (by linarith)
      (mOf_pos_of_check hpl hpu (by decide))))
  norm_num [nextRoot]

theorem contrib_nodeC_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    457 / 10000 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4
      ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩ := by
  have hw := wOf_lb_pos hpl.le hpu.le (T0 := 24) (fa := 12)
    (root := nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) (n := ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩)
    (mL := 26 - (631 / 1000) * (12 + 24 + 3) + 63 / 100)
    (m0U := 24 - (63 / 100) * (12 + 24 + 0) + 631 / 1000)
    (by unfold mOf; norm_num; linarith [hpl, hpu]) (mOf_le hpl hpu) (by norm_num) (by norm_num)
    (mOf_pos_of_check hpl hpu (by decide)) (by decide)
  have hlf := lfOf_ge_zero hpl.le hpu.le (m := mOf p 24 12 ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩)
    (mL := 26 - (631 / 1000) * (12 + 24 + 3) + 63 / 100)
    (mU := 26 - (63 / 100) * (12 + 24 + 3) + 631 / 1000)
    (by unfold mOf; norm_num; linarith [hpl, hpu]) (mOf_le hpl hpu)
    (mOf_pos_of_check hpl hpu (by decide)) (by norm_num)
  have hcontrib : contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4
        ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩ =
      lfOf p (mOf p 24 12 ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩) 0 *
        wOf p 24 12 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩)
          ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩ := by
    unfold contrib
    norm_num [differ, bits]
  rw [hcontrib]
  refine le_trans ?_ (mul_le_mul hlf hw (by norm_num [nextRoot])
    (lfOf_nonneg (by linarith) (by linarith)
      (mOf_pos_of_check hpl hpu (by decide))))
  norm_num [nextRoot]

/-! ## Assembly -/

theorem terms2_eq :
    (tree 20 12 4 8 4 (rootOf 244 139)).2 = [⟨4, 2, 23, 21, 14, 12, 13, 13, 4⟩, ⟨4, 0, 24, 20, 14, 14, 7, 15, 4⟩, ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩, ⟨3, 1, 23, 20, 10, 6, 13, 15, 4⟩, ⟨4, -2, 25, 19, 6, 2, 5, 5, 4⟩, ⟨4, 0, 24, 20, 0, 6, 7, 15, 4⟩, ⟨2, 0, 24, 20, 2, 3, 7, 15, 4⟩, ⟨2, -2, 25, 19, 1, 6, 5, 5, 4⟩, ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩, ⟨1, -1, 25, 20, 6, 2, 5, 15, 4⟩, ⟨2, -2, 24, 18, 3, 10, 7, 7, 4⟩, ⟨2, -2, 25, 19, 4, 9, 5, 5, 4⟩, ⟨2, 0, 24, 20, 5, 11, 7, 15, 4⟩, ⟨2, 0, 23, 19, 8, 14, 13, 5, 4⟩] := by decide

theorem survival_bounds {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    145 / 1000 ≤ survival p 20 12 (rootOf 244 139)
        (tree 20 12 4 8 4 (rootOf 244 139)).2 ∧
    survival p 20 12 (rootOf 244 139)
        (tree 20 12 4 8 4 (rootOf 244 139)).2 ≤ 604 / 1000 := by
  have hub0 : wOf p 20 12 (rootOf 244 139) ⟨4, 2, 23, 21, 14, 12, 13, 13, 4⟩ ≤ 12468 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨4, 2, 23, 21, 14, 12, 13, 13, 4⟩) (mU := 23 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub1 : wOf p 20 12 (rootOf 244 139) ⟨4, 0, 24, 20, 14, 14, 7, 15, 4⟩ ≤ 43621 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨4, 0, 24, 20, 14, 14, 7, 15, 4⟩) (mU := 24 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub2 : wOf p 20 12 (rootOf 244 139) ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ ≤ 43621 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) (mU := 24 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub3 : wOf p 20 12 (rootOf 244 139) ⟨3, 1, 23, 20, 10, 6, 13, 15, 4⟩ ≤ 12468 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨3, 1, 23, 20, 10, 6, 13, 15, 4⟩) (mU := 23 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub4 : wOf p 20 12 (rootOf 244 139) ⟨4, -2, 25, 19, 6, 2, 5, 5, 4⟩ ≤ 38811 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨4, -2, 25, 19, 6, 2, 5, 5, 4⟩) (mU := 25 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub5 : wOf p 20 12 (rootOf 244 139) ⟨4, 0, 24, 20, 0, 6, 7, 15, 4⟩ ≤ 43621 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨4, 0, 24, 20, 0, 6, 7, 15, 4⟩) (mU := 24 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub6 : wOf p 20 12 (rootOf 244 139) ⟨2, 0, 24, 20, 2, 3, 7, 15, 4⟩ ≤ 43621 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨2, 0, 24, 20, 2, 3, 7, 15, 4⟩) (mU := 24 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub7 : wOf p 20 12 (rootOf 244 139) ⟨2, -2, 25, 19, 1, 6, 5, 5, 4⟩ ≤ 38811 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨2, -2, 25, 19, 1, 6, 5, 5, 4⟩) (mU := 25 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub8 : wOf p 20 12 (rootOf 244 139) ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ ≤ 150888 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) (mU := 26 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub9 : wOf p 20 12 (rootOf 244 139) ⟨1, -1, 25, 20, 6, 2, 5, 15, 4⟩ ≤ 66083 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨1, -1, 25, 20, 6, 2, 5, 15, 4⟩) (mU := 25 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub10 : wOf p 20 12 (rootOf 244 139) ⟨2, -2, 24, 18, 3, 10, 7, 7, 4⟩ ≤ 15046 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨2, -2, 24, 18, 3, 10, 7, 7, 4⟩) (mU := 24 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub11 : wOf p 20 12 (rootOf 244 139) ⟨2, -2, 25, 19, 4, 9, 5, 5, 4⟩ ≤ 38811 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨2, -2, 25, 19, 4, 9, 5, 5, 4⟩) (mU := 25 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub12 : wOf p 20 12 (rootOf 244 139) ⟨2, 0, 24, 20, 5, 11, 7, 15, 4⟩ ≤ 43621 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨2, 0, 24, 20, 5, 11, 7, 15, 4⟩) (mU := 24 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hub13 : wOf p 20 12 (rootOf 244 139) ⟨2, 0, 23, 19, 8, 14, 13, 5, 4⟩ ≤ 12468 / 1000000 := by
    refine le_trans (wOf_ub hpl.le hpu.le (T0 := 20) (fa := 12) (root := rootOf 244 139) (n := ⟨2, 0, 23, 19, 8, 14, 13, 5, 4⟩) (mU := 23 - (63 / 100) * (12 + 20 + 4) + 631 / 1000) (m0L := 2438 / 1000) (mOf_le hpl hpu) ?_ (by norm_num) ?_ (by norm_num) (by decide)) ?_
    · have h := mOf_ge (p := p) (T0 := 20) (fa := 12) (n := rootOf 244 139) hpl hpu
      norm_num [rootOf] at h ⊢; linarith
    · exact (mOf_pos_of_check hpl hpu (by decide)).le
    · norm_num [rootOf]
  have hnn0 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨4, 2, 23, 21, 14, 12, 13, 13, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn1 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨4, 0, 24, 20, 14, 14, 7, 15, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn2 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn3 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨3, 1, 23, 20, 10, 6, 13, 15, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn4 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨4, -2, 25, 19, 6, 2, 5, 5, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn5 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨4, 0, 24, 20, 0, 6, 7, 15, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn6 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, 0, 24, 20, 2, 3, 7, 15, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn7 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, -2, 25, 19, 1, 6, 5, 5, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn8 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn9 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨1, -1, 25, 20, 6, 2, 5, 15, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn10 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, -2, 24, 18, 3, 10, 7, 7, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn11 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, -2, 25, 19, 4, 9, 5, 5, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn12 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, 0, 24, 20, 5, 11, 7, 15, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hnn13 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, 0, 23, 19, 8, 14, 13, 5, 4⟩ := wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))
  have hbig := w_big_ge hpl hpu
  unfold survival
  rw [terms2_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  constructor <;> linarith

theorem nextS4_big_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    697 / 10000 ≤ nextS4 p ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ := by
  have hcb0 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨0, -1, 26, 21, 3, 8, 15, 13, 0⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb1 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨1, -2, 27, 21, 5, 4, 5, 5, 1⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb2 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨2, -3, 28, 21, 0, 2, 3, 1, 2⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb3 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨2, -3, 29, 22, 1, 1, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb4 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨2, -1, 27, 22, 1, 2, 1, 3, 2⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb5 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨3, -2, 28, 22, 0, 1, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb6 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb7 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨1, 0, 26, 22, 1, 0, 7, 7, 1⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb8 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨2, -1, 27, 22, 2, 0, 1, 3, 2⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb9 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨2, -1, 27, 22, 1, 0, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb10 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨2, -1, 28, 23, 1, 1, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb11 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨2, 1, 26, 23, 0, 3, 3, 1, 2⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb12 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨3, 2, 26, 24, 0, 1, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hcb13 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩) 4 ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 26 + 630))
  have hA := contrib_nodeA_ge hpl hpu
  have hB := contrib_nodeB_ge hpl hpu
  unfold nextS4 sSum
  have hlist : (tree 24 12 ((⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ : Node).bh - 14) 4 4
        (nextRoot ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩)).1 = [⟨0, -1, 26, 21, 3, 8, 15, 13, 0⟩, ⟨1, -2, 27, 21, 5, 4, 5, 5, 1⟩, ⟨2, -3, 28, 21, 0, 2, 3, 1, 2⟩, ⟨2, -3, 29, 22, 1, 1, 1, 1, 3⟩, ⟨2, -1, 27, 22, 1, 2, 1, 3, 2⟩, ⟨3, -2, 28, 22, 0, 1, 1, 1, 3⟩, ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩, ⟨1, 0, 26, 22, 1, 0, 7, 7, 1⟩, ⟨2, -1, 27, 22, 2, 0, 1, 3, 2⟩, ⟨2, -1, 27, 22, 1, 0, 1, 1, 3⟩, ⟨2, -1, 28, 23, 1, 1, 1, 1, 3⟩, ⟨2, 1, 26, 23, 0, 3, 3, 1, 2⟩, ⟨3, 2, 26, 24, 0, 1, 1, 1, 3⟩, ⟨3, 0, 27, 23, 1, 0, 1, 1, 3⟩] := by decide
  rw [hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith

theorem nextS4_g1_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    914 / 10000 ≤ nextS4 p ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ := by
  have hcg0 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨0, 1, 24, 21, 11, 4, 7, 13, 0⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg1 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨1, 0, 25, 21, 1, 2, 5, 5, 1⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg2 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨2, -1, 26, 21, 2, 1, 3, 1, 2⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg3 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg4 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨2, 1, 25, 22, 3, 3, 1, 3, 2⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg5 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨2, 1, 26, 23, 1, 1, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg6 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨2, 1, 25, 22, 0, 1, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg7 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨1, 2, 24, 22, 1, 2, 7, 7, 1⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg8 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨2, 1, 25, 22, 2, 1, 1, 3, 2⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg9 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨3, 2, 25, 23, 1, 0, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg10 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg11 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨2, 3, 24, 23, 0, 2, 3, 1, 2⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hcg12 : 0 ≤ contrib p 24 12 4 (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩) 4 ⟨2, 3, 25, 24, 1, 1, 1, 1, 3⟩ := contrib_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)) (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 24 + 0) < 1000 * 24 + 630))
  have hC := contrib_nodeC_ge hpl hpu
  unfold nextS4 sSum
  have hlist : (tree 24 12 ((⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ : Node).bh - 14) 4 4
        (nextRoot ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩)).1 = [⟨0, 1, 24, 21, 11, 4, 7, 13, 0⟩, ⟨1, 0, 25, 21, 1, 2, 5, 5, 1⟩, ⟨2, -1, 26, 21, 2, 1, 3, 1, 2⟩, ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩, ⟨2, 1, 25, 22, 3, 3, 1, 3, 2⟩, ⟨2, 1, 26, 23, 1, 1, 1, 1, 3⟩, ⟨2, 1, 25, 22, 0, 1, 1, 1, 3⟩, ⟨1, 2, 24, 22, 1, 2, 7, 7, 1⟩, ⟨2, 1, 25, 22, 2, 1, 1, 3, 2⟩, ⟨3, 2, 25, 23, 1, 0, 1, 1, 3⟩, ⟨3, 0, 26, 22, 1, 0, 1, 1, 3⟩, ⟨2, 3, 24, 23, 0, 2, 3, 1, 2⟩, ⟨2, 3, 25, 24, 1, 1, 1, 1, 3⟩] := by decide
  rw [hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith

theorem numerator_ge {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    139 / 10000 ≤ ((tree 20 12 4 8 4 (rootOf 244 139)).2.map
      (fun term => wOf p 20 12 (rootOf 244 139) term * nextS4 p term)).sum := by
  have hpn0 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨4, 2, 23, 21, 14, 12, 13, 13, 4⟩ * nextS4 p ⟨4, 2, 23, 21, 14, 12, 13, 13, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn1 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨4, 0, 24, 20, 14, 14, 7, 15, 4⟩ * nextS4 p ⟨4, 0, 24, 20, 14, 14, 7, 15, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn2 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ * nextS4 p ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn3 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨3, 1, 23, 20, 10, 6, 13, 15, 4⟩ * nextS4 p ⟨3, 1, 23, 20, 10, 6, 13, 15, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn4 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨4, -2, 25, 19, 6, 2, 5, 5, 4⟩ * nextS4 p ⟨4, -2, 25, 19, 6, 2, 5, 5, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn5 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨4, 0, 24, 20, 0, 6, 7, 15, 4⟩ * nextS4 p ⟨4, 0, 24, 20, 0, 6, 7, 15, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn6 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, 0, 24, 20, 2, 3, 7, 15, 4⟩ * nextS4 p ⟨2, 0, 24, 20, 2, 3, 7, 15, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn7 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, -2, 25, 19, 1, 6, 5, 5, 4⟩ * nextS4 p ⟨2, -2, 25, 19, 1, 6, 5, 5, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn8 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ * nextS4 p ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn9 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨1, -1, 25, 20, 6, 2, 5, 15, 4⟩ * nextS4 p ⟨1, -1, 25, 20, 6, 2, 5, 15, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn10 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, -2, 24, 18, 3, 10, 7, 7, 4⟩ * nextS4 p ⟨2, -2, 24, 18, 3, 10, 7, 7, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn11 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, -2, 25, 19, 4, 9, 5, 5, 4⟩ * nextS4 p ⟨2, -2, 25, 19, 4, 9, 5, 5, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn12 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, 0, 24, 20, 5, 11, 7, 15, 4⟩ * nextS4 p ⟨2, 0, 24, 20, 5, 11, 7, 15, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hpn13 : 0 ≤ wOf p 20 12 (rootOf 244 139) ⟨2, 0, 23, 19, 8, 14, 13, 5, 4⟩ * nextS4 p ⟨2, 0, 23, 19, 8, 14, 13, 5, 4⟩ := mul_nonneg (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le (mOf_pos_of_check hpl hpu (by decide : 631 * (12 + 20 + 0) < 1000 * 22 + 630))) (nextS4_nonneg hpl hpu (by decide) (mOf_pos_of_check hpl hpu (by decide)))
  have hbig : (145 / 1000) * (697 / 10000) ≤
      wOf p 20 12 (rootOf 244 139) ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ *
        nextS4 p ⟨1, -1, 26, 21, 3, 8, 15, 13, 4⟩ :=
    mul_le_mul (w_big_ge hpl hpu) (nextS4_big_ge hpl hpu)
      (by norm_num)
      (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le
        (mOf_pos_of_check hpl hpu (by decide)))
  have hg1 : (418 / 10000) * (914 / 10000) ≤
      wOf p 20 12 (rootOf 244 139) ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ *
        nextS4 p ⟨3, 1, 24, 21, 11, 4, 7, 13, 4⟩ :=
    mul_le_mul (w_g1_ge hpl hpu) (nextS4_g1_ge hpl hpu)
      (by norm_num)
      (wOf_nonneg hpl hpu (mOf_pos_of_check hpl hpu (by decide)).le
        (mOf_pos_of_check hpl hpu (by decide)))
  rw [terms2_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith

/-- Every next-block node of the `(0,3)` completion fails to contribute
to `S_4`: wrong `db`, no differ, or `g > 0` (so `lf = 0`). -/
theorem next_nodes_no_contrib :
    ∀ term ∈ (tree 20 12 4 8 4 (rootOf 4 59)).2,
      ∀ n ∈ (tree 24 12 (term.bh - 14) 4 4 (nextRoot term)).1,
        n.db + 1 ≠ 4 ∨ differ (4 - n.i) n = false ∨ 0 < n.g := by decide

theorem nextS4_eq_zero (p : ℝ) {term : Node}
    (hterm : term ∈ (tree 20 12 4 8 4 (rootOf 4 59)).2) :
    nextS4 p term = 0 := by
  unfold nextS4 sSum
  have hmap : ((tree 24 12 (term.bh - 14) 4 4 (nextRoot term)).1.map
        (contrib p 24 12 4 (nextRoot term) 4)) =
      ((tree 24 12 (term.bh - 14) 4 4 (nextRoot term)).1.map
        (fun _ => (0 : ℝ))) := by
    apply List.map_congr_left
    intro n hn
    unfold contrib
    rcases next_nodes_no_contrib term hterm n hn with h | h | h
    · rw [if_neg]
      push_neg
      intro hdb _
      exact h hdb
    · rw [if_neg]
      push_neg
      intro _ hdiff
      rw [h] at hdiff
      exact Bool.false_ne_true hdiff
    · by_cases hc : n.db + 1 = 4 ∧ differ (4 - n.i) n = true
      · rw [if_pos hc]
        unfold lfOf
        rw [if_neg (by omega), if_neg (by omega)]
        simp
      · rw [if_neg hc]
  rw [hmap]
  simp

/-- `S4_next = 0` for the `(A,H) = (0,3)` completion. -/
theorem s4next_zero (p : ℝ) : s4next p 4 59 = 0 := by
  unfold s4next
  have hnum : ((tree 20 12 4 8 4 (rootOf 4 59)).2.map
        (fun term => wOf p 20 12 (rootOf 4 59) term * nextS4 p term)).sum = 0 := by
    have hmap : ((tree 20 12 4 8 4 (rootOf 4 59)).2.map
          (fun term => wOf p 20 12 (rootOf 4 59) term * nextS4 p term)) =
        ((tree 20 12 4 8 4 (rootOf 4 59)).2.map (fun _ => (0 : ℝ))) := by
      apply List.map_congr_left
      intro term hterm
      rw [nextS4_eq_zero p hterm, mul_zero]
    rw [hmap]
    simp
  rw [hnum, zero_div]

/-- `S4_next > 0.02` for the `(A,H) = (15,8)` completion. -/
theorem s4next_gt {p : ℝ} (hpl : 63 / 100 < p) (hpu : p < 631 / 1000) :
    1 / 50 < s4next p 244 139 := by
  obtain ⟨hsurv_lo, hsurv_hi⟩ := survival_bounds hpl hpu
  have hnum := numerator_ge hpl hpu
  unfold s4next
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < survival p 20 12 (rootOf 244 139)
    (tree 20 12 4 8 4 (rootOf 244 139)).2)]
  linarith

/-- Main statement: identical mod-16 key data (current `S_t` for all
`t`, and survival), but `S4_next` separates the two completions.
`p = log 2 / log 3` enters only through `0.630 < p < 0.631`. -/
theorem separating_completions {p : ℝ} (hpl : 63 / 100 < p)
    (hpu : p < 631 / 1000) :
    (∀ t : ℕ, sSum p 20 12 8 (rootOf 4 59) t
        (tree 20 12 4 8 4 (rootOf 4 59)).1 =
      sSum p 20 12 8 (rootOf 244 139) t
        (tree 20 12 4 8 4 (rootOf 244 139)).1) ∧
    survival p 20 12 (rootOf 4 59) (tree 20 12 4 8 4 (rootOf 4 59)).2 =
      survival p 20 12 (rootOf 244 139) (tree 20 12 4 8 4 (rootOf 244 139)).2 ∧
    s4next p 4 59 = 0 ∧ 1 / 50 < s4next p 244 139 :=
  ⟨fun t => current_sSum_eq p t, survival_eq p, s4next_zero p,
    s4next_gt hpl hpu⟩

#print axioms separating_completions

end CollatzConjecture.SeparatingCompletions
