import Collatz.Community.Ledger.FirstLandingPotential

/-!
# Affine windows for finite inverse shortcut trees

The finite geometry step of n-f8824df860. Coordinates are the odd count,
total shortcut length, and label, so revisits at different lengths are distinct.

* Pruned.to_cut recovers the variation sum with exact multiplicities.
* Pruned.window bounds the affine intercept using only the clock bound
  and a minimum height at every prefix.
* Pruned.mass_le, Pruned.reciprocal_le and Pruned.card_of_legs give bounds
  independent of the maximum length. The unit floor and the mean variation
  estimate for the ledger rows remain explicit hypotheses.
-/

namespace CollatzConjecture.FirstLandingPotential

open Finset StoppingTableCancellation

noncomputable section

/-- The weight of a clock with `p.1` odd shortcuts among `p.2` shortcuts. -/
def clockWeight (p : ℕ × ℕ) : ℝ := (3 : ℝ)^p.1 / 2^p.2

theorem clockWeight_pos (p : ℕ × ℕ) : 0 < clockWeight p :=
  show 0 < (3 : ℝ)^p.1 / 2^p.2 from by positivity

private theorem clock_gap (q d s t : ℕ)
    (hs : clockWeight (d, s) * 4^q ≤ 1)
    (ht : 1 < clockWeight (d, t) * 4^(q+1)) : t < s+2 := by
  by_contra! hst
  rw [clockWeight, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), one_mul] at ht
  rw [clockWeight, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul] at hs
  exact (not_le_of_gt ht) (calc
    (3 : ℝ)^d * 4^(q+1) = ((3 : ℝ)^d * 4^q) * 4 := by rw [pow_succ, mul_assoc]
    _ ≤ (2 : ℝ)^s * 4 := mul_le_mul_of_nonneg_right hs (by norm_num)
    _ = (2 : ℝ)^(s+2) := by norm_num [pow_add (2 : ℝ) s 2]
    _ ≤ (2 : ℝ)^t := pow_le_pow_right₀ (by norm_num) hst)

/-- Fixing the odd count and the length parity leaves at most one clock in
a band of weight ratio four. -/
theorem clock_count (q D : ℕ) (G : Finset (ℕ × ℕ))
    (depth : ∀ p ∈ G, p.1 < D)
    (band : ∀ p ∈ G, 1 < clockWeight p * 4^(q+1) ∧ clockWeight p * 4^q ≤ 1) :
    G.card ≤ 2*D := by
  calc
    G.card ≤ (range D ×ˢ range 2).card :=
      card_le_card_of_injOn
        (fun p : ℕ × ℕ => (p.1, p.2 % 2))
        (fun p hp => mem_product.mpr
          ⟨mem_range.mpr (depth p hp), mem_range.mpr (Nat.mod_lt _ (by decide))⟩) ?_
    _ = 2*D := by simp [Nat.mul_comm]
  rintro ⟨d, s⟩ hs ⟨e, t⟩ ht h
  obtain rfl : e = d := (congrArg Prod.fst h).symm
  exact
    have hst := clock_gap q e s t (band (e, s) hs).2 (band (e, t) ht).1
    have hts := clock_gap q e t s (band (e, t) ht).2 (band (e, s) hs).1
    have hParity : s % 2 = t % 2 := congrArg Prod.snd h
    Prod.ext rfl (show s = t from by omega)

/-- In a fixed affine window, one residue contributes at most the width
plus one weighted period after normalization by the modulus. -/
theorem affine_pack (q : ℕ) (Y : Finset ℕ) (w V M : ℝ) (hw : 0 < w) (hM : 0 ≤ M)
    (small : w * 4^q ≤ 1) (window : ∀ y ∈ Y, V - M ≤ w * y ∧ w * y ≤ V) (r : ℕ) :
    w * ((Y.filter (fun y => y % 3^(q+1) = r)).card : ℝ) ≤ (M+3) / (3:ℝ)^(q+1) := by
  let p : ℕ := 3^(q+1)
  let S := Y.filter (fun y => y % p = r)
  apply (le_div_iff₀ (pow_pos (by norm_num : (0:ℝ) < 3) (q+1))).2
  suffices w * (S.card : ℝ) * (p : ℝ) ≤ M + 3 by simpa [S, p] using this
  by_cases hS : S.Nonempty
  case neg =>
    simpa [not_nonempty_iff_eq_empty.mp hS] using (show 0 ≤ M + 3 from by linarith only [hM])
  let a := S.min' hS
  let b := S.max' hS
  have ha : a ∈ S := min'_mem S hS
  have hb : b ∈ S := max'_mem S hS
  have residue (y : ℕ) (hy : y ∈ S) : p * (y / p) + r = y := by
    simpa only [(mem_filter.mp hy).2] using Nat.div_add_mod y p
  have count : S.card ≤ (Icc (a / p) (b / p)).card :=
    card_le_card_of_injOn (fun y => y / p)
      (fun y hy => mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le S y hy),
        Nat.div_le_div_right (le_max' S y hy)⟩)
      (fun y hy z hz h => (residue y hy).symm.trans
        ((congrArg (fun n : ℕ => p * n + r) h).trans (residue z hz)))
  rw [Nat.card_Icc] at count
  have ends : a / p ≤ b / p := Nat.div_le_div_right (le_max' S a ha)
  have countNat : S.card + a / p ≤ b / p + 1 := by omega
  have countReal : (S.card : ℝ) + (↑(a / p) : ℝ) ≤ (↑(b / p) : ℝ) + 1 := by
    exact_mod_cast countNat
  have p_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have scaled := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr countReal)
    (mul_nonneg hw.le p_nonneg)
  have scaled_residue (y : ℕ) (hy : y ∈ S) :
      w * ((p : ℝ) * (↑(y / p) : ℝ) + r) = w * y :=
    congrArg (w * ·) (by exact_mod_cast residue y hy)
  have hpow : (3 : ℝ)^q ≤ 4^q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
  have period : w * (p : ℝ) ≤ 3 := calc
    _ = (w * (3 : ℝ)^q) * 3 := by simp [p, pow_succ, mul_assoc]
    _ ≤ 1 * 3 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow hw.le).trans small) (by norm_num)
    _ = _ := one_mul 3
  nlinarith only [scaled, scaled_residue a ha, scaled_residue b hb, period,
    (window a (mem_filter.mp ha).1).1, (window b (mem_filter.mp hb).1).2]

/-- A reciprocal fourth power is bounded by a telescoping difference. -/
private theorem sixth_le_telescope (x C : ℝ) (hx : 1 ≤ x) (hC : 0 ≤ C) :
    x ^ 2 * (C / x ^ 6) ≤ 2 * C * (1 / x - 1 / (x + 1)) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hscale : x + 1 ≤ 2 * x := by linarith
  have hden : x * (x + 1) ≤ 2 * x ^ 4 := calc
    _ ≤ x * (2 * x) := mul_le_mul_of_nonneg_left hscale hx_pos.le
    _ = 2 * x ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by norm_num)
  calc
    _ = C * (1 / x ^ 4) := by field_simp
    _ ≤ C * (2 / (x * (x + 1))) :=
      mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ (by positivity) (by positivity)).2
          (by simpa only [one_mul] using hden))
        hC
    _ = _ := by
      field_simp
      ring

/-- After paying the quadratic clock count, sixth-power mixing has a uniform finite cost. -/
theorem sixth_sum (Q : Finset ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (∑ q ∈ Q, (q + 1 : ℝ) ^ 2 * (C / (q + 1 : ℝ) ^ 6)) ≤ 2 * C := by
  let N := Q.sup id + 1
  let f (q : ℕ) : ℝ := 1 / (q + 1 : ℝ)
  have hQ : Q ⊆ range N := fun q hq =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hq))
  have hpoint (q : ℕ) :
      (q + 1 : ℝ) ^ 2 * (C / (q + 1 : ℝ) ^ 6) ≤ 2 * C * (f q - f (q + 1)) := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using
      sixth_le_telescope (q + 1 : ℝ) C (le_add_of_nonneg_left (Nat.cast_nonneg q)) hC
  have htail : 0 ≤ f N := by
    unfold f
    positivity
  have hfinal : f 0 - f N ≤ 1 := by
    simpa only [f, Nat.cast_zero, zero_add, div_one] using sub_le_self (1 : ℝ) htail
  calc
    _ ≤ ∑ q ∈ range N, (q + 1 : ℝ) ^ 2 * (C / (q + 1 : ℝ) ^ 6) :=
      sum_le_sum_of_subset_of_nonneg hQ (fun q _ _ => by positivity)
    _ ≤ ∑ q ∈ range N, 2 * C * (f q - f (q + 1)) :=
      sum_le_sum (fun q _ => hpoint q)
    _ = 2 * C * (f 0 - f N) := by rw [← mul_sum, sum_range_sub']
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hfinal

private theorem level_exists (p : ℕ × ℕ) :
    ∃ q : ℕ, 1 < clockWeight p * 4^(q+1) := by
  refine ⟨p.2, ?_⟩
  rw [clockWeight, div_mul_eq_mul_div, one_lt_div (by positivity : (0:ℝ) < 2^p.2)]
  have h : (2:ℝ)^p.2 ≤ 4^p.2 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : (1:ℝ) ≤ 3^p.1 := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  nlinarith [show 0 < (4:ℝ)^p.2 by positivity]

/-- The first inverse weight band with strict upper endpoint for 1/ω.
For weights at most one this is floor(log₄(1/ω)). -/
def clockLevel (p : ℕ × ℕ) : ℕ := Nat.find (level_exists p)

theorem clockLevel_le (p : ℕ × ℕ) (k : ℕ) :
    clockLevel p ≤ k ↔ 1 < clockWeight p * 4^(k+1) := by
  constructor
  intro h
  exact lt_of_lt_of_le (Nat.find_spec (level_exists p)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h 1)) (clockWeight_pos p).le)
  exact fun h => Nat.find_min' (level_exists p) h

theorem clock_band (p : ℕ × ℕ) (h : clockWeight p ≤ 1) :
    1 < clockWeight p * 4^(clockLevel p+1) ∧ clockWeight p * 4^clockLevel p ≤ 1 := by
  refine ⟨(clockLevel_le p _).mp le_rfl, ?_⟩
  cases he : clockLevel p
  simpa using h
  rename_i n
  exact le_of_not_gt (fun ht => (Nat.not_succ_le_self n) (he.ge.trans ((clockLevel_le p n).mpr ht)))

private theorem level_shift {p z : ℕ × ℕ}
    (h₁ : clockWeight z ≤ clockWeight p) (h₂ : clockWeight p ≤ 4 * clockWeight z) :
    clockLevel z = clockLevel p ∨ clockLevel z = clockLevel p + 1 := by
  have ha := (clockLevel_le p (clockLevel z)).mpr (lt_of_lt_of_le
    ((clockLevel_le z _).mp le_rfl) (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  have hb := (clockLevel_le p _).mp le_rfl
  have hc : clockLevel z ≤ clockLevel p + 1 := (clockLevel_le z _).mpr (by
    rw [pow_succ (4:ℝ) (clockLevel p+1)]; linarith only [hb,
      mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (4:ℝ)^(clockLevel p+1))])
  omega

abbrev Vertex := (ℕ × ℕ) × ℕ

def leftClock (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2 + 1)
def rightClock (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, p.2 + 1)

theorem left_weight (p : ℕ × ℕ) :
    clockWeight (leftClock p) = clockWeight p * (1/2) := by
  simp only [leftClock, clockWeight, pow_succ]
  ring

theorem right_weight (p : ℕ × ℕ) :
    clockWeight (rightClock p) = clockWeight p * (3/2) := by
  simp only [rightClock, clockWeight, pow_succ]
  ring

theorem left_level (p : ℕ × ℕ) :
    clockLevel (leftClock p) = clockLevel p ∨ clockLevel (leftClock p) = clockLevel p + 1 := by
  apply level_shift <;> rw [left_weight] <;> linarith [clockWeight_pos p]

theorem right_level (p : ℕ × ℕ) :
    clockLevel p = clockLevel (rightClock p) ∨ clockLevel p = clockLevel (rightClock p) + 1 := by
  apply level_shift <;> rw [right_weight] <;> linarith [clockWeight_pos p]

/-- A finite tree of inverse shortcuts, with a set of visited occurrences
and a set of selected leaves. Illegal odd edges must have empty subtrees.
No disjointness or multiplicity condition is imposed on the sets. -/
inductive Pruned : (ℕ × ℕ) → ℕ → Finset Vertex → Finset Vertex → Prop
  | skip (p y) : Pruned p y ∅ ∅
  | keep (p y) (unit : y % 3 ≠ 0) : Pruned p y {(p,y)} {(p,y)}
  | join {p y E O A B}
      (legal : y % 3 = 2 ∨ O = ∅)
      (left : Pruned (leftClock p) (2*y) E A)
      (right : Pruned (rightClock p) ((2*y-1)/3) O B) :
      Pruned p y (insert (p,y) (E ∪ O)) (A ∪ B)

variable {p : ℕ × ℕ} {y : ℕ} {N L : Finset Vertex}

theorem Pruned.subset (t : Pruned p y N L) : L ⊆ N := by
  induction t
  exact Subset.rfl
  exact Subset.rfl
  rename_i p y E O A B legal lt rt ih₁ ih₂
  exact Subset.trans (union_subset_union ih₁ ih₂) (subset_insert _ _)

/-- The integer label of a descendant determines its ancestor at each
earlier shortcut clock, even on a branch that revisits a label. -/
theorem Pruned.reaches (t : Pruned p y N L) :
    ∀ x ∈ N, p.2 ≤ x.1.2 ∧ shortcutStep^[x.1.2-p.2] x.2 = y := by
  induction t
  simp
  simp
  rename_i p y E O A B legal lt rt ih₁ ih₂
  intro x hx
  rcases mem_insert.mp hx with rfl | h
  simp
  rcases mem_union.mp h with he | ho
  obtain ⟨hd, hr⟩ := ih₁ x he
  simp only [leftClock] at hd hr
  refine ⟨by omega, ?_⟩
  rw [show x.1.2-p.2 = x.1.2-(p.2+1)+1 by omega, Function.iterate_succ_apply', hr]
  simp [shortcutStep]
  obtain ⟨hd, hr⟩ := ih₂ x ho
  have hy : y % 3 = 2 := legal.resolve_right (nonempty_iff_ne_empty.mp ⟨x, ho⟩)
  simp only [rightClock] at hd hr
  refine ⟨by omega, ?_⟩
  rw [show x.1.2-p.2 = x.1.2-(p.2+1)+1 by omega, Function.iterate_succ_apply', hr]
  simp only [shortcutStep, Nat.even_iff]
  split <;> omega

private theorem separated {E O A B : Finset Vertex}
    (legal : y % 3 = 2 ∨ O = ∅)
    (lt : Pruned (leftClock p) (2*y) E A)
    (rt : Pruned (rightClock p) ((2*y-1)/3) O B) :
    (p,y) ∉ E ∪ O ∧ Disjoint E O := by
  constructor
  intro h
  rcases mem_union.mp h with he | ho
  have h := (lt.reaches _ he).1
  exact Nat.not_succ_le_self _ h
  exact Nat.not_succ_le_self _ (rt.reaches _ ho).1
  apply disjoint_left.mpr
  intro x he ho
  have hy := legal.resolve_right (nonempty_iff_ne_empty.mp ⟨x, ho⟩)
  have heq := (lt.reaches _ he).2.symm.trans (rt.reaches _ ho).2
  omega

/-- Contribution of one occurrence to the total weighted variation. -/
def toll (x : Vertex) : ℝ := clockWeight x.1 * variation (clockLevel x.1) x.2

/-- Integer labels at a fixed pair of clocks. -/
def labels (N : Finset Vertex) (p : ℕ × ℕ) : Finset ℕ :=
  (N.filter fun x => x.1 = p).image Prod.snd

theorem labels_mem {z : ℕ} (h : z ∈ labels N p) : (p,z) ∈ N := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp h
  obtain ⟨hn, rfl⟩ := mem_filter.mp hx
  exact hn

theorem sum_toll (N : Finset Vertex) :
    ∑ x ∈ N, toll x =
      ∑ p ∈ N.image Prod.fst, clockWeight p *
        ∑ y ∈ labels N p, variation (clockLevel p) y := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst)
    (fun x hx => mem_image_of_mem Prod.fst hx : ∀ x ∈ N, x.1 ∈ N.image Prod.fst) toll]
  apply sum_congr rfl
  intro p _
  have hinj : Set.InjOn Prod.snd (↑(N.filter fun x => x.1 = p) : Set Vertex) :=
    fun x hx z hz h => Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) h
  rw [labels, sum_image hinj, mul_sum]
  apply sum_congr rfl
  intro x hx
  simp only [toll, (mem_filter.mp hx).2]

/-- Both coordinates of the earlier cut certificate are recovered from
finite sums. The mass uses the actual selected leaves, and each vertex
is charged exactly once in the variation sum. -/
theorem Pruned.to_cut (t : Pruned p y N L) :
    ∃ a d : ℝ, Cut y (clockLevel p) a d ∧
      clockWeight p * a = ∑ x ∈ L, clockWeight x.1 ∧
      clockWeight p * d = ∑ x ∈ N, toll x := by
  induction t
  rename_i p y
  exact ⟨0, 0, Cut.skip _ _, by simp, by simp⟩
  rename_i p y hu
  exact ⟨1, _, Cut.keep _ _ hu, by simp, by simp [toll]⟩
  rename_i p y E O A B legal lt rt ih₁ ih₂
  obtain ⟨a, d, he, ha, hd⟩ := ih₁
  obtain ⟨b, f, ho, hb, hf⟩ := ih₂
  obtain ⟨fresh, sep⟩ := separated legal lt rt
  have hA := sep.mono lt.subset rt.subset
  have hs : ∀ z : ℝ, (O = ∅ → clockWeight (rightClock p) * z = 0) →
      clockWeight p * (oddWeight y * z) = clockWeight (rightClock p) * z := by
    intro z hz
    unfold oddWeight
    split
    rw [right_weight, mul_assoc]
    rw [hz (legal.resolve_left (by assumption)), zero_mul, mul_zero]
  have h₁ := hs b (fun e => by
    have hb0 : B = ∅ := Subset.antisymm (rt.subset.trans (le_of_eq e)) (empty_subset _)
    rw [hb, hb0, sum_empty])
  have h₂ := hs f (fun e => by rw [hf, e, sum_empty])
  rw [left_weight] at ha hd
  refine ⟨_, _, Cut.join (left_level p) (right_level p) he ho, ?_, ?_⟩
  rw [sum_union hA, mul_add, h₁, hb, ← mul_assoc, ha]
  rw [sum_insert fresh, sum_union sep, mul_add, mul_add, h₂, hf, ← mul_assoc _ (1/2:ℝ) d, hd]
  exact add_assoc _ _ _

/-- The affine intercept on every inverse prefix is nonnegative. -/
theorem Pruned.ceiling (t : Pruned p y N L) :
    ∀ x ∈ N, clockWeight x.1 * x.2 ≤ clockWeight p * y := by
  induction t
  simp
  simp
  rename_i p y E O A B legal lt rt ih₁ ih₂
  intro x hx
  rcases mem_insert.mp hx with rfl | h
  exact le_rfl
  rcases mem_union.mp h with he | ho
  apply (ih₁ x he).trans
  rw [left_weight, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)
  apply (ih₂ x ho).trans
  rw [right_weight, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (clockWeight_pos p).le
  have h : 3 * ((2*y-1)/3) ≤ 2*y := by omega
  have hh : 3 * (↑((2*y-1)/3) : ℝ) ≤ 2 * (y:ℝ) := by exact_mod_cast h
  linarith only [hh]

/-- The whole variation sum, with no clock cover or residue multiplicity
hypothesis. The caller supplies the geometric bounds on individual prefixes. -/
theorem sum_toll_le (N : Finset Vertex) (V M C : ℝ) (D : ℕ)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (small : ∀ x ∈ N, clockWeight x.1 ≤ 1)
    (depth : ∀ x ∈ N, x.1.1 < D * (clockLevel x.1 + 1)^2)
    (window : ∀ x ∈ N, V - M ≤ clockWeight x.1 * x.2 ∧ clockWeight x.1 * x.2 ≤ V)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6)) :
    ∑ x ∈ N, toll x ≤ 4 * D * (M+3) * C := by
  let I := N.image Prod.fst
  let Q := I.image clockLevel
  have hq : ∀ p ∈ I, clockLevel p ∈ Q := fun p hp => mem_image_of_mem _ hp
  rw [sum_toll, ← sum_fiberwise_of_maps_to hq]
  refine le_trans (b := 2 * (D:ℝ) * (M+3) * ∑ q ∈ Q, (q+1:ℝ)^2 * (C / (q+1:ℝ)^6)) ?_ ?_
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  let G := I.filter fun p => clockLevel p = q
  have hd : ∀ p ∈ G, p.1 < D * (q+1)^2 := by
    intro p hp
    obtain ⟨hi, rfl⟩ := mem_filter.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact depth x hx
  have hb : ∀ p ∈ G, 1 < clockWeight p * 4^(q+1) ∧ clockWeight p * 4^q ≤ 1 := by
    intro p hp
    obtain ⟨hi, rfl⟩ := mem_filter.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact clock_band _ (small x hx)
  have hc : (G.card : ℝ) ≤ 2 * ((D:ℝ) * (q+1:ℝ)^2) := by
    exact_mod_cast clock_count q _ G hd hb
  refine le_trans (b := ∑ _p ∈ G, (M+3) * (C / (q+1:ℝ)^6)) ?_ ?_
  apply sum_le_sum
  intro p hp
  rw [show clockLevel p = q from (mem_filter.mp hp).2]
  refine group_le q (labels N p) _ _ _ (by positivity) ?_ (mix q)
  intro r _
  exact affine_pack q _ _ V M (clockWeight_pos p) hM (hb p hp).2
    (fun _ hy => window _ (labels_mem hy)) r
  rw [sum_const, nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (M+3) * (C / (q+1:ℝ)^6)))
  exact le_of_eq (by ring)
  apply le_trans (mul_le_mul_of_nonneg_left (sixth_sum Q C hC) (by positivity : 0 ≤ 2 * (D:ℝ) * (M+3)))
  exact le_of_eq (by ring)

theorem Pruned.weight_le_one {v : ℕ} (t : Pruned (0,0) v N L)
    (hv : 0 < v) (height : ∀ x ∈ N, v ≤ x.2) :
    ∀ x ∈ N, clockWeight x.1 ≤ 1 := by
  have upper := t.ceiling
  rw [show clockWeight (0,0) = 1 by norm_num [clockWeight], one_mul] at upper
  intro x hx
  have he : (v:ℝ) ≤ x.2 := by exact_mod_cast height x hx
  exact le_of_mul_le_mul_right ((upper x hx).trans (by simpa using he))
    (by exact_mod_cast (hv.trans_le (height x hx)) : (0:ℝ) < x.2)

/-- A uniform finite mass bound, allowing arbitrary maximum path length.
The row floor and the sixth-power marginal estimate use the unrestricted
ledger row R. The geometric inputs concern individual prefixes only. -/
theorem Pruned.mass_of_window {v D : ℕ} {c C M : ℝ}
    (t : Pruned (0,0) v N L) (hv : 0 < v) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (height : ∀ x ∈ N, v ≤ x.2)
    (depth : ∀ x ∈ N, x.1.1 < D * (clockLevel x.1 + 1)^2)
    (lower : ∀ x ∈ N, (v:ℝ) - M ≤ clockWeight x.1 * x.2)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ R q y)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6)) :
    c * ∑ x ∈ L, clockWeight x.1 ≤ 1 + 8 * D * (M+3) * C := by
  have hw : clockWeight (0,0) = 1 := by norm_num [clockWeight]
  have hq : clockLevel (0,0) = 0 := Nat.eq_zero_of_le_zero ((clockLevel_le _ _).mpr (by norm_num [hw]))
  have upper := t.ceiling
  rw [hw, one_mul] at upper
  have small := t.weight_le_one hv height
  have hs := sum_toll_le N v M C D hM hC small depth (fun x hx => ⟨lower x hx, upper x hx⟩) mix
  obtain ⟨a, d, cut, ha, hd⟩ := t.to_cut
  rw [hw, one_mul] at ha hd
  rw [hq] at cut
  have hh := cut.bound floorRow 0 (.inl rfl)
  rw [ha, hd, R] at hh
  linarith only [hh, hs]

/-- The intercept allowed after a given number of odd shortcuts. -/
def allowance (D d : ℕ) : ℝ := 3 * (D : ℝ) * d / ((D : ℝ) + d)

private theorem dyadic_clock_bound (q : ℕ) : 1 + (q + 1 : ℝ) ^ 2 ≤ 3 * 2 ^ q := by
  cases q with
  | zero => norm_num
  | succ q =>
    induction q with
    | zero => norm_num
    | succ q ih =>
      push_cast at ih ⊢
      rw [pow_succ (2 : ℝ) (q + 1)]
      nlinarith only [ih, sq_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) q]

/-- The allowance increment covers the intercept change at an odd shortcut. -/
theorem allowance_step (D d q : ℕ) (w : ℝ) (hD : 0 < D) (hw : 0 < w)
    (hs : w * 4 ^ q ≤ 1) (hd : d + 1 < D * (q + 1) ^ 2) :
    allowance D d + w / 3 ≤ allowance D (d + 1) := by
  have hD_real : 0 < (D : ℝ) := by exact_mod_cast hD
  have hd_real : (d : ℝ) + 1 ≤ (D : ℝ) * (q + 1 : ℝ) ^ 2 := by exact_mod_cast hd.le
  have hsum : (D : ℝ) + d + 1 ≤ 3 * (D : ℝ) * 2 ^ q := calc
    _ ≤ (D : ℝ) * (1 + (q + 1 : ℝ) ^ 2) := by linarith only [hd_real]
    _ ≤ (D : ℝ) * (3 * 2 ^ q) :=
      mul_le_mul_of_nonneg_left (dyadic_clock_bound q) hD_real.le
    _ = _ := by ring
  have hbase : (D : ℝ) + d ≤ 3 * (D : ℝ) * 2 ^ q :=
    (le_add_of_nonneg_right zero_le_one).trans hsum
  have hpow : ((2 : ℝ) ^ q) ^ 2 = 4 ^ q := by
    rw [← pow_mul, Nat.mul_comm q 2, pow_mul]
    norm_num
  have hprod : w * (((D : ℝ) + d) * ((D : ℝ) + d + 1)) ≤ 9 * (D : ℝ) ^ 2 := calc
    _ ≤ w * (3 * (D : ℝ) * 2 ^ q) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using mul_le_mul hbase hsum (by positivity) (by positivity))
        hw.le
    _ = 9 * (D : ℝ) ^ 2 * (w * 4 ^ q) := by
      rw [mul_pow, hpow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs
  have hdiff : allowance D (d + 1) - allowance D d =
      3 * (D : ℝ) ^ 2 / (((D : ℝ) + d) * ((D : ℝ) + d + 1)) := by
    simp only [allowance, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [add_comm, ← le_sub_iff_add_le, hdiff]
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
  nlinarith only [hprod]

/-- The allowance is uniformly bounded in the odd shortcut count. -/
theorem allowance_le (D d : ℕ) (hD : 0 < D) : allowance D d ≤ 3 * (D : ℝ) := by
  have hD_real : 0 < (D : ℝ) := by exact_mod_cast hD
  unfold allowance
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [sq_nonneg (D : ℝ)]

theorem Pruned.top (t : Pruned p y N L) (h : N.Nonempty) : (p,y) ∈ N := by
  induction t
  simp at h
  simp
  simp

/-- Distribute an allowance for affine errors over the odd edges.
An increase from d to d+1 costs exactly one third of the child weight. -/
theorem Pruned.affine_budget {D : ℕ} (t : Pruned p y N L) (hD : 0 < D)
    (small : ∀ x ∈ N, clockWeight x.1 ≤ 1)
    (depth : ∀ x ∈ N, x.1.1 < D * (clockLevel x.1 + 1)^2) :
    ∀ x ∈ N, clockWeight p * y + allowance D p.1 ≤
      clockWeight x.1 * x.2 + allowance D x.1.1 := by
  induction t
  simp
  simp
  rename_i p y E O A B legal lt rt ih₁ ih₂
  intro x hx
  rcases mem_insert.mp hx with rfl | h
  exact le_rfl
  rcases mem_union.mp h with he | ho
  have sub : E ⊆ insert (p,y) (E ∪ O) := subset_union_left.trans (subset_insert _ _)
  apply le_trans _ (ih₁ (fun z hz => small z (sub hz)) (fun z hz => depth z (sub hz)) x he)
  rw [left_weight, Nat.cast_mul, Nat.cast_ofNat, show (leftClock p).1 = p.1 from rfl]
  exact le_of_eq (by ring)
  have sub : O ⊆ insert (p,y) (E ∪ O) := subset_union_right.trans (subset_insert _ _)
  apply le_trans _ (ih₂ (fun z hz => small z (sub hz)) (fun z hz => depth z (sub hz)) x ho)
  have hr := sub (rt.top ⟨x, ho⟩)
  have hy := legal.resolve_right (nonempty_iff_ne_empty.mp ⟨x, ho⟩)
  have step := allowance_step D p.1 (clockLevel (rightClock p)) (clockWeight (rightClock p)) hD
    (clockWeight_pos _) (clock_band _ (small _ hr)).2 (depth _ hr)
  have he : 3 * (↑((2*y-1)/3) : ℝ) + 1 = 2 * (y:ℝ) := by
    exact_mod_cast (show 3 * ((2*y-1)/3) + 1 = 2*y by omega)
  rw [right_weight] at step ⊢
  rw [show (rightClock p).1 = p.1 + 1 from rfl]
  linarith only [step, congrArg (clockWeight p * ·) he]

variable {v D : ℕ} {c C : ℝ}

theorem Pruned.window (t : Pruned (0,0) v N L) (hv : 0 < v) (hD : 0 < D)
    (height : ∀ x ∈ N, v ≤ x.2)
    (depth : ∀ x ∈ N, x.1.1 < D * (clockLevel x.1 + 1)^2) :
    ∀ x ∈ N, (v:ℝ) - 3 * D ≤ clockWeight x.1 * x.2 := by
  have small := t.weight_le_one hv height
  intro x hx
  have h := t.affine_budget hD small depth x hx
  rw [show clockWeight (0,0) = 1 by norm_num [clockWeight], one_mul,
    show allowance D 0 = 0 by simp [allowance]] at h
  linarith only [h, allowance_le D x.1.1 hD]

/-- Uniform leaf mass under the two analytic row bounds, a minimum label
and an odd-count bound on prefixes. There is no upper bound on the number
of dyadic bands used. -/
theorem Pruned.mass_le (t : Pruned (0,0) v N L)
    (hv : 0 < v) (hD : 0 < D) (hC : 0 ≤ C)
    (height : ∀ x ∈ N, v ≤ x.2)
    (depth : ∀ x ∈ N, x.1.1 < D * (clockLevel x.1 + 1)^2)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ R q y)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6)) :
    c * ∑ x ∈ L, clockWeight x.1 ≤ 1 + 24 * D * ((D:ℝ)+1) * C := by
  have h := t.mass_of_window hv (by positivity : 0 ≤ 3 * (D:ℝ)) hC height depth
    (t.window hv hD height depth) floorRow mix
  linarith only [h]

/-- A bound on the number of selected occurrences with labels at most H.
This gives a nontrivial bound when v > 3D and the row floor is positive. -/
theorem Pruned.card_le (t : Pruned (0,0) v N L)
    (hv : 0 < v) (hD : 0 < D) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (height : ∀ x ∈ N, v ≤ x.2)
    (depth : ∀ x ∈ N, x.1.1 < D * (clockLevel x.1 + 1)^2)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ R q y)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6))
    (H : ℝ) (hH : 0 ≤ H) (cap : ∀ x ∈ L, (x.2:ℝ) ≤ H) :
    c * ((v:ℝ) - 3 * D) * L.card ≤ H * (1 + 24 * D * ((D:ℝ)+1) * C) := by
  have bound : ∑ _x ∈ L, ((v:ℝ) - 3 * D) ≤ ∑ x ∈ L, clockWeight x.1 * H :=
    sum_le_sum (fun x hx => (t.window hv hD height depth x (t.subset hx)).trans
      (mul_le_mul_of_nonneg_left (cap x hx) (clockWeight_pos _).le))
  rw [sum_const, nsmul_eq_mul, ← sum_mul] at bound
  have mass := t.mass_le hv hD hC height depth floorRow mix
  linarith only [mul_le_mul_of_nonneg_left bound hc, mul_le_mul_of_nonneg_left mass hH]

/-- The two clocks record consistent lengths throughout the tree. -/
theorem Pruned.ordered (t : Pruned p y N L) (h : p.1 ≤ p.2) :
    ∀ x ∈ N, x.1.1 ≤ x.1.2 := by
  induction t
  simp
  simpa using h
  rename_i p y E O A B legal lt rt ih₁ ih₂
  intro x hx
  rcases mem_insert.mp hx with rfl | hmem
  exact h
  exact (mem_union.mp hmem).elim (ih₁ (Nat.le_succ_of_le h) x) (ih₂ (Nat.succ_le_succ h) x)

/-- A reversal of leg j sits above the indicated dyadic threshold.
The extra seven shortcuts accommodate the final unit extensions.
These are pointwise conditions on integer labels and lengths. -/
def LegBound (v M : ℕ) (N : Finset Vertex) : Prop :=
  ∀ x ∈ N, ∃ j : ℕ, 2^(j-2)*v ≤ x.2 ∧ 3*x.1.2 ≤ 4*j*(M+j+1)+21

/-- A leg witness supplies both geometric hypotheses at every prefix. -/
theorem Pruned.of_legs {M : ℕ} (t : Pruned (0,0) v N L)
    (hv : 0 < v) (legs : LegBound v M N) :
    (∀ x ∈ N, v ≤ x.2) ∧
      ∀ x ∈ N, x.1.1 < (4*M+24)*(clockLevel x.1+1)^2 := by
  constructor
  intro x hx
  obtain ⟨j, hj, _⟩ := legs x hx
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(j-2))).trans hj
  intro x hx
  obtain ⟨j, hj, hs⟩ := legs x hx
  let q := clockLevel x.1
  have hpow : (2:ℝ)^(j-2) * (v:ℝ) ≤ x.2 := by exact_mod_cast hj
  have hu := t.ceiling x hx
  rw [show clockWeight (0,0) = 1 by norm_num [clockWeight], one_mul] at hu
  have hw : clockWeight x.1 * (2:ℝ)^(j-2) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < v by exact_mod_cast hv)
    rw [mul_assoc, one_mul]
    exact (mul_le_mul_of_nonneg_left hpow (clockWeight_pos _).le).trans hu
  have hlt : (2:ℝ)^(j-2) < 4^(q+1) := lt_of_mul_lt_mul_left
    (lt_of_le_of_lt hw ((clockLevel_le x.1 q).mp le_rfl)) (clockWeight_pos _).le
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul] at hlt
  have hjq : j-2 < 2*(q+1) := lt_of_not_ge (fun h =>
    (not_le_of_gt hlt) (pow_le_pow_right₀ (by norm_num) h))
  have h₁ : j ≤ 3*(q+1) := by omega
  have h₂ : M+j+1 ≤ (M+4)*(q+1) := by nlinarith
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h₁) h₂
  change x.1.1 < (4*M+24)*(q+1)^2
  nlinarith [t.ordered le_rfl x hx]

/-- The reciprocal mass version applies to leaves at unrelated heights,
as used for incomparable first contacts in n-f2cdd0896e. -/
theorem Pruned.reciprocal_le (t : Pruned (0,0) v N L)
    (hv : 0 < v) (hD : 0 < D) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (height : ∀ x ∈ N, v ≤ x.2)
    (depth : ∀ x ∈ N, x.1.1 < D * (clockLevel x.1 + 1)^2)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ R q y)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6)) :
    c * ((v:ℝ) - 3 * D) * ∑ x ∈ L, (x.2:ℝ)⁻¹ ≤ 1 + 24 * D * ((D:ℝ)+1) * C := by
  apply le_trans _ (t.mass_le hv hD hC height depth floorRow mix)
  rw [mul_assoc, mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  apply sum_le_sum
  intro x hx
  have hx' := t.subset hx
  have hpos : (0:ℝ) < x.2 := by exact_mod_cast hv.trans_le (height x hx')
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  exact t.window hv hD height depth x hx'

/-- Per-label counting bound for a pruned cut with the leg geometry
of n-f8824df860. The leg hypotheses involve integer clocks and
labels. Constructing this cut from a sample is a separate step. -/
theorem Pruned.card_of_legs {M : ℕ} (t : Pruned (0,0) v N L)
    (hv : 0 < v) (legs : LegBound v M N) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (floorRow : ∀ q y, y % 3 ≠ 0 → c ≤ R q y)
    (mix : ∀ q : ℕ, ∑ r ∈ range (3^(q+1)), variation q r ≤
      (3:ℝ)^(q+1) * (C / (q+1:ℝ)^6))
    (H : ℝ) (hH : 0 ≤ H) (cap : ∀ x ∈ L, (x.2:ℝ) ≤ H) :
    c * ((v:ℝ) - (12 * M + 72)) * L.card ≤
      H * (1 + 24 * (4 * M + 24) * (4 * M + 25) * C) := by
  obtain ⟨height, depth⟩ := t.of_legs hv legs
  have h := t.card_le hv (by omega : 0 < 4*M+24) hC hc height depth floorRow mix H hH cap
  push_cast at h
  linarith only [h]

#print axioms clock_count
#print axioms affine_pack
#print axioms sixth_sum
#print axioms Pruned.to_cut
#print axioms sum_toll_le
#print axioms allowance_step
#print axioms Pruned.window
#print axioms Pruned.mass_le
#print axioms Pruned.card_le
#print axioms Pruned.reciprocal_le
#print axioms Pruned.of_legs
#print axioms Pruned.card_of_legs

end

end CollatzConjecture.FirstLandingPotential
