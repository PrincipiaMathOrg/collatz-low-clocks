import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Infix
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Tilted count for prefix-free D/I words

Kraft-type inequality with weights `1/4` for the letter `D` and `3/4` for the letter `I`.
-/

namespace CollatzConjecture
namespace PrefixFreeTiltedCount

/-- The two-letter alphabet of the D/I grammar. -/
inductive Letter where
  | D : Letter
  | I : Letter
  deriving DecidableEq, Repr

/-- `F` is prefix-free: no member is a proper prefix of another member. -/
def PrefixFree (F : Finset (List Letter)) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, u <+: v → u = v

/-- The tilted weight of a single letter: `1/4` for `D`, `3/4` for `I`. -/
def lw : Letter → ℚ
  | Letter.D => 1 / 4
  | Letter.I => 3 / 4

/-- The tilted weight of a word. -/
def weight (w : List Letter) : ℚ :=
  (1 / 4 : ℚ) ^ (w.count Letter.D) * (3 / 4 : ℚ) ^ (w.count Letter.I)

private theorem weight_pos (w : List Letter) : 0 < weight w := by
  unfold weight; positivity

private theorem weight_nonneg (w : List Letter) : 0 ≤ weight w := (weight_pos w).le

private theorem weight_nil : weight [] = 1 := by simp [weight]

private theorem weight_cons (a : Letter) (t : List Letter) :
    weight (a :: t) = lw a * weight t := by
  cases a <;> simp [weight, lw] <;> ring

private theorem count_add_count (w : List Letter) :
    w.count Letter.D + w.count Letter.I = w.length := by
  induction w with
  | nil => simp
  | cons b t ih => cases b <;> simp <;> omega

private theorem eq_cons_of_head? {a : Letter} {w : List Letter} (h : w.head? = some a) :
    w = a :: w.tail := by
  cases w with
  | nil => simp at h
  | cons b t => simp at h; simp [h]

private theorem prefixFree_subset {F G : Finset (List Letter)} (hF : PrefixFree F)
    (h : G ⊆ F) : PrefixFree G :=
  fun u hu v hv huv => hF u (h hu) v (h hv) huv

/-- One block of the split: all words of `S` start with the letter `a`, and the sum over `S`
is at most that letter's weight. -/
private theorem block_bound {n : ℕ}
    (ih : ∀ G : Finset (List Letter), PrefixFree G → (∀ w ∈ G, w.length ≤ n) →
      ∑ w ∈ G, weight w ≤ 1)
    (a : Letter) (S : Finset (List Letter)) (hpf : PrefixFree S)
    (hhead : ∀ w ∈ S, w.head? = some a) (hlen : ∀ w ∈ S, w.length ≤ n + 1) :
    ∑ w ∈ S, weight w ≤ lw a := by
  have hcons : ∀ w ∈ S, w = a :: w.tail := fun w hw => eq_cons_of_head? (hhead w hw)
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x.tail = y.tail → x = y := by
    intro x hx y hy hxy
    rw [hcons x hx, hcons y hy, hxy]
  set T : Finset (List Letter) := S.image List.tail with hT
  have hsumT : ∑ t ∈ T, weight t = ∑ w ∈ S, weight w.tail := by
    rw [hT]; exact Finset.sum_image hinj
  have hpfT : PrefixFree T := by
    intro u hu v hv huv
    rw [hT, Finset.mem_image] at hu hv
    obtain ⟨x, hx, hxu⟩ := hu
    obtain ⟨y, hy, hyv⟩ := hv
    have hxy : x = y := by
      refine hpf x hx y hy ?_
      rw [hcons x hx, hcons y hy]
      refine List.cons_prefix_cons.mpr ⟨rfl, ?_⟩
      rw [hxu, hyv]; exact huv
    rw [← hxu, ← hyv, hxy]
  have hlenT : ∀ t ∈ T, t.length ≤ n := by
    intro t ht
    rw [hT, Finset.mem_image] at ht
    obtain ⟨x, hx, hxt⟩ := ht
    have h1 : x.length = x.tail.length + 1 := by rw [hcons x hx]; simp
    have h2 := hlen x hx
    rw [← hxt]
    omega
  have hlwpos : 0 < lw a := by cases a <;> norm_num [lw]
  calc ∑ w ∈ S, weight w = ∑ w ∈ S, lw a * weight w.tail := by
        refine Finset.sum_congr rfl ?_
        intro w hw
        rw [hcons w hw, weight_cons]
        simp
    _ = lw a * ∑ t ∈ T, weight t := by rw [hsumT, Finset.mul_sum]
    _ ≤ lw a * 1 := by
        exact mul_le_mul_of_nonneg_left (ih T hpfT hlenT) hlwpos.le
    _ = lw a := by ring

private theorem sum_weight_le_one_aux (n : ℕ) :
    ∀ F : Finset (List Letter), PrefixFree F → (∀ w ∈ F, w.length ≤ n) →
      ∑ w ∈ F, weight w ≤ 1 := by
  induction n with
  | zero =>
    intro F hpf hlen
    have hsub : F ⊆ ({([] : List Letter)} : Finset (List Letter)) := by
      intro w hw
      have h0 : w.length = 0 := Nat.le_zero.mp (hlen w hw)
      have : w = [] := List.eq_nil_of_length_eq_zero h0
      simp [this]
    calc ∑ w ∈ F, weight w
        ≤ ∑ w ∈ ({([] : List Letter)} : Finset (List Letter)), weight w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => weight_nonneg x)
      _ = 1 := by simp [weight_nil]
  | succ n ih =>
    intro F hpf hlen
    by_cases hnil : ([] : List Letter) ∈ F
    · have hFe : F = ({([] : List Letter)} : Finset (List Letter)) := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hnil, ?_⟩
        intro w hw
        exact (hpf [] hnil w hw List.nil_prefix).symm
      rw [hFe]
      simp [weight_nil]
    · have hsplit := Finset.sum_filter_add_sum_filter_not F
        (fun w => w.head? = some Letter.D) weight
      set SD := F.filter (fun w => w.head? = some Letter.D) with hSD
      set SI := F.filter (fun w => ¬ (w.head? = some Letter.D)) with hSI
      have hSDsub : SD ⊆ F := by rw [hSD]; exact Finset.filter_subset _ _
      have hSIsub : SI ⊆ F := by rw [hSI]; exact Finset.filter_subset _ _
      have hheadD : ∀ w ∈ SD, w.head? = some Letter.D := by
        intro w hw
        rw [hSD, Finset.mem_filter] at hw
        exact hw.2
      have hheadI : ∀ w ∈ SI, w.head? = some Letter.I := by
        intro w hw
        rw [hSI, Finset.mem_filter] at hw
        obtain ⟨hwF, hwD⟩ := hw
        cases w with
        | nil => exact absurd hwF hnil
        | cons b t =>
          cases b with
          | D => simp at hwD
          | I => simp
      have hD := block_bound (n := n) ih Letter.D SD (prefixFree_subset hpf hSDsub) hheadD
        (fun w hw => hlen w (hSDsub hw))
      have hI := block_bound (n := n) ih Letter.I SI (prefixFree_subset hpf hSIsub) hheadI
        (fun w hw => hlen w (hSIsub hw))
      have : lw Letter.D + lw Letter.I = 1 := by norm_num [lw]
      rw [← hsplit]
      linarith

/-- **Tilted Kraft inequality.** For every finite prefix-free set `F` of D/I words,
`∑ (1/4)^(a w) * (3/4)^(c w) ≤ 1`, where `a w` and `c w` count the letters `D` and `I`. -/
theorem sum_tilted_le_one (F : Finset (List Letter)) (hF : PrefixFree F) :
    ∑ w ∈ F, (1 / 4 : ℚ) ^ (w.count Letter.D) * (3 / 4 : ℚ) ^ (w.count Letter.I) ≤ 1 := by
  have := sum_weight_le_one_aux (F.sup List.length) F hF
    (fun w hw => Finset.le_sup (f := List.length) hw)
  simpa [weight] using this

private theorem weight_eq_div (w : List Letter) :
    weight w = (3 : ℚ) ^ (w.count Letter.I) / 4 ^ w.length := by
  have h := count_add_count w
  rw [weight, ← h, pow_add, div_pow, div_pow, one_pow, div_mul_div_comm, one_mul]

private theorem four_pow_eq (L : ℕ) : (4 : ℚ) ^ L = ((2 : ℚ) ^ L) ^ 2 := by
  have h4 : (4 : ℚ) = 2 ^ 2 := by norm_num
  rw [h4, ← pow_mul, mul_comm 2 L, pow_mul]

/-- **Corollary (general form; `K = 0` is allowed).** If every word of the prefix-free set `F`
satisfies `K * 2^(a w + c w) ≤ 3^(c w)`, then `K^2 * ∑ 1/3^(c w) ≤ 1`. -/
theorem sq_mul_sum_inv_three_pow_le_one' (F : Finset (List Letter)) (hF : PrefixFree F)
    (K : ℕ)
    (h : ∀ w ∈ F, K * 2 ^ (w.count Letter.D + w.count Letter.I) ≤ 3 ^ (w.count Letter.I)) :
    (K : ℚ) ^ 2 * ∑ w ∈ F, (1 : ℚ) / 3 ^ (w.count Letter.I) ≤ 1 := by
  have hpt : ∀ w ∈ F, (K : ℚ) ^ 2 * ((1 : ℚ) / 3 ^ (w.count Letter.I)) ≤ weight w := by
    intro w hw
    have hnat : (K * 2 ^ (w.count Letter.D + w.count Letter.I)) ^ 2
        ≤ (3 ^ (w.count Letter.I)) ^ 2 := Nat.pow_le_pow_left (h w hw) 2
    have hq : ((K : ℚ) * 2 ^ w.length) ^ 2 ≤ ((3 : ℚ) ^ (w.count Letter.I)) ^ 2 := by
      have hc := (Nat.cast_le (α := ℚ)).mpr hnat
      push_cast at hc
      rw [count_add_count w] at hc
      exact hc
    have hkey : (K : ℚ) ^ 2 * 4 ^ w.length ≤ ((3 : ℚ) ^ (w.count Letter.I)) ^ 2 := by
      calc (K : ℚ) ^ 2 * 4 ^ w.length
          = ((K : ℚ) * 2 ^ w.length) ^ 2 := by rw [four_pow_eq, mul_pow]
        _ ≤ ((3 : ℚ) ^ (w.count Letter.I)) ^ 2 := hq
    have h3 : (0 : ℚ) < 3 ^ (w.count Letter.I) := by positivity
    have h4 : (0 : ℚ) < 4 ^ w.length := by positivity
    rw [weight_eq_div]
    have e2 : (3 : ℚ) ^ (w.count Letter.I) / 4 ^ w.length
          - (K : ℚ) ^ 2 * ((1 : ℚ) / 3 ^ (w.count Letter.I))
        = (((3 : ℚ) ^ (w.count Letter.I)) ^ 2 - (K : ℚ) ^ 2 * 4 ^ w.length)
            / (4 ^ w.length * 3 ^ (w.count Letter.I)) := by
      field_simp
    have hnum : 0 ≤ ((3 : ℚ) ^ (w.count Letter.I)) ^ 2 - (K : ℚ) ^ 2 * 4 ^ w.length := by
      linarith
    have hden : (0 : ℚ) < 4 ^ w.length * 3 ^ (w.count Letter.I) := by positivity
    have hge : 0 ≤ (3 : ℚ) ^ (w.count Letter.I) / 4 ^ w.length
          - (K : ℚ) ^ 2 * ((1 : ℚ) / 3 ^ (w.count Letter.I)) := by
      rw [e2]; exact div_nonneg hnum hden.le
    linarith
  have hsum : ∑ w ∈ F, (K : ℚ) ^ 2 * ((1 : ℚ) / 3 ^ (w.count Letter.I))
      ≤ ∑ w ∈ F, weight w := Finset.sum_le_sum hpt
  have hmain : ∑ w ∈ F, weight w ≤ 1 := by
    have := sum_tilted_le_one F hF
    simpa [weight] using this
  rw [Finset.mul_sum]
  linarith

/-- **Corollary as stated in the task** (`K` a positive natural). -/
theorem sq_mul_sum_inv_three_pow_le_one (F : Finset (List Letter)) (hF : PrefixFree F)
    (K : ℕ) (_hK : 0 < K)
    (h : ∀ w ∈ F, K * 2 ^ (w.count Letter.D + w.count Letter.I) ≤ 3 ^ (w.count Letter.I)) :
    (K : ℚ) ^ 2 * ∑ w ∈ F, (1 : ℚ) / 3 ^ (w.count Letter.I) ≤ 1 :=
  sq_mul_sum_inv_three_pow_le_one' F hF K h


/-- The constant `1` is sharp and `PrefixFree` is not vacuous: `{[D], [I]}` is prefix-free and its
tilted sum is exactly `1`. -/
theorem sum_tilted_eq_one_pair :
    PrefixFree {[Letter.D], [Letter.I]} ∧
      ∑ w ∈ ({[Letter.D], [Letter.I]} : Finset (List Letter)),
        (1 / 4 : ℚ) ^ (w.count Letter.D) * (3 / 4 : ℚ) ^ (w.count Letter.I) = 1 := by
  constructor
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp_all [List.cons_prefix_cons]
  · rw [Finset.sum_pair (by decide : ([Letter.D] : List Letter) ≠ [Letter.I])]
    norm_num

/-- Prefix-freeness cannot be dropped: `{[D], [D,I], [I], [I,D]}` has tilted sum `11/8 > 1`. -/
theorem prefixFree_is_needed :
    ¬ PrefixFree {[Letter.D], [Letter.D, Letter.I], [Letter.I], [Letter.I, Letter.D]} ∧
      ∑ w ∈ ({[Letter.D], [Letter.D, Letter.I], [Letter.I], [Letter.I, Letter.D]} :
          Finset (List Letter)),
        (1 / 4 : ℚ) ^ (w.count Letter.D) * (3 / 4 : ℚ) ^ (w.count Letter.I) = 11 / 8 := by
  constructor
  · intro hpf
    have h1 : ([Letter.D] : List Letter) ∈
        ({[Letter.D], [Letter.D, Letter.I], [Letter.I], [Letter.I, Letter.D]} :
          Finset (List Letter)) := by decide
    have h2 : ([Letter.D, Letter.I] : List Letter) ∈
        ({[Letter.D], [Letter.D, Letter.I], [Letter.I], [Letter.I, Letter.D]} :
          Finset (List Letter)) := by decide
    have := hpf _ h1 _ h2 ⟨[Letter.I], rfl⟩
    simp at this
  · norm_num [Finset.sum_insert, Finset.mem_insert]

end PrefixFreeTiltedCount
end CollatzConjecture

#print axioms CollatzConjecture.PrefixFreeTiltedCount.sum_tilted_le_one
#print axioms CollatzConjecture.PrefixFreeTiltedCount.sum_tilted_eq_one_pair
#print axioms CollatzConjecture.PrefixFreeTiltedCount.prefixFree_is_needed
#print axioms CollatzConjecture.PrefixFreeTiltedCount.sq_mul_sum_inv_three_pow_le_one'
#print axioms CollatzConjecture.PrefixFreeTiltedCount.sq_mul_sum_inv_three_pow_le_one
