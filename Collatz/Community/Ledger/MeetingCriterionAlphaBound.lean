import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.Field.Basic

/-!
# Exact meeting criterion and alpha bound (abstract core)

Formalization of tcejvan19's `n-85f87fdd6d` (part
`lean-94ec57703d1c`): labels `(A, K)` with `alpha = A / 3^K`,
patterns `e` of length `h` with odd count `o` and pattern constant
`c(e)`, meeting at time `h` iff

* `o' - o = K - L`, and
* `3^o * A - 3^o' * B = c(e') - c(e)`,

the alpha bound `alpha > beta → 0 < alpha - beta <
2^(h - max(0, K-L)) / 3^L`, uniqueness of extension by a common
suffix, and the root-path deletion principle for the horizon graph
(only labels on a root-to-root path can join roots within the
horizon; deleting any other label preserves root connectivity).

This is verification/formalization of a known argument, not a new
mechanism.  Neither row-314 callback is discharged; Collatz is not
proved.

Explicit remaining links (not proved here): identification of the
abstract `Pattern` constant `c(e)` (with its bound `0 ≤ c(e) < 2^h`)
and of `Meet` with the actual line-nine pool label evolution /
meeting at time `h`, the initial-component graph construction, and
any composition toward NEVER finiteness/isolation, `Q(B(t))`,
`Remaining`, `noDivergentOrbit`, or `noNontrivialCycle`.  No
guaranteed compression is claimed (matching the source note).
-/

namespace MeetingCriterionAlphaBound

/-- A label `(A, K)` with centre `alpha = A / 3^K`. -/
structure Label where
  A : ℤ
  K : ℕ

/-- The centre of a label. -/
def alpha (l : Label) : ℚ := l.A / 3 ^ l.K

/-- A parity pattern of length `h` with odd count `o` and pattern
constant `c`, satisfying the pattern-constant bound `0 ≤ c < 2^h`
(explicit hypothesis of the abstract core). -/
structure Pattern where
  h : ℕ
  o : ℕ
  c : ℤ
  hc0 : 0 ≤ c
  hch : c < 2 ^ h

/-- Grade of a label after following a pattern. -/
def grade (l : Label) (p : Pattern) : ℕ := l.K + p.o

/-- Numerator of a label after following a pattern:
descendant centre is `numerator / 3^grade`. -/
def numerator (l : Label) (p : Pattern) : ℤ := 3 ^ p.o * l.A + p.c

/-- Descendant centre after following a pattern. -/
def descAlpha (l : Label) (p : Pattern) : ℚ :=
  numerator l p / 3 ^ grade l p

/-- Two labels meet under patterns `p`, `q`: equal descendant grade
and equal descendant numerator (hence equal descendant centre). -/
def Meet (l m : Label) (p q : Pattern) : Prop :=
  grade l p = grade m q ∧ numerator l p = numerator m q

/-- The exact meeting criterion: grade equality is
`o' - o = K - L`, and numerator equality is
`3^o * A - 3^o' * B = c(e') - c(e)`. -/
theorem meet_iff {l m : Label} {p q : Pattern} :
    Meet l m p q ↔
      (q.o : ℤ) - p.o = l.K - m.K ∧
        3 ^ p.o * l.A - 3 ^ q.o * m.A = q.c - p.c := by
  unfold Meet grade numerator
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

/-- Meeting labels have equal descendant centres. -/
theorem descAlpha_eq_of_meet {l m : Label} {p q : Pattern}
    (h : Meet l m p q) : descAlpha l p = descAlpha m q := by
  unfold descAlpha
  rw [h.1, h.2]

/-- Extension by a common suffix is unique: meeting is preserved
under extending both sides by the same suffix odd count `r` and
suffix constant `d`. -/
theorem meet_extend {l m : Label} {p q : Pattern} (h : Meet l m p q)
    (r : ℕ) (d : ℤ) :
    grade l p + r = grade m q + r ∧
      3 ^ r * numerator l p + d = 3 ^ r * numerator m q + d := by
  constructor
  · rw [h.1]
  · rw [h.2]

/-- The centre difference of meeting labels, in closed form. -/
theorem alpha_sub_eq_of_meet {l m : Label} {p q : Pattern}
    (h : Meet l m p q) :
    alpha l - alpha m = (q.c - p.c : ℚ) / 3 ^ (l.K + p.o) := by
  have hgrade : l.K + p.o = m.K + q.o := h.1
  have hnum : 3 ^ p.o * l.A - 3 ^ q.o * m.A = q.c - p.c :=
    (meet_iff.mp h).2
  have h3 : ∀ n : ℕ, (3 : ℚ) ^ n ≠ 0 := fun n => by positivity
  unfold alpha
  have e1 : (l.A : ℚ) / 3 ^ l.K
      = (3 ^ p.o * l.A : ℚ) / 3 ^ (l.K + p.o) := by
    rw [pow_add]
    field_simp
  have e2 : (m.A : ℚ) / 3 ^ m.K
      = (3 ^ q.o * m.A : ℚ) / 3 ^ (l.K + p.o) := by
    rw [hgrade, pow_add]
    field_simp
  rw [e1, e2, ← sub_div]
  congr 1
  have hnumQ : (3 ^ p.o * l.A - 3 ^ q.o * m.A : ℚ) = q.c - p.c := by
    exact_mod_cast hnum
  linarith [hnumQ]

/-- The alpha bound: if labels meet at time `h` (both patterns have
length `h`) and `alpha > beta`, then
`0 < alpha - beta < 2^(h - max(0, K-L)) / 3^L`. -/
theorem alpha_bound {l m : Label} {p q : Pattern} (h : Meet l m p q)
    (hh : p.h = q.h) (hgt : alpha m < alpha l) :
    0 < alpha l - alpha m ∧
      alpha l - alpha m
        < 2 ^ (p.h - max 0 (l.K - m.K)) / 3 ^ m.K := by
  have hdiff := alpha_sub_eq_of_meet h
  have hgrade : l.K + p.o = m.K + q.o := h.1
  -- `0 < q.c - p.c < 2 ^ p.h`
  have hpos : (0 : ℚ) < q.c - p.c := by
    have : (0 : ℚ) < (q.c - p.c : ℚ) / 3 ^ (l.K + p.o) := by
      rw [← hdiff]; linarith
    have hden : (0 : ℚ) < 3 ^ (l.K + p.o) := by positivity
    exact (div_pos_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.mpr hden.le))
  have hlt : (q.c - p.c : ℚ) < 2 ^ p.h := by
    have h1 : q.c < 2 ^ q.h := q.hch
    have h2 : 0 ≤ p.c := p.hc0
    rw [← hh] at h1
    have : q.c - p.c < (2 : ℤ) ^ p.h := by
      have hpow : (0 : ℤ) < 2 ^ p.h := by positivity
      omega
    exact_mod_cast this
  refine ⟨by linarith, ?_⟩
  rw [hdiff]
  -- Cross-multiplied form suffices:
  -- `(q.c - p.c) * 3 ^ m.K < 2 ^ (p.h - max 0 (l.K - m.K)) * 3 ^ (l.K + p.o)`
  have hmax_le : max 0 (l.K - m.K) ≤ q.o := by omega
  have hmax_le_h : max 0 (l.K - m.K) ≤ p.h ∨ p.h - max 0 (l.K - m.K) = 0 := by
    omega
  have key : (2 : ℚ) ^ p.h * 3 ^ m.K
      ≤ 2 ^ (p.h - max 0 (l.K - m.K)) * 3 ^ (l.K + p.o) := by
    -- `2 ^ max ≤ 3 ^ q.o` and `3 ^ m.K * 3 ^ q.o = 3 ^ (l.K + p.o)`.
    have h23 : (2 : ℚ) ^ max 0 (l.K - m.K) ≤ 3 ^ q.o := by
      calc (2 : ℚ) ^ max 0 (l.K - m.K)
          ≤ 3 ^ max 0 (l.K - m.K) := by
            apply pow_le_pow_left₀ (by norm_num) (by norm_num)
        _ ≤ 3 ^ q.o := by
            apply pow_le_pow_right₀ (by norm_num) hmax_le
    have hsplit : (2 : ℚ) ^ p.h
        ≤ 2 ^ (p.h - max 0 (l.K - m.K)) * 2 ^ max 0 (l.K - m.K) := by
      rcases hmax_le_h with hm | hm
      · rw [← pow_add, Nat.sub_add_cancel hm]
      · have : p.h ≤ max 0 (l.K - m.K) := by omega
        calc (2 : ℚ) ^ p.h ≤ 2 ^ max 0 (l.K - m.K) := by
              apply pow_le_pow_right₀ (by norm_num) this
          _ = 2 ^ (p.h - max 0 (l.K - m.K)) * 2 ^ max 0 (l.K - m.K) := by
              rw [hm]; simp
    calc (2 : ℚ) ^ p.h * 3 ^ m.K
        ≤ (2 ^ (p.h - max 0 (l.K - m.K)) * 2 ^ max 0 (l.K - m.K))
            * 3 ^ m.K := by
          apply mul_le_mul_of_nonneg_right hsplit (by positivity)
      _ ≤ (2 ^ (p.h - max 0 (l.K - m.K)) * 3 ^ q.o) * 3 ^ m.K := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left h23 (by positivity)
      _ = 2 ^ (p.h - max 0 (l.K - m.K)) * 3 ^ (l.K + p.o) := by
          have hexp : q.o + m.K = l.K + p.o := by omega
          rw [mul_assoc, ← pow_add, hexp]
  have hcross : (q.c - p.c : ℚ) * 3 ^ m.K
      < 2 ^ (p.h - max 0 (l.K - m.K)) * 3 ^ (l.K + p.o) := by
    calc (q.c - p.c : ℚ) * 3 ^ m.K
        < 2 ^ p.h * 3 ^ m.K := by
          apply mul_lt_mul_of_pos_right hlt (by positivity)
      _ ≤ 2 ^ (p.h - max 0 (l.K - m.K)) * 3 ^ (l.K + p.o) := key
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [hcross]

/-! ## Root-path deletion in the horizon graph -/

/-- A vertex lies on a root-to-root path. -/
def OnRootPath {V : Type*} (Adj : V → V → Prop) (Root : V → Prop)
    (v : V) : Prop :=
  ∃ r s, Root r ∧ Root s ∧
    Relation.ReflTransGen Adj r v ∧ Relation.ReflTransGen Adj v s

/-- Auxiliary: deleting `v` preserves any path that does not pass
through `v` (in the sense that `v` is not reachable from the start
with the end reachable from `v`). -/
theorem delete_aux {V : Type*} {Adj : V → V → Prop} {v a b : V}
    (hnot : ¬ (Relation.ReflTransGen Adj a v ∧
      Relation.ReflTransGen Adj v b))
    (hpath : Relation.ReflTransGen Adj a b) :
    Relation.ReflTransGen (fun x y => Adj x y ∧ x ≠ v ∧ y ≠ v) a b := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hpath hyz ih =>
    have hnot' : ¬ (Relation.ReflTransGen Adj a v ∧
        Relation.ReflTransGen Adj v y) := by
      rintro ⟨h1, h2⟩
      exact hnot ⟨h1, h2.trans (Relation.ReflTransGen.single hyz)⟩
    have hyv : y ≠ v := by
      rintro rfl
      exact hnot ⟨hpath, Relation.ReflTransGen.single hyz⟩
    have hzv : z ≠ v := by
      rintro rfl
      exact hnot ⟨hpath.trans (Relation.ReflTransGen.single hyz),
        Relation.ReflTransGen.refl⟩
    exact (ih hnot').tail ⟨hyz, hyv, hzv⟩

/-- Deleting a vertex not on any root-to-root path preserves root
connectivity: only root-to-root path labels can join roots within
the horizon, all others may be deleted. -/
theorem root_connected_of_delete_not_on_root_path {V : Type*}
    {Adj : V → V → Prop} {Root : V → Prop} {v r s : V}
    (hr : Root r) (hs : Root s)
    (hv : ¬ OnRootPath Adj Root v)
    (hpath : Relation.ReflTransGen Adj r s) :
    Relation.ReflTransGen (fun x y => Adj x y ∧ x ≠ v ∧ y ≠ v) r s := by
  apply delete_aux _ hpath
  rintro ⟨h1, h2⟩
  exact hv ⟨r, s, hr, hs, h1, h2⟩

#print axioms meet_iff
#print axioms descAlpha_eq_of_meet
#print axioms meet_extend
#print axioms alpha_sub_eq_of_meet
#print axioms alpha_bound
#print axioms delete_aux
#print axioms root_connected_of_delete_not_on_root_path

end MeetingCriterionAlphaBound
