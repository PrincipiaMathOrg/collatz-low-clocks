import Mathlib
import Collatz.Community.Ledger.RayComponentReduction

/-!
# v = 217 upper component: no buyer-capped affine helper touches it

Part lean-9f3a9056e3af (from n-7a2fb75fd5). `labels` are the 11 labels `(x, 3^k)` of the exact
upper component of the buyer `1061111159576370514 + 1247968747541495808 w` (v = 217 mod 256,
n-d83071bb75). For every `a e j` with `0 < a < 1061111159576370514` and
`2^e 3^j ≤ 1247968747541495808`:

* `lower_not_mem`: `norm (a, 2^e 3^j) e ∉ labels`;
* `upper_not_mem`: `norm (9a - 1, 9 * (2^e 3^j)) e ∉ labels`.

No residue class, receipt or price is assumed, so in particular no Shield-class (82 mod 576) or
non-Floor-fee helper capped by the buyer has an endpoint in the upper graph.

Method: `mem_level` shows that every form whose `n` forced steps end at `(x, 3^k)` lies in the
explicit reverse list `level L x k n`, pruned by `n + c ≤ L` (the sum `n + c` cannot increase along
a forced step). `check_ok` evaluates all lists by `decide +kernel` (98,880 states in total).
-/

namespace CollatzConjecture.V217UpperSmallHelpers
open RayComponentCore (Label advance norm)

/-- Reverse step at depth `e` on states `(t, c)` standing for the label `(t, 2^e 3^c)`. -/
def step (L e : ℕ) (s : ℕ × ℕ) : List (ℕ × ℕ) :=
  (if e + 1 + s.2 ≤ L then [(2 * s.1, s.2)] else []) ++
  (if 0 < s.2 ∧ s.1 % 3 = 2 ∧ e + s.2 ≤ L then [((2 * s.1 - 1) / 3, s.2 - 1)] else [])

/-- All reverse states at depth `n` from `(x, 3^k)`, pruned by `n + c ≤ L`. -/
def level (L x k : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => if k ≤ L then [(x, k)] else []
  | n + 1 => (level L x k n).flatMap (step L n)

theorem advance_even {a s : ℕ} (ha : a % 2 = 0) :
    advance (a, 2 * s) = (a / 2, s) := by
  show (if (2 * s) % 2 = 0 then
      (if a % 2 = 0 then (a / 2, 2 * s / 2) else ((3 * a + 1) / 2, 3 * (2 * s / 2)))
    else (a, 2 * s)) = (a / 2, s)
  rw [if_pos (show (2 * s) % 2 = 0 by omega), if_pos ha, Nat.mul_div_cancel_left s (by norm_num)]

theorem advance_odd {a s : ℕ} (ha : a % 2 = 1) :
    advance (a, 2 * s) = ((3 * a + 1) / 2, 3 * s) := by
  show (if (2 * s) % 2 = 0 then
      (if a % 2 = 0 then (a / 2, 2 * s / 2) else ((3 * a + 1) / 2, 3 * (2 * s / 2)))
    else (a, 2 * s)) = ((3 * a + 1) / 2, 3 * s)
  rw [if_pos (show (2 * s) % 2 = 0 by omega), if_neg (show ¬ a % 2 = 0 by omega),
    Nat.mul_div_cancel_left s (by norm_num)]

/-- Every form whose `n` forced steps end at `(x, 3^k)` lies in `level L x k n`. -/
theorem mem_level (L x k : ℕ) : ∀ (n a j : ℕ), n + j ≤ L →
    norm (a, 2 ^ n * 3 ^ j) n = (x, 3 ^ k) → (a, j) ∈ level L x k n
  | 0, a, j, hL, h => by
    have h0 : (a, 2 ^ 0 * 3 ^ j) = (x, 3 ^ k) := h
    rw [Prod.mk.injEq, pow_zero, one_mul] at h0
    have hjk : j = k := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h0.2
    have hax : a = x := h0.1
    show (a, j) ∈ (if k ≤ L then [(x, k)] else [])
    rw [if_pos (show k ≤ L by omega), hax, hjk]
    exact List.mem_singleton_self _
  | n + 1, a, j, hL, h => by
    have h1 : norm (advance (a, 2 ^ (n + 1) * 3 ^ j)) n = (x, 3 ^ k) := h
    rw [show 2 ^ (n + 1) * 3 ^ j = 2 * (2 ^ n * 3 ^ j) by ring] at h1
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · rw [advance_even ha] at h1
      have ih := mem_level L x k n (a / 2) j (by omega) h1
      refine List.mem_flatMap.mpr ⟨(a / 2, j), ih, ?_⟩
      show (a, j) ∈ (if n + 1 + j ≤ L then [(2 * (a / 2), j)] else []) ++
        (if 0 < j ∧ (a / 2) % 3 = 2 ∧ n + j ≤ L then [((2 * (a / 2) - 1) / 3, j - 1)] else [])
      have h2 : 2 * (a / 2) = a := by omega
      rw [List.mem_append, if_pos (by omega : n + 1 + j ≤ L), h2]
      exact Or.inl (List.mem_singleton_self _)
    · rw [advance_odd ha, show 3 * (2 ^ n * 3 ^ j) = 2 ^ n * 3 ^ (j + 1) by ring] at h1
      have ih := mem_level L x k n ((3 * a + 1) / 2) (j + 1) (by omega) h1
      refine List.mem_flatMap.mpr ⟨((3 * a + 1) / 2, j + 1), ih, ?_⟩
      show (a, j) ∈ (if n + 1 + (j + 1) ≤ L then [(2 * ((3 * a + 1) / 2), j + 1)] else []) ++
        (if 0 < j + 1 ∧ ((3 * a + 1) / 2) % 3 = 2 ∧ n + (j + 1) ≤ L then
          [((2 * ((3 * a + 1) / 2) - 1) / 3, j + 1 - 1)] else [])
      have h3 : (2 * ((3 * a + 1) / 2) - 1) / 3 = a := by omega
      rw [List.mem_append, if_pos (show 0 < j + 1 ∧ ((3 * a + 1) / 2) % 3 = 2 ∧ n + (j + 1) ≤ L from
        ⟨by omega, by omega, by omega⟩), h3, Nat.add_sub_cancel]
      exact Or.inr (List.mem_singleton_self _)

/-- Buyer constant and slope (v = 217 mod 256). -/
def A : ℕ := 1061111159576370514
def S : ℕ := 1247968747541495808

/-- The 11 upper-component labels, as `(x, k)` for `(x, 3^k)` (n-d83071bb75, n-7a2fb75fd5). -/
def U : List (ℕ × ℕ) :=
  [(93035751628990827962, 42), (279107254886972483855, 43), (22607687645844771190351, 47),
   (22607687645844771192817, 47), (67823062937534313582734, 48), (203469188812602940736302, 49),
   (610407566437808822173298, 50), (1831222699313426466769268, 51),
   (5493668097940279400276048, 52), (148329038644387543800319997, 55),
   (4004884043398463682387054725, 58)]

/-- The labels themselves. -/
def labels : List Label := U.map fun p => (p.1, 3 ^ p.2)

/-- A reverse state `(t, c)` at depth `n` is neither `f = (t, 2^n 3^c)` nor `9f - 1` for a capped `f`. -/
def ok (n : ℕ) (s : ℕ × ℕ) : Bool :=
  !(decide (0 < s.1) && decide (s.1 < A) && decide (2 ^ n * 3 ^ s.2 ≤ S)) &&
  !(decide (2 ≤ s.2) && decide (s.1 % 9 = 8) && decide ((s.1 + 1) / 9 < A) &&
    decide (2 ^ n * 3 ^ (s.2 - 2) ≤ S))

/-- Check `ok` on `f` consecutive levels, starting from the list at depth `n`. -/
def scan (L : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => true
  | f + 1, n, lv => lv.all (ok n) && scan L f (n + 1) (lv.flatMap (step L n))

theorem scan_spec (L x k : ℕ) : ∀ (f n : ℕ), scan L f n (level L x k n) = true →
    ∀ m, m < f → ∀ s ∈ level L x k (n + m), ok (n + m) s = true
  | 0, n, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | f + 1, n, h, m, hm => by
    have h' : ((level L x k n).all (ok n) &&
        scan L f (n + 1) ((level L x k n).flatMap (step L n))) = true := h
    rw [Bool.and_eq_true] at h'
    rcases m with _ | m
    · intro s hs
      exact List.all_eq_true.mp h'.1 s hs
    · intro s hs
      have := scan_spec L x k f (n + 1) h'.2 m (by omega)
      rw [show n + 1 + m = n + (m + 1) by omega] at this
      exact this s hs

/-- The whole finite test. -/
def check : Bool := U.all fun p => scan 62 61 0 (level 62 p.1 p.2 0)

theorem check_ok : check = true := by
  decide +kernel

theorem okAt {p : ℕ × ℕ} (hp : p ∈ U) {n : ℕ} (hn : n ≤ 60) {s : ℕ × ℕ}
    (hs : s ∈ level 62 p.1 p.2 n) : ok n s = true := by
  have h := List.all_eq_true.mp (show (U.all fun p => scan 62 61 0 (level 62 p.1 p.2 0)) = true
    from check_ok) p hp
  have := scan_spec 62 p.1 p.2 61 0 h n (by omega)
  rw [Nat.zero_add] at this
  exact this s hs

theorem small {e j : ℕ} (hs : 2 ^ e * 3 ^ j ≤ S) : e + j ≤ 60 := by
  have h1 : 2 ^ (e + j) ≤ 2 ^ e * 3 ^ j := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) j)
  by_contra hc
  have h2 : 2 ^ 61 ≤ 2 ^ (e + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : S < 2 ^ 61 := by unfold S; norm_num
  exact (lt_irrefl S) (lt_of_lt_of_le h3 (h2.trans (h1.trans hs)))

/-- No buyer-capped form has its lower endpoint on the upper component. -/
theorem lower_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (a, 2 ^ e * 3 ^ j) e ∉ labels := by
  intro hm
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
  have hej := small hs
  have mem := mem_level 62 p.1 p.2 e a j (by omega) hpe.symm
  have := okAt hp (by omega) mem
  unfold ok at this
  simp [ha, hA, hs] at this

/-- No buyer-capped form has its upper endpoint `9f - 1` on the upper component. -/
theorem upper_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (9 * a - 1, 9 * (2 ^ e * 3 ^ j)) e ∉ labels := by
  intro hm
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
  rw [show 9 * (2 ^ e * 3 ^ j) = 2 ^ e * 3 ^ (j + 2) by ring] at hpe
  have hej := small hs
  have mem := mem_level 62 p.1 p.2 e (9 * a - 1) (j + 2) (by omega) hpe.symm
  have := okAt hp (by omega) mem
  have h1 : (9 * a - 1) % 9 = 8 := by omega
  have h2 : (9 * a - 1 + 1) / 9 = a := by omega
  unfold ok at this
  simp [h1, h2, hA, hs] at this

end CollatzConjecture.V217UpperSmallHelpers

#print axioms CollatzConjecture.V217UpperSmallHelpers.lower_not_mem
#print axioms CollatzConjecture.V217UpperSmallHelpers.upper_not_mem
