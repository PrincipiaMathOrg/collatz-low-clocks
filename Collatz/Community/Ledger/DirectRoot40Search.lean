import Mathlib

namespace CollatzConjecture.DirectRoot40Search

/-- Conditional core: direct root 40 bounded component search.
BFS closure/path, Floor receipts and gate filter explicit
hypotheses; label arithmetic assembly only. -/
theorem label_powers : 3 ^ 24 = 282429536481 ∧
    3 ^ 22 = 31381059609 ∧ 2 ^ 10 = 1024 := by norm_num

theorem payment_of_path {path payment : Prop}
    (h : path → payment) (hp : path) : payment := h hp

theorem closure_excludes {closure path : Prop}
    (h : closure → ¬ path) (hc : closure) : ¬ path := h hc

end CollatzConjecture.DirectRoot40Search
