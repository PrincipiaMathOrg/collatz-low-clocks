import Mathlib.Tactic

namespace CollatzConjecture.BranchConditionalLogic

theorem closure_of_audits {A C D PropU Closure : Prop}
    (hA : A) (hC : C) (hD : D) (hU : PropU)
    (himp : A → C → D → PropU → Closure) : Closure :=
  himp hA hC hD hU

theorem any_branch {A B C D Closure : Prop}
    (h : (A → Closure) ∧ (B → Closure) ∧ (C → Closure) ∧ (D → Closure))
    (hA : A) : Closure := h.1 hA

end CollatzConjecture.BranchConditionalLogic
