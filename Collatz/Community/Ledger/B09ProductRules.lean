import Collatz.Community.Ledger.B09PowerCut
import Collatz.Community.Ledger.B09FourLabels

/-! From the common tripling parity to products of label differences.
All ring calculations below are independent of the progression. -/
namespace CollatzConjecture.B09ProductRules
open AdjacentSmoothTransport B09BottomDescent B09ForkGraph
set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable def label (P : ℕ → Prop) (x : ℕ) : ℤ := by
  classical
  exact if P x then 1 else 0

theorem same {P : ℕ → Prop} {a b : ℕ} : label P a = label P b ↔ (P a ↔ P b) := by
  classical
  by_cases x : P a <;> by_cases y : P b <;> simp [label,x,y]

theorem paid_eq {P : ℕ → Prop} {H s : ℕ} (paid : Paid P H)
    (pos : 0<s) (o : Bottom s) (lt : s<H) : label P s = label P (9*s-1) :=
  same.mpr (paid s pos o lt)

theorem product {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {s i j : ℕ} (pos : 0 < s) (par : i%2 ≠ j%2) :
    (label P (3^i*s-1) - label P (3^(i+1)*s-1)) *
    (label P (3^j*s-1) - label P (3^(j+1)*s-1)) = 0 := by
  have h := B09FourLabels.opposite inv (fun _ => s) 0 i j pos par
  rcases h with a | b
  · change P (3^i*s-1) ↔ P (3^(i+1)*s-1) at a
    rw [same.mpr a,sub_self,zero_mul]
  · change P (3^j*s-1) ↔ P (3^(j+1)*s-1) at b
    rw [same.mpr b,sub_self,mul_zero]

theorem telescope {a b : ℤ} (terms : List ℤ)
    (h : ∀ e ∈ terms, (a-b)*e=0) (s : terms.sum=a-b) : a=b := by
  have z : (a-b)*terms.sum=0 := by
    clear s
    induction terms with
    | nil => simp
    | cons a' l ih =>
      rw [List.sum_cons,mul_add,h a' (by simp),ih (fun e he => h e (List.mem_cons_of_mem _ he)),add_zero]
  rw [s] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).elim id id)

theorem square {a b : ℤ} (h : (a-b)*(a-b)=0) : a=b :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).elim id id)

theorem cubic (u v w : ℤ) :
    u^3 = u*(u*(u-v)) + (u+v-w)*(u*w) + u*((u-w)*(v-w)) := by ring

theorem close_cubic {A B C D : ℤ}
    (p : (A-B)*(A-C)=0) (q : (A-B)*(B-D)=0) (r : (A-D)*(C-D)=0) : A=B := by
  have eq := cubic (A-B) (C-B) (D-B)
  have z : (A-B)^3=0 := by
    rw [eq]
    linear_combination (A-B)*p - (A-B+(C-B)-(D-B))*q + (A-B)*r
  by_contra bad
  exact pow_ne_zero _ (sub_ne_zero.mpr bad) z

theorem rule_ABAB {A B : ℤ}
    (h0 : (A-B)*(A-B)=0)
    : A=B := by
  have eqAB : A=B := by
    apply square
    linear_combination h0
  exact eqAB

theorem rule_ABACBCBC {A B C : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (B-C)*(B-C)=0)
    : A=B := by
  have eqBC : B=C := by
    apply square
    linear_combination h1
  subst C
  have eqAB : A=B := by
    apply square
    linear_combination h0
  exact eqAB

theorem rule_ABACABBC {A B C : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (A-B)*(B-C)=0)
    : A=B := by
  have eqAB : A=B := by
    apply square
    linear_combination h0 - h1
  exact eqAB

theorem rule_ACACBCBC {A B C : ℤ}
    (h0 : (A-C)*(A-C)=0)
    (h1 : (B-C)*(B-C)=0)
    : A=B := by
  have eqAC : A=C := by
    apply square
    linear_combination h0
  subst C
  have eqAB : A=B := by
    apply square
    linear_combination h1
  exact eqAB

theorem rule_ACACBCBDCDCD {A B C D : ℤ}
    (h0 : (A-C)*(A-C)=0)
    (h1 : (B-C)*(B-D)=0)
    (h2 : (C-D)*(C-D)=0)
    : A=B := by
  have eqAC : A=C := by
    apply square
    linear_combination h0
  subst C
  have eqAD : A=D := by
    apply square
    linear_combination h2
  subst D
  have eqAB : A=B := by
    apply square
    linear_combination h1
  exact eqAB

theorem rule_ABACBCCDBDBD {A B C D : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (B-C)*(C-D)=0)
    (h2 : (B-D)*(B-D)=0)
    : A=B := by
  have eqBD : B=D := by
    apply square
    linear_combination h2
  subst D
  have eqBC : B=C := by
    apply square
    linear_combination - h1
  subst C
  have eqAB : A=B := by
    apply square
    linear_combination h0
  exact eqAB

theorem rule_ABACBCBDCDCD {A B C D : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (B-C)*(B-D)=0)
    (h2 : (C-D)*(C-D)=0)
    : A=B := by
  have eqCD : C=D := by
    apply square
    linear_combination h2
  subst D
  have eqBC : B=C := by
    apply square
    linear_combination h1
  subst C
  have eqAB : A=B := by
    apply square
    linear_combination h0
  exact eqAB

theorem rule_ABACABBDCDCD {A B C D : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (A-B)*(B-D)=0)
    (h2 : (C-D)*(C-D)=0)
    : A=B := by
  have eqCD : C=D := by
    apply square
    linear_combination h2
  subst D
  have eqAB : A=B := by
    apply square
    linear_combination h0 - h1
  exact eqAB

theorem rule_ACACADCDBCBD {A B C D : ℤ}
    (h0 : (A-C)*(A-C)=0)
    (h1 : (A-D)*(C-D)=0)
    (h2 : (B-C)*(B-D)=0)
    : A=B := by
  have eqAC : A=C := by
    apply square
    linear_combination h0
  subst C
  have eqAD : A=D := by
    apply square
    linear_combination h1
  subst D
  have eqAB : A=B := by
    apply square
    linear_combination h2
  exact eqAB

theorem rule_ABACABCDBDBD {A B C D : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (A-B)*(C-D)=0)
    (h2 : (B-D)*(B-D)=0)
    : A=B := by
  have eqBD : B=D := by
    apply square
    linear_combination h2
  subst D
  have eqAB : A=B := by
    apply square
    linear_combination h0 + h1
  exact eqAB

theorem rule_ABACADADBCBD {A B C D : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (A-D)*(A-D)=0)
    (h2 : (B-C)*(B-D)=0)
    : A=B := by
  have eqAD : A=D := by
    apply square
    linear_combination h1
  subst D
  have eqAB : A=B := by
    apply square
    linear_combination h0 + h2
  exact eqAB

theorem rule_ABACBDBDCDCD {A B C D : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (B-D)*(B-D)=0)
    (h2 : (C-D)*(C-D)=0)
    : A=B := by
  have eqBD : B=D := by
    apply square
    linear_combination h1
  subst D
  have eqBC : B=C := by
    apply square
    linear_combination h2
  subst C
  have eqAB : A=B := by
    apply square
    linear_combination h0
  exact eqAB

theorem rule_ABACBCBDBCCD {A B C D : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (B-C)*(B-D)=0)
    (h2 : (B-C)*(C-D)=0)
    : A=B := by
  have eqBC : B=C := by
    apply square
    linear_combination h1 - h2
  subst C
  have eqAB : A=B := by
    apply square
    linear_combination h0
  exact eqAB

theorem rule_ACACADBCBCBD {A B C D : ℤ}
    (h0 : (A-C)*(A-C)=0)
    (h1 : (A-D)*(B-C)=0)
    (h2 : (B-C)*(B-D)=0)
    : A=B := by
  have eqAC : A=C := by
    apply square
    linear_combination h0
  subst C
  have eqAB : A=B := by
    apply square
    linear_combination - h1 + h2
  exact eqAB

theorem rule_ACACADCDBDBD {A B C D : ℤ}
    (h0 : (A-C)*(A-C)=0)
    (h1 : (A-D)*(C-D)=0)
    (h2 : (B-D)*(B-D)=0)
    : A=B := by
  have eqAC : A=C := by
    apply square
    linear_combination h0
  subst C
  have eqAD : A=D := by
    apply square
    linear_combination h1
  subst D
  have eqAB : A=B := by
    apply square
    linear_combination h2
  exact eqAB

theorem rule_ACACBDBDCDCD {A B C D : ℤ}
    (h0 : (A-C)*(A-C)=0)
    (h1 : (B-D)*(B-D)=0)
    (h2 : (C-D)*(C-D)=0)
    : A=B := by
  have eqAC : A=C := by
    apply square
    linear_combination h0
  subst C
  have eqAD : A=D := by
    apply square
    linear_combination h2
  subst D
  have eqAB : A=B := by
    apply square
    linear_combination h1
  exact eqAB

theorem rule_ACACADADBCBD {A B C D : ℤ}
    (h0 : (A-C)*(A-C)=0)
    (h1 : (A-D)*(A-D)=0)
    (h2 : (B-C)*(B-D)=0)
    : A=B := by
  have eqAC : A=C := by
    apply square
    linear_combination h0
  subst C
  have eqAD : A=D := by
    apply square
    linear_combination h1
  subst D
  have eqAB : A=B := by
    apply square
    linear_combination h2
  exact eqAB

theorem rule_ACACBCBDBCCD {A B C D : ℤ}
    (h0 : (A-C)*(A-C)=0)
    (h1 : (B-C)*(B-D)=0)
    (h2 : (B-C)*(C-D)=0)
    : A=B := by
  have eqAC : A=C := by
    apply square
    linear_combination h0
  subst C
  have eqAB : A=B := by
    apply square
    linear_combination - h2 + h1
  exact eqAB

theorem rule_ABACABBDABCD {A B C D : ℤ}
    (h0 : (A-B)*(A-C)=0)
    (h1 : (A-B)*(B-D)=0)
    (h2 : (A-B)*(C-D)=0)
    : A=B := by
  have eqAB : A=B := by
    apply square
    linear_combination h0 + h2 - h1
  exact eqAB

end CollatzConjecture.B09ProductRules
