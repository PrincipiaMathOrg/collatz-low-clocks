import Collatz.Community.Ledger.MonksArithmetic
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.HeightOneCofinalPullback
open Function

def Joined (a b : ℕ) : Prop := ∃ p q : ℕ, collatzStep^[p] a=collatzStep^[q] b

private theorem symm {x y : ℕ} (eqn : Joined x y) : Joined y x := by
  obtain ⟨p,q,h⟩:=eqn; exact ⟨q,p,h.symm⟩

private theorem trans {x y z : ℕ} (left : Joined x y) (right : Joined y z) : Joined x z := by
  obtain ⟨p,q,L⟩:=left; obtain ⟨u,v,R⟩:=right
  refine ⟨u+p,q+v,?_⟩
  rw [iterate_add_apply,L,←iterate_add_apply,Nat.add_comm u q,iterate_add_apply,R,iterate_add_apply]

/-- If the two destination ports meet throughout a positive arithmetic
progression, literal transport of a fixed original pair to arbitrarily
large destination buyers is equivalent to that original pair meeting. -/
theorem fixed_iff (a b A D : ℕ) (F : ℕ → ℕ) (positive : 0 < a) (slope : 0 < D)
    (paid : ∀ j, Joined (A+D*j) (F j)) :
    (∀ K : ℕ, ∃ j : ℕ, K < A+D*j ∧ Joined a (A+D*j) ∧ Joined b (F j)) ↔ Joined a b := by
  constructor
  · intro every
    obtain ⟨j,_,lo,hi⟩:=every 0
    exact trans (trans lo (paid j)) (symm hi)
  · intro original K
    obtain ⟨j,p,q,large,route⟩:=Monks.progression_merger_above A D a K slope positive
    have place : Joined a (A+D*j) := ⟨p,q,route⟩
    exact ⟨j,large,place,trans (symm original) (trans place (paid j))⟩

theorem shortcut {a b : ℕ} {p q : ℕ} (hit : shortcutStep^[p] a=shortcutStep^[q] b) : Joined a b := by
  obtain ⟨i,ia⟩:=exists_collatzIterate_eq_shortcutIterate p a
  obtain ⟨j,jb⟩:=exists_collatzIterate_eq_shortcutIterate q b
  exact ⟨i,j,ia.trans (hit.trans jb.symm)⟩

/-- A literal original Sparse and a literal original Three Rows pair.
The separately verified Sparse full guard and Three Guard are in the input
receipt. Each fixed original comparison here uses its own ordinary clocks. -/
theorem controls :
    Joined 148686132639754 (9*148686132639754-1) ∧
    Joined (82+288*(41+2^41)) (9*(82+288*(41+2^41))-1) := by
  constructor
  · apply shortcut (p:=220) (q:=209); decide +kernel
  · apply shortcut (p:=116) (q:=265); decide +kernel



/-- Pointwise credit from a *fixed* wallet on a complete positive affine ray
already places every positive ordinary component in that same wallet. -/
theorem fixed_wallet_iff (A D : ℕ) (pos : 0 < A) (stride : 0 < D) (wallet : ℕ → Prop) :
    (∀ j, ∃ w : ℕ, wallet w ∧ Joined (A+D*j) w) ↔
      (∀ x, 0 < x → ∃ w, wallet w ∧ Joined x w) := by
  constructor
  · intro purchased x hx
    obtain ⟨j,p,q,_,route⟩:=Monks.progression_merger_above A D x 0 stride hx
    obtain ⟨w,paid,meet⟩:=purchased j
    exact ⟨w,paid,trans ⟨p,q,route⟩ meet⟩
  · intro allPositive j
    exact allPositive (A+D*j) (by omega)

theorem fixed_purse (A D B : ℕ) (pos : 0 < A) (stride : 0 < D)
    (fund : ∀ j, ∃ w, (0 < w ∧ 196609*w ≤ B) ∧ Joined (A+D*j) w)
    (rooted : ∀ w, 0 < w → 196609*w ≤ B → Joined w 1) :
    ∀ x, 0 < x → Joined x 1 := by
  intro x hx
  obtain ⟨w,⟨pp,price⟩,route⟩:=(fixed_wallet_iff A D pos stride (fun w => 0 < w ∧ 196609*w ≤ B)).mp fund x hx
  exact trans route (rooted w pp price)

#print axioms fixed_wallet_iff
#print axioms fixed_purse

#print axioms fixed_iff
#print axioms controls
end CollatzConjecture.HeightOneCofinalPullback
