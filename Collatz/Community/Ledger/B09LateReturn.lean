import Collatz.Community.Ledger.B09OddReturn

/-! For the convergence predicate itself, late returns force agreement regardless
of the slopes, the signs of intermediate ranks or the relative clock rates. -/
namespace CollatzConjecture.B09LateReturn
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
local notation "T" => shortcutStep

def Reaches (x : ℕ) := ∃ n : ℕ, T^[n] x = 1

theorem inv (x : ℕ) : Reaches x ↔ Reaches (T x) := by
  constructor
  · rintro ⟨_|n,h⟩
    · change x=1 at h
      exact ⟨1,by rw [h];decide +kernel⟩
    · exact ⟨n,by rw [Function.iterate_succ_apply] at h;exact h⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,by rw [Function.iterate_succ_apply];exact h⟩

theorem stay (n : ℕ) : T^[n] 1=1 ∨ T^[n] 1=2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide +kernel

theorem late {x n : ℕ} (h : T^[n] x=1) {m : ℕ} (ge : n ≤ m) :
    T^[m] x=1 ∨ T^[m] x=2 := by
  rw [show m=m-n+n by omega,Function.iterate_add_apply,h]
  exact stay _

theorem transfer {x m : ℕ} (h : Reaches (T^[m] x)) : Reaches x := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+m,by rw [Function.iterate_add_apply];exact hn⟩

def Visits (x y : ℕ) :=
  ∀ N : ℕ, ∃ m n w : ℕ, N ≤ m ∧ N ≤ n ∧ 0<w ∧
    T^[m] x=w ∧ T^[n] y=9*w-1

theorem agree {x y : ℕ} (v : Visits x y) : Reaches x ↔ Reaches y := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨m,n,w,gm,_,_,e,f⟩ := v t
    have hw := late ht gm
    rw [e] at hw
    apply transfer (m:=n)
    rw [f]
    rcases hw with h|h
    · exact ⟨3,by rw [h];decide +kernel⟩
    · exact ⟨9,by rw [h];decide +kernel⟩
  · rintro ⟨t,ht⟩
    obtain ⟨m,n,w,_,gn,p,_,f⟩ := v t
    have hw := late ht gn
    omega

theorem close {g j b q : ℕ} (paid : Paid Reaches (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (v : Visits g (9*g-1)) : Q Reaches (b9 j) :=
  (B09OddReturn.at_depth inv paid scale run).mpr (agree v)
#print axioms close
end CollatzConjecture.B09LateReturn
