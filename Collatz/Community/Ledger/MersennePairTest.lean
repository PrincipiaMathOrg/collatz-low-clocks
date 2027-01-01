import Collatz.Community.Ledger.TriplingSparseWitness

/-!
Price one and its first rejected Mersenne value (S52).
The orbit test is independent of the first-column construction. In particular,
the exclusion in skip30 only needs the two adjacent labels and invariance.
-/

namespace CollatzConjecture.MersennePairTest
open Function
local notation "T" => shortcutStep
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

variable {P : ℕ → Prop} {k t z : ℕ}

theorem positive_exp {j : ℕ} (p : 0<j) : 1 < (2:ℕ)^j :=
  one_lt_pow₀ (by decide) p.ne'

theorem price_iff (pos : 0<z) (miss : ¬P (2^(k+1)*z-1))
    (low : ∀ n j : ℕ, 0<n → ¬P n → n+1=2^j*1 → z≤1) :
    z=1 ↔ ∃ j : ℕ, 0<j ∧ ¬P (2^j-1) := by
  constructor
  · intro eq
    exact ⟨k+1,by omega,by simpa only [eq,mul_one] using miss⟩
  rintro ⟨j,p,h⟩
  have := positive_exp p
  exact Nat.le_antisymm (low _ j (by omega) h (by omega)) pos

theorem three_mod (j : ℕ) : (3:ℕ)^j%4 = if j%2=0 then 1 else 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    split at ih <;> split <;> omega

theorem shape (scale : 4*t+1=3^k*z) (miss : ¬P (2^(k+1)*z-1))
    (first : ∀ n j : ℕ, 0<n → ¬P n → n+1=2^j*z → k+1≤j) (h : z=1) :
    4*t+1=3^k ∧ k%2=0 ∧ ¬P (2^(k+1)-1) ∧
      ∀ j : ℕ, 0<j → j≤k → P (2^j-1) := by
  subst z
  rw [mul_one] at scale miss
  refine ⟨scale,?_,miss,?_⟩
  · have p := three_mod k
    split at p <;> omega
  intro j p le
  by_contra bad
  have := positive_exp p
  have := first _ j (by omega) bad (by omega)
  omega

theorem labels (inv : ∀ n, P n ↔ P (T n)) (i n : ℕ) : P n ↔ P (T^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply]
    exact (inv n).trans (ih _)

theorem tower (inv : ∀ n, P n ↔ P (T n)) (j : ℕ) :
    P (2^j-1) ↔ P (3^j-1) := by
  have e := TriplingSparseWitness.tower j 1 (by decide)
  simp only [mul_one] at e
  exact (labels inv j _).trans (by rw [e])

theorem mixed (inv : ∀ n, P n ↔ P (T n)) (a b : ℕ) :
    P (2^a*3^b-1) ↔ P (2^(a+b)-1) := by
  have e := TriplingSparseWitness.tower a (3^b) (by positivity)
  rw [←pow_add] at e
  rw [labels inv a (2^a*3^b-1),e,tower inv]

theorem halve_three (u : ℕ) : T^[3] (8*u) = u := by
  change T (T (T (8*u))) = u
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem join_two {w : ℕ} (mod : w%4=3) :
    T^[2] (3*w-1) = T^[2] (w-1) := by
  change T (T (3*w-1)) = T (T (w-1))
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem merge {x d v : ℕ} (e : x+1=2^(d+3)*v) (res : (3^(d+2)*v)%4=3) :
    T^[d+5] x = T^[d+5] (9*x+1) := by
  have vp : 0 < v := by
    by_contra! a
    rw [show v=0 by omega,mul_zero] at e
    omega
  have lo : T^[d+3] x = 3*(3^(d+2)*v)-1 := by
    have h := TriplingSparseWitness.tower (d+3) v vp
    rw [←e,Nat.add_sub_cancel,pow_succ',mul_assoc] at h
    exact h
  have hi : T^[d+3] (9*x+1) = 3^(d+2)*v-1 := by
    have eq : 9*x+1 = 8*(2^d*(9*v)-1) := by
      rw [pow_add] at e
      have h : 2^d*(9*v) = 9*(2^d*v) := by ring
      have h' : 2^d*2^3*v = 8*(2^d*v) := by ring
      omega
    rw [eq,iterate_add_apply,halve_three,TriplingSparseWitness.tower _ _ (by positivity)]
    rw [pow_add]
    congr 1
    ring
  rw [show d+5=2+(d+3) by omega,iterate_add_apply,lo,iterate_add_apply,hi]
  exact join_two res

theorem up_three (x : ℕ) : T^[3] (24*x+2) = 9*x+1 := by
  change T (T (T (24*x+2))) = _
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem repunit (even : k%2=0) : 3^k = 8*((3^k-1)/8)+1 := by
  have p : (3:ℕ)^k%8=1 := by
    rw [show k=2*(k/2) by omega,pow_mul,Nat.pow_mod]
    change 1^(k/2)%8=1
    rw [one_pow]
    decide
  have pos : 0 < (3:ℕ)^k := by positivity
  omega

theorem first_repunit (inv : ∀ n, P n ↔ P (T n)) (even : k%2=0)
    (prev : P (2^k-1)) (no : ¬P (2^(k+1)-1)) :
    let x := (3^k-1)/8
    P x ∧ ¬P (9*x+1) ∧ ¬P (2^(k+2)-1) ∧
      ∀ d v : ℕ, x+1=2^(d+3)*v → (3^(d+2)*v)%4 ≠ 3 := by
  let x := (3^k-1)/8
  have e : 3^k = 8*x+1 := repunit even
  have yes := (tower inv _).mp prev
  rw [e,Nat.add_sub_cancel,labels inv 3 (8*x),halve_three] at yes
  have bad : ¬ P (3^(k+1)-1) := fun h => no ((tower inv _).mpr h)
  have eq : 3^(k+1)-1=24*x+2 := by rw [pow_succ,e];omega
  rw [eq,labels inv 3 (24*x+2),up_three] at bad
  refine ⟨yes,bad,?_,?_⟩
  · intro h
    have z := (tower inv _).mp h
    have id : 3^(k+2)-1 = 8*(9*x+1) := by rw [pow_add,e];omega
    rw [id,labels inv 3 (8*(9*x+1)),halve_three] at z
    exact bad z
  intro d v step res
  have same := merge step res
  exact bad ((labels inv _ _).mpr (same ▸ (labels inv (d+5) x).mp yes))

theorem skip30 (inv : ∀ n, P n ↔ P (T n)) (even : k%2=0)
    (prev : P (2^k-1)) (no : ¬P (2^(k+1)-1)) : k%64 ≠ 30 := by
  intro eq
  have phase : (3:ℕ)^k%256=185 := by
    have order : (3:ℕ)^64%256=1 := by decide +kernel
    have e : k=64*(k/64)+30 := by omega
    rw [e,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod _ (k/64),order,one_pow]
    decide +kernel
  obtain ⟨_,_,_,forbid⟩ := first_repunit inv even prev no
  let x := (3^k-1)/8
  have pos : 0 < (3:ℕ)^k := by positivity
  exact forbid 0 ((x+1)/8) (by unfold x;omega) (by unfold x;omega)

#print axioms price_iff
#print axioms shape
#print axioms mixed
#print axioms merge
#print axioms first_repunit
#print axioms skip30

end CollatzConjecture.MersennePairTest
