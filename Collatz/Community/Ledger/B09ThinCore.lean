import Collatz.Community.Ledger.B09AfterHop

/-! Only a subset of Through is needed. The price of a long triple
is 3v/2 rounded up. Two short residue classes disappear entirely. -/
namespace CollatzConjecture.B09ThinCore
open AdjacentSmoothTransport B09BottomDescent B09FixedHop B09RankInterval B09AfterHop
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500

def Keep (V v : ℕ) : Prop :=
  if flag (3*v+1) then 3*v≤2*V else v%9≠0 ∧ v%9≠6

def Thin (P : ℕ → Prop) (V : ℕ) : Prop :=
  ∀ v, v%8=5 → v≤V → Keep V v → (P (3*v) ↔ P v)

def Wide (V n : ℕ) : Prop :=
  3*n≤4*V ∨ (2*n≤3*V ∧ n%96≠27) ∨
  (n≤2*V ∧ (n%3=2 ∨ n%4=1 ∨ n%24=15)) ∨ (3*n≤8*V ∧ n%2=0)

theorem ofThrough {P : ℕ → Prop} {V : ℕ} (h : Through P V) : Thin P V :=
  fun v a b _ => h v a b

theorem mono {P : ℕ → Prop} {U V : ℕ} (h : Thin P V) (le : U≤V) : Thin P U := by
  intro v bit sm k
  exact h v bit (by omega) (by unfold Keep at *;split_ifs at k ⊢ <;> omega)

theorem reverseFlag {n : ℕ} (pos : 0<n) : flag (2*n) = !flag n := by
  rw [flag,dite_eq_left (by omega),show 2*n/2=n by omega]

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem unit_case {V n : ℕ} (t : Thin P V) (odd : n%4=3) (tr : n%3=1)
    (fit : 2*n≤3*V) (ih : ∀ m, m < n → 0 < m → Wide V m → (P m ↔ P 1)) : P n ↔ P 1 := by
  have f := (fork inv (by omega : n%2=1))
  by_cases b : flag (n+1)=true
  · let v := (2*n+1)/3
    have h : v%8=5 ∧ 3*v=2*n+1 ∧ v≤V := by unfold v;omega
    by_cases a : v%3=0
    · let u := n/9
      have e : n=9*u+4 := by unfold u;omega
      have c := center inv u
      rw [←e] at c
      exact c.symm.trans (ih _ (by omega) (by omega) (Or.inl (by omega)))
    have l : flag (3*v+1)=false := by
      rw [show 3*v+1=2*(n+1) by omega,reverseFlag (by omega),b];rfl
    have k : Keep V v := by unfold Keep;rw [l];simp only [Bool.false_eq_true,if_false];omega
    rw [f.1 b,←h.2.1,t v h.1 h.2.2 k]
    exact ih v (by omega) (by omega) (Or.inl (by omega))
  exact (f.2 (by simpa using b)).trans (ih _ (by omega) (by omega) (Or.inl (by omega)))

private theorem middle_case {V n : ℕ} (t : Thin P V) (b : n%8=3) (tr : n%3=0)
    (fit : 3*n≤4*V ∨ (2*n≤3*V ∧ n%96≠27))
    (ih : ∀ m, m < n → 0 < m → Wide V m → (P m ↔ P 1)) : P n ↔ P 1 := by
  let u := n/8
  have e : n=8*u+3 ∧ u%3=0 := by unfold u;omega
  have c := center inv u
  rw [←e.1] at c
  refine c.trans ?_
  by_cases ev : (9*u+4)%2=0
  · exact (half inv ev).trans (ih _ (by omega) (by omega) (Or.inl (by omega)))
  by_cases o : (9*u+4)%4=1
  · exact (down inv o).trans (ih _ (by omega) (by omega) (Or.inl (by omega)))
  have f := fork inv (by omega : (9*u+4)%2=1)
  by_cases l : flag (9*u+4+1)=true
  · have k : Keep V (6*u+3) := by
      unfold Keep
      rw [show 3*(6*u+3)+1=2*(9*u+4+1) by omega,reverseFlag (by omega),l]
      norm_num
      omega
    rw [f.1 l,show 2*(9*u+4)+1=3*(6*u+3) by omega,
      t (6*u+3) (by omega) (by omega) k]
    exact ih _ (by omega) (by omega) (Or.inl (by omega))
  exact (f.2 (by simpa using l)).trans (ih _ (by omega) (by omega) (Or.inl (by omega)))

theorem wide {V n : ℕ} (t : Thin P V) (p : 0<n) (fee : Wide V n) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases one : n=1
    · rw [one]
    unfold Wide at fee
    by_cases ev : n%2=0
    · exact (half inv ev).trans (ih _ (by omega) (by omega) (Or.inl (by omega)))
    by_cases b : n%4=1
    · exact (down inv b).trans
        (ih _ (by omega) (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    by_cases two : n%3=2
    · have h := odd_label inv (x:=(2*n-1)/3) (y:=n) (by omega) (by omega)
      exact h.symm.trans (ih _ (by omega) (by omega) (Or.inl (by omega)))
    by_cases tr : n%3=1
    · exact unit_case inv t (by omega) tr (by omega) ih
    by_cases sev : n%8=7
    · have f := fork inv (by omega : n%2=1)
      by_cases h : flag (n+1)=true
      · have k : Keep V (n/3) := by
          unfold Keep
          rw [show 3*(n/3)=n by omega,h,ite_eq_left rfl]
          omega
        have z := t _ (by omega : n/3%8=5) (by omega) k
        rw [show 3*(n/3)=n by omega] at z
        exact z.trans (ih _ (by omega) (by omega) (Or.inl (by omega)))
      exact (f.2 (by simpa using h)).trans (ih _ (by omega) (by omega) (Or.inl (by omega)))
    exact middle_case inv t (by omega) (by omega) (by omega) ih

theorem low_thin {V a : ℕ} (t : Thin P V) (p : 0<a) (fee : Low V a) : P a ↔ P 1 :=
  wide inv t p (by unfold Low at fee;unfold Wide;omega)

theorem interval_thin {V n : ℕ} (t : Thin P V) (p : 0<n)
    (fee : 3*n+3<4*(V+1) ∨ n%3=1 ∧ 2*n+1<3*(V+1)) : P n ↔ P 1 :=
  wide inv t p (by unfold Wide;omega)

theorem exact_range {V : ℕ} :
    Thin P V ↔ ∀ n, 0<n → Wide V n → (P n ↔ P 1) := by
  refine ⟨fun t _ => wide inv t,?_⟩
  intro all v b s k
  refine Iff.trans ?_ (all v (by omega) (Or.inl (by omega))).symm
  by_cases f : flag (3*v+1)=true
  · unfold Keep at k
    rw [ite_eq_left f] at k
    exact all _ (by omega) (Or.inr (Or.inr (Or.inl ⟨k,Or.inr (Or.inr (by omega))⟩)))
  exact ((fork inv (by omega : (3*v)%2=1)).2 (by simpa using f)).trans
    (all _ (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))

#print axioms ofThrough
#print axioms mono
#print axioms reverseFlag
#print axioms wide
#print axioms low_thin
#print axioms interval_thin
#print axioms exact_range
end CollatzConjecture.B09ThinCore
