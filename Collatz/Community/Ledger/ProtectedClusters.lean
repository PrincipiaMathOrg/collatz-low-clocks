import Collatz.Community.Ledger.FirstHighVisit
import Collatz.Community.Ledger.HighRise

/- Even many overlapping consecutive high rises can precede every
   smaller visitor. A universal count barrier via least high sources. -/
namespace CollatzConjecture.ProtectedClusters
open Function HighRise FirstHighVisit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

def Last (n : ℕ) : ℕ → Prop
  | 0 => False
  | j+1 => Mark n n j

/-- Number of adjacent pairs of marked steps so far. Three consecutive
    marks contribute two. -/
noncomputable def pairs (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => pairs n j + if Last n j ∧ Mark n n j then 1 else 0

def Bound (n k x : ℕ) : Prop :=
  5*2^k*(x+1) ≤ 3^k*(16*n+5)

theorem relax {n k x : ℕ} (h : Bound n k x) : Bound n (k+1) x := by
  unfold Bound at *
  rw [pow_succ,pow_succ]
  linarith only [h,Nat.zero_le (3^k*(16*n+5))]

/-- A non-marked step pays for a subsequent isolated rise. -/
theorem account {n : ℕ} (hn : 0<n) (j : ℕ) :
    Bound n (pairs n j+1) (shortcutStep^[j] n) ∧
    (¬Last n j → Bound n (pairs n j) (shortcutStep^[j] n)) := by
  induction j with
  | zero =>
    have h : Bound n 0 n := by unfold Bound;norm_num;omega
    exact ⟨relax h,fun _ => h⟩
  | succ j ih =>
    by_cases hm : Mark n n j
    · refine ⟨?_,fun h => False.elim (h hm)⟩
      have old : Bound n (pairs n (j+1)) (shortcutStep^[j] n) := by
        rw [pairs]
        by_cases hl : Last n j
        · rw [ite_eq_left ⟨hl,hm⟩];exact ih.1
        · rw [ite_eq_right (fun h => hl h.1),add_zero];exact ih.2 hl
      have h : 2*(shortcutStep^[j+1] n+1)=3*(shortcutStep^[j] n+1) := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one hm.1]
        have := hm.1
        omega
      unfold Bound at old ⊢
      rw [pow_succ,pow_succ]
      linarith only [old,congrArg (fun t => 2^pairs n (j+1)*t) h]
    · have cur : Bound n (pairs n (j+1)) (shortcutStep^[j+1] n) := by
        rw [pairs,ite_eq_right (fun h => hm h.2),add_zero]
        by_cases hlow : 5*shortcutStep^[j+1] n ≤ 16*n
        · unfold Bound
          have h := Nat.mul_le_mul (Nat.pow_le_pow_left (show 2≤3 by decide) (pairs n j))
            (show 5*(shortcutStep^[j+1] n+1) ≤ 16*n+5 by omega)
          linarith only [h]
        have he : shortcutStep^[j] n%2=0 := by
          by_contra! h
          exact hm ⟨by omega,by omega⟩
        have hstep : 3*(shortcutStep^[j+1] n+1) ≤ 2*(shortcutStep^[j] n+1) := by
          have := shortcutIterate_pos hn j
          rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero he]
          omega
        have old := ih.1
        unfold Bound at old ⊢
        rw [pow_succ,pow_succ] at old
        linarith only [old,Nat.mul_le_mul_left (5*2^pairs n j) hstep]
      exact ⟨relax cur,fun _ => cur⟩

theorem cost {n r j : ℕ} (hn : 0<n) (hu : n<2^(r+3))
    (hh : 3^(r+3)≤ shortcutStep^[j] n+1) : r≤ pairs n j := by
  by_contra! h
  have h1 := (account hn j).1
  have h2 : Bound n r (shortcutStep^[j] n) := by
    have : ∀ u, pairs n j+1≤ u → Bound n u (shortcutStep^[j] n) := by
      intro u hu'
      induction u,hu' using Nat.le_induction with
      | base => exact h1
      | succ _ _ ih => exact relax ih
    exact this r h
  unfold Bound at h2
  rw [pow_add] at hu hh
  have lo := Nat.mul_le_mul_left (5*2^r) hh
  have hi := Nat.mul_lt_mul_of_pos_left
    (show 16*n+5 < 135*2^r by norm_num at hu;omega) (by positivity : 0<3^r)
  linarith only [lo,h2,hi]

/-- At least r consecutive pairs on the way to a high threshold,
    with no smaller visitor at any competing clock through that hit. -/
theorem barrier (r : ℕ) :
    ∃ n j, 1<n ∧ n<2^(r+3) ∧ r+3≤ j ∧ r≤ pairs n j ∧ ¬MergeBy j n := by
  have hex : Hits (3^(r+3)) (2^(r+3)-1) := by
    have hp : 4≤ (2:ℕ)^(r+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤ r+3)
    refine ⟨by omega,r+3,?_⟩
    simpa using (shortcutIterate_two_pow_mul_sub_one_add_one (r+3) (n:=1) (by decide)).ge
  have ex : ∃ n, Hits (3^(r+3)) n := ⟨_,hex⟩
  let n := Nat.find ex
  have hall : ∀ m, Hits (3^(r+3)) m → n ≤ m := fun _ hm => Nat.find_min' ex hm
  have hn : n<2^(r+3) := by have := hall _ hex;have := hex.1;omega
  obtain ⟨hp,j,hj⟩ := (show Hits (3^(r+3)) n from Nat.find_spec ex)
  have h1 : 1<n := by
    by_contra! h
    rw [show n=1 by omega] at hj
    have := one_stays_small j
    have hu : 9≤ (3:ℕ)^(r+3) := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤ r+3)
    omega
  exact ⟨n,j,h1,hn,time_lower_bound hn hj,cost hp hn hj,first_source_protected hall ⟨j,le_rfl,hj⟩⟩

theorem below71 :
    ∃ n j, 1<n ∧ n<2^71 ∧ 71≤ j ∧ 68≤ pairs n j ∧ ¬MergeBy j n := barrier 68

#print axioms below71

end CollatzConjecture.ProtectedClusters
