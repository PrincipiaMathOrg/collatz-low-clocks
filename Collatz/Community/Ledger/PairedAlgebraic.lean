import Collatz.Community.Ledger.OrbitPlaneCurves
import Collatz.Community.Ledger.PairedChartRigidity

namespace CollatzConjecture.PairedChart
open Function CurveVisit
set_option maxHeartbeats 1600000

private theorem row_orbit {W : ℕ → ℕ} {b : ℕ → Bool}
    (base : 5<W 0) (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i)) :
    (StrictMono W) ∧ ∀ i, shortcutStep^[3*i] (W 0-5)+5 = W i := by
  have inc : StrictMono W := by
    apply strictMono_nat_of_lt_succ
    intro n
    have p := Wpos (by omega) input n
    have h := input n
    omega
  refine ⟨inc,?_⟩
  intro i
  induction i with
  | zero => simpa using Nat.sub_add_cancel (show 5 ≤ W 0 by omega)
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*i) 3,iterate_add_apply]
    let x := shortcutStep^[3*i] (W 0-5)
    have y : x+5 = W i := ih
    have z := physical x
    have h := input i
    change shortcutStep (shortcutStep (shortcutStep x)) + 5 = W (i+1)
    cases e : b i
    · rw [e] at h
      simp only [bit,Bool.false_eq_true,↓reduceIte] at h
      rw [show x%8=3 by omega] at z
      norm_num [count,fee] at z
      linarith only [z,y,h]
    · rw [e] at h
      simp only [bit,↓reduceIte] at h
      rw [show x%8=6 by omega] at z
      norm_num [count,fee] at z
      linarith only [z,y,h]

/-- The full-language rigidity result extends to any polynomial
relation between sampled orbits, without a degree bound. -/
theorem algebraic_cuts {W I T : ℕ → ℕ} {b : ℕ → Bool} {y K L : ℕ} {P : Biv}
    (hp : P ≠ 0) (base : 5<W 0)
    (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i))
    (mi : StrictMono I) (mt : StrictMono T)
    (ci : ∀ j, I (j+1)-I j ≤ K) (ct : ∀ j, T (j+1)-T j ≤ L)
    (ey : Esc (fun j => shortcutStep^[T j] y))
    (eq : ∀ j, val P (W (I j)-5 : ℕ) (shortcutStep^[T j] y) = 0) (full : Rich b) :
    ∃ k l : ℕ, Only (fun i => W (k+i))
      (fun i => shortcutStep^[l+3*i] y) (fun i => b (k+i)) := by
  obtain ⟨inc,row⟩ := row_orbit base input
  let s j := 3*I j
  have ms : StrictMono s := by
    intro i j h
    have h' := mi h
    unfold s
    omega
  have cs (j : ℕ) : s (j+1)-s j ≤ 3*K := by
    have := ci j
    unfold s
    omega
  let X j := shortcutStep^[s j] (W 0-5)
  have rx (j : ℕ) : X j+5 = W (I j) := row (I j)
  have ex : Esc X := by
    intro M
    obtain ⟨n,l⟩ := exists_nat_gt M
    refine ⟨n+5,?_⟩
    intro j h
    have a := (inc.comp mi).id_le j
    change j ≤ W (I j) at a
    have := rx j
    exact l.trans_le (by exact_mod_cast (show n ≤ X j by omega))
  have hit (i : ℕ) : val P (X i) (shortcutStep^[T i] y) = 0 := by
    rw [show X i=W (I i)-5 by have := rx i; omega]
    exact eq i
  obtain ⟨f,N,fin,h⟩ := affine_cover hp ms mt cs ct ex ey hit
  let g (j : ℕ) := (5*(f (N+j)).1,5*(f (N+j)).1-(f (N+j)).2)
  have fg : (Set.range g).Finite := mapped (after fin (N+·)) (fun z => (5*z.1,5*z.1-z.2))
  refine moving_cuts (I:=fun j => I (N+j)) (T:=fun j => T (N+j)) fg (by omega) input
    (fun _ _ h => mi (Nat.add_lt_add_left h N)) (fun _ _ h => mt (Nat.add_lt_add_left h N))
    (K:=K) (L:=L) (fun j => ci (N+j)) (fun j => ct (N+j)) ?_ ?_ full
  · intro j
    have e := (h (N+j) (by omega)).2
    have p : (X (N+j):ℚ)+5 = (W (I (N+j)):ℚ) := by exact_mod_cast rx (N+j)
    change (shortcutStep^[T (N+j)] y:ℚ) = _
    dsimp only [g]
    rw [e,←p]
    unfold X s
    ring
  · intro j
    exact mul_pos (by norm_num) (h (N+j) (by omega)).1

end CollatzConjecture.PairedChart
