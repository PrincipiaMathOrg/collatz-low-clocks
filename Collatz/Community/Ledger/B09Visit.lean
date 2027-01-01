import Collatz.Community.Ledger.B09TwoReturns
import Collatz.Community.Ledger.B09Shallow
import Collatz.Community.Ledger.B09DescentClock

/-! Algebraic bound on the number of close visits along a nonnegative
rank segment. Scaled coordinates are X=2x+1, Y=2y+1, D=A*X-Y.
The statement applies also when no exact return occurs. -/
namespace CollatzConjecture.B09Visit
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- No visit cost when the new rank is zero or the difference too large. -/
def charge (m B E : ℕ) : ℕ :=
  if 1<B ∧ E ≤ m*(B-1) then 1 else 0

/-- Y,D are the old upper coordinate and difference. V,E are the new ones.
The upper parity multiplier f is either one or three. -/
theorem local_bound {m Y D V E B f x : ℕ}
    (pos : 0<D) (ep : 0<E) (bp : 0<B) (fp : 0<f)
    (odd : V%2=1) (even : E%2=0)
    (step : 2*V=f*Y+1) (diff : 2*E+1=f*D+B)
    (coord : V+E=B*(2*x+1)) (high : m*m≤x) :
    V/E + charge m B E ≤ Y/D := by
  let M := Y/D
  have h : Y+1 ≤ (M+1)*D := by
    have t := Nat.mod_lt Y pos
    have e := Nat.mod_add_div Y D
    unfold M
    rw [Nat.add_mul,Nat.mul_comm (Y/D)]
    omega
  have main : 2*V+(M+1)*(B-1) ≤ 2*((M+1)*E) := by
    have e := Nat.mul_le_mul_left f h
    have z : f*D+(B-1)=2*E := by omega
    have a : f*Y+f+(M+1)*(B-1) ≤ 2*((M+1)*E) := by
      calc
        _ = f*(Y+1)+(M+1)*(B-1) := by ring
        _ ≤ f*((M+1)*D)+(M+1)*(B-1) := Nat.add_le_add_right e _
        _ = (M+1)*(f*D+(B-1)) := by ring
        _ = _ := by rw [z];ring
    omega
  have strict (k : ℕ) (le : V≤k*E) : V/E<k := by
    apply (Nat.div_lt_iff_lt_mul ep).mpr
    have rem : (k*E)%2=0 := by rw [Nat.mul_mod,even];simp
    omega
  have low : V<(M+1)*E := by
    have := strict (M+1) (by omega)
    exact (Nat.div_lt_iff_lt_mul ep).mp this
  unfold charge
  split
  next hit =>
    have large : 2*m≤M+1 := by
      by_contra! small
      have l : V+E < 2*m*B*m := by
        calc
          _ < (M+1)*E+E := Nat.add_lt_add_right low _
          _ = (M+1+1)*E := by ring
          _ ≤ 2*m*(m*B) := Nat.mul_le_mul (by omega) (hit.2.trans
            (Nat.mul_le_mul_left m (Nat.sub_le B 1)))
          _ = _ := by ring
      have u : 2*m*B*m ≤ V+E := by
        rw [coord,show 2*m*B*m=B*(2*(m*m)) by ring]
        exact Nat.mul_le_mul_left B (by omega)
      omega
    have e : 2*E≤(M+1)*(B-1) := by
      calc
        _ ≤ 2*(m*(B-1)) := Nat.mul_le_mul_left _ hit.2
        _ = 2*m*(B-1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ large
    rw [Nat.add_mul M 1 E,one_mul] at main
    exact strict M (by omega)
  next =>
    have := (Nat.div_lt_iff_lt_mul ep).mpr low
    change V/E+0≤M
    omega

open AdjacentSmoothTransport B09BottomDescent

/-- Along the two actual orbits, D is the scaled difference and z counts
arrivals satisfying the test. No bound on the rank or duration is required. -/
inductive Track (g m : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | start : Track g m g (9*g-1) 10 0
  | step {x y D z B E : ℕ} : Track g m x y D z →
      0<B → 0<E → E%2=0 →
      2*E+1=(1+2*(y%2))*D+B →
      2*shortcutStep y+1+E=B*(2*shortcutStep x+1) →
      Track g m (shortcutStep x) (shortcutStep y) E (z+charge m B E)

private theorem centered (y : ℕ) :
    2*(2*shortcutStep y+1)=(1+2*(y%2))*(2*y+1)+1 := by
  rcases show y%2=0 ∨ y%2=1 by omega with p|p
  · rw [shortcutStep_of_mod_two_eq_zero p,p];omega
  · rw [shortcutStep_of_mod_two_eq_one p,p];omega

variable {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
include inv
theorem count {m g x y D z : ℕ} (pg : 0<g)
    (low : ∀ u, 0<u → u < m*m → (P u ↔ P 1)) (path : Track g m x y D z) :
    0<D ∧ 0<x ∧ (P g ↔ P x) ∧
      ((P g ↔ P 1) ∨ (2*y+1)/D+z ≤ (18*g-1)/10) := by
  induction path with
  | start =>
    refine ⟨by decide,pg,Iff.rfl,Or.inr ?_⟩
    rw [show 2*(9*g-1)+1=18*g-1 by omega,Nat.add_zero]
  | @step x y D z B E _ pb pe even diff coord ih =>
    obtain ⟨pd,px,track,bound⟩ := ih
    have hx : 0<shortcutStep x := by
      have a := centered x
      have e := Nat.le_mul_of_pos_left (2*x+1) (by omega : 0<1+2*(x%2))
      omega
    have eq := track.trans (inv x)
    refine ⟨pe,hx,eq,?_⟩
    rcases bound with done|prior
    · exact Or.inl done
    by_cases high : m*m ≤ shortcutStep x
    · have debit := local_bound (m:=m) pd pe pb (by omega) (by omega) even (centered y) diff coord high
      exact Or.inr (by omega)
    · exact Or.inl (eq.trans (low _ hx (by omega)))

theorem close {j b q g x y D z m : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q) (lo : 6≤b)
    (run : 3^(b+1)*q+1=8*g) (price : 2048*(m*m) ≤ b9 j)
    (path : Track g m x y D z) (visits : (18*g-1)/10<z) : Q P (b9 j) := by
  have div : 64 ∣ 48341+59049*j := by
    rw [scale]
    exact dvd_mul_of_dvd_left (show 2^6 ∣ 2^b from pow_dvd_pow 2 lo) _
  have rhs := B09ArbitraryClock.six_right inv paid div
  rw [scale, shortcutLabel_two_pow_mul inv] at rhs
  have low : ∀ u, 0<u → u < m*m → (P u ↔ P 1) := by
    intro u pos lt
    exact interval inv paid pos (by clear * - lt price;omega)
  have hit := (count inv (by clear * - run;omega : 0<g) low path).2.2.2
  obtain good|bad := hit
  · rw [pow_succ,show 3^b*3*q=3*(3^b*q) by ring] at run
    obtain ⟨v,eq,odd,step⟩ : ∃ v, 3^b*q=4*v+1 ∧ v%2=1 ∧ 3*v+1=2*g :=
      ⟨3^b*q/4,by clear * - run;omega,by clear * - run;omega,by clear * - run;omega⟩
    rw [B09Shallow.raw inv scale eq,odd_label inv odd step.symm]
    exact good.trans rhs.symm
  · exact False.elim ((Nat.not_le_of_gt visits) ((Nat.le_add_left _ _).trans bad))

#print axioms close
end CollatzConjecture.B09Visit
