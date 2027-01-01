import Collatz.Community.Ledger.Row314RayFirstFailureCriteria
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic

namespace CollatzConjecture.Row314AngularFirstDeterminant

noncomputable section

/-- The two root charges (a+b,a-b) in the closed first quadrant. -/
abbrev Charge := ℕ × ℕ

/-- A surviving monomial after pairing the fourth coordinate with its negative. -/
def Occupied (n : ℕ) (w : Charge) : Prop :=
  ∃ a b c : ℤ, a + b = (w.1 : ℤ) ∧ a - b = (w.2 : ℤ) ∧
    c % 3 = 1 ∧ a^2 + b^2 + c^2 = 2 * (n : ℤ)

open Classical in
def shell (n : ℕ) (w : Charge) : ZMod 2 := if Occupied n w then 1 else 0

open Classical in
def marked (n : ℕ) (w : Charge) : ZMod 2 := if ReachesOne (n+2) then 0 else shell n w

def A (w : Charge) : PowerSeries (ZMod 2) := PowerSeries.mk (fun n => shell n w)
def M (w : Charge) : PowerSeries (ZMod 2) := PowerSeries.mk (fun n => marked n w)
def determinant (w : Charge) := M w * A (0,0) - A w * M (0,0)

theorem shell_zero (w : Charge) : shell 0 w = 0 := by
  classical
  apply ite_eq_right
  rintro ⟨a,b,c,_,_,unit,eq⟩
  norm_num at eq
  have hc : c^2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have : c = 0 := by simpa using hc
  omega

private theorem zero_charge {n : ℕ} (oc : Occupied n (0,0)) :
    ∃ c : ℤ, c^2 = 2*(n : ℤ) := by
  obtain ⟨a,b,c,h₁,h₂,_,eq⟩ := oc
  change a + b = 0 at h₁
  change a - b = 0 at h₂
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  exact ⟨c,by simpa [ha,hb] using eq⟩

theorem zero_at_odd (n : ℕ) (odd : n % 2 = 1) : shell n (0,0) = 0 := by
  classical
  apply ite_eq_right
  intro oc
  obtain ⟨c,h⟩ := zero_charge oc
  have mod4 : c^2 % 4 = 0 ∨ c^2 % 4 = 1 := by
    rw [pow_two,Int.mul_emod]
    have r : c%4=0 ∨ c%4=1 ∨ c%4=2 ∨ c%4=3 := by omega
    rcases r with r|r|r|r <;> rw [r] <;> decide
  omega

theorem zero_at_two : shell 2 (0,0) = 1 := by
  classical
  exact ite_eq_left ⟨0,0,-2,by decide,by decide,by decide,by decide⟩

private theorem reaches_double (x : ℕ) (reach : ReachesOne x) : ReachesOne (2*x) := by
  obtain ⟨i,hit⟩ := reach
  refine ⟨i+1,?_⟩
  rw [Function.iterate_succ_apply]
  refine Eq.trans ?_ hit
  apply congrArg
  change (if Even (2*x) then 2*x/2 else _) = x
  rw [ite_eq_left (show Even (2*x) from ⟨x,by omega⟩)]
  omega

/-- The order statement is for the actual ordinary reaching mark. -/
def First (N : ℕ) : Prop :=
  0 < N ∧ ¬ ReachesOne N ∧ ∀ x, 0 < x → x < N → ReachesOne x

private theorem neighbors {N : ℕ} (h : First N) :
    2 < N ∧ N % 2 = 1 ∧ ReachesOne (N+1) := by
  obtain ⟨pos, bad, prior⟩ := h
  have root : ReachesOne 1 := ⟨0,rfl⟩
  have notOne : N ≠ 1 := fun eq => bad (eq ▸ root)
  have odd : N%2 = 1 := by
    by_contra no
    obtain ⟨k,eq⟩ : ∃ k, N=2*k := ⟨N/2,by omega⟩
    exact bad (eq ▸ reaches_double k (prior k (by omega) (by omega)))
  refine ⟨by omega,odd,?_⟩
  have eq : N+1 = 2*((N+1)/2) := by omega
  exact eq ▸ reaches_double _ (prior _ (by omega) (by omega))

private theorem early {N n : ℕ} (h : First N) (lt : n < N-2) (w : Charge) :
    marked n w = 0 := by
  classical
  exact ite_eq_left (h.2.2 _ (by omega) (by omega))

private theorem early_anchor {N n : ℕ} (h : First N) (lt : n < N) : marked n (0,0) = 0 := by
  classical
  obtain ⟨large,odd,following⟩ := neighbors h
  by_cases lower : n < N-2
  · exact early h lower _
  by_cases eq : n = N-2
  · have odd' : n%2=1 := by omega
    simp [marked,zero_at_odd n odd']
  · exact ite_eq_left (show ReachesOne (n+2) by rw [show n+2=N+1 by omega]; exact following)

private theorem vanish_right {N k : ℕ} (h : First N) (hk : k ≤ N) (w : Charge) :
    PowerSeries.coeff k (A w * M (0,0)) = 0 := by
  classical
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij mem
  have add : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
  by_cases lt : ij.2 < N
  · simp [M,early_anchor h lt]
  · have fst : ij.1=0 := by omega
    simp [A,fst,shell_zero]

private theorem left_summand {N k : ℕ} (h : First N) (hk : k ≤ N)
    (w : Charge) (ij : ℕ × ℕ) (sum : ij.1+ij.2=k) (ne : ij ≠ (N-2,2)) :
    marked ij.1 w * shell ij.2 (0,0) = 0 := by
  have large := (neighbors h).1
  by_cases lt : ij.1 < N-2
  · rw [early h lt,zero_mul]
  · have small : ij.2 < 2 := by
      by_contra no
      exact ne (Prod.ext (by omega) (by omega))
    rcases (show ij.2=0 ∨ ij.2=1 by omega) with d|d
    · rw [d,shell_zero,mul_zero]
    · rw [d,zero_at_odd 1 (by decide),mul_zero]

theorem coefficient_before {N k : ℕ} (h : First N) (lt : k < N) (w : Charge) :
    PowerSeries.coeff k (determinant w) = 0 := by
  classical
  rw [determinant,map_sub,vanish_right h lt.le,sub_zero,PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij mem
  have sum := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
  have large := (neighbors h).1
  simp only [M,A,PowerSeries.coeff_mk]
  apply left_summand h lt.le w ij sum
  rintro rfl
  change N-2+2=k at sum
  omega

theorem coefficient_at {N : ℕ} (h : First N) (w : Charge) :
    PowerSeries.coeff N (determinant w) = shell (N-2) w := by
  classical
  have large := (neighbors h).1
  have idN : N-2+2=N := by omega
  rw [determinant,map_sub,vanish_right h le_rfl,sub_zero,PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (N-2,2)]
  · simp [M,A,marked,idN,h.2.1,zero_at_two]
  · intro ij mem ne
    simpa only [M,A,PowerSeries.coeff_mk] using left_summand h le_rfl w ij (Finset.HasAntidiagonal.mem_antidiagonal.mp mem) ne
  · exact fun absent => False.elim (absent (Finset.HasAntidiagonal.mem_antidiagonal.mpr idN))

/-- This is the sole three-square representation input. -/
def OddShells := ∀ n : ℕ, n%2=1 → ∃ w : Charge, Occupied n w

theorem first_nonzero {N : ℕ} (h : First N) (geometry : OddShells) :
    (∀ k < N, ∀ w, PowerSeries.coeff k (determinant w) = 0) ∧
    ∃ w, PowerSeries.coeff N (determinant w) = 1 := by
  classical
  have data := neighbors h
  obtain ⟨w,occupied⟩ := geometry (N-2) (by omega)
  exact ⟨fun _ lt w => coefficient_before h lt w, w,(coefficient_at h w).trans (ite_eq_left occupied)⟩

theorem vanishing_iff (geometry : OddShells) :
    (∀ w, determinant w = 0) ↔ ∀ n : ℕ, 0 < n → ReachesOne n := by
  classical
  constructor
  · intro zero
    by_contra broken
    obtain ⟨n,pos,bad⟩ : ∃ n : ℕ, 0 < n ∧ ¬ ReachesOne n := by
      push Not at broken
      exact broken
    let ex : ∃ n : ℕ, 0 < n ∧ ¬ ReachesOne n := ⟨n,pos,bad⟩
    let N := Nat.find ex
    have fail := Nat.find_spec ex
    have nf : First N := ⟨fail.1,fail.2,fun x xp lt => by
      by_contra bx
      exact Nat.find_min ex lt ⟨xp,bx⟩⟩
    obtain ⟨w,coeff⟩ := (first_nonzero nf geometry).2
    rw [zero w,map_zero] at coeff
    exact zero_ne_one coeff
  · intro all w
    have mz (v : Charge) : M v = 0 := by
      ext n
      simp [M,marked,all _ (by omega : 0 < n+2)]
    simp [determinant,mz]

theorem goals_iff (geometry : OddShells) :
    Row314RayFirstFailureCriteria.Goals ↔ ∀ w, determinant w = 0 :=
  Row314RayFirstFailureCriteria.goals_iff.trans (vanishing_iff geometry).symm

end
end CollatzConjecture.Row314AngularFirstDeterminant
