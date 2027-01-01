import Collatz.Community.Ledger.PairedCollisionPrefixes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! For any ray of unit intercept with stride 2^a 3^b,
refine the parameter by a power of three so every value has a
positive ancestor smaller than an arbitrary fraction of the parameter. -/
namespace CollatzConjecture.TernaryAncestors
open Function

private theorem double_iter (n x : ℕ) :
    shortcutStep^[n] (2^n*x) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ, mul_right_comm,
        shortcutStep_of_mod_two_eq_zero (by omega), show 2^n*x*2/2 = 2^n*x by omega]
    exact ih

private theorem choose_digit (x : ℕ) (hx : x%3 ≠ 0) :
    ∃ e r : ℕ, r%3 ≠ 0 ∧ 3*r+1 = 2^(e+1)*x := by
  have h : (2*x%3 = 1 ∧ 2*x%9 ≠ 1) ∨ (4*x%3 = 1 ∧ 4*x%9 ≠ 1) ∨
      (8*x%3 = 1 ∧ 8*x%9 ≠ 1) ∨ (16*x%3 = 1 ∧ 16*x%9 ≠ 1) := by omega
  rcases h with h|h|h|h
  · exact ⟨0, (2*x-1)/3, by omega, by norm_num; omega⟩
  · exact ⟨1, (4*x-1)/3, by omega, by norm_num; omega⟩
  · exact ⟨2, (8*x-1)/3, by omega, by norm_num; omega⟩
  · exact ⟨3, (16*x-1)/3, by omega, by norm_num; omega⟩

/-- Each inverse odd departure removes one factor of three in the stride.
Inserted inverse even steps keep the intercept prime to three. -/
theorem peel (a b x : ℕ) (hx : x%3 ≠ 0) :
    ∃ j c r : ℕ, r%3 ≠ 0 ∧ ∀ z : ℕ,
      shortcutStep^[j] (r+2^c*z) = x+2^a*3^b*z := by
  induction b generalizing a x with
  | zero => exact ⟨0,a,x,hx,by simp⟩
  | succ b ih =>
    obtain ⟨e,y,hy,eq⟩ := choose_digit x hx
    obtain ⟨j,c,r,hr,iter⟩ := ih (e+1+a) y hy
    refine ⟨e+1+j,c,r,hr,fun z => ?_⟩
    rw [iterate_add_apply,iter,iterate_succ_apply]
    have rel : 3*(y+2^(e+1+a)*3^b*z)+1 = 2*(2^e*(x+2^a*3^(b+1)*z)) := by
      rw [pow_add, pow_succ, pow_succ, mul_add 3,
          Nat.add_right_comm, eq, pow_succ]
      ring
    rw [shortcutStep_of_mod_two_eq_one (by omega), rel,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), double_iter]

private theorem unit_pow (a : ℕ) : (2:ℕ)^a%3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

private theorem refine_unit (r c L : ℕ) :
    ∃ u v : ℕ, 0 < v ∧ r+2^c*u+1 = 3^L*v := by
  induction L with
  | zero => exact ⟨0, r+1, by omega, by simp⟩
  | succ L ih =>
    obtain ⟨u,v,hv,eq⟩ := ih
    obtain ⟨i,w,hw,e⟩ : ∃ i w : ℕ, 0 < w ∧ v+2^c*i = 3*w := by
      have hh := unit_pow c
      have dis : v%3=0 ∨ (v+2^c)%3=0 ∨ (v+2^c*2)%3=0 := by
        have ha : 2^c%3=1 ∨ 2^c%3=2 := by omega
        have hb : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
        rcases ha with g|g <;> rcases hb with f|f|f <;> omega
      rcases dis with h|h|h
      · exact ⟨0,v/3,by omega,by rw [mul_zero]; omega⟩
      · have e : v+2^c = 3*((v+2^c)/3) := by omega
        have sp : 0 < v+2^c := by positivity
        rw [e] at sp
        exact ⟨1,(v+2^c)/3,by omega,by rw [mul_one]; exact e⟩
      · exact ⟨2,(v+2^c*2)/3,by omega,by omega⟩
    refine ⟨u+3^L*i,w,hw,?_⟩
    calc
      _ = r+2^c*u+1 + 3^L*(2^c*i) := by ring
      _ = 3^L*(v+2^c*i) := by rw [eq, mul_add]
      _ = _ := by rw [e, pow_succ, mul_assoc]


private theorem enough (w : ℕ) : w*2^(2*w) ≤ 3^(2*w) := by
  have h : 2^w * 2^(2*w) ≤ 3^(2*w) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := w)).le).trans h

/-- The same clock works on the entire refined ray, for any required factor K. -/
theorem small_ancestor (a b x K : ℕ) (hx : x%3 ≠ 0) (hk : 0 < K) :
    ∃ u L j : ℕ, ∀ z : ℕ, let w := u+3^L*z
      ∃ y : ℕ, 0 < y ∧ K*y < w+1 ∧ shortcutStep^[j] y = x+2^a*3^b*w := by
  obtain ⟨j,c,r,_,hit⟩ := peel a b x hx
  let C := r+1+2^c
  let L := 2*(K*C)
  have pc : 0 < C := by unfold C; positivity
  have pl : 0 < L := by unfold L; positivity
  obtain ⟨u,v,hv,e⟩ := refine_unit r c L
  refine ⟨u,L,j+L,fun z => ?_⟩
  let w := u+3^L*z
  let n := v+2^c*z
  have pn : 0 < n := by dsimp [n]; omega
  have eq : r+2^c*w+1 = 3^L*n := by
    unfold n w
    calc
      _ = r+2^c*u+1 + 3^L*(2^c*z) := by ring
      _ = _ := by rw [e, mul_add]
  have bound : 3^L*n ≤ C*(w+1) := by
    rw [← eq]
    unfold C
    rw [Nat.add_mul, Nat.mul_add (r+1) w 1, Nat.mul_add (2^c) w 1, Nat.mul_one, Nat.mul_one]
    calc
      _ ≤ (r+2^c*w+1) + ((r+1)*w+2^c) := Nat.le_add_right _ _
      _ = _ := by ac_rfl
  have gain : K*C*2^L ≤ 3^L := enough (K*C)
  have sh : K*(2^L*n) ≤ w+1 := by
    apply Nat.le_of_mul_le_mul_left _ pc
    calc
      _ = K*C*2^L*n := by ring
      _ ≤ _ := (Nat.mul_le_mul_right n gain).trans bound
  have big : 2 ≤ 2^L*n := by
    exact Nat.le_trans (show 2 ≤ 2^L from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) pl)
      (Nat.le_mul_of_pos_right _ pn)
  refine ⟨2^L*n-1,by omega, (Nat.mul_lt_mul_of_pos_left (by omega : 2^L*n-1 < 2^L*n) hk).trans_le sh, ?_⟩
  rw [iterate_add_apply]
  have s := shortcutIterate_two_pow_mul_sub_one_add_one L pn
  rw [← eq] at s
  rw [Nat.add_right_cancel s]
  exact hit w

end CollatzConjecture.TernaryAncestors

namespace CollatzConjecture.PairedTernaryLift

private theorem cube_lift (n : ℕ) :
    ∃ u : ℕ, 2 ^ (2 * 3 ^ n) = 1 + 3 ^ (n + 1) * (1 + 3 * u) := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    let r := 3 ^ n * (1 + 3 * u)
    refine ⟨u + (1 + 3 * u) * (r + r ^ 2), ?_⟩
    rw [pow_succ (3 : ℕ) n, ← Nat.mul_assoc, pow_mul, hu]
    dsimp only [r]
    ring

private theorem advance_eq {h W q : ℕ} (d : ℕ)
    (eq : 2 ^ h * W = 3603366 + 3 ^ 17 * q) :
    ∃ v : ℕ, 2 ^ (h + 2 * 3 ^ (12 + d)) * W =
      3603366 + 3 ^ 17 * (q + 3 ^ d * (2 + 3 * v)) := by
  obtain ⟨u, hu⟩ := cube_lift (12 + d)
  let v := 14828 + 3 ^ 12 * q + (44486 + 3 ^ 13 * q) * u
  refine ⟨v, ?_⟩
  rw [pow_add, Nat.mul_comm (2 ^ h), Nat.mul_assoc, eq, hu,
    show 12 + d + 1 = 13 + d by omega, pow_add]
  dsimp only [v]
  ring

private theorem advance {h W q : ℕ} (d : ℕ)
    (eq : 2 ^ h * W = 3603366 + 3 ^ 17 * q) :
    ∃ H Q v : ℕ, h ≤ H ∧ 2 ^ H * W = 3603366 + 3 ^ 17 * Q ∧
      Q = q + 3 ^ d * (2 + 3 * v) := by
  obtain ⟨v, ev⟩ := advance_eq d eq
  exact ⟨h + 2 * 3 ^ (12 + d), q + 3 ^ d * (2 + 3 * v), v,
    Nat.le_add_right _ _, ev, rfl⟩

theorem refine_lift {h W q a : ℕ} (d : ℕ)
    (eq : 2 ^ h * W = 3603366 + 3 ^ 17 * q) (le : a ≤ q) :
    ∃ H Q z : ℕ, h ≤ H ∧ 2 ^ H * W = 3603366 + 3 ^ 17 * Q ∧
      Q = a + 3 ^ d * z := by
  induction d with
  | zero => exact ⟨h, q, q - a, le_rfl, eq, by simp [Nat.add_sub_of_le le]⟩
  | succ d ih =>
    obtain ⟨H, Q, z, hH, e, qz⟩ := ih
    by_cases h0 : z % 3 = 0
    · refine ⟨H, Q, z / 3, hH, e, ?_⟩
      rw [qz, pow_succ, Nat.mul_assoc, show 3 * (z / 3) = z by omega]
    obtain ⟨H₁, Q₁, v₁, h₁, e₁, q₁⟩ := advance d e
    by_cases h1 : z % 3 = 1
    · refine ⟨H₁, Q₁, (z + (2 + 3 * v₁)) / 3, hH.trans h₁, e₁, ?_⟩
      rw [q₁, qz, Nat.add_assoc, ← Nat.mul_add, pow_succ, Nat.mul_assoc,
        show 3 * ((z + (2 + 3 * v₁)) / 3) = z + (2 + 3 * v₁) by omega]
    obtain ⟨H₂, Q₂, v₂, h₂, e₂, q₂⟩ := advance d e₁
    let s := z + (2 + 3 * v₁) + (2 + 3 * v₂)
    have hs : 3 * (s / 3) = s := by dsimp only [s]; omega
    refine ⟨H₂, Q₂, s / 3, (hH.trans h₁).trans h₂, e₂, ?_⟩
    rw [pow_succ, Nat.mul_assoc, hs, q₂, q₁, qz]
    dsimp only [s]
    ring

private theorem advance_many {h W q : ℕ} (d n : ℕ)
    (eq : 2 ^ h * W = 3603366 + 3 ^ 17 * q) :
    ∃ w : ℕ, 2 ^ (h + 2 * 3 ^ (12 + d) * n) * W =
      3603366 + 3 ^ 17 * (q + 3 ^ d * (2 * n + 3 * w)) := by
  induction n with
  | zero => exact ⟨0, by simpa using eq⟩
  | succ n ih =>
    obtain ⟨w, ew⟩ := ih
    obtain ⟨v, ev⟩ := advance_eq d ew
    refine ⟨w + v, ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, ev]
    ring

private theorem digit_choice {c : ℕ} (hc : c % 3 ≠ 0) (z : ℕ) :
    ∃ m t : ℕ, z + 2 * (c * m) = 3 * t := by
  by_cases h0 : z % 3 = 0
  · exact ⟨0, z / 3, by omega⟩
  by_cases h1 : (z + 2 * c) % 3 = 0
  · exact ⟨1, (z + 2 * c) / 3, by omega⟩
  refine ⟨2, (z + 4 * c) / 3, ?_⟩
  by_cases hc1 : c % 3 = 1 <;> by_cases hz1 : z % 3 = 1 <;> omega

private theorem shift_ray {h W q c d b k u z : ℕ} (m : ℕ)
    (eq : 2 ^ (h + (3 ^ d * c) * u) * W =
      3603366 + 3 ^ 17 * (q + 3 ^ d * (b + 3 ^ k * z))) :
    ∃ w : ℕ, 2 ^ (h + (3 ^ d * c) * (u + 2 * 3 ^ (12 + k) * m)) * W =
      3603366 + 3 ^ 17 * (q + 3 ^ d * (b + 3 ^ k * (z + 2 * (c * m) + 3 * w))) := by
  obtain ⟨w, ew⟩ := advance_many (d + k) (c * m) eq
  refine ⟨w, ?_⟩
  rw [show h + (3 ^ d * c) * (u + 2 * 3 ^ (12 + k) * m) =
    h + (3 ^ d * c) * u + 2 * 3 ^ (12 + (d + k)) * (c * m) by ring, ew]
  ring

theorem height_ray {h W q : ℕ} (c d b L : ℕ) (hc : c % 3 ≠ 0)
    (eq : 2 ^ h * W = 3603366 + 3 ^ 17 * q) :
    ∃ u v : ℕ, 0 < v ∧ ∀ r : ℕ, ∃ z : ℕ,
      2 ^ (h + (3 ^ d * c) * (u + v * r)) * W =
        3603366 + 3 ^ 17 * (q + 3 ^ d * (b + 3 ^ L * z)) := by
  have start : ∃ u z : ℕ, 2 ^ (h + (3 ^ d * c) * u) * W =
      3603366 + 3 ^ 17 * (q + 3 ^ d * (b + 3 ^ L * z)) := by
    induction L with
    | zero =>
      obtain ⟨w, ew⟩ := advance_many d (c * b) eq
      have hb : b ≤ 2 * (c * b) + 3 * w := by
        have : b ≤ c * b := Nat.le_mul_of_pos_left b (by omega)
        omega
      refine ⟨2 * 3 ^ 12 * b, 2 * (c * b) + 3 * w - b, ?_⟩
      rw [pow_zero, Nat.one_mul, Nat.add_sub_of_le hb,
        show (3 ^ d * c) * (2 * 3 ^ 12 * b) = 2 * 3 ^ (12 + d) * (c * b) by ring]
      exact ew
    | succ k ih =>
      obtain ⟨u, z, ez⟩ := ih
      obtain ⟨m, t, ht⟩ := digit_choice hc z
      obtain ⟨w, ew⟩ := shift_ray m ez
      refine ⟨u + 2 * 3 ^ (12 + k) * m, t + w, ?_⟩
      rw [ht, ← Nat.mul_add, ← Nat.mul_assoc (3 ^ k), ← pow_succ] at ew
      exact ew
  obtain ⟨u, z, ez⟩ := start
  refine ⟨u, 2 * 3 ^ (12 + L), Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), ?_⟩
  intro r
  obtain ⟨w, ew⟩ := shift_ray r ez
  exact ⟨z + 2 * (c * r) + 3 * w, ew⟩

end CollatzConjecture.PairedTernaryLift


namespace CollatzConjecture.PairedTernaryAncestors
open PairedInitialClocks OneFamilyComponentMinimum

/-- Both witnesses join already at the first step from the respective
source. Their clocks i and j can be much longer than that first step. -/
def Witnesses (K i j q : ℕ) : Prop :=
  (∃ u : ℕ, 0 < u ∧ K*u < t q ∧ shortcutStep^[i] u = shortcutStep (t q)) ∧
  (∃ v : ℕ, 0 < v ∧ K*v < t q ∧ shortcutStep^[j] v = shortcutStep (m q))

theorem excluded {K i j q : ℕ} (hk : 0 < K) (w : Witnesses K i j q) :
    ¬ ComponentMin (t q) ∧ ¬ ComponentMin (m q) := by
  obtain ⟨⟨u,pu,lt,eu⟩,⟨v,pv,lv,ev⟩⟩ := w
  have tm : t q < m q := by unfold t m; omega
  exact ⟨fun h => (h u pu ⟨1,i,eu.symm⟩).not_gt
           ((Nat.le_mul_of_pos_left _ hk).trans_lt lt),
    fun h => (h v pv ⟨1,j,ev.symm⟩).not_gt
           ((Nat.le_mul_of_pos_left _ hk).trans_lt (lv.trans tm))⟩

private theorem t_one (q : ℕ) : shortcutStep (t q) = 592475+21233664*q := by
  unfold t
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem m_one (q : ℕ) : shortcutStep (m q) = 5061497+181398528*q := by
  unfold m
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem ray_bound (a d z : ℕ) : z+1 ≤ t (a+3^d*z) := by
  have := Nat.le_mul_of_pos_left z (by positivity : 0 < (3:ℕ)^d)
  unfold t
  omega

private theorem t_refine (a d K : ℕ) (hk : 0 < K) :
    ∃ u L i : ℕ, ∀ z : ℕ, let q := a+3^d*(u+3^L*z)
      ∃ y : ℕ, 0 < y ∧ K*y < t q ∧ shortcutStep^[i] y = shortcutStep (t q) := by
  obtain ⟨u,L,i,h⟩ := TernaryAncestors.small_ancestor 18 (4+d)
    (592475+21233664*a) K (by omega) hk
  refine ⟨u,L,i,fun z => ?_⟩
  obtain ⟨y,py,yl,e⟩ := h z
  refine ⟨y,py,yl.trans_le (ray_bound _ _ _),?_⟩
  rw [e,t_one,pow_add]
  ring

/-- Inside every ternary progression is an entire subprogression with
two uniformly timed witnesses of any prescribed relative size. -/
theorem refine_both (a d K : ℕ) (hk : 0 < K) :
    ∃ b L i j : ℕ, ∀ z : ℕ, Witnesses K i j (a+3^d*(b+3^L*z)) := by
  obtain ⟨u,L,i,h⟩ := t_refine a d K hk
  let A := a+3^d*u
  obtain ⟨v,N,j,g⟩ := TernaryAncestors.small_ancestor 10 (11+(d+L))
    (5061497+181398528*A) K (by omega) hk
  refine ⟨u+3^L*v,L+N,i,j,fun z => ?_⟩
  have eq : u+3^L*v + 3^(L+N)*z = u+3^L*(v+3^N*z) := by rw [pow_add]; ring
  rw [eq]
  refine ⟨h _,?_⟩
  have qeq : a+3^d*(u+3^L*(v+3^N*z)) = A+3^(d+L)*(v+3^N*z) := by
    unfold A
    rw [pow_add]
    ring
  rw [qeq]
  obtain ⟨y,py,yl,e⟩ := g z
  refine ⟨y,py,yl.trans_le (ray_bound _ _ _),?_⟩
  rw [e,m_one,pow_add 3 11]
  ring


open PairedCollisionPrefixes TriplingOneFamilySparseRequests

/-- Uniform inverse clocks on a subray, with actual admissible signed lifts
at unbounded heights. Even on the longer finite tests the sources never
drop or meet one another, yet neither can be a component minimum. -/
theorem cofinal (a d K : ℕ) (hk : 0 < K) :
    ∃ b L i j : ℕ, ∀ N : ℕ, ∃ h W q z : ℕ,
      N ≤ h ∧ 16384 ≤ h ∧ N ≤ q ∧ 3^17 ≤ W ∧ W < 2*3^17 ∧
      2^h*W = 3603366+3^17*q ∧ q = a+3^d*(b+3^L*z) ∧
      Tested q ∧ Witnesses K i j q ∧ ¬ ComponentMin (t q) ∧ ¬ ComponentMin (m q) ∧
      let E := h/400
      drops (t q) ((t q).size+E) (t q) = false ∧
      drops (m q) ((m q).size+E) (m q) = false ∧
      ∀ s ≤ (t q).size+E, ∀ r ≤ (m q).size+E,
        shortcutStep^[s] (t q) ≠ shortcutStep^[r] (m q) := by
  obtain ⟨b,L,i,j,all⟩ := refine_both a d K hk
  refine ⟨b,L,i,j,fun N => ?_⟩
  let A := a+3^d*b
  let H := A+N+16384
  obtain ⟨W,p,lo,hi,first,pb⟩ := lift_exists H
  unfold X at first
  obtain ⟨h,q,z,up,eq,ray⟩ := PairedTernaryLift.refine_lift (a := A) (d+L)
    first (by unfold H at pb; omega)
  have mono := Nat.mul_le_mul_right W
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) up)
  rw [first,eq] at mono
  have large : 16384 ≤ h := by unfold H at up; omega
  have path : q = a+3^d*(b+3^L*z) := by
    rw [ray, pow_add]
    unfold A
    ring
  have good : Witnesses K i j q := by rw [path]; exact all z
  have ex := excluded hk good
  refine ⟨h,W,q,z,by unfold H at up; omega,large,by unfold H at pb; omega,
    lo,hi,eq,path,tested large lo hi eq,good,ex.1,ex.2,?_⟩
  exact extended (q := q) (E := h/400) (by omega : 5280+264*(h/400) ≤ h) lo hi eq


private theorem split_three (p : ℕ) (hp : 0 < p) :
    ∃ d c : ℕ, p = 3^d*c ∧ c%3 ≠ 0 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases mul : p%3 = 0
    · obtain ⟨d,c,e,hc⟩ := ih (p/3) (by omega) (by omega)
      refine ⟨d+1,c,?_,hc⟩
      rw [pow_succ',mul_assoc,← e]
      omega
    exact ⟨0,p,by simp,mul⟩

/-- Every infinite arithmetic progression of heights contains an infinite
subprogression with fixed W and fixed inverse clocks. Both original
sources are ruled out as component minima on that entire subprogression. -/
theorem every_progression (H P K : ℕ) (hp : 0 < P) (hk : 0 < K) :
    ∃ U V W i j : ℕ, 0 < V ∧ 3^17 ≤ W ∧ W < 2*3^17 ∧
      ∀ n : ℕ, let h := H+P*(U+V*n)
        ∃ q : ℕ, 16384 ≤ h ∧ 2^h*W = 3603366+3^17*q ∧
        Tested q ∧ Witnesses K i j q ∧ ¬ ComponentMin (t q) ∧ ¬ ComponentMin (m q) := by
  obtain ⟨d,c,fac,hc⟩ := split_three P hp
  obtain ⟨W,p,lo,hi,base,_⟩ := lift_exists (H+P*16384)
  obtain ⟨b,L,i,j,all⟩ := refine_both p d K hk
  obtain ⟨u,v,pv,ray⟩ := PairedTernaryLift.height_ray c d b L hc base
  refine ⟨16384+u,v,W,i,j,pv,lo,hi,fun n => ?_⟩
  obtain ⟨z,eq⟩ := ray n
  rw [← fac, Nat.add_assoc H, ← Nat.mul_add, ← Nat.add_assoc 16384] at eq
  have big : 16384 ≤ H+P*(16384+u+v*n) :=
    (show 16384 ≤ 16384+u+v*n by omega).trans
      ((Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_left _ _))
  have ex := excluded hk (all z)
  exact ⟨_,big,eq,tested big lo hi eq,all z,ex⟩

#print axioms every_progression

#print axioms TernaryAncestors.small_ancestor
#print axioms PairedTernaryLift.refine_lift
#print axioms refine_both
#print axioms cofinal

end CollatzConjecture.PairedTernaryAncestors
