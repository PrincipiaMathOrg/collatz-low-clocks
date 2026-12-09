import Mathlib
import Collatz.Community.Routes.TriplingDescent
import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.MixedResiduesMore

/-! The full-progression affine obstruction, a paid dyadic refinement, and the distinct logarithmic first-contact lower bound. -/

namespace CollatzConjecture.NoUniformBase

open Function

def base (t : ℕ) : ℕ := 1972+2592*t

theorem base_pos (t : ℕ) : 0 < base t := by unfold base; omega

theorem base_admitted (t : ℕ) : base t % 9 = 1 := by unfold base; omega

theorem base_residue16 (t : ℕ) : base t % 16 = 4 := by unfold base; omega

theorem base_residue32 (t : ℕ) : base t % 32 = 20 := by unfold base; omega

theorem base_residue81 (t : ℕ) : base t % 81 = 28 := by unfold base; omega

private theorem residue_ne {t m p a r : ℕ}
    (hm : p∣m) (ht : base t%p=r) (ha : a%p≠r) : base t%m≠a := by
  intro h
  have hrs := congrArg (fun x : ℕ => x%p) h
  rw [Nat.mod_mod_of_dvd _ hm, ht] at hrs
  exact ha hrs.symm

theorem extended_weight_eq (t : ℕ) : extendedTriplingWeight (base t) = base t := by
  have h16 := base_residue16 t
  have h81 := base_residue81 t
  have hn8192 : base t % 8192 ≠ 2031 := residue_ne (by decide) h16 (by decide)
  have hn16 : base t % 16 ≠ 1 := by rw [h16]; decide
  have hn3a : base t % 4782969 ≠ 1 := residue_ne (by decide) h81 (by decide)
  have hn3b : base t % 4782969 ≠ 4782952 := residue_ne (by decide) h81 (by decide)
  have hn40a : base t % 1099511627776 ≠ 1099511627759 := residue_ne (by decide) h16 (by decide)
  have hn40b : base t % 1099511627776 ≠ 1099511627768 := residue_ne (by decide) h16 (by decide)
  have hn40c : base t % 1099511627776 ≠ 1099511627775 := residue_ne (by decide) h16 (by decide)
  have hn40d : base t % 1099511627776 ≠ 0 := residue_ne (by decide) h16 (by decide)
  simp [extendedTriplingWeight, hn8192, hn16, hn3a, hn3b, hn40a, hn40b, hn40c, hn40d]

/-- The induction budget is light for every compatible rank, uniformly on the row. -/
theorem weight_eq {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (t : ℕ) :
    W (base t) = base t := by
  have hext := extended_weight_eq t
  have h4 : base t % 4 ≠ 1 := by unfold base; omega
  have h262144 : base t % 262144 ≠ 194543 :=
    residue_ne (by decide) (base_residue16 t) (by decide)
  exact Nat.le_antisymm (hW.2.2 _ hext (Or.inl h4) h262144)
    (by simpa only [hext] using hW.1 (base t))

theorem iterate_base_five (t : ℕ) : shortcutStep^[5] (base t) = 185+243*t := by
  rw [show base t = 1972+2^5*(81*t) by unfold base; ring,
    shortcutIterate_add_pow, show shortcutStep^[5] 1972 = 185 by decide,
    show shortcutSlope 5 1972 = 3 by decide]
  ring

theorem iterate_pair_five (t : ℕ) : shortcutStep^[5] (9*base t-1) = 14975+19683*t := by
  rw [show 9*base t-1 = 17747+2^5*(729*t) by unfold base; omega,
    shortcutIterate_add_pow, show shortcutStep^[5] 17747 = 14975 by decide,
    show shortcutSlope 5 17747 = 27 by decide]
  ring

end CollatzConjecture.NoUniformBase

namespace CollatzConjecture.NoUniformRigidity

open Function

private theorem slope_odd (k x : ℕ) : Odd (shortcutSlope k x) := by
  induction k generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    change Odd ((if Even x then 1 else 3)*shortcutSlope k (shortcutStep x))
    by_cases hx : Even x
    · simpa [hx] using ih (shortcutStep x)
    · rw [ite_eq_right hx]
      exact (by decide : Odd (3 : ℕ)).mul (ih (shortcutStep x))

private theorem exponent_le_of_mul_eq {i j a b : ℕ} (hb : Odd b)
    (h : 2^i * a = 2^j * b) : i ≤ j := by
  by_contra! hij
  have hp : (2 : ℕ)^(j+1) ∣ (2 : ℕ)^i := pow_dvd_pow 2 hij
  have hd : (2 : ℕ)^j * 2 ∣ (2 : ℕ)^j * b := by
    rw [← pow_succ, ← h]
    exact hp.trans (dvd_mul_right _ _)
  have htwo : 2 ∣ b := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hd
  have hodd := Nat.odd_iff.mp hb
  have heven := Nat.mod_eq_zero_of_dvd htwo
  omega

private theorem exists_dyadic_input (a k : ℕ) {u : ℕ} (hu : Odd u) :
    ∃ t : ℕ, 2^k ∣ a + u*t := by
  let m := (2 : ℕ)^k
  have hm : 0 < m := by dsimp [m]; positivity
  have hc : Nat.Coprime u m := (Nat.coprime_two_right.mpr hu).pow_right k
  obtain ⟨t, _, ht⟩ := Nat.exists_mul_mod_eq_of_coprime (m - a % m) hc (ne_of_gt hm)
  have hadd : a % m + (m - a % m) = m := by
    have hlt := Nat.mod_lt a hm
    omega
  refine ⟨t, Nat.dvd_of_mod_eq_zero ?_⟩
  change (a + u*t) % m = 0
  rw [Nat.add_mod, ht, Nat.add_mod_mod, hadd, Nat.mod_self]

private theorem slope_one_on_dyadic_multiples (k q : ℕ) :
    shortcutSlope k (2^k * q) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have he : Even (2 * (2^k * q)) := ⟨2^k * q, by ring⟩
    change (if Even (2*(2^k*q)) then 1 else 3) * shortcutSlope k (shortcutStep (2*(2^k*q))) = 1
    simpa [shortcutStep, he, Nat.mul_div_cancel_left] using ih

private theorem iterate_from_slope_one (k x : ℕ) (h : shortcutSlope k x = 1) :
    2^k * shortcutStep^[k] x = x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    change (if Even x then 1 else 3)*shortcutSlope k (shortcutStep x) = 1 at h
    by_cases hx : Even x
    · have hnext : shortcutSlope k (shortcutStep x) = 1 := by simpa [hx] using h
      rw [iterate_succ_apply, pow_succ', mul_assoc, ih (shortcutStep x) hnext]
      rw [shortcutStep, ite_eq_left hx]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hx)
    · simp only [ite_eq_right hx] at h
      omega

private theorem scaled_slope_eq {a b u v i j : ℕ}
    (h : ∀ t : ℕ, shortcutStep^[i] (a+u*t) = shortcutStep^[j] (b+v*t)) (t : ℕ) :
    2^j * (shortcutSlope i (a+u*t) * u) = 2^i * (shortcutSlope j (b+v*t) * v) := by
  have hleft : a+u*(t+2^(i+j)) = (a+u*t) + 2^i*(2^j*u) := by rw [pow_add]; ring
  have hright : b+v*(t+2^(i+j)) = (b+v*t) + 2^j*(2^i*v) := by rw [pow_add]; ring
  have heq := h (t+2^(i+j))
  rw [hleft, hright, shortcutIterate_add_pow, shortcutIterate_add_pow, h t] at heq
  have hcancel := Nat.add_left_cancel heq
  simpa only [mul_assoc, mul_left_comm] using hcancel

/-- Uniform equality on positive odd-stride affine rows determines both clocks
and both coefficients. -/
theorem affine_iterate_rigid {a b u v i j : ℕ} (hu : Odd u) (hv : Odd v)
    (h : ∀ t : ℕ, shortcutStep^[i] (a+u*t) = shortcutStep^[j] (b+v*t)) :
    i = j ∧ u = v ∧ a = b := by
  have hclock : i = j := by
    have hs := scaled_slope_eq h 0
    have ha := (slope_odd i (a+u*0)).mul hu
    have hb := (slope_odd j (b+v*0)).mul hv
    exact le_antisymm (exponent_le_of_mul_eq ha hs.symm) (exponent_le_of_mul_eq hb hs)
  subst j
  have hlocal (t : ℕ) : shortcutSlope i (a+u*t) * u = shortcutSlope i (b+v*t) * v :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (scaled_slope_eq h t)
  obtain ⟨ta, qa, hta⟩ := exists_dyadic_input a i hu
  obtain ⟨tb, qb, htb⟩ := exists_dyadic_input b i hv
  have hA : shortcutSlope i (a+u*ta) = 1 := by rw [hta, slope_one_on_dyadic_multiples]
  have hB : shortcutSlope i (b+v*tb) = 1 := by rw [htb, slope_one_on_dyadic_multiples]
  have hstride : u = v := by
    have hu_le : u ≤ v := calc
      u ≤ shortcutSlope i (a+u*tb) * u := by
        simpa only [one_mul] using Nat.mul_le_mul_right u
          (show 1 ≤ shortcutSlope i (a+u*tb) from (slope_odd i (a+u*tb)).pos)
      _ = v := by simpa only [hB, one_mul] using hlocal tb
    have hv_le : v ≤ u := calc
      v ≤ shortcutSlope i (b+v*ta) * v := by
        simpa only [one_mul] using Nat.mul_le_mul_right v
          (show 1 ≤ shortcutSlope i (b+v*ta) from (slope_odd i (b+v*ta)).pos)
      _ = u := by simpa only [hA, one_mul] using (hlocal ta).symm
    exact le_antisymm hu_le hv_le
  subst v
  have hB' : shortcutSlope i (b+u*ta) = 1 := by
    have hs : shortcutSlope i (b+u*ta) * u = 1 * u := by simpa only [hA] using (hlocal ta).symm
    exact Nat.eq_of_mul_eq_mul_right hu.pos hs
  have hsame : a+u*ta = b+u*ta := calc
    _ = 2^i * shortcutStep^[i] (a+u*ta) := (iterate_from_slope_one i _ hA).symm
    _ = 2^i * shortcutStep^[i] (b+u*ta) := by rw [h ta]
    _ = _ := iterate_from_slope_one i _ hB'
  exact ⟨rfl, rfl, Nat.add_right_cancel hsame⟩

/-- Equality from any natural threshold onwards has the same rigidity. -/
theorem affine_iterate_eventually_rigid {a b u v i j N : ℕ} (hu : Odd u) (hv : Odd v)
    (h : ∀ t ≥ N, shortcutStep^[i] (a+u*t) = shortcutStep^[j] (b+v*t)) :
    i = j ∧ u = v ∧ a = b := by
  have hs (t : ℕ) : shortcutStep^[i] ((a+u*N)+u*t) = shortcutStep^[j] ((b+v*N)+v*t) := by
    simpa only [Nat.mul_add, Nat.add_assoc] using h (N+t) (Nat.le_add_right N t)
  obtain ⟨hi, hv', ha⟩ := affine_iterate_rigid hu hv hs
  refine ⟨hi, hv', ?_⟩
  rw [hv'] at ha
  exact Nat.add_right_cancel ha


end CollatzConjecture.NoUniformRigidity

namespace NoUniformInverseCut

open Function

def step (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2

/-- The natural shortcut predecessors of a target, with the odd branch
present exactly when the target is two modulo three. -/
def predecessors (target : ℕ) : List ℕ :=
  2*target :: (if target%3=2 then [(2*target-1)/3] else [])

theorem mem_predecessors {x target : ℕ} :
    x ∈ predecessors target ↔ step x = target := by
  constructor
  · intro hm
    simp only [predecessors, List.mem_cons] at hm
    rcases hm with rfl | hm
    · have h : 2*target%2=0 := by omega
      simp only [step, h, ite_true]
      omega
    · by_cases h : target%3=2
      · simp only [h, ite_true, List.mem_singleton] at hm
        have hodd : x%2≠0 := by omega
        simp only [step, hodd, ite_false]
        omega
      · simp [h] at hm
  · intro heq
    by_cases heven : x%2=0
    · simp only [step, heven, ite_true] at heq
      have h : x = 2*target := by omega
      simp [predecessors, h]
    · simp only [step, heven, ite_false] at heq
      have htarget : target%3 = 2 := by omega
      have hx : x = (2*target-1)/3 := by omega
      simp [predecessors, htarget, hx]

/-- All starts at exactly the indicated shortcut distance from the target. -/
def frontier : ℕ → ℕ → List ℕ
  | 0, target => [target]
  | n+1, target => (frontier n target).flatMap predecessors

theorem mem_frontier {n x target : ℕ} :
    x ∈ frontier n target ↔ step^[n] x = target := by
  induction n generalizing x with
  | zero => simp [frontier]
  | succ n ih =>
    simp only [frontier, List.mem_flatMap, mem_predecessors, ih, iterate_succ_apply]
    exact ⟨fun ⟨y, hy, hxy⟩ => by rwa [hxy], fun h => ⟨step x, h, rfl⟩⟩

/-- An endpoint below the selected parameter in either affordable arm. -/
def EarlyArm (x : ℕ) : Prop :=
  (0<x ∧ x<1972 ∧ x%9=1) ∨ (8≤x ∧ x<17747 ∧ x%81=8)

instance (x : ℕ) : Decidable (EarlyArm x) := by
  unfold EarlyArm
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem census : ∀ n ∈ List.range 12, ∀ x ∈ frontier n 14975, ¬ EarlyArm x := by
  decide +kernel

theorem no_early_arm {n x : ℕ} (hn : n≤11) (hx : EarlyArm x) :
    step^[n] x ≠ 14975 := by
  intro hit
  exact census n (List.mem_range.mpr (by omega)) x (mem_frontier.mpr hit) hx

theorem no_earlier_seed {a n : ℕ} (hpos : 0<a) (hlt : a<1972) (hmod : a%9=1) (hn : n≤11) :
    step^[n] a ≠ 14975 ∧ step^[n] (9*a-1) ≠ 14975 := by
  constructor
  · exact no_early_arm hn (Or.inl ⟨hpos, hlt, hmod⟩)
  · exact no_early_arm hn (Or.inr ⟨by omega, by omega, by omega⟩)

theorem selected_upper_reaches_target : step^[5] (9*1972-1) = 14975 := by
  decide +kernel

theorem selected_lower_reaches_anchor : step^[5] 1972 = 185 := by
  decide +kernel

theorem distinct_normalized_arms : ((185,243) : ℕ × ℕ) ≠ (14975,19683) := by
  decide


end NoUniformInverseCut

namespace CollatzConjecture.NoUniformPrimary

open Function
open NoUniformBase (base)

abbrev Row := ℕ → ℕ

def affine (a h : ℕ) : Row := fun t => a+h*t

def upper : Row := fun t => 9*base t-1

def rightNormal : Row := affine 14975 19683

def leftNormal : Row := affine 185 243

/-- Ordinary edges use two fixed clocks, and equality for every parameter. -/
def UniformJoin (x y : Row) : Prop :=
  ∃ i j : ℕ, ∀ t : ℕ, shortcutStep^[i] (x t) = shortcutStep^[j] (y t)

theorem UniformJoin.symm {x y : Row} (h : UniformJoin x y) : UniformJoin y x := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,fun t => (h t).symm⟩

theorem UniformJoin.trans {x y z : Row} (h : UniformJoin x y) (h' : UniformJoin y z) :
    UniformJoin x z := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨k,l,h'⟩ := h'
  refine ⟨k+i,j+l,fun t => ?_⟩
  calc
    _ = shortcutStep^[k] (shortcutStep^[i] (x t)) := iterate_add_apply ..
    _ = shortcutStep^[k] (shortcutStep^[j] (y t)) := congrArg _ (h t)
    _ = shortcutStep^[j] (shortcutStep^[k] (y t)) := by
      rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply]
    _ = shortcutStep^[j] (shortcutStep^[l] (z t)) := congrArg _ (h' t)
    _ = _ := (iterate_add_apply ..).symm

theorem upper_normal : UniformJoin upper rightNormal :=
  ⟨5,0,NoUniformBase.iterate_pair_five⟩

theorem lower_normal : UniformJoin base leftNormal :=
  ⟨5,0,NoUniformBase.iterate_base_five⟩

theorem separated_normal : ¬UniformJoin leftNormal rightNormal := by
  rintro ⟨i,j,h⟩
  have h' := NoUniformRigidity.affine_iterate_rigid (by decide : Odd 243)
    (by decide : Odd 19683) h
  exact (by decide : (243:ℕ) ≠ 19683) h'.2.1

theorem no_ordinary_join : ¬UniformJoin base upper :=
  fun h => separated_normal (lower_normal.symm.trans (h.trans upper_normal))

private theorem slope_odd (k a : ℕ) : Odd (shortcutSlope k a) := by
  induction k generalizing a with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    change Odd ((if Even a then 1 else 3)*shortcutSlope k (shortcutStep a))
    split_ifs
    · simpa using ih (shortcutStep a)
    · exact (by decide : Odd 3).mul (ih (shortcutStep a))

private theorem normalize (a q u : ℕ) :
    UniformJoin (affine a (2^q*u)) (affine (shortcutStep^[q] a) (shortcutSlope q a*u)) := by
  refine ⟨q,0,fun t => ?_⟩
  change shortcutStep^[q] (a+(2^q*u)*t) = shortcutStep^[q] a+(shortcutSlope q a*u)*t
  rw [Nat.mul_assoc,shortcutIterate_add_pow,←Nat.mul_assoc]

private theorem valuation_le {q u h : ℕ} (hu : Odd u) (hh : h=2^q*u) (hb : h≤2592) :
    q≤11 := by
  by_contra! hq
  have h1 : (2:ℕ)^12 ≤ 2^q := Nat.pow_le_pow_right (by decide) hq
  have h2 : (2:ℕ)^q ≤ h := by
    rw [hh]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^q) (show 1≤u from hu.pos)
  omega

private theorem no_join_constant (a : ℕ) : ¬UniformJoin (affine a 0) rightNormal := by
  rintro ⟨i,j,h⟩
  have h0 := h 0
  have h1 := h (2^j)
  simp only [affine,rightNormal,zero_mul,add_zero,mul_zero] at h0 h1
  rw [Nat.mul_comm 19683,shortcutIterate_add_pow] at h1
  have hp : 0<shortcutSlope j 14975 := (slope_odd j 14975).pos
  have hproduct : 0<shortcutSlope j 14975*19683 := Nat.mul_pos hp (by decide)
  omega

private theorem no_join_with_bad_seed {a q u : ℕ} (hu : Odd u)
    (hseed : shortcutStep^[q] a ≠ 14975) :
    ¬UniformJoin (affine a (2^q*u)) rightNormal := by
  intro h
  obtain ⟨i,j,heq⟩ := (normalize a q u).symm.trans h
  have hs := (slope_odd q a).mul hu
  have h' := NoUniformRigidity.affine_iterate_rigid hs (by decide : Odd 19683) heq
  exact hseed h'.2.2

private theorem upper_affine {a h : ℕ} (ha : 0<a) :
    (fun t => 9*affine a h t-1) = affine (9*a-1) (9*h) := by
  funext t
  simp only [affine,Nat.mul_add,Nat.mul_assoc]
  omega

theorem no_helper_arm_meets_normal {a h : ℕ} (ha : 0<a) (ham : a%9=1)
    (haB : a<1972) (hhB : h≤2592) :
    ¬UniformJoin (affine a h) rightNormal ∧ ¬UniformJoin (affine (9*a-1) (9*h)) rightNormal := by
  by_cases h0 : h=0
  · subst h
    simp only [Nat.mul_zero]
    exact ⟨no_join_constant a,no_join_constant (9*a-1)⟩
  · obtain ⟨q,u,hu,hh⟩ := Nat.exists_eq_two_pow_mul_odd h0
    have hq := valuation_le hu hh hhB
    have hstep : NoUniformInverseCut.step = shortcutStep := by
      funext n
      simp [NoUniformInverseCut.step,shortcutStep,Nat.even_iff]
    obtain ⟨hl,hr⟩ := NoUniformInverseCut.no_earlier_seed ha haB ham hq
    rw [hstep] at hl hr
    have hupper : 9*h=2^q*(9*u) := by rw [hh]; ac_rfl
    rw [hupper,hh]
    exact ⟨no_join_with_bad_seed hu hl,no_join_with_bad_seed ((by decide : Odd 9).mul hu) hr⟩

/-- Both orientations of every globally admitted, strictly cheaper affine
helper are allowed. Zero slope is included. -/
def Helper (W : ℕ → ℕ) (x y : Row) : Prop :=
  ∃ a h : ℕ,
    (∀ t, 0<affine a h t ∧ affine a h t%9=1 ∧ W (affine a h t)<W (base t)) ∧
      ((x=affine a h ∧ y=fun t => 9*affine a h t-1) ∨
       (y=affine a h ∧ x=fun t => 9*affine a h t-1))

theorem helper_avoids_right_normal {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {x y : Row} (edge : Helper W x y) :
    ¬UniformJoin x rightNormal ∧ ¬UniformJoin y rightNormal := by
  obtain ⟨a,h,valid,orient⟩ := edge
  have hfee (t : ℕ) : a+h*t<base t := by
    have hi := (extendedTriplingWeight_ge (affine a h t)).trans (hW.1 _)
    have hlt := hi.trans_lt (valid t).2.2
    rw [NoUniformBase.weight_eq hW t] at hlt
    exact hlt
  obtain ⟨ha,ham,_⟩ := valid 0
  simp only [affine,mul_zero,add_zero] at ha ham
  have haB : a<1972 := by simpa [base] using hfee 0
  have hhB : h≤2592 := by
    by_contra! hhigh
    have hm := Nat.mul_le_mul_right 1972 (show 2593≤h by omega)
    have hh := hfee 1972
    unfold base at hh
    omega
  obtain ⟨hl,hr⟩ := no_helper_arm_meets_normal ha ham haB hhB
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hl,upper_affine ha ▸ hr⟩
  · exact ⟨upper_affine ha ▸ hr,hl⟩

theorem right_arm_isolated {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {x y : Row} (edge : Helper W x y) :
    ¬UniformJoin x upper ∧ ¬UniformJoin y upper := by
  obtain ⟨hx,hy⟩ := helper_avoids_right_normal hW edge
  exact ⟨fun h => hx (h.trans upper_normal),fun h => hy (h.trans upper_normal)⟩

/-- No uniform affine certificate works on the entire progression, even with
arbitrarily many fixed-clock joins and either orientation of each helper.
The claim applies to this full progression. A certificate on a finer
dyadic refinement or with parameter-dependent clocks can evade this test. -/
theorem no_uniform_certificate {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) :
    (∀ t, W (base t)=base t) ∧
    ¬Relation.ReflTransGen (fun x y => UniformJoin x y ∨ Helper W x y) base upper := by
  refine ⟨NoUniformBase.weight_eq hW,fun path => no_ordinary_join ?_⟩
  refine path.head_induction_on (motive := fun x _ => UniformJoin x upper) ⟨0,0,fun _ => rfl⟩ ?_
  intro x y edge _ hy
  rcases edge with hj | he
  · exact hj.trans hy
  · exact ((right_arm_isolated hW he).2 hy).elim


end CollatzConjecture.NoUniformPrimary

namespace CollatzConjecture.NoUniformRefinement

open Function

set_option maxRecDepth 4096

def B (t : ℕ) : ℕ := 1972+81*2^51*t

def c (t : ℕ) : ℕ := 460+19683*2^41*t

theorem parent_is_base (t : ℕ) : B t = NoUniformBase.base (2^46*t) := by
  unfold B NoUniformBase.base
  ring

theorem parent_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (t : ℕ) :
    W (B t) = B t := by
  rw [parent_is_base]
  exact NoUniformBase.weight_eq hW _

theorem helper_pos (t : ℕ) : 0 < c t := by unfold c; omega

theorem helper_admitted (t : ℕ) : c t % 9 = 1 := by unfold c; omega

theorem helper_residue16 (t : ℕ) : c t % 16 = 12 := by unfold c; omega

theorem helper_residue81 (t : ℕ) : c t % 81 = 55 := by unfold c; omega

private theorem residue_ne {t m p a r : ℕ}
    (hm : p∣m) (ht : c t%p=r) (ha : a%p≠r) : c t%m≠a := by
  intro h
  have hrs := congrArg (fun x : ℕ => x%p) h
  rw [Nat.mod_mod_of_dvd _ hm, ht] at hrs
  exact ha hrs.symm

theorem helper_extended_weight (t : ℕ) : extendedTriplingWeight (c t) = c t := by
  have h16 := helper_residue16 t
  have h81 := helper_residue81 t
  have hn8192 : c t % 8192 ≠ 2031 := residue_ne (by decide) h16 (by decide)
  have hn16 : c t % 16 ≠ 1 := by rw [h16]; decide
  have hn3a : c t % 4782969 ≠ 1 := residue_ne (by decide) h81 (by decide)
  have hn3b : c t % 4782969 ≠ 4782952 := residue_ne (by decide) h81 (by decide)
  have hn40a : c t % 1099511627776 ≠ 1099511627759 := residue_ne (by decide) h16 (by decide)
  have hn40b : c t % 1099511627776 ≠ 1099511627768 := residue_ne (by decide) h16 (by decide)
  have hn40c : c t % 1099511627776 ≠ 1099511627775 := residue_ne (by decide) h16 (by decide)
  have hn40d : c t % 1099511627776 ≠ 0 := residue_ne (by decide) h16 (by decide)
  simp [extendedTriplingWeight, hn8192, hn16, hn3a, hn3b, hn40a, hn40b, hn40c, hn40d]

theorem helper_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (t : ℕ) :
    W (c t) = c t := by
  have hext := helper_extended_weight t
  have h4 : c t % 4 ≠ 1 := by unfold c; omega
  have h262144 : c t % 262144 ≠ 194543 :=
    residue_ne (by decide) (helper_residue16 t) (by decide)
  exact Nat.le_antisymm (hW.2.2 _ hext (Or.inl h4) h262144)
    (by simpa only [hext] using hW.1 (c t))

theorem helper_lt_parent (t : ℕ) : c t < B t := by
  unfold c B
  exact Nat.add_lt_add_of_lt_of_le (by decide)
    (Nat.mul_le_mul_right t (by decide : 19683*2^41≤81*2^51))

theorem helper_weight_lt {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (t : ℕ) :
    W (c t) < W (B t) := by
  rw [helper_weight hW, parent_weight hW]
  exact helper_lt_parent t

theorem parent_lower_clock (t : ℕ) : shortcutStep^[51] (B t) = 1+3^27*t := by
  rw [show B t = 1972+2^51*(81*t) by unfold B; ring,
    shortcutIterate_add_pow, show shortcutStep^[51] 1972 = 1 by decide,
    show shortcutSlope 51 1972 = 3^23 by decide]
  ring

theorem helper_lower_clock (t : ℕ) : shortcutStep^[41] (c t) = 1+3^27*t := by
  rw [show c t = 460+2^41*(19683*t) by unfold c; ring,
    shortcutIterate_add_pow, show shortcutStep^[41] 460 = 1 by decide,
    show shortcutSlope 41 460 = 3^18 by decide]
  ring

theorem parent_upper_clock (t : ℕ) : shortcutStep^[51] (9*B t-1) = 182+3^34*t := by
  rw [show 9*B t-1 = 17747+2^51*(729*t) by unfold B; omega,
    shortcutIterate_add_pow, show shortcutStep^[51] 17747 = 182 by decide,
    show shortcutSlope 51 17747 = 3^28 by decide]
  ring

theorem helper_upper_clock (t : ℕ) : shortcutStep^[41] (9*c t-1) = 182+3^34*t := by
  rw [show 9*c t-1 = 4139+2^41*(177147*t) by unfold c; omega,
    shortcutIterate_add_pow, show shortcutStep^[41] 4139 = 182 by decide,
    show shortcutSlope 41 4139 = 3^23 by decide]
  ring

theorem two_clock_joins (t : ℕ) :
    shortcutStep^[51] (B t) = shortcutStep^[41] (c t) ∧
    shortcutStep^[51] (9*B t-1) = shortcutStep^[41] (9*c t-1) := by
  exact ⟨(parent_lower_clock t).trans (helper_lower_clock t).symm,
    (parent_upper_clock t).trans (helper_upper_clock t).symm⟩

private theorem preserves_iteration {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (p x : ℕ) :
    P x ↔ P (shortcutStep^[p] x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [iterate_succ_apply']
    exact ih.trans (hp (shortcutStep^[p] x))

/-- On this finer residue class, one smaller, admitted pair suffices. -/
theorem ranked_agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W) (t : ℕ)
    (below : ∀ x, 0<x → x%9=1 → W x<W (B t) → (P x ↔ P (9*x-1))) :
    P (B t) ↔ P (9*B t-1) := by
  obtain ⟨hl, hr⟩ := two_clock_joins t
  have h₁ := preserves_iteration hp 51 (B t)
  have h₂ := preserves_iteration hp 51 (9*B t-1)
  rw [hl] at h₁
  rw [hr] at h₂
  exact h₁.trans ((preserves_iteration hp 41 (c t)).symm.trans
    ((below (c t) (helper_pos t) (helper_admitted t) (helper_weight_lt hW t)).trans
      ((preserves_iteration hp 41 (9*c t-1)).trans h₂.symm)))

end CollatzConjecture.NoUniformRefinement

namespace CollatzConjecture.IsolationSixReverse

inductive Inverse where
  | even
  | odd
  deriving DecidableEq

def Inverse.eval (op : Inverse) (x : ℚ) : ℚ :=
  match op with
  | .even => 2*x
  | .odd => (2*x-1)/3

def run (w : List Inverse) (x : ℚ) : ℚ := w.foldl (fun x op => op.eval x) x

theorem run_append (u v : List Inverse) (x : ℚ) : run (u++v) x = run v (run u x) := by
  simp only [run, List.foldl_append]

structure Offset where
  doublings : ℕ
  inverseOdds : ℕ
  numerator : ℕ

def Offset.advance (c : Offset) (op : Inverse) : Offset :=
  match op with
  | .even => ⟨c.doublings+1, c.inverseOdds, 2*c.numerator⟩
  | .odd => ⟨c.doublings, c.inverseOdds+1, 2*c.numerator+3^c.inverseOdds⟩

def data (w : List Inverse) : Offset := w.foldl Offset.advance ⟨0, 0, 1⟩

def Offset.slope (L : ℕ) (c : Offset) : ℚ :=
  2^c.doublings * ((3:ℚ)/2)^L * ((2:ℚ)/3)^c.inverseOdds

def Offset.offset (c : Offset) : ℚ := (c.numerator : ℚ)/3^c.inverseOdds

theorem eval_advance (c : Offset) (L : ℕ) (u : ℚ) (op : Inverse) :
    op.eval (c.slope L*u-c.offset) = (c.advance op).slope L*u-(c.advance op).offset := by
  cases op
  · simp only [Inverse.eval, Offset.advance, Offset.slope, Offset.offset, pow_succ]
    push_cast
    ring
  · simp only [Inverse.eval, Offset.advance, Offset.slope, Offset.offset, pow_succ]
    push_cast
    have pow_ne : (3:ℚ)^c.inverseOdds ≠ 0 := by positivity
    field_simp
    ring

theorem run_affine (w : List Inverse) (L : ℕ) (u : ℚ) :
    run w (((3:ℚ)/2)^L*u-1) = (data w).slope L*u-(data w).offset := by
  induction w using List.reverseRecOn with
  | nil => simp [run, data, Offset.slope, Offset.offset]
  | append_singleton w op ih =>
      rw [run_append, ih]
      simpa only [run, data, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        eval_advance (data w) L u op

private theorem numerator_bounds_step (c : Offset) (op : Inverse)
    (lo : 3^c.inverseOdds ≤ c.numerator) (hi : c.numerator ≤ 2^c.doublings*3^c.inverseOdds) :
    3^(c.advance op).inverseOdds ≤ (c.advance op).numerator ∧
      (c.advance op).numerator ≤ 2^(c.advance op).doublings*3^(c.advance op).inverseOdds := by
  cases op
  · simp only [Offset.advance, pow_succ]
    constructor
    · exact lo.trans (by omega)
    · calc
        _ ≤ 2*(2^c.doublings*3^c.inverseOdds) := Nat.mul_le_mul_left 2 hi
        _ = _ := by ring
  · simp only [Offset.advance, pow_succ]
    constructor
    · omega
    · have one : 1 ≤ (2:ℕ)^c.doublings := Nat.pow_pos (by decide)
      calc
        _ ≤ 2*(2^c.doublings*3^c.inverseOdds)+2^c.doublings*3^c.inverseOdds :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hi) (by simpa using Nat.mul_le_mul_right (3^c.inverseOdds) one)
        _ = _ := by ring

theorem numerator_bounds (w : List Inverse) :
    3^(data w).inverseOdds ≤ (data w).numerator ∧
      (data w).numerator ≤ 2^(data w).doublings*3^(data w).inverseOdds := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w op ih =>
      simpa only [data, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        numerator_bounds_step (data w) op ih.1 ih.2

theorem offset_bounds (w : List Inverse) :
    1 ≤ (data w).offset ∧ (data w).offset ≤ 2^(data w).doublings := by
  obtain ⟨lo, hi⟩ := numerator_bounds w
  have denPositive : 0 < (3:ℚ)^(data w).inverseOdds := by positivity
  constructor
  · apply (le_div_iff₀ denPositive).2
    simpa only [one_mul] using (show (3:ℚ)^(data w).inverseOdds ≤ (data w).numerator by exact_mod_cast lo)
  · apply (div_le_iff₀ denPositive).2
    exact_mod_cast hi

def step (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2

def forward : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => forward n (step x)

private theorem one_inverse (x : ℕ) : ∃ op : Inverse, op.eval (step x : ℚ) = x := by
  by_cases even : x%2=0
  · refine ⟨Inverse.even, ?_⟩
    have law : 2*step x=x := by simp only [step, even, ite_true]; omega
    change 2*(step x : ℚ) = x
    exact_mod_cast law
  · refine ⟨Inverse.odd, ?_⟩
    have law : 2*step x=3*x+1 := by simp only [step, even, ite_false]; omega
    change (2*(step x : ℚ)-1)/3 = x
    have cast_law : 2*(step x : ℚ)=3*x+1 := by exact_mod_cast law
    rw [cast_law]
    ring

theorem reverse_of_forward (n x : ℕ) :
    ∃ w : List Inverse, w.length=n ∧ run w (forward n x : ℚ) = x ∧
      ∀ j ≤ n, ∃ y : ℕ, run (w.take j) (forward n x : ℚ) = y := by
  induction n generalizing x with
  | zero =>
      refine ⟨[], rfl, rfl, ?_⟩
      intro j hj
      obtain rfl : j=0 := by omega
      exact ⟨x, rfl⟩
  | succ n ih =>
      obtain ⟨w, hw, last, inside⟩ := ih (step x)
      obtain ⟨op, inv⟩ := one_inverse x
      have all : run (w++[op]) (forward (n+1) x : ℚ) = x := by
        rw [run_append]
        change op.eval (run w (forward n (step x) : ℚ)) = x
        rw [last, inv]
      refine ⟨w++[op], by simp [hw], all, ?_⟩
      intro j hj
      by_cases short : j≤n
      · rw [List.take_append_of_le_length (by simpa only [hw] using short)]
        exact inside j short
      · obtain rfl : j=n+1 := by omega
        have all' : run (w++[op]) (forward n.succ x : ℚ) = x := all
        have length : (w++[op]).length=n+1 := by simp [hw]
        have take_all : (w++[op]).take (n+1) = w++[op] := by
          rw [←length, List.take_length]
        rw [take_all]
        exact ⟨x, all'⟩


end CollatzConjecture.IsolationSixReverse

namespace CollatzConjecture.NoUniformSixCensus

open Function

abbrev step := shortcutStep

private abbrev Tiny (x : ℕ) : Prop := x = 1 ∨ x = 2

private abbrev VisitOK (a y j x : ℕ) : Prop :=
  x ≤ 1046276 ∧
  (x = 255878 → a = 1972 ∧ y = 17747 ∧ j = 12) ∧
  x ≠ 767635 ∧ x ≠ 767636

private def checkOrbit (a y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, x => decide (Tiny x)
  | fuel + 1, j, x =>
      if Tiny x then true
      else decide (VisitOK a y j x) && checkOrbit a y fuel (j+1) (step x)

private def checkBase (k : ℕ) : Bool :=
  let a := 1+9*k
  let y := 9*a-1
  checkOrbit a a 152 0 a && checkOrbit a y 152 0 y

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem census_table : (List.range 220).all checkBase = true := by
  decide +kernel

private theorem tiny_step {x : ℕ} (h : Tiny x) : Tiny (step x) := by
  rcases h with rfl | rfl <;> decide

private theorem tiny_iterate {x : ℕ} (h : Tiny x) (k : ℕ) : Tiny (step^[k] x) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact tiny_step ih

private theorem tiny_good (a y j : ℕ) {x : ℕ} (h : Tiny x) : VisitOK a y j x := by
  rcases h with rfl | rfl <;>
    exact ⟨by decide, by intro h; omega, by decide, by decide⟩

private theorem checkOrbit_properties {a y fuel j x : ℕ}
    (h : checkOrbit a y fuel j x = true) :
    Tiny (step^[fuel] x) ∧ ∀ k, VisitOK a y (j+k) (step^[k] x) := by
  induction fuel generalizing j x with
  | zero =>
      have ht : Tiny x := by simpa [checkOrbit] using h
      exact ⟨ht, fun k => tiny_good a y (j+k) (tiny_iterate ht k)⟩
  | succ fuel ih =>
      by_cases ht : Tiny x
      · exact ⟨tiny_iterate ht (fuel+1), fun k => tiny_good a y (j+k) (tiny_iterate ht k)⟩
      · rw [checkOrbit, ite_eq_right ht, Bool.and_eq_true] at h
        have hpoint : VisitOK a y j x := of_decide_eq_true h.1
        have hr := ih h.2
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply]; exact hr.1
        · intro k
          cases k with
          | zero => simpa using hpoint
          | succ k =>
              rw [Function.iterate_succ_apply, show j+(k+1) = j+1+k by omega]
              exact hr.2 k

private theorem checked_endpoint {a y : ℕ} (ha : a ≤ 1972) (hm : a % 9 = 1)
    (hy : y = a ∨ y = 9*a-1) : checkOrbit a y 152 0 y = true := by
  have hshape : a = 1+9*(a/9) := by omega
  have hidx : a/9 ∈ List.range 220 := by simp; omega
  have hpair := List.all_eq_true.mp census_table (a/9) hidx
  change (checkOrbit (1+9*(a/9)) (1+9*(a/9)) 152 0 (1+9*(a/9)) &&
    checkOrbit (1+9*(a/9)) (9*(1+9*(a/9))-1) 152 0 (9*(1+9*(a/9))-1)) = true at hpair
  rw [← hshape, Bool.and_eq_true] at hpair
  rcases hy with rfl | rfl
  · exact hpair.1
  · exact hpair.2

/-- The small admitted pair endpoints enter the trivial shortcut cycle by clock 152. -/
theorem endpoint_tiny {a y : ℕ} (ha : a ≤ 1972) (hm : a % 9 = 1)
    (hy : y = a ∨ y = 9*a-1) : step^[152] y = 1 ∨ step^[152] y = 2 :=
  (checkOrbit_properties (checked_endpoint ha hm hy)).1

/-- This height bound holds at every clock, including beyond the census horizon. -/
theorem endpoint_height {a y j : ℕ} (ha : a ≤ 1972) (hm : a % 9 = 1)
    (hy : y = a ∨ y = 9*a-1) : step^[j] y ≤ 1046276 :=
  ((checkOrbit_properties (checked_endpoint ha hm hy)).2 j).1

theorem exceptional_visit : step^[12] (9*1972-1) = 255878 := by decide +kernel

/-- The only visit of any admitted small pair endpoint to any signed-comparison window. -/
theorem window_visit {a y j l : ℕ} (ha : a ≤ 1972) (hm : a % 9 = 1)
    (hy : y = a ∨ y = 9*a-1)
    (hlo : 13*3^(9+l)-2^l ≤ step^[j] y) (hhi : step^[j] y ≤ 13*3^(9+l)-1) :
    a = 1972 ∧ y = 9*a-1 ∧ j = 12 ∧ l = 0 := by
  have hgood : VisitOK a y j (step^[j] y) := by
    simpa using (checkOrbit_properties (checked_endpoint ha hm hy)).2 j
  rcases l with _ | l
  · have hx : step^[j] y = 255878 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := hgood.2.1 hx
    decide
  · rcases l with _ | l
    · have hx : step^[j] y = 767635 ∨ step^[j] y = 767636 := by omega
      exact (hx.elim hgood.2.2.1 hgood.2.2.2).elim
    · have hpow : 2^(l+1+1) ≤ 3^(l+1+1) := Nat.pow_le_pow_left (by decide) _
      have hgrow : 9 ≤ 3^(l+1+1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 2≤l+1+1 by omega)
      have hlarge : 255879*3^(l+1+1)-2^(l+1+1) ≤ step^[j] y := by
        simpa only [pow_add, ← mul_assoc, show 13*3^9 = 255879 by decide] using hlo
      omega


end CollatzConjecture.NoUniformSixCensus

namespace CollatzConjecture.IsolationSix

open IsolationSixReverse (step forward Inverse run data Offset run_affine)

def parameter (k : ℕ) : ℕ := 13+2187*k

def budget (k : ℕ) : ℕ := 1972+331776*k

def upper (k : ℕ) : ℕ := 9*budget k-1

def cut (k : ℕ) : ℕ := 3^9*parameter k-1

theorem budget_scale (k : ℕ) : 27*budget k+4=4096*parameter k := by
  unfold budget parameter
  omega

theorem budget_formula (k : ℕ) : budget k=(4096*parameter k-4)/27 := by
  have h := budget_scale k
  omega

theorem forward_add (i j x : ℕ) : forward (i+j) x=forward j (forward i x) := by
  induction i generalizing x with
  | zero => simp [forward]
  | succ i ih => simpa only [Nat.succ_add, forward] using ih (step x)

/-- The twelve prescribed shortcuts are checked using their exact affine inputs. -/
theorem forward_upper (k : ℕ) : forward 12 (upper k)=cut k := by
  have h0 : upper k = 2985984*k+17747 := by unfold upper budget; omega
  rw [h0]
  have h1 : step (2985984*k+17747)=4478976*k+26621 := by unfold step; split <;> omega
  have h2 : step (4478976*k+26621)=6718464*k+39932 := by unfold step; split <;> omega
  have h3 : step (6718464*k+39932)=3359232*k+19966 := by unfold step; split <;> omega
  have h4 : step (3359232*k+19966)=1679616*k+9983 := by unfold step; split <;> omega
  have h5 : step (1679616*k+9983)=2519424*k+14975 := by unfold step; split <;> omega
  have h6 : step (2519424*k+14975)=3779136*k+22463 := by unfold step; split <;> omega
  have h7 : step (3779136*k+22463)=5668704*k+33695 := by unfold step; split <;> omega
  have h8 : step (5668704*k+33695)=8503056*k+50543 := by unfold step; split <;> omega
  have h9 : step (8503056*k+50543)=12754584*k+75815 := by unfold step; split <;> omega
  have h10 : step (12754584*k+75815)=19131876*k+113723 := by unfold step; split <;> omega
  have h11 : step (19131876*k+113723)=28697814*k+170585 := by unfold step; split <;> omega
  have h12 : step (28697814*k+170585)=43046721*k+255878 := by unfold step; split <;> omega
  simp only [forward, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  unfold cut parameter
  omega

theorem forward_odd_plus {n x u : ℕ} (hu : 0<u) (hx : x+1=2^n*u) :
    forward n x+1=3^n*u := by
  induction n generalizing x u with
  | zero => simpa [forward] using hx
  | succ n ih =>
    have hstep : step x+1=2^n*(3*u) := by
      have hs : 2^(n+1)*u=2*(2^n*u) := by rw [pow_succ]; ring
      rw [hs] at hx
      have h : x%2≠0 := by omega
      rw [step, ite_eq_right h]
      rw [show 2^n*(3*u)=3*(2^n*u) by ring]
      omega
    rw [forward, ih (by omega : 0<3*u) hstep, pow_succ]
    ring

theorem forward_cut_rat {k l : ℕ} (hd : 2^l ∣ parameter k) :
    (forward l (cut k):ℚ) = ((3:ℚ)/2)^l*(3^9*(parameter k:ℚ))-1 := by
  obtain ⟨v,hv⟩ := hd
  have hz : 0<parameter k := by simp [parameter]
  have hvpos : 0<v := by
    by_contra! h
    have hzv : v=0 := by omega
    simp [hzv] at hv
    omega
  have hx : cut k+1 = 2^l*(3^9*v) := by
    unfold cut
    rw [hv]
    have hpos : 0 < 3^9*(2^l*v) := by positivity
    rw [show 2^l*(3^9*v)=3^9*(2^l*v) by ring]
    exact Nat.sub_add_cancel hpos
  have hf := forward_odd_plus (by positivity : 0<3^9*v) hx
  have hfr : (forward l (cut k):ℚ)+1=(3:ℚ)^l*(3^9*(v:ℚ)) := by exact_mod_cast hf
  have hvr : (parameter k:ℚ)=(2:ℚ)^l*(v:ℚ) := by exact_mod_cast hv
  rw [hvr, div_pow]
  have hn : (2:ℚ)^l ≠ 0 := by positivity
  field_simp
  linarith only [hfr]

def replay (l : ℕ) (w : List Inverse) (z : ℕ) : ℚ :=
  run w (((3:ℚ)/2)^l*(3^9*(z:ℚ))-1)

theorem replay_affine (l : ℕ) (w : List Inverse) (z : ℕ) :
    replay l w z = (data w).slope l*(3^9*(z:ℚ))-(data w).offset :=
  run_affine ..

theorem data_count (w : List Inverse) : (data w).doublings+(data w).inverseOdds=w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w op ih =>
    simp only [data, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    change ((data w).advance op).doublings+((data w).advance op).inverseOdds=w.length+1
    cases op <;> simp only [Offset.advance] <;> omega

/-- Once the reverse word has at least `l` steps, its binary denominator
cancels. A suitable ternary cut then makes the parameter change an integer
multiple of 81. -/
theorem replay_change {H k l : ℕ} (w : List Inverse) (hl : l≤w.length)
    (hw : w.length≤H+12) (hk : 3^H ∣ k) :
    ∃ d : ℕ, replay l w (parameter k)=replay l w 13+81*(d:ℚ) := by
  let o := (data w).inverseOdds
  let e := (data w).doublings
  have hc : e+o=w.length := data_count w
  have ho : o≤H+12 := by omega
  obtain ⟨v,hv⟩ := hk
  refine ⟨2^(w.length-l)*3^(H+12-o)*3^l*v, ?_⟩
  have h2 : (2:ℚ)^e*(2:ℚ)^o=(2:ℚ)^l*(2:ℚ)^(w.length-l) := by
    rw [← pow_add, hc, ← pow_add, Nat.add_sub_of_le hl]
  have h3 : (3:ℚ)^H*3^12=(3:ℚ)^o*(3:ℚ)^(H+12-o) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le ho]
  have hkq : (k:ℚ)=(3:ℚ)^H*(v:ℚ) := by exact_mod_cast hv
  rw [replay_affine, replay_affine, parameter]
  push_cast
  rw [hkq]
  change (2:ℚ)^e*((3:ℚ)/2)^l*((2:ℚ)/3)^o*
      (3^9*(13+2187*(3^H*(v:ℚ))))-(data w).offset = _
  unfold Offset.slope
  change (2:ℚ)^e*((3:ℚ)/2)^l*((2:ℚ)/3)^o*
      (3^9*(13+2187*(3^H*(v:ℚ))))-(data w).offset =
    (2:ℚ)^e*((3:ℚ)/2)^l*((2:ℚ)/3)^o*(3^9*13)-(data w).offset+
      81*(2^(w.length-l)*3^(H+12-o)*3^l*(v:ℚ))
  rw [div_pow, div_pow]
  have hn2 : (2:ℚ)^l ≠ 0 := by positivity
  have hn3 : (3:ℚ)^o ≠ 0 := by positivity
  field_simp
  linear_combination
    81*(3:ℚ)^l*(3:ℚ)^o*(3:ℚ)^(H+12-o)*(v:ℚ)*h2 +
    81*(3:ℚ)^l*(2:ℚ)^e*(2:ℚ)^o*(v:ℚ)*h3


end CollatzConjecture.IsolationSix

namespace CollatzConjecture.IsolationSix

open IsolationSixReverse
  (step forward Inverse run data Offset run_append offset_bounds reverse_of_forward)

private theorem cast_int_of_change {H k l : ℕ} (w : List Inverse) (hl : l≤w.length)
    (hw : w.length≤H+12) (hk : 3^H ∣ k)
    (hphysical : ∃ x : ℕ, replay l w (parameter k) = (x:ℚ)) :
    ∃ z : ℤ, replay l w 13=(z:ℚ) := by
  obtain ⟨x,hx⟩ := hphysical
  obtain ⟨d,hd⟩ := replay_change w hl hw hk
  refine ⟨(x:ℤ)-81*(d:ℤ), ?_⟩
  push_cast
  linarith only [hx,hd]

private theorem nat_of_positive_integer {q : ℚ} (hpos : 0<q)
    (hi : ∃ z : ℤ, q=(z:ℚ)) : ∃ a : ℕ, 0<a ∧ q=(a:ℚ) := by
  obtain ⟨z,hz⟩ := hi
  have hzpos : 0<z := by exact_mod_cast hz ▸ hpos
  refine ⟨z.toNat, by omega, ?_⟩
  calc
    q = (z:ℚ) := hz
    _ = (z.toNat:ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hzpos.le).symm

private theorem forward_of_inverse_nat {x y : ℕ} {op : Inverse}
    (h : op.eval (x:ℚ)=(y:ℚ)) : step y=x := by
  cases op
  · change 2*(x:ℚ)=(y:ℚ) at h
    have h' : 2*x=y := by exact_mod_cast h
    have heven : y%2=0 := by omega
    rw [step, ite_eq_left heven]
    omega
  · change (2*(x:ℚ)-1)/3=(y:ℚ) at h
    have hr : 3*(y:ℚ)+1=2*(x:ℚ) := by linarith only [h]
    have h' : 3*y+1=2*x := by exact_mod_cast hr
    have hodd : y%2≠0 := by omega
    rw [step, ite_eq_right hodd]
    omega

private theorem positive_run_of_integral_prefixes (w : List Inverse) {x : ℕ}
    (hpos : 0<x) (hint : ∀ i ≤ w.length, ∃ z : ℤ, run (w.take i) (x:ℚ)=z) :
    ∃ y : ℕ, 0<y ∧ run w (x:ℚ)=y ∧ forward w.length y=x := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨x,hpos,rfl,rfl⟩
  | append_singleton w op ih =>
    have hlen : (w++[op]).length=w.length+1 := by simp
    have hint' : ∀ i ≤ w.length, ∃ z : ℤ, run (w.take i) (x:ℚ)=z := by
      intro i hi
      have h := hint i (by omega)
      rwa [List.take_append_of_le_length hi] at h
    obtain ⟨a,ha,hrun,hfw⟩ := ih hint'
    have hup : run (w++[op]) (x:ℚ)=op.eval (a:ℚ) := by
      rw [run_append, hrun]
      rfl
    have hp : 0<run (w++[op]) (x:ℚ) := by
      rw [hup]
      have ha' : (1:ℚ)≤a := by exact_mod_cast ha
      cases op <;> simp only [Inverse.eval] <;> linarith only [ha']
    obtain ⟨y,hy,hyq⟩ := nat_of_positive_integer hp (by
      simpa only [List.take_length] using hint (w++[op]).length (by omega))
    refine ⟨y,hy,hyq,?_⟩
    rw [hlen, forward, forward_of_inverse_nat (hup.symm.trans hyq), hfw]

theorem replay_at_binary_cut {l z : ℕ} {w : List Inverse} (hw : w.length=l) :
    replay l w z=(3:ℚ)^(data w).doublings*(3^9*(z:ℚ))-(data w).offset := by
  let e := (data w).doublings
  let o := (data w).inverseOdds
  have hc : e+o=l := (data_count w).trans hw
  have hsl : (data w).slope l=(3:ℚ)^e := by
    change (2:ℚ)^e*((3:ℚ)/2)^l*((2:ℚ)/3)^o=3^e
    rw [← hc, pow_add, div_pow, div_pow, div_pow]
    have he : (2:ℚ)^e ≠ 0 := by positivity
    have ho2 : (2:ℚ)^o ≠ 0 := by positivity
    have ho3 : (3:ℚ)^o ≠ 0 := by positivity
    field_simp
  rw [replay_affine,hsl]

private theorem replay_anchor {l : ℕ} {w : List Inverse} (hw : w.length=l) :
    replay l w 13=13*3^(9+(data w).doublings)-(data w).offset := by
  rw [replay_at_binary_cut hw,pow_add]
  norm_num
  ring

private theorem anchor_pos {l : ℕ} {w : List Inverse} (hw : w.length=l) :
    0<replay l w 13 := by
  rw [replay_anchor hw, pow_add]
  have h₂₃ : (2:ℚ)^(data w).doublings ≤ (3:ℚ)^(data w).doublings := by
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : (1:ℚ) ≤ 3^(data w).doublings := one_le_pow₀ (by norm_num)
  have hbound := (offset_bounds w).2
  norm_num
  linarith only [h₂₃, h3, hbound]

/-- The final centre is a positive initial point whose forward orbit hits the
short interval associated to the first `l` reverse steps. -/
theorem centre_hit_details {H k l : ℕ} (w : List Inverse) (hl : l≤w.length)
    (hw : w.length≤H+12) (hk : 3^H ∣ k)
    (hphysical : ∀ i≤w.length, ∃ x : ℕ, replay l (w.take i) (parameter k)=(x:ℚ)) :
    ∃ y j x : ℕ, 0<y ∧ replay l w 13=(y:ℚ) ∧ forward (w.length-l) y=x ∧
      13*3^(9+j)-2^j≤x ∧ x≤13*3^(9+j)-1 ∧ j=(data (w.take l)).doublings := by
  let p := w.take l
  let q := w.drop l
  have hp : p.length=l := by simp [p, Nat.min_eq_left hl]
  have hq : q.length=w.length-l := by simp [q]
  have hpq : p++q=w := List.take_append_drop l w
  have hanchor_int : ∃ z : ℤ, replay l p 13=(z:ℚ) :=
    cast_int_of_change p (by omega) (by omega) hk (hphysical l hl)
  obtain ⟨x,hx,hxr⟩ := nat_of_positive_integer (anchor_pos hp) hanchor_int
  have hreplay (i : ℕ) : replay l (w.take (l+i)) 13 = run (q.take i) (x:ℚ) := by
    conv_lhs => rw [← hpq]
    rw [List.take_append, show (l+i)-p.length=i by omega,
      List.take_of_length_le (by omega : p.length≤l+i), replay, run_append]
    exact congrArg (run (q.take i)) hxr
  have hprefix (i : ℕ) (hi : i≤q.length) : ∃ z : ℤ, run (q.take i) (x:ℚ)=z := by
    have hli : l+i≤w.length := by omega
    have hpref : (w.take (l+i)).length=l+i := by simp [Nat.min_eq_left hli]
    rw [← hreplay]
    exact cast_int_of_change (w.take (l+i)) (by omega) (by omega) hk (hphysical (l+i) hli)
  obtain ⟨y,hy,hyq,hyfw⟩ := positive_run_of_integral_prefixes q hx hprefix
  have hycentre : replay l w 13=(y:ℚ) := by
    have h := hreplay q.length
    have hlength : l+q.length=w.length := by omega
    rw [hlength] at h
    have h' : replay l w 13=run q (x:ℚ) := by simpa only [List.take_length] using h
    exact h'.trans hyq
  have hxcenter := replay_anchor hp
  rw [hxr] at hxcenter
  let j := (data p).doublings
  have hbound : (1:ℚ)≤(data p).offset ∧ (data p).offset≤2^j := offset_bounds p
  have hlo : (13*3^(9+j):ℚ)-2^j≤x := by linarith only [hxcenter, hbound.2]
  have hhi : (x:ℚ)+1≤13*3^(9+j) := by linarith only [hxcenter, hbound.1]
  have hloc : 13*3^(9+j)≤x+2^j := by
    exact_mod_cast (sub_le_iff_le_add.mp hlo)
  have hhic : x+1≤13*3^(9+j) := by exact_mod_cast hhi
  exact ⟨y,j,x,hy,hycentre,by simpa [hq] using hyfw, by omega, by omega, rfl⟩

theorem centre_hit {H k l : ℕ} (w : List Inverse) (hl : l≤w.length)
    (hw : w.length≤H+12) (hk : 3^H ∣ k)
    (hphysical : ∀ i≤w.length, ∃ x : ℕ, replay l (w.take i) (parameter k)=(x:ℚ)) :
    ∃ y j x : ℕ, 0<y ∧ replay l w 13=(y:ℚ) ∧ forward (w.length-l) y=x ∧
      13*3^(9+j)-2^j≤x ∧ x≤13*3^(9+j)-1 := by
  obtain ⟨y,j,x,hy,hcentre,hforward,hlo,hhi,_⟩ := centre_hit_details w hl hw hk hphysical
  exact ⟨y,j,x,hy,hcentre,hforward,hlo,hhi⟩


end CollatzConjecture.IsolationSix

namespace CollatzConjecture.IsolationSix

open IsolationSixReverse (Inverse data Offset offset_bounds)

private theorem parameter_pos (k : ℕ) : 0<(parameter k:ℚ) := by
  exact_mod_cast (by simp [parameter] : 0<parameter k)

private theorem offset_small {H k : ℕ} (w : List Inverse) (hw : w.length≤H+12)
    (hsize : 2^(H+16)≤parameter k) : (data w).offset ≤ (parameter k:ℚ)/16 := by
  have he : (data w).doublings≤H+12 := by have h := data_count w; omega
  have hs : (2:ℚ)^(data w).doublings≤(2:ℚ)^(H+12) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) he
  have hb : (2:ℚ)^(H+16)≤(parameter k:ℚ) := by exact_mod_cast hsize
  rw [show H+16=H+12+4 by omega, pow_add] at hb
  norm_num at hb
  linarith only [hb, hs, (offset_bounds w).2]

private theorem slope_ge_one {l : ℕ} (w : List Inverse) (hle : w.length≤l) :
    1≤(data w).slope l := by
  let e := (data w).doublings
  let o := (data w).inverseOdds
  have hc : e+o=w.length := data_count w
  have hl : o≤l := by omega
  have hf : (data w).slope l=(2:ℚ)^e*((3:ℚ)/2)^(l-o) := by
    change (2:ℚ)^e*((3:ℚ)/2)^l*((2:ℚ)/3)^o=_
    conv_lhs => rw [← Nat.add_sub_of_le hl, pow_add]
    rw [div_pow, div_pow]
    have h2 : (2:ℚ)^o≠0 := by positivity
    have h3 : (3:ℚ)^o≠0 := by positivity
    field_simp
    rw [div_pow]
    field_simp
  rw [hf]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

/-- An affordable contact has enough reverse steps to reach the dyadic cut. -/
theorem clock_le_reverse_length {H k l y : ℕ} (w : List Inverse) (hw : w.length≤H+12)
    (hsize : 2^(H+16)≤parameter k) (hbudget : y≤9*budget k)
    (hphysical : replay l w (parameter k)=(y:ℚ)) : l≤w.length := by
  by_contra! hshort
  have hsl := slope_ge_one w hshort.le
  have hz := parameter_pos k
  have hmul := mul_le_mul_of_nonneg_right hsl (by positivity : 0≤(3:ℚ)^9*(parameter k:ℚ))
  rw [replay_affine] at hphysical
  have hs := offset_small w hw hsize
  have hb : (y:ℚ)≤9*(budget k:ℚ) := by exact_mod_cast hbudget
  have hbz : 27*(budget k:ℚ)+4=4096*(parameter k:ℚ) := by exact_mod_cast budget_scale k
  norm_num at hmul hphysical
  linarith only [hmul, hphysical, hs, hb, hbz, hz]

/-- The centre substitution sends an admitted affordable gate to a gate in the
finite census, with the same side. -/
theorem centre_gate {H k l c y y0 : ℕ} (w : List Inverse) (hl : l≤w.length)
    (hw : w.length≤H+12) (hk : 3^H ∣ k) (hsize : 2^(H+16)≤parameter k)
    (hbudget : c≤budget k) (hmod : c%9=1) (hy0 : 0<y0)
    (horient : y=c ∨ y+1=9*c)
    (hphysical : replay l w (parameter k)=(y:ℚ)) (hcenter : replay l w 13=(y0:ℚ)) :
    ∃ a : ℕ, 0<a ∧ a≤1972 ∧ a%9=1 ∧
      ((y=c ∧ y0=a) ∨ (y+1=9*c ∧ y0+1=9*a)) := by
  obtain ⟨d,hd⟩ := replay_change w hl hw hk
  rw [hphysical,hcenter] at hd
  have hdiff : y=y0+81*d := by exact_mod_cast hd
  have hsmall := offset_small w hw hsize
  have hone := (offset_bounds w).1
  have hz := parameter_pos k
  have hcr : (c:ℚ)≤(budget k:ℚ) := by exact_mod_cast hbudget
  have hbz : 27*(budget k:ℚ)+4=4096*(parameter k:ℚ) := by exact_mod_cast budget_scale k
  let A := (data w).slope l*(3:ℚ)^9
  have hpa : A*(parameter k:ℚ)=(y:ℚ)+(data w).offset := by
    rw [replay_affine] at hphysical
    dsimp [A]
    linear_combination hphysical
  have hca : (y0:ℚ)=13*A-(data w).offset := by
    rw [replay_affine] at hcenter
    dsimp [A]
    linear_combination -hcenter
  have hslope {q : ℚ} (hq : 0≤q) (hy : (y:ℚ)≤q*(budget k:ℚ)) :
      A≤q*4096/27+1/16 := by
    apply le_of_mul_le_mul_right ?_ hz
    have hb : (budget k:ℚ)≤4096*(parameter k:ℚ)/27 := by linarith
    have hqb := mul_le_mul_of_nonneg_left hb hq
    nlinarith only [hpa, hsmall, hy, hqb]
  rcases horient with hlow | hupp
  · have hly : (y:ℚ)≤1*(budget k:ℚ) := by simpa [hlow] using hcr
    have hlo := hslope (by norm_num) hly
    have hr : (y0:ℚ)<1981 := by linarith only [hca, hlo, hone]
    have hlt : y0<1981 := by exact_mod_cast hr
    have hm : y0%9=1 := by omega
    exact ⟨y0,hy0,by omega,hm,Or.inl ⟨hlow,rfl⟩⟩
  · let a := (y0+1)/9
    have hau : y0+1=9*a := by omega
    have ha : 0<a := by omega
    have ham : a%9=1 := by omega
    have hury : (y:ℚ)≤9*(budget k:ℚ) := by
      have h : y≤9*budget k := by omega
      exact_mod_cast h
    have hup := hslope (by norm_num) hury
    have hura : (y0:ℚ)+1=9*(a:ℚ) := by exact_mod_cast hau
    have hr : (a:ℚ)<1981 := by linarith only [hca,hup,hone,hura]
    have hlt : a<1981 := by exact_mod_cast hr
    exact ⟨a,ha,by omega,ham,Or.inr ⟨hupp,hau⟩⟩


end CollatzConjecture.IsolationSix

namespace CollatzConjecture.IsolationSix

open IsolationSixReverse (Inverse data Offset run run_append run_affine offset_bounds)

private theorem replay_append (l : ℕ) (p q : List Inverse) (z : ℕ) :
    replay l (p++q) z=run q (replay l p z) :=
  run_append ..

private theorem suffix_slope {q : List Inverse} (hq : q.length=12) :
    (data q).slope 0=4096/(3:ℚ)^(data q).inverseOdds := by
  have he : (2:ℚ)^(data q).doublings*(2:ℚ)^(data q).inverseOdds=4096 := by
    rw [← pow_add, data_count, hq]
    norm_num
  rw [Offset.slope,pow_zero,mul_one,div_pow,← mul_div_assoc,he]

private theorem suffix_odd_count_check : ∀ o ∈ List.range 13,
    17748 * 3^o ≤ 4096 * 255879 → 4096 * 255879 ≤ 21843 * 3^o → o=10 := by
  decide +kernel

/-- The unique census endpoint identifies the physical endpoint exactly. The
numerator bounds force ten odd inverse steps in its twelve-step suffix. -/
theorem physical_return {k l : ℕ} (w : List Inverse) (hl : l≤w.length)
    (hsteps : w.length-l=12) (hzero : (data (w.take l)).doublings=0)
    (hcentre : replay l w 13=17747) : replay l w (parameter k)=(upper k:ℚ) := by
  let p := w.take l
  let q := w.drop l
  let o := (data q).inverseOdds
  have hp : p.length=l := by simp [p,Nat.min_eq_left hl]
  have hq : q.length=12 := by simp [q,hsteps]
  have hpq : p++q=w := List.take_append_drop l w
  have hpd : (data p).doublings=0 := hzero
  have hpo : (data p).offset=1 := by
    have h := offset_bounds p
    rw [hpd,pow_zero] at h
    exact le_antisymm h.2 h.1
  have hpform (z : ℕ) : replay l p z=3^9*(z:ℚ)-1 := by
    rw [replay_at_binary_cut hp,hpd,pow_zero,one_mul,hpo]
  have hwform (z : ℕ) : replay l w z = (4096/(3:ℚ)^o)*(3^9*(z:ℚ))-(data q).offset := by
    rw [←hpq,replay_append,hpform]
    simpa only [pow_zero,one_mul,suffix_slope hq] using run_affine q 0 (3^9*(z:ℚ))
  have hcref := hwform 13
  rw [hcentre] at hcref
  norm_num at hcref
  have hs := offset_bounds q
  have hcount := data_count q
  have he12 : (data q).doublings≤12 := by omega
  have ho12 : o≤12 := by dsimp [o]; omega
  have hmax : (2:ℚ)^(data q).doublings≤4096 := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) he12
  have hlow : (17748:ℚ)≤(4096/(3:ℚ)^o)*255879 := by linarith only [hcref, hs.1]
  have hhig : (4096/(3:ℚ)^o)*255879≤21843 := by linarith only [hcref, hs.2, hmax]
  rw [div_mul_eq_mul_div] at hlow hhig
  have hpos : 0<(3:ℚ)^o := by positivity
  have hl' : 17748*3^o≤4096*255879 := by exact_mod_cast (le_div_iff₀ hpos).mp hlow
  have hh' : 4096*255879≤21843*3^o := by exact_mod_cast (div_le_iff₀ hpos).mp hhig
  have ho : o=10 := suffix_odd_count_check o (List.mem_range.mpr (by omega)) hl' hh'
  have hb : (27:ℚ)*(budget k:ℚ)+4=4096*(parameter k:ℚ) := by exact_mod_cast budget_scale k
  have hcast : (upper k:ℚ)=9*(budget k:ℚ)-1 := by
    unfold upper
    rw [Nat.cast_sub (by unfold budget; omega)]
    push_cast
    rfl
  rw [hwform,hcast,ho]
  rw [ho] at hcref
  norm_num at hcref ⊢
  linarith only [hb,hcref]


end CollatzConjecture.IsolationSix

namespace CollatzConjecture.IsolationSix

open IsolationSixReverse (Inverse forward run step data reverse_of_forward)

private theorem step_eq_census : step = NoUniformSixCensus.step := by
  funext x
  simp [step, NoUniformSixCensus.step, shortcutStep, Nat.even_iff]

private theorem forward_eq_census (i x : ℕ) : forward i x = NoUniformSixCensus.step^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [forward, Function.iterate_succ_apply, step_eq_census, ih]

/-- A gate of at most the base budget can meet the upper orbit at the two
bounded clocks only when the gate and endpoint are the original ones. -/
theorem affordable_contact_eq {H k i g c y : ℕ}
    (h2 : 2^H ∣ parameter k) (h3 : 3^H ∣ k) (hsize : 2^(H+16)≤parameter k)
    (hi : i≤H) (hg : g≤H) (hcost : c≤budget k) (hgate : c%9=1)
    (hy : y=c ∨ y+1=9*c) (hcontact : forward i (upper k)=forward g y) :
    c=budget k ∧ y=upper k ∧ i=g := by
  have hcontact' : forward (g+12) y=forward i (cut k) := by
    rw [forward_add, ← hcontact, ← forward_add, Nat.add_comm i 12, forward_add, forward_upper]
  obtain ⟨w,hw,hend,hprefix⟩ := reverse_of_forward (g+12) y
  have hup : (forward (g+12) y:ℚ)=((3:ℚ)/2)^i*(3^9*(parameter k:ℚ))-1 := by
    rw [hcontact']
    exact forward_cut_rat ((Nat.pow_dvd_pow 2 hi).trans h2)
  have hphys : replay i w (parameter k)=(y:ℚ) := by
    rw [replay, ←hup, hend]
  have hpref (j : ℕ) (hj : j≤w.length) :
      ∃ x : ℕ, replay i (w.take j) (parameter k)=(x:ℚ) := by
    rw [replay, ←hup]
    exact hprefix j (by omega)
  have hwH : w.length≤H+12 := by omega
  have hcost' : y≤9*budget k := by rcases hy with h | h <;> omega
  have hil := clock_le_reverse_length w hwH hsize hcost' hphys
  obtain ⟨y0,j,x,hy0,hcent,hfw,hlo,hhi,hj⟩ := centre_hit_details w hil hwH h3 hpref
  obtain ⟨a,ha,haB,ham,hori⟩ := centre_gate w hil hwH h3 hsize hcost hgate hy0 hy hphys hcent
  have hyo : y0=a ∨ y0=9*a-1 := hori.elim (fun h => Or.inl h.2) (fun h => Or.inr (by omega))
  rw [forward_eq_census] at hfw
  obtain ⟨haeq,hyeq,hnum,hj0⟩ := NoUniformSixCensus.window_visit haB ham hyo
    (hfw.symm ▸ hlo) (hfw.symm ▸ hhi)
  have hy0eq : y0=17747 := by omega
  have hd : (data (w.take i)).doublings=0 := hj.symm.trans hj0
  have hce : replay i w 13=17747 := by rw [hcent, hy0eq]; norm_num
  have hret := physical_return (k:=k) w hil hnum hd hce
  have hyret : y=upper k := by exact_mod_cast hphys.symm.trans hret
  refine ⟨?_,hyret,by omega⟩
  have hupos : 0<budget k := by simp [budget]
  have hupper := hyret
  unfold upper at hupper
  rcases hy with h | h <;> omega


end CollatzConjecture.IsolationSix

namespace CollatzConjecture.IsolationSix

open IsolationSixReverse (forward)

private theorem affine_residue {a b m : ℕ} (hm : 0< m) (hc : b.Coprime m) :
    ∃ r < m, m ∣ a+b*r := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime b hc
  let s : ZMod m := -(a:ZMod m) * (↑(u⁻¹):ZMod m)
  refine ⟨s.val, ZMod.val_lt s, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hb : (b:ZMod m) = ↑u := (ZMod.coe_unitOfCoprime b hc).symm
  have hunit : (↑u:ZMod m) * ↑(u⁻¹) = 1 :=
    congrArg (fun x : (ZMod m)ˣ => (x:ZMod m)) (mul_inv_cancel u)
  rw [hb, show s = -(a:ZMod m) * (↑(u⁻¹):ZMod m) by rfl,
    ← mul_assoc, mul_comm ((↑u):ZMod m) (-(a:ZMod m)), mul_assoc, hunit, mul_one]
  exact add_neg_cancel _

/-- The least dyadic representative produces an entire progression satisfying
both congruence cuts. -/
theorem crt_progression (H : ℕ) : ∃ r < 2^H, ∀ s : ℕ,
    2^H ∣ parameter (3^H*(r+2^H*s)) := by
  have hcop : ((2187:ℕ)*3^H).Coprime (2^H) := by
    rw [show (2187:ℕ)=3^7 by decide, ←pow_add]
    exact Nat.Coprime.pow (7+H) H (by decide : Nat.Coprime 3 2)
  obtain ⟨r,hr,hdiv⟩ := affine_residue (a:=13) (Nat.pow_pos (by decide : 0<2)) hcop
  refine ⟨r,hr,fun s => ?_⟩
  have hform : parameter (3^H*(r+2^H*s))=(13+(2187*3^H)*r)+2^H*((2187*3^H)*s) := by
    unfold parameter
    ring
  rw [hform]
  exact dvd_add hdiv (dvd_mul_right _ _)

private theorem progression_large {H r s : ℕ} (hs : 30≤ s) :
    2^(H+16)≤parameter (3^H*(r+2^H*s)) := by
  have h3 : 1≤(3:ℕ)^H := Nat.pow_pos (by decide)
  have hsr : (2:ℕ)^H*30≤ r+2^H*s :=
    (Nat.mul_le_mul_left _ hs).trans (Nat.le_add_left _ _)
  have hks : (2:ℕ)^H*30≤3^H*(r+2^H*s) :=
    hsr.trans (Nat.le_mul_of_pos_left _ h3)
  rw [pow_add]
  unfold parameter
  norm_num
  omega

/-- Parameters satisfying the two congruences and the size condition are unbounded. -/
theorem crt_unbounded (H R : ℕ) : ∃ k > R, 2^H ∣ parameter k ∧ 3^H ∣ k ∧
    2^(H+16)≤parameter k := by
  obtain ⟨r,hr,hdiv⟩ := crt_progression H
  let s := R+30
  let k := 3^H*(r+2^H*s)
  have h2 : (1:ℕ)≤2^H := Nat.pow_pos (by decide)
  have h3 : (1:ℕ)≤3^H := Nat.pow_pos (by decide)
  have hsk : s≤k :=
    (Nat.le_mul_of_pos_left s h2).trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ h3))
  exact ⟨k, by dsimp [s] at hsk; omega, hdiv s, dvd_mul_right _ _, progression_large (by dsimp [s]; omega)⟩

/-- One bounded representative has budget less than `6^(H+10)`. -/
theorem crt_bounded (H : ℕ) : ∃ k, 2^H ∣ parameter k ∧ 3^H ∣ k ∧
    2^(H+16)≤parameter k ∧ budget k<6^(H+10) := by
  obtain ⟨r,hr,hdiv⟩ := crt_progression H
  let k := 3^H*(r+2^H*30)
  have hg : r+2^H*30<31*2^H := by omega
  have hkg : k<31*6^H := by
    have h := Nat.mul_lt_mul_of_pos_left hg (show 0<(3:ℕ)^H from Nat.pow_pos (by decide))
    have hf : (3:ℕ)^H*(31*2^H)=31*6^H := by
      rw [show (6:ℕ)=3*2 by decide, mul_pow]
      ring
    rw [hf] at h
    exact h
  refine ⟨k,hdiv 30,dvd_mul_right _ _,progression_large (by decide),?_⟩
  have hp : 0<(6:ℕ)^H := Nat.pow_pos (by decide)
  rw [pow_add]
  unfold budget
  norm_num
  omega

/-- For every horizon there is an affordable-contact obstruction at a budget
whose base-six logarithm is at most that horizon plus nine. -/
theorem logarithmic_contact_obstruction (H : ℕ) : ∃ k,
    Nat.log 6 (budget k)≤H+9 ∧
    ∀ i g c y : ℕ, c<budget k → c%9=1 → (y=c ∨ y+1=9*c) →
      forward i (upper k) = forward g y → (H < i ∨ H < g) := by
  obtain ⟨k,h2,h3,hsize,hbudget⟩ := crt_bounded H
  have hbpos : 0<budget k := by simp [budget]
  have hlog := Nat.log_lt_of_lt_pow hbpos.ne' hbudget
  refine ⟨k,by omega,?_⟩
  intro i g c y hc hmod hy hj
  by_contra! hclock
  have heq := affordable_contact_eq h2 h3 hsize hclock.1 hclock.2 hc.le hmod hy hj
  omega


end CollatzConjecture.IsolationSix

namespace CollatzConjecture.IsolationSix

/-- The sixth-root subfamily lies on the original affine base progression. -/
theorem budget_on_original_row (k : ℕ) : budget k=1972+2592*(128*k) := by
  unfold budget
  omega

/-- Exact bounded-contact classification in the project shortcut convention. -/
theorem shortcut_affordable_contact_eq {H k i g c y : ℕ}
    (h2 : 2^H ∣ parameter k) (h3 : 3^H ∣ k) (hsize : 2^(H+16)≤parameter k)
    (hi : i≤H) (hg : g≤H) (hcost : c≤budget k) (hgate : c%9=1)
    (hy : y=c ∨ y+1=9*c) (hcontact : shortcutStep^[i] (upper k)=shortcutStep^[g] y) :
    c=budget k ∧ y=upper k ∧ i=g := by
  apply affordable_contact_eq h2 h3 hsize hi hg hcost hgate hy
  simpa only [forward_eq_census] using hcontact

/-- The logarithmic contact obstruction stated on the original affine row. -/
theorem original_row_logarithmic_contact_obstruction (H : ℕ) : ∃ t : ℕ,
    Nat.log 6 (1972+2592*t) ≤ H+9 ∧
    ∀ i g c y : ℕ, c < 1972+2592*t → c%9=1 → (y=c ∨ y+1=9*c) →
      shortcutStep^[i] (9*(1972+2592*t)-1)=shortcutStep^[g] y → (H < i ∨ H < g) := by
  obtain ⟨k,hlog,h⟩ := logarithmic_contact_obstruction H
  refine ⟨128*k, by simpa only [budget_on_original_row] using hlog, ?_⟩
  intro i g c y hc hmod hy hcontact
  apply h i g c y (by simpa only [budget_on_original_row] using hc) hmod hy
  simpa only [forward_eq_census, upper, budget_on_original_row] using hcontact


end CollatzConjecture.IsolationSix

#print axioms CollatzConjecture.NoUniformBase.weight_eq
#print axioms CollatzConjecture.NoUniformPrimary.no_uniform_certificate
#print axioms CollatzConjecture.NoUniformRefinement.ranked_agreement
#print axioms CollatzConjecture.IsolationSix.shortcut_affordable_contact_eq
#print axioms CollatzConjecture.IsolationSix.original_row_logarithmic_contact_obstruction
