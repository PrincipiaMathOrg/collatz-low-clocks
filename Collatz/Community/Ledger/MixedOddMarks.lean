import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Ledger.BoundedOrbitDensity

/-!
# Mixed signs at odd marks without a predecessor of the starting value

The time sequence starts at zero. The two span tests and one strict gap
inequality imply a genuine output orbit by divisibility from future dates.
The theorem visitor treats arbitrary lags and transfers escape separately
from nonarrival. Theorem descent pays a strict 28 to 27 comparison from
just two specified input dates, t₈=12 and t₁₂=19.
-/

namespace CollatzConjecture.OneSidedMarks
open Function

private abbrev OddStart := {z : ℕ // 0 < z ∧ Odd z}

private theorem next_mark (y : OddStart) :
    ∃ (k : ℕ) (z : OddStart), 0 < k ∧
      2^k * z.val = 3*y.val + 1 ∧ shortcutStep^[k] y.val = z.val := by
  obtain ⟨k,z,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (shortcutStep_pos y.property.1).ne'
  have pos : 0 < z := by
    have hp := shortcutStep_pos y.property.1
    rw [e] at hp
    exact Nat.pos_of_mul_pos_left hp
  refine ⟨k+1,⟨z,pos,odd⟩,Nat.succ_pos _,?_,?_⟩
  · change 2^(k+1)*z = 3*y.val+1
    rw [pow_succ',mul_assoc,←e,two_mul_shortcutStep_of_mod_two_eq_one
      (Nat.odd_iff.mp y.property.2)]
  · rw [iterate_succ_apply,e,shortcutIterate_two_pow_mul]

/-- Sample all odd terms of a positive odd start's shortcut orbit, retaining
the cumulative shortcut clock and the exact weighted recurrence. -/
theorem exists_marks {m : ℕ} (hm : 0 < m) (ho : Odd m) :
    ∃ x t : ℕ → ℕ, x 0 = m ∧ t 0 = 0 ∧ StrictMono t ∧ (∀ i, Odd (x i)) ∧
      (∀ i, 2^(t (i+1))*x (i+1) = 3*(2^(t i)*x i) + 2^(t i)) ∧
      (∀ i, shortcutStep^[t i] m = x i) := by
  choose k advance pos recurrence orbit using next_mark
  let z : ℕ → OddStart := fun i => advance^[i] ⟨m,hm,ho⟩
  let x : ℕ → ℕ := fun i => (z i).val
  let t : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i u => k (z i) + u)
  have xt (i : ℕ) : x (i+1) = (advance (z i)).val := by
    simp only [x,z,iterate_succ_apply']
  have tt (i : ℕ) : t (i+1) = k (z i) + t i := rfl
  refine ⟨x,t,rfl,rfl,strictMono_nat_of_lt_succ ?_,fun i => (z i).property.2,?_,?_⟩
  · intro i
    rw [tt]
    exact Nat.lt_add_of_pos_left (pos _)
  · intro i
    rw [tt,xt,Nat.add_comm (k _),pow_add,mul_assoc,recurrence]
    change 2^(t i) * (3*x i + 1) = _
    ring
  · intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [tt,xt,iterate_add_apply,ih]
      exact orbit _

/-- A bound on all marks bounds the full, unaccelerated orbit.
At any clock the current value is a power of two times a mark. -/
theorem marks_unbounded {m : ℕ} {x t : ℕ → ℕ} (hu : HasUnboundedOrbit m)
    (hx : x 0 = m) (ht : StrictMono t) (ho : ∀ i, Odd (x i))
    (he : ∀ i, 2^(t (i+1))*x (i+1) = 3*(2^(t i)*x i) + 2^(t i)) :
    ∀ B : ℕ, ∃ i, B < x i := by
  have divide (i : ℕ) : 3*x i+1 = 2^(t (i+1)-t i)*x (i+1) := by
    apply Nat.mul_left_cancel (by positivity : 0 < 2^(t i))
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (ht.monotone (Nat.le_succ i)),he]
    ring
  intro B
  by_contra! bounded
  have cover (j : ℕ) : ∃ i k : ℕ, collatzStep^[j] m = 2^k*x i ∧
      collatzStep^[j] m ≤ 3*B+1 := by
    induction j with
    | zero =>
      refine ⟨0,0,by simp [hx],?_⟩
      change m ≤ 3*B+1
      have := bounded 0
      omega
    | succ j ih =>
      obtain ⟨i,k,hk,hle⟩ := ih
      rw [iterate_succ_apply',hk]
      rw [hk] at hle
      cases k with
      | zero =>
        rw [pow_zero,one_mul,collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr (ho i))]
        exact ⟨i+1,t (i+1)-t i,divide i,by have := bounded i; omega⟩
      | succ k =>
        rw [pow_succ',mul_assoc] at hle ⊢
        rw [collatzStep,ite_eq_left (even_two_mul _)]
        exact ⟨i,k,by omega,by omega⟩
  obtain ⟨j,hj⟩ := hu (3*B+1)
  obtain ⟨_,_,_,le⟩ := cover j
  exact hj.not_ge le

theorem marks_unbounded_late {m : ℕ} {x t : ℕ → ℕ} (hu : HasUnboundedOrbit m)
    (hx : x 0 = m) (ht : StrictMono t) (ho : ∀ i, Odd (x i))
    (he : ∀ i, 2^(t (i+1))*x (i+1) = 3*(2^(t i)*x i) + 2^(t i)) :
    ∀ B N : ℕ, ∃ i ≥ N, B < x i := by
  intro B N
  obtain ⟨i,hi⟩ := marks_unbounded hu hx ht ho he (max B ((Finset.range N).sup x))
  refine ⟨i,?_,(le_max_left _ _).trans_lt hi⟩
  by_contra! lt
  exact hi.not_ge ((Finset.le_sup (f := x) (Finset.mem_range.mpr lt)).trans (le_max_right _ _))

theorem high_tail {x : ℕ → ℕ} (hh : ∀ B, ∃ i, B < x i) (k B : ℕ) :
    ∃ i, B < x (i+k) := by
  obtain ⟨j,hj⟩ := hh (max B ((Finset.range k).sup x))
  have ge : k ≤ j := by
    by_contra! lt
    exact hj.not_ge ((Finset.le_sup (f := x) (Finset.mem_range.mpr lt)).trans (le_max_right _ _))
  refine ⟨j-k,?_⟩
  rw [Nat.sub_add_cancel ge]
  exact (le_max_left _ _).trans_lt hj

end CollatzConjecture.OneSidedMarks

/-!
# Recovering the forward orbit from one-sided divisibility

A later numerator determines the required divisibility of every
earlier one, since the intervening additive terms already vanish
modulo the earlier power of two and the multiplier is odd.
-/
namespace CollatzConjecture.OneSidedMarks
open Function

variable {Z w Y : ℕ → ℕ}

theorem pull_div (rec : ∀ i, Z (i+1) = 3*Z i+2^(w i)) (mono : Monotone w)
    {i j q : ℕ} (ij : i≤j) (qi : q≤w i) (h : 2^q ∣ Z j) : 2^q ∣ Z i := by
  induction j,ij using Nat.le_induction with
  | base => exact h
  | succ j ij ih =>
    rw [rec] at h
    have d : (2:ℕ)^q ∣ 2^(w j) := pow_dvd_pow _ (qi.trans (mono ij))
    have odd : Nat.Coprime (2^q) 3 := Nat.Coprime.pow_left _ (by decide)
    exact ih (odd.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left d).mpr h))

theorem full_div (rec : ∀ i, Z (i+1) = 3*Z i+2^(w i)) (mono : StrictMono w)
    (div : ∀ i, 2^i ∣ Z i) (i : ℕ) : 2^(w i) ∣ Z i :=
  pull_div rec mono.monotone (show i≤w i from mono.id_le i) le_rfl (div (w i))

/-- The normalized marks obey the exact odd-step equation. -/
theorem mark_eq (rec : ∀ i, Z (i+1) = 3*Z i+2^(w i)) (mono : StrictMono w)
    (eq : ∀ i, Z i = 2^(w i)*Y i) (i : ℕ) :
    3*Y i+1 = 2^(w (i+1)-w i)*Y (i+1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (w i))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^(w i)) 3,←eq i,←rec,
    ←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (mono.monotone (Nat.le_succ i)),eq (i+1)]

theorem jump {x y k : ℕ} (pos : 0<k) (eq : 3*x+1=2^k*y) :
    x%2=1 ∧ shortcutStep^[k] x = y := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [pow_succ',Nat.mul_assoc] at eq
  have odd : x%2=1 := by omega
  refine ⟨odd,?_⟩
  have h : shortcutStep x = 2^t*y := shortcutStep_eq_iff.mpr (.inr ⟨odd,eq⟩)
  rw [iterate_succ_apply,h,shortcutIterate_two_pow_mul]

theorem recover (rec : ∀ i, Z (i+1) = 3*Z i+2^(w i)) (mono : StrictMono w)
    (div : ∀ i, 2^i ∣ Z i) :
    ∃ Y : ℕ → ℕ, (∀ i, Z i = 2^(w i)*Y i) ∧
      (∀ i, shortcutStep^[w (i+1)-w i] (Y i) = Y (i+1)) := by
  choose Y eq using full_div rec mono div
  exact ⟨Y,eq,fun i => (jump (Nat.sub_pos_of_lt (mono (Nat.lt_succ_self i)))
    (mark_eq rec mono eq i)).2⟩

theorem at_mark (mono : Monotone w)
    (step : ∀ i, shortcutStep^[w (i+1)-w i] (Y i)=Y (i+1)) (i : ℕ) :
    shortcutStep^[w i-w 0] (Y 0)=Y i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have p := mono (Nat.zero_le i)
    have q : w i ≤ w (i+1) := mono (Nat.le_succ i)
    rw [show w (i+1)-w 0=(w (i+1)-w i)+(w i-w 0) by omega,iterate_add_apply,ih,step]

theorem unbounded (step : ∀ i, shortcutStep^[w (i+1)-w i] (Y i)=Y (i+1))
    (high : ∀ B, ∃ i, B < Y i) : HasUnboundedOrbit (Y 0) := by
  have hit (i : ℕ) : ∃ k : ℕ, shortcutStep^[k] (Y 0) = Y i := by
    induction i with
    | zero => exact ⟨0,rfl⟩
    | succ i ih =>
      obtain ⟨k,h⟩ := ih
      exact ⟨(w (i+1)-w i)+k,by rw [iterate_add_apply,h,step]⟩
  intro B
  obtain ⟨i,h⟩ := high B
  obtain ⟨k,e⟩ := hit i
  obtain ⟨m,q⟩ := exists_collatzIterate_eq_shortcutIterate k (Y 0)
  exact ⟨m,by rw [q,e]; exact h⟩

theorem not_reaches (mono : StrictMono w)
    (step : ∀ i, shortcutStep^[w (i+1)-w i] (Y i)=Y (i+1))
    (high : ∀ i, 2 < Y i) : ¬ReachesOne (Y 0) := by
  have tiny (t : ℕ) : shortcutStep^[t] 1 = 1 ∨ shortcutStep^[t] 1 = 2 := by
    induction t with
    | zero => exact .inl rfl
    | succ t ih =>
      rw [iterate_succ_apply']
      exact ih.elim (fun e => .inr (by rw [e,shortcutStep_one]))
        (fun e => .inl (by rw [e,shortcutStep_two]))
  intro done
  obtain ⟨k,h⟩ := (reachesOne_iff_shortcut _).mp done
  let i := k+w 0
  have a : i ≤ w i := mono.id_le i
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show k ≤ w i-w 0 from (Nat.le_sub_iff_add_le (mono.monotone (Nat.zero_le i))).mpr a)
  have q := at_mark mono.monotone step i
  rw [e,Nat.add_comm k t,iterate_add_apply,h] at q
  have := tiny t
  have := high i
  omega

end CollatzConjecture.OneSidedMarks

namespace CollatzConjecture.OneSidedMarks
open Function

/-- The two span tests are alternatives. The last inequality makes the
new mark dates strictly increasing. The old marks have no negative indices. -/
structure Mixed (t : ℕ → ℕ) (h r a b : ℕ) : Prop where
  expand : 2^a < 3^h
  matchSpan : ∀ i, t (i+r+h) = t (i+r)+a ∨ t (i+r) = t i+b
  gaps : ∀ i, t (i+r+h) + t i + t (i+1+r) <
      t (i+1+r+h) + t (i+1) + t (i+r)

def date (t : ℕ → ℕ) (h r a b i : ℕ) : ℕ :=
  if t (i+r+h) = t (i+r)+a then t i+a+b else t (i+r+h)

def charge (x t : ℕ → ℕ) (i : ℕ) := 2^(t i)*x i

def mixedValue (x t : ℕ → ℕ) (h r a b i : ℕ) : ℕ :=
  charge x t (i+r+h) - 2^a * charge x t (i+r) + 2^(a+b) * charge x t i

variable {h r a b : ℕ} {x t : ℕ → ℕ}

theorem Mixed.date_eq (s : Mixed t h r a b) (i : ℕ) :
    date t h r a b i + t (i+r) = t (i+r+h) + t i + b := by
  have := s.matchSpan i
  unfold date
  split <;> omega

theorem Mixed.date_mono (s : Mixed t h r a b) : StrictMono (date t h r a b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := s.date_eq i
  have := s.date_eq (i+1)
  have := s.gaps i
  omega

theorem Mixed.pow_eq (s : Mixed t h r a b) (i : ℕ) :
    2^(date t h r a b i) + 2^(t (i+r)+a) = 2^(t (i+r+h)) + 2^(t i+(a+b)) := by
  rcases s.matchSpan i with e | e
  · rw [date, ite_eq_left e, e, Nat.add_assoc (t i)]
    exact Nat.add_comm _ _
  · have eq : date t h r a b i = t (i+r+h) := by have := s.date_eq i; omega
    rw [eq,e,show t i+b+a=t i+(a+b) by omega]

variable (he : ∀ i, 2^(t (i+1))*x (i+1) = 3*(2^(t i)*x i) + 2^(t i))
include he

theorem growth (i h : ℕ) : 3^h * charge x t i ≤ charge x t (i+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : charge x t (i+h+1) = 3 * charge x t (i+h) + 2^(t (i+h)) := he _
    rw [pow_succ, mul_comm (3^h), mul_assoc]
    exact le_trans (Nat.mul_le_mul_left 3 ih) (le_trans (Nat.le_add_right _ _) (le_of_eq e.symm))

theorem balance (s : Mixed t h r a b) (i : ℕ) :
    mixedValue x t h r a b i + 2^a * charge x t (i+r) =
      charge x t (i+r+h) + 2^(a+b) * charge x t i := by
  have := (Nat.mul_le_mul_right (charge x t (i+r)) s.expand.le).trans (growth he (i+r) h)
  unfold mixedValue
  omega

theorem mixed_rec (s : Mixed t h r a b) (i : ℕ) :
    mixedValue x t h r a b (i+1) =
      3 * mixedValue x t h r a b i + 2^(date t h r a b i) := by
  have e (j : ℕ) : charge x t (j+1) = 3 * charge x t j + 2^(t j) := he j
  have b₁ := balance he s (i+1)
  rw [show i+1+r+h = i+r+h+1 by omega, show i+1+r=i+r+1 by omega,
    e (i+r+h),e (i+r),e i] at b₁
  have ep := s.pow_eq i
  rw [pow_add (2:ℕ) (t (i+r)) a,pow_add (2:ℕ) (t i) (a+b)] at ep
  have b₀ := balance he s i
  zify at b₀ b₁ ep ⊢
  linear_combination b₁ - 3*b₀ - ep

theorem mixed_div (ht : StrictMono t) (s : Mixed t h r a b) (i : ℕ) :
    2^i ∣ mixedValue x t h r a b i := by
  have d (j : ℕ) (hij : i ≤ j) : 2^i ∣ charge x t j :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (hij.trans (ht.id_le j))) _
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (d (i+r) (by omega)) (2^a))).mpr
  rw [balance he s]
  exact dvd_add (d (i+r+h) (by omega)) (dvd_mul_of_dvd_right (d i le_rfl) _)

theorem lower_charge (s : Mixed t h r a b) (i : ℕ) :
    (3^h-2^a) * charge x t (i+r+h) ≤ 3^h * mixedValue x t h r a b i := by
  have hs := s.expand
  have e := Nat.mul_le_mul_left (2^a) (growth he (i+r) h)
  rw [Nat.mul_left_comm] at e
  have e' := Nat.mul_le_mul_left (3^h) (le_trans (le_of_eq (balance he s i).symm)
    (le_rfl : mixedValue x t h r a b i + 2^a * charge x t (i+r) ≤ _))
  rw [Nat.sub_mul]
  rw [Nat.mul_add,Nat.mul_add] at e'
  omega

theorem large_out {Y : ℕ → ℕ} (s : Mixed t h r a b) (ht : StrictMono t)
    (hy : ∀ i, mixedValue x t h r a b i = 2^(date t h r a b i)*Y i) (i : ℕ) :
    x (i+r+h) ≤ 2^b * 3^h * Y i := by
  have hw : date t h r a b i ≤ t (i+r+h)+b := by
    have := s.date_eq i
    have := ht.monotone (Nat.le_add_right i r)
    omega
  have hs := s.expand
  have hh : charge x t (i+r+h) ≤ 3^h * mixedValue x t h r a b i :=
    (Nat.le_mul_of_pos_left _ (show 0 < 3^h-2^a by omega)).trans (lower_charge he s i)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(t (i+r+h)))
  rw [hy] at hh
  apply hh.trans
  calc
    _ ≤ 3^h * (2^(t (i+r+h)+b) * Y i) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw))
    _ = _ := by rw [pow_add]; ring

theorem protect {Y : ℕ → ℕ} {L : ℕ} (s : Mixed t h r a b)
    (hy : ∀ i, mixedValue x t h r a b i = 2^(date t h r a b i)*Y i)
    (hx : ∀ i, L ≤ x i) (i : ℕ) : (3^h-2^a)*L ≤ 3^h * Y i := by
  by_cases e : t (i+r+h) = t (i+r)+a
  · have h₁ : 2^(a+b)*charge x t i ≤ mixedValue x t h r a b i :=
      Nat.le_add_left _ _
    rw [hy, date, ite_eq_left e, charge, Nat.add_assoc, pow_add (2:ℕ) (t i) (a+b)] at h₁
    have h₂ : x i ≤ Y i := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(t i) * 2^(a+b))
      rw [← Nat.mul_assoc, Nat.mul_comm (2^(a+b))] at h₁
      exact h₁
    exact Nat.mul_le_mul (Nat.sub_le _ _) ((hx _).trans h₂)
  · have h₁ := lower_charge he s i
    rw [hy, date, ite_eq_right e, charge, Nat.mul_left_comm, Nat.mul_left_comm (3^h)] at h₁
    exact (Nat.mul_le_mul_left _ (hx _)).trans
      (Nat.le_of_mul_le_mul_left h₁ (by positivity))

end CollatzConjecture.OneSidedMarks

namespace CollatzConjecture.OneSidedMarks
open Function

/-- Input odd marks and the mixed-span test alone determine the output
start, its clock, and the two separate transfers. -/
theorem visitor {x t : ℕ → ℕ} {h r a b : ℕ} (ht : StrictMono t)
    (he : ∀ i, 2^(t (i+1))*x (i+1) = 3*(2^(t i)*x i) + 2^(t i))
    (s : Mixed t h r a b) :
    ∃ y, mixedValue x t h r a b 0 = 2^(date t h r a b 0)*y ∧
      ((∀ B, ∃ i, B < x i) → HasUnboundedOrbit y) ∧
      (∀ L, (∀ i, L ≤ x i) → 2*3^h < (3^h-2^a)*L → ¬ReachesOne y) := by
  obtain ⟨Y,hy,step⟩ := recover (mixed_rec he s) s.date_mono (mixed_div he ht s)
  refine ⟨Y 0,hy 0,?_,?_⟩
  · intro high
    apply unbounded step
    intro B
    obtain ⟨i,hi⟩ := high_tail high (r+h) (2^b*3^h*B)
    rw [← Nat.add_assoc] at hi
    exact ⟨i,Nat.lt_of_mul_lt_mul_left (hi.trans_le (large_out he s ht hy i))⟩
  · intro L hx hl
    apply not_reaches s.date_mono step
    intro i
    rw [Nat.mul_comm 2] at hl
    exact Nat.lt_of_mul_lt_mul_left (hl.trans_le (protect he s hy hx i))


/-- Only the two dates are fixed. No individual gap in the opening is prescribed. -/
theorem price {t x : ℕ → ℕ} (ht : StrictMono t)
    (he : ∀ i, 2^(t (i+1))*x (i+1) = 3*(2^(t i)*x i) + 2^(t i))
    (s : Mixed t 4 8 6 12) (t0 : t 0 = 0) (t8 : t 8 = 12) (t12 : t 12 = 19)
    {y : ℕ} (hy : mixedValue x t 4 8 6 12 0 = 2^(date t 4 8 6 12 0)*y) :
    524288*y ≤ 373681*x 0 + 2513051 := by
  have bound (i k : ℕ) (hi : t i ≤ k) :
      charge x t (i+1) ≤ 3 * charge x t i + 2^k := by
    unfold charge
    rw [he]
    exact Nat.add_le_add le_rfl (Nat.pow_le_pow_right (by decide) hi)
  have F : charge x t 0 = x 0 := by simp [charge,t0]
  have h1 : t 1 < t 2 := ht (by decide)
  have h2 : t 2 < t 3 := ht (by decide)
  have h3 : t 3 < t 4 := ht (by decide)
  have h4 : t 4 < t 5 := ht (by decide)
  have h5 : t 5 < t 6 := ht (by decide)
  have h6 : t 6 < t 7 := ht (by decide)
  have h7 : t 7 < t 8 := ht (by decide)
  have h8 : t 8 < t 9 := ht (by decide)
  have h9 : t 9 < t 10 := ht (by decide)
  have h10 : t 10 < t 11 := ht (by decide)
  have h11 : t 11 < t 12 := ht (by decide)
  have e0 : charge x t 1 ≤ 3 * charge x t 0 + 1 := bound 0 0 (by omega)
  have e1 : charge x t 2 ≤ 3 * charge x t 1 + 32 := bound 1 5 (by omega)
  have e2 : charge x t 3 ≤ 3 * charge x t 2 + 64 := bound 2 6 (by omega)
  have e3 : charge x t 4 ≤ 3 * charge x t 3 + 128 := bound 3 7 (by omega)
  have e4 : charge x t 5 ≤ 3 * charge x t 4 + 256 := bound 4 8 (by omega)
  have e5 : charge x t 6 ≤ 3 * charge x t 5 + 512 := bound 5 9 (by omega)
  have e6 : charge x t 7 ≤ 3 * charge x t 6 + 1024 := bound 6 10 (by omega)
  have e7 : charge x t 8 ≤ 3 * charge x t 7 + 2048 := bound 7 11 (by omega)
  have e8 : charge x t 9 ≤ 3 * charge x t 8 + 4096 := bound 8 12 (by omega)
  have e9 : charge x t 10 ≤ 3 * charge x t 9 + 65536 := bound 9 16 (by omega)
  have e10 : charge x t 11 ≤ 3 * charge x t 10 + 131072 := bound 10 17 (by omega)
  have e11 : charge x t 12 ≤ 3 * charge x t 11 + 262144 := bound 11 18 (by omega)

  have b8 : charge x t 8 ≤ 6561 * x 0 + 68075 := by omega
  have b12 : charge x t 12 ≤ 81 * charge x t 8 + 1355776 := by omega
  have hd : date t 4 8 6 12 0 + t 8 = t 12 + t 0 + 12 := s.date_eq 0
  have dd : date t 4 8 6 12 0 = 19 := by omega
  have hh := balance he s 0
  rw [hy,dd] at hh
  change 524288 * y + 64 * charge x t 8 = charge x t 12 + 262144 * charge x t 0 at hh
  omega

set_option maxHeartbeats 500000 in
theorem twenty_le {n : ℕ} (hn : 0 < n) (hf : ¬ReachesOne n) : 20 ≤ n := by
  by_contra! h
  apply hf
  apply (reachesOne_iff_shortcut _).mpr
  have small : ∀ j ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] : List ℕ),
      shortcutStep^[30] j = 1 ∨ shortcutStep^[31] j = 1 := by decide +kernel
  have mem : n ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact (small n mem).elim (fun e => ⟨30,e⟩) (fun e => ⟨31,e⟩)

/-- Both transfers concern the same fixed cheaper visitor. No assumptions
on the parity of its future, integrality of a quotient, or past of m. -/
theorem descent {m : ℕ} {x t : ℕ → ℕ}
    (hx : x 0 = m) (ht : StrictMono t) (ho : ∀ i, Odd (x i))
    (he : ∀ i, 2^(t (i+1))*x (i+1) = 3*(2^(t i)*x i) + 2^(t i))
    (hm : ∀ i, shortcutStep^[t i] m = x i)
    (s : Mixed t 4 8 6 12) (t0 : t 0 = 0) (t8 : t 8 = 12) (t12 : t 12 = 19)
    (low : 20 ≤ m) :
    ∃ y, 0 < y ∧ 28*y < 27*m ∧ 524288*y ≤ 373681*m+2513051 ∧
      (HasUnboundedOrbit m → HasUnboundedOrbit y) ∧
      (¬ReachesOne m → ¬ReachesOne y) := by
  obtain ⟨y,hy,hu,hf⟩ := visitor ht he s
  have eq := price ht he s t0 t8 t12 hy
  rw [hx] at eq
  have y0 : 0 < y := by
    by_contra! e
    have z := balance he s 0
    rw [hy,show y = 0 by omega,Nat.mul_zero,zero_add] at z
    have p := (Nat.mul_le_mul_right (charge x t (0+8)) s.expand.le).trans (growth he (0+8) 4)
    have hz : 0 < 2^(6+12) * charge x t 0 := Nat.mul_pos (by decide)
      (Nat.mul_pos (by positivity) (ho 0).pos)
    omega
  refine ⟨y,y0,by omega,eq,fun h => hu (marks_unbounded h hx ht ho he),?_⟩
  intro h
  apply hf 20 _ (by decide)
  intro i
  apply twenty_le (ho i).pos
  rw [← hm i, ← reachesOne_shortcutIterate]
  exact h

#print axioms visitor
#print axioms descent
end CollatzConjecture.OneSidedMarks
