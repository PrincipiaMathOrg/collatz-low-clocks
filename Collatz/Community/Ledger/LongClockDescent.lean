import Collatz.Community.Ledger.LongClockLattice
import Collatz.Community.Ledger.EightVisitPacking

/-!
Exact integer descent and visitor tests. The floor is only on departures.
The terminal value can cross the floor. The visitor has no floor condition
and its clock can be longer than the actual clock.
-/
namespace CollatzConjecture.LongClockDescent
open Function CommonContinuation ReciprocalGainTransfer LongClockLattice
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

def points (h x : ℕ) : ℤ := score h (shortcutOddCount h x)

def Budget (N h : ℕ) : Prop :=
  4096 ≤ N ∧ 62500000000*(69*h+400) < 253*N

def Above (x h N : ℕ) : Prop :=
  N ≤ x ∧ ∀ i < h, N ≤ shortcutStep^[i] x

theorem top {N h : ℕ} (hn : 3*2^69 ≤ N) (hh : h < width) : Budget N h := by
  unfold width at hh
  unfold Budget
  omega

theorem Budget.shorten {N h t : ℕ} (hb : Budget N h) (ht : t ≤ h) : Budget N t :=
  ⟨hb.1,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)) hb.2⟩

theorem Above.shorten {x h N t : ℕ} (ha : Above x h N) (ht : t ≤ h) : Above x t N :=
  ⟨ha.1,fun i hi => ha.2 i (hi.trans_le ht)⟩

theorem price_bound {x h N : ℕ} (hb : Budget N h) (ha : Above x h N) :
    price h x < (x:ℝ) * Real.exp eps := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : 0<4096) (hb.1.trans ha.1)
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by have := hb.1; omega)
  have hy : 0 < (shortcutStep^[h] x:ℝ) := by exact_mod_cast positive_iter hx h
  have hx' : (N:ℝ) ≤ x := by exact_mod_cast ha.1
  have hh : (62500000000:ℝ)*(69*(h:ℝ)+400) < 253*N := by exact_mod_cast hb.2
  have hm := EightVisitPacking.total hb.1 ha.2
  have he : (mass x h + 1/(x:ℝ) - 1/(shortcutStep^[h] x:ℝ))/4 < eps := by
    have hh' : ((69/100)*(h:ℝ)+3)/N + 1/N < 4*eps := by
      rw [← add_div,div_lt_iff₀ hp]
      unfold eps
      linarith only [hh]
    linarith only [hh',hm,one_div_le_one_div_of_le hp hx',one_div_pos.mpr hy]
  have ht := trajectory_price h hx
  have hg : 0 < (shortcutSlope h x:ℝ) := by exact_mod_cast shortcutSlope_pos h x
  have hx0 := hp.trans_le hx'
  have hl := ht.trans_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he)
    (by positivity : 0 < (shortcutSlope h x:ℝ)*x))
  rw [price,div_lt_iff₀ (gain_pos _ _),gain,←mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [hl]

/-- Strictly better integer score at the same endpoint forces a smaller
actual start. This conclusion does not assume that x is a minimum. -/
theorem lower {x m h j N : ℕ} (hb : Budget N h) (ha : Above x h N)
    (hl : h < j+width) (hu : j < h+width)
    (he : shortcutStep^[h] x = shortcutStep^[j] m)
    (hs : points h x < points j m) : m < x := by
  have hg : gain h x * Real.exp eps ≤ gain j m := by
    rw [gain_eq,gain_eq]
    exact margin hl hu hs
  by_contra! hlower
  have hxm : (x:ℝ) ≤ price j m := (show (x:ℝ) ≤ m by exact_mod_cast hlower).trans (start_le j m)
  have hc : price h x * gain h x < price j m * gain j m := by
    apply (mul_lt_mul_of_pos_right (price_bound hb ha) (gain_pos h x)).trans_le
    rw [mul_assoc,mul_comm (Real.exp _)]
    exact mul_le_mul hxm hg (by have := gain_pos h x; positivity)
      ((Nat.cast_nonneg x).trans hxm)
  rw [price_mul,price_mul,he] at hc
  exact lt_irrefl _ hc

theorem meeting {x m h j N : ℕ} (hb : Budget N h) (ha : Above x h N)
    (hl : h < j+width) (hu : j < h+width) (hm : 0 < m)
    (he : shortcutStep^[h] x = shortcutStep^[j] m)
    (hs : points h x < points j m) : MeetsSmaller x := by
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate h x
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate j m
  exact ⟨m,i,k,hm,lower hb ha hl hu he hs,hi.trans (he.trans hk.symm)⟩

@[simp] theorem zero (x : ℕ) : points 0 x = 0 := by
  simp [points,score,shortcutOddCount]

theorem gain_order {h j x m : ℕ} (hl : h < j+width) (hu : j < h+width) :
    gain h x < gain j m ↔ points h x < points j m := by
  rw [gain_eq,gain_eq]
  exact order hl hu

theorem nonzero {h x : ℕ} (hp : 0<h) (ht : h<width) : points h x ≠ 0 := by
  intro he
  rw [← zero x] at he
  have he' := equal (k:=shortcutOddCount h x) (a:=shortcutOddCount 0 x)
    (j:=0) (by simpa using ht) (by omega) he
  omega

/-- The exact strict order holds for any segment clearing the floor before
its last step. Equality at a positive time is also impossible. -/
theorem dichotomy {x h N : ℕ} (hb : Budget N h) (ha : Above x h N)
    (hp : 0<h) (ht : h<width) :
    (points h x < 0 ∧ shortcutStep^[h] x < x) ∨
    (0 < points h x ∧ x < shortcutStep^[h] x) := by
  rcases lt_or_gt_of_ne (nonzero (x:=x) hp ht) with hl|hg
  · left
    refine ⟨hl,lower (j:=0) hb ha (by simpa using ht) (by omega) rfl ?_⟩
    simpa using hl
  · right
    have he : 1 < gain h x := by
      have h := (gain_order (h:=0) (j:=h) (x:=x) (m:=x) (by omega)
        (by simpa using ht)).mpr (by simpa using hg)
      simpa [gain,shortcutSlope] using h
    have hx : 0 < (x:ℝ) := by
      exact_mod_cast (show 0<x by have := hb.1.trans ha.1; omega)
    have hl : (x:ℝ) < shortcutStep^[h] x := by
      rw [← price_mul]
      exact (start_le h x).trans_lt (lt_mul_of_one_lt_right (hx.trans_le (start_le _ _)) he)
    exact ⟨hg,by exact_mod_cast hl⟩

/-- A test on the odd-count walk alone, even when a drop does occur. -/
theorem survives_iff {x H : ℕ} (hb : Budget x H) (ht : H<width) :
    (∀ i ≤ H, x ≤ shortcutStep^[i] x) ↔ (∀ i ≤ H, 0 ≤ points i x) := by
  constructor
  · intro hf i hi
    by_cases hj : i=0
    · simp [hj]
    rcases dichotomy (hb.shorten hi) (x:=x) ⟨le_rfl,fun t h => hf _ (by omega)⟩
        (by omega) (hi.trans_lt ht) with h|h
    · exact (not_lt_of_ge (hf i hi) h.2).elim
    · exact h.1.le
  · intro h i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases hj : i=0
      · simp [hj]
      rcases dichotomy (hb.shorten hi) (x:=x) ⟨le_rfl,fun t h => ih t h (by omega)⟩
          (by omega) (hi.trans_lt ht) with t|t
      · exact (not_lt_of_ge (h i hi) t.1).elim
      · exact t.2.le

#print axioms price_bound
#print axioms lower
#print axioms meeting
#print axioms dichotomy
#print axioms survives_iff
end
end CollatzConjecture.LongClockDescent
