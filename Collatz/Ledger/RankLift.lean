import Collatz.Ledger.RankSign
import Collatz.Ledger.CycleFormula

/-!
# The dyadic rank lift of a cycle

The transport by `t` ranks applies the predecessor permutation and a
power of two for each wrap. In chronological coordinates, successive
mechanical clocks differ by exactly the wrap count.
-/

namespace CollatzConjecture.RankLift

open RankSign
open Fin.CommRing

/-- The predecessor permutation for a forward shift by `t` ranks. -/
def predecessor (k t : ℕ) : Equiv.Perm (Fin (k + 1)) := finCycle (-(t : Fin (k + 1)))

theorem predecessor_apply (k t : ℕ) (r : Fin (k + 1)) :
    predecessor k t r = r - (t : Fin (k + 1)) := by
  simp [predecessor, sub_eq_add_neg]

/-- The number of weighted wraps needed to reach `r` from its `t`-predecessor. -/
def wrap (k t : ℕ) (r : Fin (k + 1)) : ℕ := (t + (predecessor k t r).val) / (k + 1)

theorem wrap_identity (k t : ℕ) (r : Fin (k + 1)) :
    r.val + (k + 1) * wrap k t r = t + (predecessor k t r).val := by
  have he : ((t + (predecessor k t r).val : ℕ) : Fin (k + 1)) = r := by
    simp only [Nat.cast_add, Fin.cast_val_eq_self, predecessor_apply]
    abel
  have hv : (t + (predecessor k t r).val) % (k + 1) = r.val := by
    simpa only [Fin.val_natCast] using congrArg Fin.val he
  simpa [wrap, hv] using Nat.mod_add_div (t + (predecessor k t r).val) (k + 1)

/-- A transport adds a factor of two for each weighted wrap of the rank boundary. -/
def transport (k t : ℕ) : (Fin (k + 1) → ℤ) →ₗ[ℤ] (Fin (k + 1) → ℤ) :=
  companion (predecessor k t) (fun r => (2 : ℤ) ^ wrap k t r)

theorem transport_apply (k t : ℕ) (V : Fin (k + 1) → ℤ) (r : Fin (k + 1)) :
    transport k t V r = (2 : ℤ) ^ wrap k t r * V (predecessor k t r) := rfl

theorem predecessor_add (k u v : ℕ) (r : Fin (k + 1)) :
    predecessor k u (predecessor k v r) = predecessor k (u + v) r := by
  simp only [predecessor_apply, Nat.cast_add, sub_sub]
  rw [add_comm (u : Fin (k + 1)) (v : Fin (k + 1))]

theorem wrap_add (k u v : ℕ) (r : Fin (k + 1)) :
    wrap k (u + v) r = wrap k v r + wrap k u (predecessor k v r) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 by omega)
  have hv := wrap_identity k v r
  have hu := wrap_identity k u (predecessor k v r)
  have huv := wrap_identity k (u + v) r
  rw [predecessor_add] at hu
  rw [Nat.mul_add]
  omega

theorem transport_add_apply (k u v : ℕ) (V : Fin (k + 1) → ℤ) :
    transport k (u + v) V = transport k v (transport k u V) := by
  ext r
  simp only [transport_apply, wrap_add, pow_add, mul_assoc, predecessor_add]

theorem transport_zero (k : ℕ) (V : Fin (k + 1) → ℤ) : transport k 0 V = V := by
  ext r
  have hp : predecessor k 0 r = r := by simp [predecessor_apply]
  simp [transport_apply, wrap, hp, Nat.div_eq_of_lt r.isLt]

/-- The weighted one-rank shift is the difference map plus the identity. -/
theorem transport_one (k : ℕ) (V : Fin (k + 1) → ℤ) :
    transport k 1 V = dyadicDifference V + V := by
  ext r
  refine Fin.cases ?_ (fun j => ?_) r
  · have hp : predecessor k 1 0 = Fin.last k := by
      rw [predecessor_apply, Nat.cast_one, zero_sub, ← Fin.neg_last k, neg_neg]
    have hw : wrap k 1 0 = 1 := by
      simp [wrap, hp, Nat.add_comm]
    simp [transport_apply, hp, hw]
  · have hp : predecessor k 1 j.succ = j.castSucc := by
      rw [predecessor_apply, Nat.cast_one, ← finRotate_symm_apply]
      apply (finRotate (k + 1)).symm_apply_eq.mpr
      simp
    have hw : wrap k 1 j.succ = 0 := by
      apply Nat.div_eq_of_lt
      rw [hp]
      have hj := j.isLt
      simp only [Fin.val_castSucc]
      omega
    simp [transport_apply, hp, hw]

theorem transport_pow (k t : ℕ) : transport k t = transport k 1 ^ t := by
  induction t with
  | zero =>
    apply LinearMap.ext
    intro V
    simp [transport_zero]
  | succ t ih =>
    apply LinearMap.ext
    intro V
    rw [transport_add_apply, ih, pow_succ']
    rfl

theorem transport_full_period (k : ℕ) :
    transport k 1 ^ (k + 1) = (2 : ℤ) • LinearMap.id := by
  rw [← transport_pow]
  apply LinearMap.ext
  intro V
  funext r
  have hp : predecessor k (k + 1) r = r := by simp [predecessor_apply]
  have hw : wrap k (k + 1) r = 1 := by
    rw [wrap, hp, Nat.add_comm, Nat.add_div_right _ (show 0 < k + 1 by omega), Nat.div_eq_of_lt r.isLt]
  simp [transport_apply, hp, hw]

/-- The concrete dyadic difference commutes with transport by any number of ranks. -/
theorem dyadicDifference_transport (k t : ℕ) (V : Fin (k + 1) → ℤ) :
    dyadicDifference (transport k t V) = transport k t (dyadicDifference V) := by
  have hdiff (W : Fin (k + 1) → ℤ) : dyadicDifference W = transport k 1 W - W := by
    rw [transport_one, add_sub_cancel_right]
  rw [hdiff, hdiff, map_sub, ← transport_add_apply, ← transport_add_apply, Nat.add_comm t 1]

/-- The remainder of `-i*s` modulo the positive cycle length `k+1`. -/
def rankAt (k s i : ℕ) : Fin (k + 1) := -(s : Fin (k + 1)) * (i : Fin (k + 1))

/-- Coprimality makes chronological rank a permutation. -/
def phaseRank (k s : ℕ) (hcop : Nat.Coprime s (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  Units.mulLeft (-(ZMod.unitOfCoprime s hcop))

theorem phaseRank_apply (k s : ℕ) (hcop : Nat.Coprime s (k + 1)) (i : Fin (k + 1)) :
    phaseRank k s hcop i = rankAt k s i.val := by
  change ((↑(-(ZMod.unitOfCoprime s hcop)) : ZMod (k + 1)) * (show ZMod (k + 1) from i)) = _
  rw [Units.val_neg, ZMod.coe_unitOfCoprime]
  change -(s : Fin (k + 1)) * i = _
  simp [rankAt]

theorem rankAt_step (k s i : ℕ) : predecessor k s (rankAt k s i) = rankAt k s (i + 1) := by
  simp only [predecessor_apply, rankAt, Nat.cast_add, Nat.cast_one]
  ring

theorem phaseRank_rotate (k s : ℕ) (hcop : Nat.Coprime s (k + 1)) (i : Fin (k + 1)) :
    predecessor k s (phaseRank k s hcop i) = phaseRank k s hcop (finRotate (k + 1) i) := by
  simp only [phaseRank_apply, predecessor_apply, rankAt, Fin.cast_val_eq_self, finRotate_apply]
  ring

private theorem rotate_iterate (k t : ℕ) (i : Fin (k + 1)) :
    (finRotate (k + 1))^[t] i = i + (t : Fin (k + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, finRotate_apply, Nat.cast_succ, add_assoc]

/-- Coprimality makes the rank predecessor permutation transitive. -/
theorem predecessor_transitive (k s : ℕ) (hcop : Nat.Coprime s (k + 1)) (r q : Fin (k + 1)) :
    ∃ t : ℕ, (predecessor k s)^[t] r = q := by
  obtain ⟨i, rfl⟩ := (phaseRank k s hcop).surjective r
  obtain ⟨j, rfl⟩ := (phaseRank k s hcop).surjective q
  have hs : Function.Semiconj (phaseRank k s hcop) (finRotate (k + 1)) (predecessor k s) :=
    fun r => (phaseRank_rotate k s hcop r).symm
  refine ⟨(j - i).val, (hs.iterate_right _ i).symm.trans ?_⟩
  rw [rotate_iterate, Fin.cast_val_eq_self]
  congr 1
  abel

/-- The mechanical division clock, equal to `ceil (i*s/(k+1))`. -/
def clock (k s i : ℕ) : ℕ := (i * s + (rankAt k s i).val) / (k + 1)

theorem clock_identity (k s i : ℕ) :
    (k + 1) * clock k s i = i * s + (rankAt k s i).val := by
  have h : ((i * s + (rankAt k s i).val : ℕ) : Fin (k + 1)) = 0 := by
    simp only [Nat.cast_add, Nat.cast_mul, Fin.cast_val_eq_self, rankAt]
    ring
  have hv : (i * s + (rankAt k s i).val) % (k + 1) = 0 := by
    simpa only [Fin.val_natCast, Fin.val_zero] using congrArg Fin.val h
  simpa [clock, hv] using Nat.mod_add_div (i * s + (rankAt k s i).val) (k + 1)

theorem clock_eq_div (k s i : ℕ) : clock k s i = (i * s + k) / (k + 1) := by
  symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm (clock k s i), clock_identity]
    have := (rankAt k s i).isLt
    omega
  · rw [Nat.add_mul, Nat.mul_comm (clock k s i), clock_identity, Nat.one_mul]
    omega

theorem clock_zero (k s : ℕ) : clock k s 0 = 0 := by
  simp [clock, rankAt]

theorem clock_total (k s : ℕ) : clock k s (k + 1) = s := by
  simp [clock, rankAt, Nat.mul_comm]

theorem clock_step (k s i : ℕ) :
    clock k s (i + 1) = clock k s i + wrap k s (rankAt k s i) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 by omega)
  rw [Nat.mul_add, clock_identity, clock_identity]
  have hw := wrap_identity k s (rankAt k s i)
  rw [rankAt_step] at hw
  rw [Nat.add_mul]
  omega

/-- A mechanical clock is at most any integral clock lying above the mean line. -/
theorem clock_le_of_mul_le (k s i A : ℕ) (h : i * s ≤ (k + 1) * A) : clock k s i ≤ A := by
  by_contra! hn
  have hh := Nat.mul_le_mul_left (k + 1) (show A + 1 ≤ clock k s i by omega)
  rw [Nat.mul_add, Nat.mul_one, clock_identity] at hh
  have := (rankAt k s i).isLt
  omega

/-- Chronological state and division data of a closed affine word of length `k+1`. -/
structure CycleData (k s : ℕ) where
  state : ℕ → ℕ
  exponent : ℕ → ℕ
  cumulative : ℕ → ℕ
  cumulative_zero : cumulative 0 = 0
  cumulative_total : cumulative (k + 1) = s
  cumulative_step : ∀ i < k + 1, cumulative (i + 1) = cumulative i + exponent i
  state_total : state (k + 1) = state 0
  state_positive : ∀ i < k + 1, 0 < state i
  affine_step : ∀ i < k + 1, (2 : ℕ) ^ exponent i * state (i + 1) = 3 * state i + 1

private theorem chronological_data {w : List ℕ} {x y : ℕ} (hw : AffineWord w x y) (hx : 0 < x) :
    ∃ X A : ℕ → ℕ, X 0 = x ∧ X w.length = y ∧ A 0 = 0 ∧ A w.length = w.sum ∧
      (∀ i < w.length, 0 < X i) ∧
      (∀ i < w.length, A (i + 1) = A i + w.getD i 0) ∧
      (∀ i < w.length, (2 : ℕ) ^ w.getD i 0 * X (i + 1) = 3 * X i + 1) := by
  induction hw with
  | nil x =>
    refine ⟨fun _ => x, fun _ => 0, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
      intro i hi <;> simp at hi
  | @cons a w x y z hstep _ ih =>
    have hy : 0 < y := by
      by_contra! h
      simp [show y = 0 by omega] at hstep
    obtain ⟨X, A, hx₀, hxlast, ha₀, halast, hxpos, ha, hs⟩ := ih hy
    let X' : ℕ → ℕ := Nat.rec x (fun i _ => X i)
    let A' : ℕ → ℕ := Nat.rec 0 (fun i _ => a + A i)
    refine ⟨X', A', rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [X'] using hxlast
    · simp [A', halast]
    · intro i hi
      cases i with
      | zero => exact hx
      | succ i => exact hxpos i (by simpa using hi)
    · intro i hi
      cases i with
      | zero => simp [A', ha₀]
      | succ i =>
        have hae := ha i (by simpa using hi)
        change a + A (i + 1) = (a + A i) + (a :: w).getD (i + 1) 0
        rw [List.getD_cons_succ, hae]
        omega
    · intro i hi
      cases i with
      | zero => simpa [X', hx₀, List.getD_cons_zero] using hstep
      | succ i =>
        simpa [X', List.getD_cons_succ] using hs i (by simpa using hi)

/-- A positive closed affine word supplies the chronological cycle data. -/
theorem CycleData.of_affineWord {k x : ℕ} {w : List ℕ} (hlen : w.length = k + 1)
    (hx : 0 < x) (hw : AffineWord w x x) :
    ∃ C : CycleData k w.sum, C.state 0 = x ∧ C.exponent = fun i => w.getD i 0 := by
  obtain ⟨X, A, hx₀, hxlast, ha₀, halast, hxpos, ha, hs⟩ := chronological_data hw hx
  rw [hlen] at hxlast halast hxpos ha hs
  exact ⟨⟨X, fun i => w.getD i 0, A, ha₀, halast, ha, hxlast.trans hx₀.symm, hxpos, hs⟩, hx₀, rfl⟩

theorem CycleData.cumulative_eq_take_sum {k s : ℕ} (C : CycleData k s) {w : List ℕ}
    (hlen : w.length = k + 1) (hexponent : C.exponent = fun i => w.getD i 0)
    {i : ℕ} (hi : i ≤ k + 1) : C.cumulative i = (w.take i).sum := by
  induction i with
  | zero => simp [C.cumulative_zero]
  | succ i ih =>
    have hlt : i < k + 1 := hi
    have hword : i < w.length := by simpa [hlen] using hlt
    rw [C.cumulative_step i hlt, ih hlt.le, hexponent, List.take_succ_eq_append_getElem hword,
      List.sum_append]
    change (w.take i).sum + w.getD i 0 = (w.take i).sum + [w[i]].sum
    rw [List.getD_eq_getElem w 0 hword, List.sum_singleton]

/-- Excess division count, with an optional common offset before taking natural powers. -/
def height {k s : ℕ} (C : CycleData k s) (offset i : ℕ) : ℕ := C.cumulative i + offset - clock k s i

/-- The dyadic forcing in rank coordinates. -/
def forcing {k s : ℕ} (C : CycleData k s) (hcop : Nat.Coprime s (k + 1))
    (offset : ℕ) (r : Fin (k + 1)) : ℤ :=
  (2 : ℤ) ^ height C offset ((phaseRank k s hcop).symm r).val

/-- The state multiplied by its dyadic forcing in rank coordinates. -/
def liftedState {k s : ℕ} (C : CycleData k s) (hcop : Nat.Coprime s (k + 1))
    (offset : ℕ) (r : Fin (k + 1)) : ℤ :=
  forcing C hcop offset r * (C.state ((phaseRank k s hcop).symm r).val : ℤ)

private theorem height_rotate {k s : ℕ} (C : CycleData k s) (offset : ℕ) (i : Fin (k + 1)) :
    height C offset (finRotate (k + 1) i).val = height C offset (i.val + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · subst i
    simp [height, C.cumulative_zero, C.cumulative_total, clock_zero, clock_total]
  · rfl

private theorem state_rotate {k s : ℕ} (C : CycleData k s) (i : Fin (k + 1)) :
    C.state (finRotate (k + 1) i).val = C.state (i.val + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · subst i
    simpa using C.state_total.symm
  · rfl

theorem height_step {k s : ℕ} (C : CycleData k s) (offset : ℕ)
    (hnorm : ∀ i ≤ k + 1, clock k s i ≤ C.cumulative i + offset) {i : ℕ} (hi : i < k + 1) :
    wrap k s (rankAt k s i) + height C offset (i + 1) = C.exponent i + height C offset i := by
  have ha := Nat.sub_add_cancel (hnorm i hi.le)
  have hb := Nat.sub_add_cancel (hnorm (i + 1) (by omega))
  have hc := clock_step k s i
  have hp := C.cumulative_step i hi
  unfold height
  omega

/-- The chronological affine equations imply the exact integer rank recurrence. -/
theorem recurrence {k s : ℕ} (C : CycleData k s) (hcop : Nat.Coprime s (k + 1)) (offset : ℕ)
    (hnorm : ∀ i ≤ k + 1, clock k s i ≤ C.cumulative i + offset) :
    Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r)
      (liftedState C hcop offset) (forcing C hcop offset) := by
  intro r
  obtain ⟨i, rfl⟩ := (phaseRank k s hcop).surjective r
  have hw := height_step C offset hnorm i.isLt
  rw [← phaseRank_apply k s hcop i] at hw
  rw [phaseRank_rotate]
  simp only [liftedState, forcing, Equiv.symm_apply_apply, height_rotate, state_rotate]
  have hs : (2 : ℤ) ^ C.exponent i.val * (C.state (i.val + 1) : ℤ) = 3 * (C.state i.val : ℤ) + 1 := by
    exact_mod_cast C.affine_step i.val i.isLt
  rw [← mul_assoc, ← pow_add, hw, pow_add]
  calc
    _ = (2 : ℤ) ^ height C offset i.val * ((2 : ℤ) ^ C.exponent i.val * C.state (i.val + 1)) := by ring
    _ = _ := by rw [hs]; ring

/-- The same recurrence uses the `s`th power of the standard one-rank weighted shift. -/
theorem shift_equation {k s : ℕ} (C : CycleData k s) (hcop : Nat.Coprime s (k + 1)) (offset : ℕ)
    (hnorm : ∀ i ≤ k + 1, clock k s i ≤ C.cumulative i + offset) :
    (transport k 1 ^ s) (liftedState C hcop offset) =
      (3 : ℤ) • liftedState C hcop offset + forcing C hcop offset := by
  rw [← transport_pow]
  exact recurrence_iff.mp (recurrence C hcop offset hnorm)

/-- A common offset of `s` suffices for any starting phase, with no centering hypothesis. -/
theorem recurrence_with_offset {k s : ℕ} (C : CycleData k s) (hcop : Nat.Coprime s (k + 1)) :
    Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r)
      (liftedState C hcop s) (forcing C hcop s) := by
  apply recurrence C hcop s
  intro i hi
  have hc := clock_le_of_mul_le k s i s (Nat.mul_le_mul_right s hi)
  omega

/-- A word whose centered prefixes are nonnegative needs no common offset. -/
theorem recurrence_centered {k s : ℕ} (C : CycleData k s) (hcop : Nat.Coprime s (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i) :
    Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r)
      (liftedState C hcop 0) (forcing C hcop 0) := by
  apply recurrence C hcop 0
  intro i hi
  rcases lt_or_eq_of_le hi with hi | rfl
  · simpa using clock_le_of_mul_le k s i (C.cumulative i) (hcenter i hi)
  · simp [clock_total, C.cumulative_total]

/-- The lift starts directly from a positive closed affine word, with a common offset if needed. -/
theorem affineWord_shift_equation {k x : ℕ} {w : List ℕ} (hlen : w.length = k + 1)
    (hx : 0 < x) (hw : AffineWord w x x) (hcop : Nat.Coprime w.sum (k + 1)) :
    ∃ C : CycleData k w.sum, C.state 0 = x ∧ C.exponent = (fun i => w.getD i 0) ∧
      (transport k 1 ^ w.sum) (liftedState C hcop w.sum) =
        (3 : ℤ) • liftedState C hcop w.sum + forcing C hcop w.sum := by
  obtain ⟨C, hstart, hexponent⟩ := CycleData.of_affineWord hlen hx hw
  refine ⟨C, hstart, hexponent, ?_⟩
  rw [← transport_pow]
  exact recurrence_iff.mp (recurrence_with_offset C hcop)

theorem liftedState_positive {k s : ℕ} (C : CycleData k s) (hcop : Nat.Coprime s (k + 1))
    (offset : ℕ) (r : Fin (k + 1)) : 0 < liftedState C hcop offset r := by
  unfold liftedState forcing
  refine mul_pos (pow_pos (by norm_num) _) ?_
  exact_mod_cast C.state_positive _ ((phaseRank k s hcop).symm r).isLt

private theorem centered_height_identity {k s : ℕ} (C : CycleData k s) {i : ℕ}
    (hcenter : i * s ≤ (k + 1) * C.cumulative i) :
    (k + 1) * C.cumulative i = i * s + (rankAt k s i).val + (k + 1) * height C 0 i := by
  have hl := clock_le_of_mul_le k s i (C.cumulative i) hcenter
  have ha : height C 0 i + clock k s i = C.cumulative i := by
    simpa [height] using Nat.sub_add_cancel hl
  calc
    _ = (k + 1) * (height C 0 i + clock k s i) := congrArg ((k + 1) * ·) ha.symm
    _ = _ := by rw [Nat.mul_add, clock_identity]; omega

/-- A centered span less than `2-1/(k+1)` gives exactly the binary forcing and the endpoints for the sign test. -/
theorem low_span_forcing {k s : ℕ} (C : CycleData k s) (hcop : Nat.Coprime s (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hspan : ∀ i < k + 1, (k + 1) * C.cumulative i < i * s + (2 * (k + 1) - 1)) :
    (∀ r, 1 ≤ forcing C hcop 0 r ∧ forcing C hcop 0 r ≤ 2) ∧
      forcing C hcop 0 0 = 1 ∧ forcing C hcop 0 (Fin.last k) = 1 := by
  have hheight (i : Fin (k + 1)) : height C 0 i.val ≤ 1 := by
    have he := centered_height_identity C (hcenter i.val i.isLt)
    have hs := hspan i.val i.isLt
    by_contra! hn
    have hmul := Nat.mul_le_mul_left (k + 1) (show 2 ≤ height C 0 i.val by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro r
    let i := (phaseRank k s hcop).symm r
    have hi := hheight i
    have hz : height C 0 i.val = 0 ∨ height C 0 i.val = 1 := by omega
    change 1 ≤ (2 : ℤ) ^ height C 0 i.val ∧ (2 : ℤ) ^ height C 0 i.val ≤ 2
    rcases hz with h | h <;> simp [h]
  · have hzero : (phaseRank k s hcop).symm 0 = 0 := by
      apply (phaseRank k s hcop).injective
      simp [phaseRank_apply, rankAt]
    simp [forcing, hzero, height, C.cumulative_zero, clock_zero]
  · let i := (phaseRank k s hcop).symm (Fin.last k)
    have hr : (rankAt k s i.val).val = k := by
      rw [← phaseRank_apply k s hcop i]
      simp [i]
    have he := centered_height_identity C (hcenter i.val i.isLt)
    have hs := hspan i.val i.isLt
    have hz : height C 0 i.val = 0 := by
      by_contra! hn
      have hmul := Nat.mul_le_mul_left (k + 1) (show 1 ≤ height C 0 i.val by omega)
      omega
    change (2 : ℤ) ^ height C 0 i.val = 1
    simp [hz]

/-- Low centered span forces both dyadic differences of the actual positive integer lift to be positive. -/
theorem low_span_differences_positive {k s : ℕ} (C : CycleData (k + 1) s)
    (hcop : Nat.Coprime s (k + 2))
    (hcenter : ∀ i < k + 2, i * s ≤ (k + 2) * C.cumulative i)
    (hspan : ∀ i < k + 2, (k + 2) * C.cumulative i < i * s + (2 * (k + 2) - 1)) :
    (∀ i, 0 < dyadicDifference (liftedState C hcop 0) i) ∧
      (∀ i, 0 < dyadicDifference (dyadicDifference (liftedState C hcop 0)) i) := by
  let ω : ℝ := (2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by positivity)
  have hω : ω ^ (k + 2) = 2 := by
    dsimp only [ω]
    rw [← Real.rpow_mul_natCast (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
  obtain ⟨hF, h₀, hlast⟩ := low_span_forcing C hcop hcenter hspan
  have hrec := recurrence_centered C hcop hcenter
  have he : 0 < eval (fun i => ω ^ i.val) (liftedState C hcop 0) := by
    refine Finset.sum_pos (fun i _ => mul_pos (pow_pos (by linarith) _) ?_) Finset.univ_nonempty
    exact_mod_cast liftedState_positive C hcop 0 i
  exact hrec.dyadicDifference_positive (fun _ => pow_pos (by norm_num) _)
    (predecessor_transitive (k + 1) s hcop) (dyadicDifference_transport (k + 1) s)
    hF h₀ hlast hw hω he

/-- The sign test applies directly to the prefix sums of a positive closed affine word. -/
theorem affineWord_low_span_differences_positive {k x : ℕ} {w : List ℕ} (hlen : w.length = k + 2)
    (hx : 0 < x) (hw : AffineWord w x x) (hcop : Nat.Coprime w.sum (k + 2))
    (hcenter : ∀ i < w.length, i * w.sum ≤ w.length * (w.take i).sum)
    (hspan : ∀ i < w.length, w.length * (w.take i).sum < i * w.sum + (2 * w.length - 1)) :
    ∃ C : CycleData (k + 1) w.sum, C.state 0 = x ∧ C.exponent = (fun i => w.getD i 0) ∧
      (∀ i, 0 < dyadicDifference (liftedState C hcop 0) i) ∧
      (∀ i, 0 < dyadicDifference (dyadicDifference (liftedState C hcop 0)) i) := by
  obtain ⟨C, hstart, hexponent⟩ := CycleData.of_affineWord hlen hx hw
  refine ⟨C, hstart, hexponent, low_span_differences_positive C hcop ?_ ?_⟩
  · intro i hi
    rw [C.cumulative_eq_take_sum hlen hexponent hi.le, ← hlen]
    exact hcenter i (by simpa [hlen] using hi)
  · intro i hi
    rw [C.cumulative_eq_take_sum hlen hexponent hi.le, ← hlen]
    exact hspan i (by simpa [hlen] using hi)

#print axioms predecessor_apply
#print axioms wrap_identity
#print axioms transport_apply
#print axioms predecessor_add
#print axioms wrap_add
#print axioms transport_add_apply
#print axioms transport_zero
#print axioms transport_one
#print axioms transport_pow
#print axioms transport_full_period
#print axioms dyadicDifference_transport
#print axioms phaseRank_apply
#print axioms rankAt_step
#print axioms phaseRank_rotate
#print axioms predecessor_transitive
#print axioms clock_identity
#print axioms clock_eq_div
#print axioms clock_zero
#print axioms clock_total
#print axioms clock_step
#print axioms clock_le_of_mul_le
#print axioms CycleData.of_affineWord
#print axioms CycleData.cumulative_eq_take_sum
#print axioms height_step
#print axioms recurrence
#print axioms shift_equation
#print axioms recurrence_with_offset
#print axioms recurrence_centered
#print axioms affineWord_shift_equation
#print axioms liftedState_positive
#print axioms low_span_forcing
#print axioms low_span_differences_positive
#print axioms affineWord_low_span_differences_positive

end CollatzConjecture.RankLift
