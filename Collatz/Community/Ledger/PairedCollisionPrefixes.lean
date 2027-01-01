import Collatz.Community.Ledger.PairedCollisionData
import Collatz.Community.Ledger.PairedSignedCycle
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-! The signed lifts of rows 3, 4 and 293. The long parts of both
prefixes are separated modulo W. At an independent clock beyond the
periodic section, a short affine calculation leaves opposite parity
after cancelling W. The construction works for every requested height. -/

namespace CollatzConjecture.PairedClockSeparation

open Function PairedSignedCycle

private theorem short_affine (x b : ℕ) :
    ∃ l e : ℕ, l ≤ b ∧ e + 2^b ≤ 3^b ∧ 2^b * shortcutStep^[b] x = 3^l * x + e := by
  induction b with
  | zero => exact ⟨0, 0, le_rfl, by decide, by simp⟩
  | succ b ih =>
    obtain ⟨l, e, le, bd, eq⟩ := ih
    let v := shortcutStep^[b] x
    change 2^b * v = _ at eq
    rw [iterate_succ_apply']
    by_cases ev : v % 2 = 0
    · have step : 2 * shortcutStep v = v := by
        rw [shortcutStep_of_mod_two_eq_zero ev]
        omega
      refine ⟨l, e, by omega, by rw [pow_succ, pow_succ]; omega, ?_⟩
      rw [pow_succ, mul_assoc, step, eq]
    · have step : 2 * shortcutStep v = 3*v + 1 := by
        rw [shortcutStep_of_mod_two_eq_one (by omega)]
        omega
      refine ⟨l+1, 3*e + 2^b, by omega, by rw [pow_succ, pow_succ]; omega, ?_⟩
      rw [pow_succ, mul_assoc, step, pow_succ]
      rw [show 2^b * (3*v+1) = 3*(2^b*v)+2^b by ring, eq]
      ring

/-- After the signed word has run out, matching a long odd run would
force the bounded affine offsets to agree modulo 3^(b+5). The remaining
multipliers would then have opposite parity. -/
private theorem tail_miss {b k d W x a r : ℕ} (pos : 0 < b)
    (big : b+5 ≤ k) (small : d ≤ 136) (hW : 0 < W) (hr : b+5 ≤ r)
    (hit : x + d = 3^k * W) :
    shortcutStep^[b] x + 1 ≠ 3^r * 2^a * W := by
  intro eq
  obtain ⟨l, e, le, bd, aff⟩ := short_affine x b
  let u := 2^b * (3^r * 2^a)
  let v := 3^l * 3^k
  have balance : u * W + 3^l * d = v * W + (e + 2^b) := by
    unfold u v
    rw [mul_assoc (2^b), ← eq, mul_assoc (3^l), ← hit, mul_add, aff, mul_add]
    ring
  have dl : 3^l * d < 3^(b+5) := by
    have le' := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : (3:ℕ)>0)
      le) small
    rw [pow_add]
    exact lt_of_le_of_lt le' (Nat.mul_lt_mul_of_pos_left (by decide) (by positivity))
  have de : e + 2^b < 3^(b+5) := by
    exact lt_of_le_of_lt bd (Nat.pow_lt_pow_right (by decide) (by omega))
  have du : 3^(b+5) ∣ u * W :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hr) _) _) _
  have dv : 3^(b+5) ∣ v * W :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ big) _) _
  have rest : 3^l * d = e + 2^b := by
    obtain ⟨i, hi⟩ := du
    obtain ⟨j, hj⟩ := dv
    have h := congrArg (fun z : ℕ => z % 3^(b+5)) balance
    rwa [hi, hj, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt dl, Nat.mod_eq_of_lt de] at h
  rw [rest] at balance
  have uv := Nat.mul_right_cancel hW (Nat.add_right_cancel balance)
  have eu : u % 2 = 0 := by
    unfold u
    rw [show b = b-1+1 by omega, pow_succ, Nat.mul_mod]
    simp
  have ov : v % 2 = 1 := by
    unfold v
    rw [← pow_add, Nat.pow_mod]
    simp
  omega

private theorem gap (n z : ℕ) (hn : 2*z ≤ n) : 2^z * 2^n ≤ (3 : ℕ)^n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add 2 (2*z), pow_add 3 (2*z), ← mul_assoc, pow_mul, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

variable {R : ℕ}

/-- By the last few steps of the first arm its extra odd departures
give more headroom than any of the remaining steps can use. -/
private theorem upper_mult {s h k : ℕ} (big : 132 * (R + (R+6)) ≤ h) (le : s ≤ h)
    (cnt : k + 4 * (s / 11) ≤ s) :
    2^(2*R+2) * (3^(k+1) * 2^(h-s)) ≤ (3 : ℕ)^h := by
  by_cases many : 2*((2*R+2)+2) ≤ h - s
  · calc
      _ = 3^k * ((3*2^(2*R+2)) * 2^(h-s)) := by rw [pow_succ]; ring
      _ ≤ 3^s * 3^(h-s) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.mul_le_mul_right _ (show 3*2^(2*R+2) ≤ (2:ℕ)^((2*R+2)+2) by rw [pow_add 2 (2*R+2)]; omega)).trans (gap _ _ many)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le le]
  · have e : 2^(2*R+2) * 3^(k+1) ≤ (3 : ℕ)^s := by
      calc
        _ ≤ 3^(2*R+2) * 3^(k+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
        _ = 3^((2*R+2)+(k+1)) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul e (Nat.pow_le_pow_left (by decide : 2 ≤ (3:ℕ)) (h-s))).trans
      (by rw [← pow_add, Nat.add_sub_of_le le])

private theorem growth {h s k : ℕ} (le : s ≤ h)
    (gain : 27 * 2^s * 2187^(s/11) ≤ 64 * 3^k * 2048^(s/11))
    {L : ℕ} (coef : L * 2048^(s/11) ≤ 2187^(s/11)) (W : ℕ) :
    81 * L * (2^h * W) ≤ 64 * (3^(k+1) * 2^(h-s) * W) := by
  have e : 27 * 2^s * L ≤ 64 * 3^k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2048:ℕ)^(s/11) from Nat.pow_pos (by decide))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ coef).trans gain
  calc
    _ = (27 * 2^s * L) * (3 * 2^(h-s) * W) := by
      rw [show 2^h = (2:ℕ)^s * 2^(h-s) by rw [← pow_add, Nat.add_sub_of_le le]]
      ring
    _ ≤ (64 * 3^k) * (3 * 2^(h-s) * W) := Nat.mul_le_mul_right _ e
    _ = _ := by rw [pow_succ]; ring

private theorem gain_at_end {h : ℕ} (big : 132 * (R + (R+6)) ≤ h) :
    2^(R+(R+6)) * (2048:ℕ)^(h/11) ≤ 2187^(h/11) := by
  have v : (2:ℕ) * 2048^12 ≤ 2187^12 := by decide
  have step := Nat.pow_le_pow_left v (R+(R+6))
  rw [mul_pow, ← pow_mul, ← pow_mul] at step
  have e : h / 11 = 12 * (R+(R+6)) + (h / 11 - 12 * (R+(R+6))) := by omega
  have hmul := Nat.mul_le_mul step (Nat.pow_le_pow_left (by decide : 2048 ≤ (2187:ℕ)) (h/11-12*(R+(R+6))))
  rw [mul_assoc, ← pow_add, ← pow_add, ← e] at hmul
  exact hmul

variable {h W x y : ℕ}

private theorem left_run (start : x + 1 = 2^h * W) (w : 0 < W)
    {r : ℕ} (le : r ≤ h) :
    shortcutStep^[r] x + 1 = 3^r * 2^(h-r) * W := by
  have eq : x = 2^r * (2^(h-r) * W) - 1 := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le le]
    omega
  rw [eq, shortcutIterate_two_pow_mul_sub_one_add_one _ (by positivity), mul_assoc]

theorem left_scaled (start : x + 1 = 2^h * W) (w : 0 < W)
    {r : ℕ} (le : r ≤ h) :
    2^r * (shortcutStep^[r] x + 1) = 3^r * (2^h * W) := by
  rw [left_run start w le, ← mul_assoc, mul_left_comm (2^r) (3^r),
    ← pow_add, Nat.add_sub_of_le le, mul_assoc]

private theorem left_late (start : x + 1 = 2^h * W) (w : 0 < W)
    {r : ℕ} (lo : h ≤ r) (hi : r ≤ h+R) :
    3^h * W ≤ 2^R * shortcutStep^[r] x + 1 := by
  have eq := left_run start w (le_refl h)
  rw [Nat.sub_self, pow_zero, mul_one] at eq
  have le := le_two_pow_mul_shortcutIterate (r-h) (shortcutStep^[h] x)
  rw [← iterate_add_apply, Nat.sub_add_cancel lo] at le
  have b := Nat.pow_le_pow_right (by decide : (2:ℕ)>0) (show r-h ≤ R by omega)
  rw [← eq]
  exact Nat.add_le_add_right (le.trans (Nat.mul_le_mul_right _ b)) _

private theorem right_upper (start : y + 41 = 3 * 2^h * W)
    (big : 132 * (R + (R+6)) ≤ h) {s : ℕ} (hi : s ≤ h+R) :
    4 * (2^R * shortcutStep^[s] y) ≤ 3^h * W := by
  let j := min s h
  have le : j ≤ h := min_le_right _ _
  have js : j ≤ s := min_le_left _ _
  obtain ⟨d,k,_,_,_,cnt,eq,_⟩ := PairedSignedCycle.cycle start j le
  have gap := Nat.mul_le_mul_right W (upper_mult big le cnt)
  rw [mul_assoc (2^(2*R+2)), ← eq] at gap
  have diff : s-j ≤ R := by unfold j; omega
  have bound := shortcutIterate_le_two_pow_mul (s-j) (shortcutStep^[j] y)
  rw [← iterate_add_apply, Nat.sub_add_cancel js] at bound
  have ub := bound.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : (2:ℕ)>0) diff))
  calc
    _ ≤ 4 * (2^R * (2^R * (shortcutStep^[j] y + d))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ub.trans (Nat.mul_le_mul_left _ (by omega))))
    _ = 2^(2*R+2) * (shortcutStep^[j] y + d) := by
      rw [pow_add, two_mul R, pow_add]
      ring
    _ ≤ _ := gap

private theorem right_last (start : y + 41 = 3 * 2^h * W)
    (big : 132 * (R + (R+6)) ≤ h) (w : 136 < W)
    {s : ℕ} (lo : h ≤ s) (hi : s ≤ h+R) :
    2^(R+6) * (2^h * W) < shortcutStep^[s] y := by
  obtain ⟨d,k,_,hd,_,_,eq,gain⟩ := PairedSignedCycle.cycle start h le_rfl
  have g := growth (le_refl h) gain (gain_at_end big) W
  rw [← eq] at g
  have diff : s-h ≤ R := by omega
  have b := le_two_pow_mul_shortcutIterate (s-h) (shortcutStep^[h] y)
  rw [← iterate_add_apply, Nat.sub_add_cancel lo] at b
  have ub := b.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : (2:ℕ)>0) diff))
  apply Nat.lt_of_not_ge
  intro bad
  have le := ub.trans (Nat.mul_le_mul_left _ bad)
  rw [← mul_assoc, ← pow_add] at le
  have px : W ≤ 2^h * W := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)
  have pos : 64 ≤ (2:ℕ)^(R+(R+6)) :=
    Nat.pow_le_pow_right (by decide : (2:ℕ)>0) (show 6 ≤ R+(R+6) by omega)
  have bound := Nat.mul_le_mul_right (2^h * W) pos
  rw [mul_assoc] at g
  omega

theorem right_high (start : y + 41 = 3 * 2^h * W)
    (big : 132 * (R + (R+6)) ≤ h) (w : 136 < W)
    {s : ℕ} (hi : s ≤ h+R) : 2^h * W < shortcutStep^[s] y := by
  by_cases le : s ≤ h
  · obtain ⟨d,k,_,hd,_,_,eq,gain⟩ := PairedSignedCycle.cycle start s le
    have g := growth le gain (L := 1)
      (by rw [one_mul]; exact Nat.pow_le_pow_left (by decide) _) W
    rw [← eq] at g
    have v : 1024 ≤ (2:ℕ)^h := Nat.pow_le_pow_right (by decide : (2:ℕ)>0)
      (show 10 ≤ h by omega)
    have wx := Nat.mul_le_mul_right W v
    omega
  · have g := right_last start big w (by omega : h ≤ s) hi
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) g

theorem left_high (start : x + 1 = 2^h * W) (big : 132 * (R + (R+6)) ≤ h) (w : 136 < W)
    {r : ℕ} (hi : r ≤ h+R) :
    x ≤ shortcutStep^[r] x ∧ (5 ≤ r → 7 * (2^h * W) ≤ shortcutStep^[r] x) := by
  have pw : 0 < W := by omega
  have wx : W ≤ 2^h * W := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)
  by_cases le : r ≤ h
  · have eq := left_scaled start pw le
    constructor
    · have u := Nat.mul_le_mul_right (2^h * W) (Nat.pow_le_pow_left (by decide : 2 ≤ (3:ℕ)) r)
      rw [← eq, ← start] at u
      have b := Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos r)
      omega
    · intro hr
      have b : 243 * 2^r ≤ 32 * (3:ℕ)^r := by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
        rw [pow_add 2, pow_add 3, ← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
      have drop := Nat.mul_le_mul_right (2^h * W) b
      rw [mul_assoc, mul_assoc (32:ℕ), ← eq, mul_left_comm, mul_left_comm 32] at drop
      have dom := Nat.le_of_mul_le_mul_left drop (Nat.two_pow_pos r)
      omega
  · have l := left_late start pw (by omega : h ≤ r) hi
    have g := Nat.mul_le_mul_right W (gap h (R+4) (by omega))
    rw [mul_assoc, pow_add 2 R, mul_comm (2^R), mul_assoc] at g
    have high : 7 * (2^h * W) ≤ shortcutStep^[r] x := by
      apply Nat.le_of_not_gt
      intro bad
      have t := Nat.mul_le_mul_left (2^R) bad.le
      rw [mul_left_comm (2^R) 7] at t
      have p : 0 < 2^R * (2^h * W) := by positivity
      omega
    exact ⟨by omega, fun _ => high⟩

/-- No meeting during either tested suffix. First use the different
residues modulo W. Only one mixed case needs the small-offset argument. -/
theorem separate (sx : x + 1 = 2^h * W) (sy : y + 41 = 3 * 2^h * W)
    (big : 132 * (R + (R+6)) ≤ h) (w : 136 < W) {r s : ℕ} (hr : r ≤ h+R) (hs : s ≤ h+R) :
    shortcutStep^[r] x ≠ shortcutStep^[s] y := by
  have pw : 0 < W := by omega
  intro same
  by_cases le : r ≤ h
  · have eq := left_run sx pw le
    rw [same] at eq
    by_cases js : s ≤ h
    · obtain ⟨d,k,lo,hi,_,_,e,_⟩ := PairedSignedCycle.cycle sy s js
      have small : d - 1 < W := by omega
      have diff : (d - 1) + W * (3^r * 2^(h-r)) = W * (3^(k+1) * 2^(h-s)) := by
        rw [mul_comm W, mul_comm W, ← eq, ← e]
        omega
      have rem := congrArg (fun z : ℕ => z % W) diff
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, Nat.mul_mod_right] at rem
      omega
    · by_cases many : R+6 ≤ r
      · obtain ⟨d,k,_,small,cnt,_,hit,_⟩ := PairedSignedCycle.cycle sy h le_rfl
        rw [Nat.sub_self, pow_zero, mul_one] at hit
        have miss := tail_miss (b := s-h) (a := h-r) (by omega)
          (by omega : s-h+5 ≤ k+1) small pw (by omega : s-h+5 ≤ r) hit
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : h ≤ s)] at miss
        exact miss eq
      · have tall := right_last sy big w (by omega : h ≤ s) hs
        have bound := (shortcutIterate_le_two_pow_mul r x).trans
          (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : (2:ℕ)>0)
            (by omega : r ≤ R+6)))
        rw [same] at bound
        have upper := Nat.mul_le_mul_left (2^(R+6)) (show x ≤ 2^h * W by omega)
        omega
  · have l := left_late sx pw (by omega : h ≤ r) hr
    have u := right_upper sy big hs
    have pos : 0 < shortcutStep^[s] y := Nat.lt_trans (by positivity) (right_high sy big w hs)
    rw [same] at l
    have p : 0 < 2^R * shortcutStep^[s] y := by positivity
    omega

end CollatzConjecture.PairedClockSeparation

namespace CollatzConjecture.PairedCollisionPrefixes

open Function PairedInitialClocks PairedClockSeparation
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open ActualSparseIncidence (Request)

private theorem no_drop {n f x : ℕ}
    (safe : ∀ i ≤ f, n ≤ shortcutStep^[i] x) : drops n f x = false := by
  have nx : n ≤ x := safe 0 (Nat.zero_le _)
  induction f generalizing x with
  | zero =>
    change decide (0 < x ∧ x < n) = false
    simp [Nat.not_lt.mpr nx]
  | succ f ih =>
    have tail (i : ℕ) (hi : i ≤ f) : n ≤ shortcutStep^[i] (shortcutStep x) :=
      safe (i+1) (Nat.succ_le_succ hi)
    have e := ih tail (tail 0 (Nat.zero_le _))
    change (decide (0 < x ∧ x < n) || drops n f (shortcutStep x)) = false
    simp [Nat.not_lt.mpr nx, e]

private theorem horizons {h W q : ℕ} (hi : W < 2*3^17) (eq : 2^h * W = X q) :
    (t q).size ≤ h+25 ∧ (m q).size ≤ h+28 := by
  have b := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos h)
  rw [eq] at b
  rw [Nat.size_le, Nat.size_le, pow_add, pow_add]
  unfold t m X at *
  omega

/-- Every additional 264 lift bits allow another step on both arms beyond
the bit-length tests, including independent clocks. -/
theorem extended {h W q E : ℕ} (budget : 5280 + 264*E ≤ h) (lo : 3^17 ≤ W)
    (hi : W < 2*3^17) (eq : 2^h * W = X q) :
    drops (t q) ((t q).size + E) (t q) = false ∧ drops (m q) ((m q).size + E) (m q) = false ∧
    ∀ i ≤ ((t q).size + E), ∀ j ≤ ((m q).size + E),
      shortcutStep^[i] (t q) ≠ shortcutStep^[j] (m q) := by
  have big : 132 * ((17+E) + ((17+E)+6)) ≤ h := by omega
  obtain ⟨ht, hm⟩ := horizons hi eq
  have w : 136 < W := by omega
  have sx : shortcutStep^[19] (t q) + 1 = 2^h * W := (start_t q).trans eq.symm
  have sy : shortcutStep^[11] (m q) + 41 = 3 * 2^h * W := by
    rw [start_m, mul_assoc, eq]
  have tm : t q < X q := by unfold t X; omega
  have mx : m q < X q := by unfold m X; omega
  have safe_t (i : ℕ) (le : i ≤ ((t q).size + E)) : t q ≤ shortcutStep^[i] (t q) := by
    by_cases e : i < 19
    · exact (early_t _ _ e).1
    have b := (left_high sx big w (by omega : i-19 ≤ h+(17+E))).1
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : 19 ≤ i)] at b
    omega
  have safe_m (j : ℕ) (le : j ≤ ((m q).size + E)) : m q ≤ shortcutStep^[j] (m q) := by
    by_cases e : j < 11
    · exact (early_m _ _ e).1
    have b := right_high sy big w (by omega : j-11 ≤ h+(17+E))
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : 11 ≤ j)] at b
    omega
  refine ⟨no_drop safe_t, no_drop safe_m, ?_⟩
  intro i hi' j hj
  by_cases e : i < 19
  · exact ne_of_lt ((early_t _ _ e).2.trans_le (safe_m j hj))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  rw [Nat.add_comm 19, iterate_add_apply]
  by_cases f : j < 11
  · by_cases small : r < 5
    · have cmp := left_scaled sx (by omega) (by omega : r ≤ h)
      rw [eq] at cmp
      intro meet
      rw [meet] at cmp
      exact cross_early q j r f small cmp
    · have high := (left_high sx big w (by omega : r ≤ h+(17+E))).2 (by omega)
      rw [eq] at high
      exact ne_of_gt ((early_m _ _ f).2.trans_le high)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt f)
  rw [Nat.add_comm 11, iterate_add_apply]
  exact separate sx sy big w (by omega) (by omega)

/-- For each parameter in the signed lift, both native survival bits hold,
and the two entire tested prefixes are disjoint at independent clocks. -/
theorem prefixes {h W q : ℕ} (big : 16384 ≤ h) (lo : 3^17 ≤ W)
    (hi : W < 2*3^17) (eq : 2^h * W = X q) :
    drops (t q) (t q).size (t q) = false ∧ drops (m q) (m q).size (m q) = false ∧
    ∀ i ≤ (t q).size, ∀ j ≤ (m q).size,
      shortcutStep^[i] (t q) ≠ shortcutStep^[j] (m q) := by
  simpa only [Nat.add_zero] using extended (q := q) (E := 0) (by omega : 5280 + 264*0 ≤ h) lo hi eq

/-- Keep W in a fixed half-open interval by adding one or two moduli
before halving. This constructs the entire family without any extra
solvability hypothesis. -/
theorem lift_exists (h : ℕ) :
    ∃ W q : ℕ, 3^17 ≤ W ∧ W < 2*3^17 ∧ 2^h * W = X q ∧ h ≤ q := by
  induction h with
  | zero => exact ⟨3^17 + 3603366, 1, by decide, by decide, by decide, by decide⟩
  | succ h ih =>
    obtain ⟨W, q, lo, hi, eq, le⟩ := ih
    obtain ⟨v, k, vl, vh, ke, kp⟩ : ∃ v k : ℕ,
        3^17 ≤ v ∧ v < 2*3^17 ∧ 2*v = W + 129140163*k ∧ 0 < k := by
      by_cases ev : W % 2 = 0
      · exact ⟨W/2 + 129140163, 2, by omega, by omega, by omega, by decide⟩
      · exact ⟨(W + 129140163)/2, 1, by omega, by omega, by omega, by decide⟩
    refine ⟨v, q + 2^h*k, vl, vh, ?_, ?_⟩
    · rw [pow_succ, mul_assoc, ke, mul_add, eq]
      unfold X
      ring
    · have pk : 0 < 2^h * k := by positivity
      omega

/-- All conditions here concern literal issuance, finite survival and
finite separation. No infinite nonmeeting or component minimality. -/
structure Tested (q : ℕ) : Prop where
  order : t q < m q
  high : 8*t q + 2 ≤ a q
  distinct : a q ≠ c q
  tight : 8*m q + 6 = 27*c q
  issued_a : Request (t q) (a q)
  issued_c : Request (t q) (c q)
  shared : Request (m q) (c q)
  live_t : drops (t q) (t q).size (t q) = false
  live_m : drops (m q) (m q).size (m q) = false
  sparse_a : S (a q)
  sparse_c : S (c q)
  disjoint : ∀ i ≤ (t q).size, ∀ j ≤ (m q).size,
    shortcutStep^[i] (t q) ≠ shortcutStep^[j] (m q)

private theorem kept {x z : ℕ} (req : Request x z) (live : drops x x.size x = false) :
    S z := by
  obtain ⟨r, mem, n, src, rfl⟩ := req
  obtain ⟨stride, bd⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  apply sparse_of_request (fuel := Nat.size) mem stride (bd n).2.1
  rw [src]
  exact live

theorem tested {h W q : ℕ} (big : 16384 ≤ h) (lo : 3^17 ≤ W)
    (hi : W < 2*3^17) (eq : 2^h * W = 3603366 + 3^17*q) : Tested q := by
  obtain ⟨lt, lm, dis⟩ := prefixes (q := q) big lo hi eq
  obtain ⟨ra, rc, rm⟩ := PairedLiteralRows.requests q
  refine ⟨?_, ?_, ?_, ?_, ra, rc, rm, lt, lm, kept ra lt, kept rm lm, dis⟩
  · unfold t m
    omega
  · unfold t a
    omega
  · unfold a c
    omega
  · unfold m c
    omega

/-- Arbitrarily large literal pairs survive the two full bit-length
tests without any meeting inside those prefixes. -/
theorem unbounded (N : ℕ) :
    ∃ q, N ≤ q ∧ N < t q ∧ N < m q ∧ Tested q := by
  obtain ⟨W, q, lo, hi, eq, le⟩ := lift_exists (N + 16384)
  exact ⟨q, by omega, by unfold t; omega, by unfold m; omega,
    tested (h := N + 16384) (W := W) (by omega) lo hi eq⟩

/-- On these same arbitrarily large examples one can add a fixed positive
fraction of the longer bit length to *both* horizons. -/
theorem proportional (N : ℕ) :
    ∃ q, N ≤ q ∧ Tested q ∧
      let E := (m q).size / 400
      drops (t q) ((t q).size + E) (t q) = false ∧
      drops (m q) ((m q).size + E) (m q) = false ∧
      ∀ i ≤ (t q).size + E, ∀ j ≤ (m q).size + E,
        shortcutStep^[i] (t q) ≠ shortcutStep^[j] (m q) := by
  obtain ⟨W, q, lo, hi, eq, le⟩ := lift_exists (N + 16384)
  obtain ⟨_, size⟩ := horizons hi eq
  refine ⟨q, by omega, tested (h := N + 16384) (W := W) (by omega) lo hi eq, ?_⟩
  exact extended (E := (m q).size / 400)
    (by omega : 5280 + 264*((m q).size / 400) ≤ N + 16384) lo hi eq

/-- The final comparison c is above t. It has a representative below t
by a meeting after four steps from c and one from the representative. -/
theorem low_end (q : ℕ) :
    let d := 124975 + 4478976 * q
    0 < d ∧ d < t q ∧ t q < c q ∧ c q < m q ∧
      shortcutStep^[4] (c q) = shortcutStep d := by
  unfold t m c
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep _))) = _
  rw [shortcutStep_of_mod_two_eq_zero (n := 999802 + 35831808 * q) (by omega),
      shortcutStep_of_mod_two_eq_one (n := (999802 + 35831808 * q)/2) (by omega),
      shortcutStep_of_mod_two_eq_zero (n := (3*((999802 + 35831808 * q)/2)+1)/2) (by omega),
      shortcutStep_of_mod_two_eq_zero (by omega),
      shortcutStep_of_mod_two_eq_one (by omega)]
  omega

#print axioms low_end

#print axioms extended
#print axioms proportional
#print axioms prefixes
#print axioms tested
#print axioms unbounded

end CollatzConjecture.PairedCollisionPrefixes
