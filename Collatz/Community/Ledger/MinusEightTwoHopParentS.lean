import Collatz.Community.Ledger.MinusEightTwoHopLowerArm
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! S-membership for the two-hop lower-arm parents on the genuine family.

`parent1_S` / `parent2_S`: if `3^98 ∣ B+8` (resp. `3^110`), `2^(11k+4) ∣ B+6` and a size budget
holds, then `S (parent1 B)` (resp. `S (parent2 B)`), via request row 15484
`(1990639, 995328, 17005978, 8503056)` (chunk 241): the source follows the `-17` cycle of
`3x+1` on negatives (phase `-25`, 11 steps / 7 odd per lap), so `2^i ≤ 3^(oddc i n)` throughout.
`parent{1,2}_family_S`: the genuine family `B = 2^(H+4) v - 6`, `0 < v < 3^q`, `3^q ∣ B+8`,
`H ≥ 187(q+48)`, `q ≥ 98` (resp. `q ≥ 110`).

S on the bare 3-adic class is false (note n-71d165df01): the least class member `b0` has
`parent1 b0 ∉ S` (rows 0 and 15484 drop at clocks 12 and 115), so a dyadic condition is needed.
-/

namespace CollatzConjecture.MinusEightTwoHopParentS
open ThreeGradeLadder

theorem step_ge (x : ℕ) : x ≤ 2 * shortcutStep x := by
  unfold shortcutStep; split
  · rename_i h; rw [Nat.even_iff] at h; omega
  · omega

theorem step_odd_ge (x : ℕ) (h : x % 2 = 1) : 3 * x ≤ 2 * shortcutStep x := by
  unfold shortcutStep; split
  · rename_i he; exact absurd he (by rw [Nat.even_iff]; omega)
  · omega

theorem scale : ∀ i x, 3^(oddc i x) * x ≤ 2^i * shortcutStep^[i] x
  | 0, x => by simp [oddc]
  | i+1, x => by
    have ih := scale i (shortcutStep x)
    rw [Function.iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have e : oddc (i+1) x = oddc i (shortcutStep x) := by simp [oddc, h]
      rw [e]
      have := step_ge x
      calc 3^(oddc i (shortcutStep x)) * x ≤ 3^(oddc i (shortcutStep x)) * (2 * shortcutStep x) :=
            Nat.mul_le_mul_left _ this
        _ = 2 * (3^(oddc i (shortcutStep x)) * shortcutStep x) := by ring
        _ ≤ 2 * (2^i * shortcutStep^[i] (shortcutStep x)) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
    · have e : oddc (i+1) x = oddc i (shortcutStep x) + 1 := by simp [oddc, h]; ring
      rw [e]
      have := step_odd_ge x h
      calc 3^(oddc i (shortcutStep x) + 1) * x = 3^(oddc i (shortcutStep x)) * (3 * x) := by ring
        _ ≤ 3^(oddc i (shortcutStep x)) * (2 * shortcutStep x) := Nat.mul_le_mul_left _ this
        _ = 2 * (3^(oddc i (shortcutStep x)) * shortcutStep x) := by ring
        _ ≤ 2 * (2^i * shortcutStep^[i] (shortcutStep x)) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

theorem drops_false_of_ge (n : ℕ) : ∀ f x, (∀ i ≤ f, n ≤ shortcutStep^[i] x) →
    TriplingOneFamilySparseRequests.drops n f x = false
  | 0, x, h => by
    have := h 0 le_rfl
    simp only [TriplingOneFamilySparseRequests.drops, decide_eq_false_iff_not]
    simp at this; omega
  | f+1, x, h => by
    have h0 := h 0 (Nat.zero_le _)
    simp only [TriplingOneFamilySparseRequests.drops, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨by simp at h0; omega, drops_false_of_ge n f _ ?_⟩
    intro i hi
    have := h (i+1) (by omega)
    rwa [Function.iterate_succ_apply] at this

theorem survives_of_profile (n f : ℕ) (h : ∀ i ≤ f, 2^i ≤ 3^(oddc i n)) :
    TriplingOneFamilySparseRequests.drops n f n = false := by
  apply drops_false_of_ge
  intro i hi
  have s := scale i n
  have := Nat.mul_le_mul_right n (h i hi)
  have pos : 0 < 2^i := by positivity
  exact Nat.le_of_mul_le_mul_left (this.trans s) pos

theorem oddc_split : ∀ a b x, oddc (a+b) x = oddc a x + oddc b (shortcutStep^[a] x)
  | 0, b, x => by simp [oddc]
  | a+1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by ring]
    simp only [oddc]
    rw [oddc_split a b (shortcutStep x), Function.iterate_succ_apply]; ring

theorem oddc_mono (x : ℕ) {a b : ℕ} (h : a ≤ b) : oddc a x ≤ oddc b x := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [oddc_split]; omega

theorem run_eq : ∀ k c t, shortcutStep^[k] (c + 2^k*t) = shortcutStep^[k] c + 3^(oddc k c)*t
  | 0, c, t => by simp [oddc]
  | k+1, c, t => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : c + 2^(k+1)*t = c + 2*(2^k*t) := by ring
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · rw [step_even_add c _ hc, run_eq k]
      simp [oddc, hc]
    · rw [step_odd_add c _ hc]
      rw [show 3*(2^k*t) = 2^k*(3*t) by ring, run_eq k]
      simp only [oddc, hc, ite_true]; ring

theorem oddc_add : ∀ i k c t, i ≤ k → oddc i (c + 2^k*t) = oddc i c
  | 0, _, _, _, _ => by simp [oddc]
  | i+1, k, c, t, h => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e : c + 2^(k'+1)*t = c + 2*(2^k'*t) := by ring
    simp only [oddc]
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · have hc' : (c + 2*(2^k'*t)) % 2 = 0 := by omega
      rw [step_even_add c _ hc, oddc_add i k' _ _ (by omega)]; simp [hc, hc']
    · have hc' : (c + 2*(2^k'*t)) % 2 = 1 := by omega
      rw [step_odd_add c _ hc, show 3*(2^k'*t) = 2^k'*(3*t) by ring,
        oddc_add i k' _ _ (by omega)]; simp [hc, hc']

theorem size_pow_le (n : ℕ) (hn : 0 < n) : 2^(Nat.size n) ≤ 2*n := by
  by_contra h
  rw [not_le] at h
  have s : 1 ≤ Nat.size n := Nat.size_pos.mpr hn
  have : n < 2^(Nat.size n - 1) := by
    have e : 2^(Nat.size n) = 2 * 2^(Nat.size n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have := Nat.size_le.mpr this
  omega

theorem lap (p : ℕ) (hp : p ≤ 2047) (h11 : shortcutStep^[11] (2048 - p) = 2187 - p)
    (o11 : oddc 11 (2048 - p) = 7) (y : ℕ) (hy : 1 ≤ y) :
    shortcutStep^[11] (2048*y - p) = 2187*y - p ∧ oddc 11 (2048*y - p) = 7 := by
  have e : 2048*y - p = (2048 - p) + 2^11*(y-1) := by
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y-1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring_nf; omega
  rw [e, run_eq, h11, o11, oddc_add 11 11 _ _ le_rfl, o11]
  refine ⟨?_, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y-1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring_nf; omega

theorem cycle (p : ℕ) (hp : p ≤ 2047) (h11 : shortcutStep^[11] (2048 - p) = 2187 - p)
    (o11 : oddc 11 (2048 - p) = 7) : ∀ k y, 1 ≤ y →
    shortcutStep^[11*k] (2^(11*k)*y - p) = 3^(7*k)*y - p ∧
      oddc (11*k) (2^(11*k)*y - p) = 7*k
  | 0, y, _ => by simp [oddc]
  | k+1, y, hy => by
    have ex : 2^(11*(k+1))*y = 2048*(2^(11*k)*y) := by ring
    have hy' : 1 ≤ 2^(11*k)*y := Nat.one_le_iff_ne_zero.mpr (by positivity)
    obtain ⟨l1, l2⟩ := lap p hp h11 o11 _ hy'
    have e2 : 2187*(2^(11*k)*y) = 2^(11*k)*(2187*y) := by ring
    obtain ⟨c1, c2⟩ := cycle p hp h11 o11 k (2187*y) (by omega)
    have it : shortcutStep^[11*(k+1)] (2048*(2^(11*k)*y) - p) =
        shortcutStep^[11*k] (shortcutStep^[11] (2048*(2^(11*k)*y) - p)) := by
      rw [show 11*(k+1) = 11*k + 11 by ring, Function.iterate_add_apply]
    have ot : oddc (11*(k+1)) (2048*(2^(11*k)*y) - p) =
        oddc 11 (2048*(2^(11*k)*y) - p) + oddc (11*k) (shortcutStep^[11] (2048*(2^(11*k)*y) - p)) := by
      rw [show 11*(k+1) = 11 + 11*k by ring, oddc_split]
    rw [ex, it, ot, l1, l2, e2, c1, c2]
    constructor
    · rw [show 3^(7*(k+1))*y = 3^(7*k)*(2187*y) by ring]
    · ring

theorem cycle_partial (p c : ℕ) (hp : p ≤ 2047) (h11 : shortcutStep^[11] (2048 - p) = 2187 - p)
    (o11 : oddc 11 (2048 - p) = 7)
    (tab : ∀ r < 11, 2^r ≤ 2^c * 3^(oddc r (2048 - p))) : ∀ k y, 1 ≤ y →
    ∀ j ≤ 11*k, 2^j ≤ 2^c * 3^(oddc j (2^(11*k)*y - p))
  | 0, y, _, j, hj => by
    have : j = 0 := by omega
    subst this; simp [oddc]; exact Nat.one_le_two_pow
  | k+1, y, hy, j, hj => by
    have ex : 2^(11*(k+1))*y = 2048*(2^(11*k)*y) := by ring
    have hy' : 1 ≤ 2^(11*k)*y := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [ex]
    rcases Nat.lt_or_ge j 11 with h | h
    · have e : 2048*(2^(11*k)*y) - p = (2048 - p) + 2^11*(2^(11*k)*y - 1) := by
        obtain ⟨z, hz⟩ : ∃ z, 2^(11*k)*y = z + 1 := ⟨2^(11*k)*y - 1, by omega⟩
        rw [hz]; simp only [Nat.add_sub_cancel]; ring_nf; omega
      rw [e, oddc_add j 11 _ _ h.le]
      exact tab j h
    · obtain ⟨j', rfl⟩ : ∃ j', j = 11 + j' := ⟨j - 11, by omega⟩
      obtain ⟨l1, l2⟩ := lap p hp h11 o11 _ hy'
      rw [oddc_split, l2, l1, show 2187*(2^(11*k)*y) = 2^(11*k)*(2187*y) by ring]
      have ih := cycle_partial p c hp h11 o11 tab k (2187*y) (by omega) j' (by omega)
      calc 2^(11 + j') = 2048 * 2^j' := by rw [pow_add]; norm_num
        _ ≤ 2187 * (2^c * 3^(oddc j' (2^(11*k)*(2187*y) - p))) := by omega
        _ = _ := by rw [pow_add]; ring

theorem assemble (n N M K a p c k y : ℕ) (hn : n = N + 2^K * M) (hpos : 0 < n)
    (hpre : ∀ i ≤ K, 2^i ≤ 3^(oddc i N)) (ho : oddc K N = a)
    (hrun : shortcutStep^[K] N + 3^a * M = 2^(11*k) * y - p) (hy : 1 ≤ y)
    (hgain : 2^(K + c) ≤ 3^a)
    (lapc : ∀ k y, 1 ≤ y → oddc (11*k) (2^(11*k)*y - p) = 7*k)
    (part : ∀ k y, 1 ≤ y → ∀ j ≤ 11*k, 2^j ≤ 2^c * 3^(oddc j (2^(11*k)*y - p)))
    (hsize : 2*n ≤ 3^(a + 7*k)) :
    TriplingOneFamilySparseRequests.drops n (Nat.size n) n = false := by
  apply survives_of_profile
  intro i hi
  have runK : shortcutStep^[K] n = 2^(11*k) * y - p := by
    rw [hn, run_eq, ho, hrun]
  have oK : oddc K n = a := by rw [hn, oddc_add K K _ _ le_rfl, ho]
  by_cases h1 : i ≤ K
  · rw [hn, oddc_add i K _ _ h1]; exact hpre i h1
  by_cases h2 : i ≤ K + 11*k
  · obtain ⟨j, rfl⟩ : ∃ j, i = K + j := ⟨i - K, by omega⟩
    rw [oddc_split, oK, runK]
    have := part k y hy j (by omega)
    calc 2^(K+j) = 2^K * 2^j := pow_add _ _ _
      _ ≤ 2^K * (2^c * 3^(oddc j (2^(11*k)*y - p))) := Nat.mul_le_mul_left _ this
      _ = 2^(K+c) * 3^(oddc j (2^(11*k)*y - p)) := by rw [pow_add]; ring
      _ ≤ 3^a * 3^(oddc j (2^(11*k)*y - p)) := Nat.mul_le_mul_right _ hgain
      _ = _ := (pow_add _ _ _).symm
  · have m := oddc_mono n (show K + 11*k ≤ i by omega)
    rw [oddc_split, oK, runK, lapc k y hy] at m
    calc 2^i ≤ 2^(Nat.size n) := Nat.pow_le_pow_right (by norm_num) hi
      _ ≤ 2*n := size_pow_le n hpos
      _ ≤ 3^(a + 7*k) := hsize
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) m

def walkOK : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, i, a => decide (2^i ≤ 3^a)
  | f+1, x, i, a => decide (2^i ≤ 3^a) && walkOK f (shortcutStep x) (i+1) (a + x % 2)

theorem walkOK_spec : ∀ f x i a, walkOK f x i a = true → ∀ j ≤ f, 2^(i+j) ≤ 3^(a + oddc j x)
  | 0, x, i, a, h, j, hj => by
    have : j = 0 := by omega
    subst this
    simpa [walkOK, oddc] using h
  | f+1, x, i, a, h, j, hj => by
    simp only [walkOK, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa [oddc] using h.1
    | succ j =>
      have := walkOK_spec f _ _ _ h.2 j (by omega)
      have e1 : i + (j+1) = (i+1) + j := by omega
      have e2 : a + oddc (j+1) x = (a + x % 2) + oddc j (shortcutStep x) := by
        simp only [oddc]
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx] <;> omega
      rw [e1, e2]; exact this

theorem prefix_of_walk {K N : ℕ} (h : walkOK K N 0 0 = true) : ∀ i ≤ K, 2^i ≤ 3^(oddc i N) := by
  intro i hi
  have := walkOK_spec K N 0 0 h i hi
  simpa using this

theorem h16_of {B k y : ℕ} (hy : B + 6 = 2^(11*k+4)*y) : B % 16 = 10 := by
  have e : 2^(11*k+4)*y = 16*(2^(11*k)*y) := by ring
  omega

theorem pos_y {B X y : ℕ} (hy : B + 6 = X*y) : 1 ≤ y := by
  rcases Nat.eq_zero_or_pos y with h | h
  · rw [h, mul_zero] at hy; omega
  · exact h

theorem three_pos {y : ℕ} (h : 1 ≤ y) : 1 ≤ 3*y := by omega

theorem run_fix (a Z : ℕ) (h : 25 ≤ 3*a) : 3*a - 25 + 3*Z = 3*(a+Z) - 25 := by omega

theorem split531441 {m : ℕ} (c : 531441 ∣ 2 + 16*m) : m = 66430 + 531441*(m/531441) := by omega

theorem fam_arith (H q : ℕ) (hH : 187*(q+48) ≤ H) :
    11*(17*(H/187)) + 4 ≤ H + 4 ∧ H + 5 ≤ 187*(H/187) + 191 ∧ 189 + q ≤ 141 + H/187 ∧
      224 + q ≤ 211 + H/187 ∧ 11*(17*((H-4)/187)) + 8 ≤ H + 4 ∧
      H + 5 ≤ 187*((H-4)/187) + 196 ∧ 276 + q ≤ 316 + (H-4)/187 := by
  omega

theorem le17 (a X : ℕ) : a * (2 * X) ≤ 2 * (a * (X + 17)) :=
  calc a * (2 * X) = 2 * (a * X) := by ring
    _ ≤ 2 * (a * (X + 17)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem phase25 : shortcutStep^[11] (2048 - 25) = 2187 - 25 ∧ oddc 11 (2048 - 25) = 7 ∧
    ∀ r < 11, 2^r ≤ 2^1 * 3^(oddc r (2048 - 25)) := by decide

open TriplingOneFamilySparseRequests TriplingMersenneSupport in
theorem rayA_mem : (⟨1990639, 995328, 17005978, 8503056⟩ : RequestRay) ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨chunks[241]'(by decide +kernel), List.getElem_mem _, by decide +kernel⟩

open TriplingOneFamilySparseRequests in
def rayA : RequestRay := ⟨1990639, 995328, 17005978, 8503056⟩

def N1 : ℕ := 7423943599827952966850571430262174928146005999
def W0 : ℕ := 7158021121277935153284182357855851009751493361

theorem prefix1 : walkOK 111 N1 0 0 = true ∧ oddc 111 N1 = 71 ∧
    shortcutStep^[111] N1 = 3*W0 - 25 := by decide +kernel

theorem consts1 : 16 * W0 = MinusEightTwoHopLowerArm.b0 + 6 ∧
    MinusEightTwoHopLowerArm.b1 = 17005978 + 8503056 * 7458791071715005472417706957166054735870 ∧
    3^70 * (N1 + 17) = 2^107 * (MinusEightTwoHopLowerArm.b0 + 8) ∧ 25 ≤ 3*W0 := by
  decide +kernel

open TriplingOneFamilySparseRequests in
theorem parent1_S (B k : ℕ) (h3 : 3^98 ∣ B + 8) (h2 : 2^(11*k+4) ∣ B + 6)
    (hsize : 2^108 * (B + 8) ≤ 3^(141 + 7*k)) :
    TriplingMersenneSupport.S (MinusEightTwoHopLowerArm.parent1 B) := by
  obtain ⟨y, hy⟩ := h2
  have h16 : B % 16 = 10 := h16_of hy
  have hB := MinusEightTwoHopLowerArm.class_decomp B h16 h3
  obtain ⟨m, hm⟩ : ∃ m, m = B / (16 * 3^98) := ⟨_, rfl⟩
  rw [← hm] at hB
  obtain ⟨e16, eb1, eid, e25⟩ := consts1
  have hy1 : 1 ≤ y := pos_y hy
  have hw : W0 + 3^98*m = 2^(11*k)*y := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 16 by norm_num)
    have e1 : 16*(W0 + 3^98*m) = B + 6 := by
      rw [hB]
      calc 16*(W0 + 3^98*m) = 16*W0 + 2^4*3^98*m := by ring
        _ = _ := by rw [e16]; ring
    rw [e1, hy]; ring
  let t := 7458791071715005472417706957166054735870 + 2^99*3^23*m
  have hpar : parent rayA t = MinusEightTwoHopLowerArm.parent1 B := by
    unfold MinusEightTwoHopLowerArm.parent1
    rw [← hm, eb1]
    show 17005978 + 8503056*(7458791071715005472417706957166054735870 + 2^99*3^23*m) = _
    ring
  have hsrc : source rayA t = N1 + 2^111*(3^28*m) := by
    show 1990639 + 995328*(7458791071715005472417706957166054735870 + 2^99*3^23*m) = _
    unfold N1; ring
  unfold TriplingMersenneSupport.S
  rw [← hpar]
  apply sparse_of_request rayA_mem (by decide)
  · change parent rayA t % 144 = 10
    rw [hpar]; exact MinusEightTwoHopLowerArm.parent1_row B
  · change drops (source rayA t) (Nat.size (source rayA t)) (source rayA t) = false
    rw [hsrc]
    obtain ⟨pre, o111, r111⟩ := prefix1
    have id : 3^70 * ((N1 + 2^111*(3^28*m)) + 17) = 2^107 * (B + 8) := by
      rw [hB]
      have : 3^70 * ((N1 + 2^111*(3^28*m)) + 17) = 3^70*(N1+17) + 2^107*(2^4*3^98*m) := by ring
      rw [this, eid]; ring
    apply assemble (N1 + 2^111*(3^28*m)) N1 (3^28*m) 111 71 25 1 k (3*y) rfl
      (Nat.lt_of_lt_of_le (by unfold N1; norm_num) (Nat.le_add_right _ _)) (prefix_of_walk pre) o111
    · rw [r111, show 3^71*(3^28*m) = 3*(3^98*m) by ring,
        show 2^(11*k)*(3*y) = 3*(2^(11*k)*y) by ring, ← hw]
      exact run_fix W0 (3^98*m) e25
    · exact three_pos hy1
    · norm_num
    · exact fun k y hy => (cycle 25 (by norm_num) phase25.1 phase25.2.1 k y hy).2
    · exact cycle_partial 25 1 (by norm_num) phase25.1 phase25.2.1 phase25.2.2
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^70 by positivity)
      calc 3^70 * (2 * (N1 + 2^111*(3^28*m))) ≤ 2 * (3^70 * ((N1 + 2^111*(3^28*m)) + 17)) :=
            le17 _ _
        _ = 2^108 * (B + 8) := by rw [id]; ring
        _ ≤ 3^(141 + 7*k) := hsize
        _ = 3^70 * 3^(71 + 7*k) := by rw [← pow_add, show 70 + (71 + 7*k) = 141 + 7*k by ring]

def N2 : ℕ := 2841159182971275272987963314800454190211132863545327
def W2 : ℕ := 3804065902713067135796499156441271316473343383329631

theorem prefix2 : walkOK 166 N2 0 0 = true ∧ oddc 166 N2 = 106 ∧
    shortcutStep^[166] N2 = 3*W2 - 25 := by decide +kernel

theorem consts2 : 16 * W2 = MinusEightTwoHopLowerArm.b0 + 6 + 16*3^98*66430 ∧
    MinusEightTwoHopLowerArm.b2 + 66430 * 2^158 =
      17005978 + 8503056 * 2854495385411919762116571938898990272765493246 ∧
    3^105 * (N2 + 17) = 2^162 * (MinusEightTwoHopLowerArm.b0 + 8 + 16*3^98*66430) ∧
    25 ≤ 3*W2 := by
  decide +kernel

open TriplingOneFamilySparseRequests in
theorem parent2_S (B k : ℕ) (h3 : 3^110 ∣ B + 8) (h2 : 2^(11*k+4) ∣ B + 6)
    (hsize : 2^163 * (B + 8) ≤ 3^(211 + 7*k)) :
    TriplingMersenneSupport.S (MinusEightTwoHopLowerArm.parent2 B) := by
  obtain ⟨y, hy⟩ := h2
  have h16 : B % 16 = 10 := h16_of hy
  have h98 : 3^98 ∣ B + 8 := (Nat.pow_dvd_pow 3 (by norm_num)).trans h3
  have hB := MinusEightTwoHopLowerArm.class_decomp B h16 h98
  have c := MinusEightTwoHopLowerArm.cofactor_mod B 12 h16 h3
  rw [show (3:ℕ)^12 = 531441 by norm_num] at c
  obtain ⟨m, hm⟩ : ∃ m, m = B / (16 * 3^98) := ⟨_, rfl⟩
  rw [← hm] at hB c
  obtain ⟨k', hk⟩ : ∃ k', m = 66430 + 531441*k' := ⟨m / 531441, split531441 c⟩
  obtain ⟨e16, eb2, eid, e25⟩ := consts2
  have hy1 : 1 ≤ y := pos_y hy
  have hw : W2 + 3^110*k' = 2^(11*k)*y := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 16 by norm_num)
    have e1 : 16*(W2 + 3^110*k') = B + 6 := by
      rw [hB, hk]
      calc 16*(W2 + 3^110*k') = 16*W2 + 2^4*3^98*(531441*k') := by ring
        _ = _ := by rw [e16]; ring
    rw [e1, hy]; ring
  let t := 2854495385411919762116571938898990272765493246 + 2^154*k'
  have hpar : parent rayA t = MinusEightTwoHopLowerArm.parent2 B := by
    unfold MinusEightTwoHopLowerArm.parent2
    rw [← hm, hk]
    show 17005978 + 8503056*(2854495385411919762116571938898990272765493246 + 2^154*k') = _
    have : MinusEightTwoHopLowerArm.b2 + 2^158*(66430 + 531441*k') =
        (MinusEightTwoHopLowerArm.b2 + 66430 * 2^158) + 8503056*(2^154*k') := by ring
    rw [this, eb2]; ring
  have hsrc : source rayA t = N2 + 2^166*(3^5*k') := by
    show 1990639 + 995328*(2854495385411919762116571938898990272765493246 + 2^154*k') = _
    unfold N2; ring
  unfold TriplingMersenneSupport.S
  rw [← hpar]
  apply sparse_of_request rayA_mem (by decide)
  · change parent rayA t % 144 = 10
    rw [hpar]; exact MinusEightTwoHopLowerArm.parent2_row B h16 ((Nat.pow_dvd_pow 3 (by norm_num)).trans h3)
  · change drops (source rayA t) (Nat.size (source rayA t)) (source rayA t) = false
    rw [hsrc]
    obtain ⟨pre, o166, r166⟩ := prefix2
    have id : 3^105 * ((N2 + 2^166*(3^5*k')) + 17) = 2^162 * (B + 8) := by
      rw [hB, hk]
      have : 3^105 * ((N2 + 2^166*(3^5*k')) + 17) =
          3^105*(N2+17) + 2^162*(2^4*3^98*(531441*k')) := by ring
      rw [this, eid]; ring
    apply assemble (N2 + 2^166*(3^5*k')) N2 (3^5*k') 166 106 25 1 k (3*y) rfl
      (Nat.lt_of_lt_of_le (by unfold N2; norm_num) (Nat.le_add_right _ _)) (prefix_of_walk pre) o166
    · rw [r166, show 3^106*(3^5*k') = 3*(3^110*k') by ring,
        show 2^(11*k)*(3*y) = 3*(2^(11*k)*y) by ring, ← hw]
      exact run_fix W2 (3^110*k') e25
    · exact three_pos hy1
    · norm_num
    · exact fun k y hy => (cycle 25 (by norm_num) phase25.1 phase25.2.1 k y hy).2
    · exact cycle_partial 25 1 (by norm_num) phase25.1 phase25.2.1 phase25.2.2
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^105 by positivity)
      calc 3^105 * (2 * (N2 + 2^166*(3^5*k'))) ≤ 2 * (3^105 * ((N2 + 2^166*(3^5*k')) + 17)) :=
            le17 _ _
        _ = 2^163 * (B + 8) := by rw [id]; ring
        _ ≤ 3^(211 + 7*k) := hsize
        _ = 3^105 * 3^(106 + 7*k) := by rw [← pow_add, show 105 + (106 + 7*k) = 211 + 7*k by ring]

theorem budget (A E D R H v q i : ℕ) (hv : 0 < v) (hcap : v < 3^q) (hHi : H + 5 ≤ 187*i + R)
    (hA : 2^(A+R) ≤ 3^D) (hq : D + q ≤ E + i) :
    2^A * (2^(H+4)*v - 6 + 8) ≤ 3^(E + 7*(17*i)) := by
  have h16 : 16 ≤ 2^(H+4)*v := by
    have a : (16:ℕ) ≤ 2^(H+4) := by
      calc (16:ℕ) = 2^4 := by norm_num
        _ ≤ 2^(H+4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact a.trans (Nat.le_mul_of_pos_right _ hv)
  have e1 : 2^(H+4)*v - 6 + 8 ≤ 2^(H+5)*v := by
    have : 2^(H+5)*v = 2*(2^(H+4)*v) := by ring
    omega
  have e2 : 2^(H+5)*v ≤ 2^(187*i+R)*3^q :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hHi) hcap.le
  have e3 : 2^(187*i)*3^i ≤ 3^(119*i) := by
    have b : 2^187*3 ≤ 3^119 := by norm_num
    calc 2^(187*i)*3^i = (2^187*3)^i := by rw [mul_pow, pow_mul]
      _ ≤ (3^119)^i := Nat.pow_le_pow_left b i
      _ = 3^(119*i) := by rw [pow_mul]
  calc 2^A * (2^(H+4)*v - 6 + 8) ≤ 2^A * (2^(187*i+R)*3^q) := Nat.mul_le_mul_left _ (e1.trans e2)
    _ = 2^(A+R) * (2^(187*i) * 3^q) := by rw [pow_add, pow_add]; ring
    _ ≤ 3^D * (2^(187*i) * 3^q) := Nat.mul_le_mul_right _ hA
    _ = 2^(187*i) * 3^(D+q) := by rw [pow_add]; ring
    _ ≤ 2^(187*i) * 3^(E+i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)
    _ = 3^E * (2^(187*i)*3^i) := by rw [pow_add]; ring
    _ ≤ 3^E * 3^(119*i) := Nat.mul_le_mul_left _ e3
    _ = 3^(E + 7*(17*i)) := by rw [← pow_add]; congr 1; ring

theorem family_six (H v : ℕ) (hv : 0 < v) : 2^(H+4)*v - 6 + 6 = 2^(H+4)*v := by
  have a : (16:ℕ) ≤ 2^(H+4) := by
    calc (16:ℕ) = 2^4 := by norm_num
      _ ≤ 2^(H+4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := a.trans (Nat.le_mul_of_pos_right _ hv)
  omega

theorem parent1_family_S (q H v : ℕ) (hq : 98 ≤ q) (hv : 0 < v) (hcap : v < 3^q)
    (hH : 187*(q+48) ≤ H) (h3 : 3^q ∣ 2^(H+4)*v - 6 + 8) :
    TriplingMersenneSupport.S (MinusEightTwoHopLowerArm.parent1 (2^(H+4)*v - 6)) := by
  apply parent1_S _ (17*(H/187)) ((Nat.pow_dvd_pow 3 hq).trans h3)
  · rw [family_six H v hv]
    exact (Nat.pow_dvd_pow 2 (fam_arith H q hH).1).trans (dvd_mul_right _ _)
  · exact budget 108 141 189 191 H v q (H/187) hv hcap (fam_arith H q hH).2.1 (by decide +kernel)
      (fam_arith H q hH).2.2.1

theorem parent2_family_S (q H v : ℕ) (hq : 110 ≤ q) (hv : 0 < v) (hcap : v < 3^q)
    (hH : 187*(q+48) ≤ H) (h3 : 3^q ∣ 2^(H+4)*v - 6 + 8) :
    TriplingMersenneSupport.S (MinusEightTwoHopLowerArm.parent2 (2^(H+4)*v - 6)) := by
  apply parent2_S _ (17*(H/187)) ((Nat.pow_dvd_pow 3 hq).trans h3)
  · rw [family_six H v hv]
    exact (Nat.pow_dvd_pow 2 (fam_arith H q hH).1).trans (dvd_mul_right _ _)
  · exact budget 163 211 224 191 H v q (H/187) hv hcap (fam_arith H q hH).2.1 (by decide +kernel)
      (fam_arith H q hH).2.2.2.1

end CollatzConjecture.MinusEightTwoHopParentS
