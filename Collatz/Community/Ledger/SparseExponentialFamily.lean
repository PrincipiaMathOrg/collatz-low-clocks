import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! Sparse exponential family of the one-family row (2;1,4) (n-4df482a809).

For `t : ℕ` put `L = 37 + 162 t`, `m = L - 2 = 35 + 162 t` and
`B_t = (2^L - 2)/27`. This file proves, with `T = shortcutStep`:
* `27 B_t + 2 = 2^L` and `B_t % 144 = 10`;
* the orbit of the requesting source `n = 4 B_t - 1 = 39 + 576 k`
  (`B_t = 10 + 144 k`): `n ↦ 6B-1 ↦ 9B-1 ↦ 2(2^m - 1) ↦ N = 2^m - 1`, then
  `T^[j] N = 3^j 2^(m-j) - 1` for `j ≤ m`; every state at clocks `0..m+4`
  is `≥ n`;
* `Nat.size n = m` (bit length `L - 2`);
* `B_t` is in the landed decidable sparse set `sparse fuel rays` whenever the
  request ray `⟨39, 576, 10, 144⟩` is in `rays` and `fuel n ≤ m + 4`; in
  particular for `fuel = Nat.size`;
* grouped first contacts at the mixed point `N₂ = -1`, `N₃ = 2^(-127) - 1`:
  over `ℚ`, `I^[b] (D^[a] x) = (2/3)^b (2^a x + 1) - 1` (`D y = 2y`,
  `I y = (2y-1)/3`); with `M_a = (1 - 2^127) 2^a + 2^127`, for `a ≥ 128` and
  `3^b ∣ M_a` one has `4·3^b < 3·2^(a+b)`, i.e. slope
  `(27/4) 2^a (2/3)^b > 9`; for `a < 128` the exact census: `b ≤ 5`, 225
  cases, slope `≥ 4` with equality only at `(1,3)`, slope `≤ 9` only at
  `(0,0) (1,1) (1,2) (1,3)`, the in-family R screen passes only at `(1,1)`
  (whose helper is `B` itself: `T (9B-1) = 2N`, i.e. `I (D N) = 9B-1`), and
  the G screen (slope `≤ 1`) is empty.
-/
namespace CollatzConjecture.SparseExponentialFamily
open TriplingOneFamilySparseRequests

theorem step_odd (y : ℕ) (hy : 0 < y) : shortcutStep (2*y-1) = 3*y-1 := by
  unfold shortcutStep
  split_ifs with h <;> rw [Nat.even_iff] at h <;> omega

theorem step_even (y : ℕ) : shortcutStep (2*y) = y := by
  unfold shortcutStep
  split_ifs with h <;> rw [Nat.even_iff] at h <;> omega

/-- Odd tower: `T^[j] (2^j s - 1) = 3^j s - 1` for `s > 0`. -/
theorem tower (j : ℕ) : ∀ s, 0 < s → shortcutStep^[j] (2^j*s-1) = 3^j*s-1 := by
  induction j with
  | zero => intro s _; simp
  | succ j ih =>
    intro s hs
    have h2 : 2^(j+1)*s - 1 = 2*(2^j*s) - 1 := by congr 1; ring
    rw [Function.iterate_succ_apply, h2, step_odd _ (Nat.mul_pos (by positivity) hs)]
    have h3 : 3*(2^j*s) - 1 = 2^j*(3*s) - 1 := by congr 1; ring
    rw [h3, ih (3*s) (by omega)]
    congr 1; ring

def famB (t : ℕ) : ℕ := (2^(37+162*t) - 2)/27

theorem pow_mod (t : ℕ) : 2^(37+162*t) % 3888 = 272 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show 37+162*(t+1) = (37+162*t)+162 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

/-- `27 B + 2 = 4·2^m` with `m = 35+162t`, and `B ≡ 10 mod 144`. -/
theorem family (t : ℕ) :
    27*famB t + 2 = 4*2^(35+162*t) ∧ famB t % 144 = 10 := by
  have h := pow_mod t
  have e : 2^(37+162*t) = 4*2^(35+162*t) := by
    rw [show 37+162*t = 2+(35+162*t) by ring, pow_add]; norm_num
  unfold famB
  rw [e] at h ⊢
  generalize 2^(35+162*t) = Y at h ⊢
  omega

theorem famB_eq (t : ℕ) : famB t = 10 + 144*(famB t/144) := by
  have := (family t).2; omega

/-- The first four shortcut states of the source `n = 4B-1`. -/
theorem orbit (t : ℕ) :
    shortcutStep (4*famB t-1) = 6*famB t-1 ∧
    shortcutStep (6*famB t-1) = 9*famB t-1 ∧
    shortcutStep (9*famB t-1) = 2*(2^(35+162*t)-1) ∧
    shortcutStep (2*(2^(35+162*t)-1)) = 2^(35+162*t)-1 := by
  obtain ⟨h1, h2⟩ := family t
  have Ypos : 0 < 2^(35+162*t) := by positivity
  generalize 2^(35+162*t) = Y at h1 Ypos ⊢
  generalize famB t = b at h1 h2 ⊢
  refine ⟨?_, ?_, ?_, step_even _⟩
  · rw [show 4*b-1 = 2*(2*b)-1 by omega, step_odd _ (by omega)]; omega
  · rw [show 6*b-1 = 2*(3*b)-1 by omega, step_odd _ (by omega)]; omega
  · rw [show 9*b-1 = 2*(9*(b/2))-1 by omega, step_odd _ (by omega)]; omega

theorem iterate_four (t : ℕ) :
    shortcutStep^[4] (4*famB t-1) = 2^(35+162*t)-1 := by
  obtain ⟨e1, e2, e3, e4⟩ := orbit t
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep _))) = _
  rw [e1, e2, e3, e4]

/-- `N = 2^m - 1` makes `m` odd moves: `T^[j] N = 3^j 2^(m-j) - 1`. -/
theorem odd_run (t j : ℕ) (hj : j ≤ 35+162*t) :
    shortcutStep^[j] (2^(35+162*t)-1) = 3^j*2^(35+162*t-j)-1 := by
  have e : 2^(35+162*t) = 2^j*2^(35+162*t-j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [e, tower j _ (by positivity)]

theorem source_lt (t : ℕ) : 4*famB t-1 < 2^(35+162*t) := by
  have := (family t).1; omega

/-- Every state of the source at clocks `0..m+4` is at least the source. -/
theorem stays (t i : ℕ) (hi : i ≤ 39+162*t) :
    4*famB t-1 ≤ shortcutStep^[i] (4*famB t-1) := by
  obtain ⟨e1, e2, e3, e4⟩ := orbit t
  have hlt := source_lt t
  have Ypos : 0 < 2^(35+162*t) := by positivity
  rcases (show i ≤ 3 ∨ 4 ≤ i by omega) with h | h
  · interval_cases i
    · simp
    · show _ ≤ shortcutStep _; rw [e1]; omega
    · show _ ≤ shortcutStep (shortcutStep _); rw [e1, e2]; omega
    · show _ ≤ shortcutStep (shortcutStep (shortcutStep _)); rw [e1, e2, e3]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i-4, by omega⟩
    rw [Function.iterate_add_apply, iterate_four, odd_run t j (by omega)]
    have h3 : 2^j ≤ 3^j := Nat.pow_le_pow_left (by norm_num) j
    have h4 : 2^j*2^(35+162*t-j) ≤ 3^j*2^(35+162*t-j) := Nat.mul_le_mul_right _ h3
    have e : 2^j*2^(35+162*t-j) = 2^(35+162*t) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    omega

/-- A failed descent test from clocks `0..f`. -/
theorem drops_false_of_ge (n : ℕ) : ∀ f x,
    (∀ i ≤ f, n ≤ shortcutStep^[i] x) → drops n f x = false
  | 0, x, h => by
      have := h 0 le_rfl
      simp only [Function.iterate_zero, id] at this
      simp only [drops, decide_eq_false_iff_not, not_and, not_lt]
      intro _; exact this
  | f+1, x, h => by
      have h0 := h 0 (by omega)
      simp only [Function.iterate_zero, id] at h0
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and, not_lt]
      refine ⟨fun _ => h0, drops_false_of_ge n f _ (fun i hi => ?_)⟩
      have := h (i+1) (by omega)
      rwa [Function.iterate_succ_apply] at this

theorem source_drops_false (t f : ℕ) (hf : f ≤ 39+162*t) :
    drops (4*famB t-1) f (4*famB t-1) = false :=
  drops_false_of_ge _ _ _ (fun i hi => stays t i (by omega))

/-- Bit length of the source is `L-2 = 35+162t`. -/
theorem source_size (t : ℕ) : Nat.size (4*famB t-1) = 35+162*t := by
  have h1 := (family t).1
  have e : 2^(35+162*t) = 2*2^(34+162*t) := by
    rw [show 35+162*t = 1+(34+162*t) by ring, pow_add]; norm_num
  apply le_antisymm
  · exact Nat.size_le.2 (source_lt t)
  · have : 2^(34+162*t) ≤ 4*famB t-1 := by
      have : 0 < 2^(34+162*t) := by positivity
      omega
    have := Nat.lt_size.2 this
    omega

/-- The packet request ray of row `9 144 OOR`: source `39+576k`, parent `10+144k`. -/
def ray : RequestRay := ⟨39, 576, 10, 144⟩

theorem source_ray (t : ℕ) : source ray (famB t/144) = 4*famB t-1 := by
  have := famB_eq t; simp only [source, ray]; omega

theorem parent_ray (t : ℕ) : parent ray (famB t/144) = famB t := by
  have := famB_eq t; simp only [parent, ray]; omega

/-- Membership of `B_t` in the landed decidable sparse set. -/
theorem sparse_member (t : ℕ) {fuel : ℕ → ℕ} {rays : List RequestRay}
    (mem : ray ∈ rays) (hf : fuel (4*famB t-1) ≤ 39+162*t) :
    sparse fuel rays (famB t) = true := by
  have h := sparse_of_request (fuel:=fuel) mem (t:=famB t/144)
    (by simp [ray]) (by rw [parent_ray]; exact (family t).2)
    (by rw [source_ray]; exact source_drops_false t _ hf)
  rwa [parent_ray] at h

theorem sparse_member_size (t : ℕ) {rays : List RequestRay} (mem : ray ∈ rays) :
    sparse Nat.size rays (famB t) = true :=
  sparse_member t mem (by rw [source_size]; omega)

/-- The in-family reverse offer: `I (D N) = 9B-1`, i.e. `T (9B-1) = 2N`. -/
theorem reverse_offer (t : ℕ) :
    shortcutStep (9*famB t-1) = 2*(2^(35+162*t)-1) := (orbit t).2.2.1

/-! ## Grouped first contacts at the mixed point -/

/-- Over `ℚ`: `a` doublings then `b` ordinary inverse odd steps. -/
theorem grouped_affine (x : ℚ) (a b : ℕ) :
    (fun y : ℚ => (2*y-1)/3)^[b] ((fun y : ℚ => 2*y)^[a] x) =
      (2/3)^b*(2^a*x+1) - 1 := by
  have hD : ∀ a (x : ℚ), (fun y : ℚ => 2*y)^[a] x = 2^a*x := by
    intro a; induction a with
    | zero => intro x; simp
    | succ a ih => intro x; rw [Function.iterate_succ_apply', ih]; ring
  have hI : ∀ b (w : ℚ), (fun y : ℚ => (2*y-1)/3)^[b] w = (2/3)^b*(w+1) - 1 := by
    intro b; induction b with
    | zero => intro w; simp
    | succ b ih => intro w; rw [Function.iterate_succ_apply', ih]; ring
  rw [hD, hI]

/-- The ternary numerator at the mixed point `2^(-127) - 1`. -/
def Mz (a : ℕ) : ℤ := (1 - 2^127)*2^a + 2^127

theorem Mz_spec (a : ℕ) : (2:ℚ)^a*((2:ℚ)^127)⁻¹ - 2^a + 1 = (Mz a : ℚ)/2^127 := by
  unfold Mz; push_cast; field_simp; ring

/-- For `a ≥ 128` every legal grouped endpoint has slope `> 9`. -/
theorem slope_large (a b : ℕ) (ha : 128 ≤ a) (hd : (3:ℤ)^b ∣ Mz a) :
    4*3^b < 3*2^(a+b) := by
  obtain ⟨k, hk⟩ := hd
  have hy : (2:ℤ)^128 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have hx : (0:ℤ) < 3^b := by positivity
  have hY : (0:ℤ) < 2^a := by positivity
  have hZ : (0:ℤ) < 2^b := by positivity
  have hneg : Mz a < 0 := by unfold Mz; norm_num at hy ⊢; linarith
  have hk1 : k ≤ -1 := by
    by_contra hc; push_neg at hc
    have : 0 ≤ (3:ℤ)^b*k := mul_nonneg hx.le (by omega)
    linarith
  have hxM : (3:ℤ)^b ≤ -Mz a := by
    have : (3:ℤ)^b*1 ≤ (3:ℤ)^b*(-k) := mul_le_mul_of_nonneg_left (by omega) hx.le
    linarith
  have hxlt : (3:ℤ)^b < 2^127*2^a := by unfold Mz at hxM; norm_num at hxM ⊢; linarith
  have hxz : (3:ℤ)^b ≤ 2^b*2^b := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) b
  have key : (4:ℤ)*3^b < 3*(2^a*2^b) := by
    by_contra H; push_neg at H
    have h1 : (3*(2^a*2^b))*(3*(2^a*2^b)) ≤ ((4:ℤ)*3^b)*(4*3^b) :=
      mul_le_mul H H (by positivity) (by positivity)
    have h2 : (3:ℤ)^b*3^b ≤ 3^b*(2^b*2^b) := mul_le_mul_of_nonneg_left hxz hx.le
    have h3 : (3:ℤ)^b*(2^b*2^b) < (2^127*2^a)*(2^b*2^b) :=
      mul_lt_mul_of_pos_right hxlt (by positivity)
    have h4 : (2:ℤ)^128*(2^a*(2^b*2^b)) ≤ 2^a*(2^a*(2^b*2^b)) :=
      mul_le_mul_of_nonneg_right hy (by positivity)
    have h5 : (0:ℤ) < 2^a*(2^b*2^b) := by positivity
    nlinarith [h1, h2, h3, h4, h5]
  rw [pow_add]
  exact_mod_cast key

theorem no_729 : ∀ a : ℕ, a < 128 → Mz a % 729 ≠ 0 := by decide +kernel

set_option synthInstance.maxSize 4096 in
theorem table_slope : ∀ a : ℕ, a < 128 → ∀ b : ℕ, b < 6 → Mz a % 3^b = 0 →
    16*3^b ≤ 27*2^(a+b) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
theorem table_eq : ∀ a : ℕ, a < 128 → ∀ b : ℕ, b < 6 → Mz a % 3^b = 0 →
    16*3^b = 27*2^(a+b) → a = 1 ∧ b = 3 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
theorem table_le9 : ∀ a : ℕ, a < 128 → ∀ b : ℕ, b < 6 → Mz a % 3^b = 0 →
    3*2^(a+b) ≤ 4*3^b → (a = 0 ∧ b = 0) ∨ (a = 1 ∧ 1 ≤ b ∧ b ≤ 3) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
theorem table_R : ∀ a : ℕ, a < 128 → ∀ b : ℕ, b < 6 → Mz a % 3^b = 0 →
    ((2:ℤ)^b*(1-2^a) - 10*3^b) % 16 = 0 →
    ((2:ℤ)^b*(Mz a/3^b) - 9*2^127) % 81 = 0 → 3*2^(a+b) ≤ 4*3^b →
    a = 1 ∧ b = 1 := by
  decide +kernel

theorem census_count :
    ((List.range 128).map (fun a =>
      ((List.range 6).filter (fun b => Mz a % 3^b == 0)).length)).sum = 225 := by
  decide +kernel

theorem b_le_five (a b : ℕ) (ha : a < 128) (hd : (3:ℤ)^b ∣ Mz a) : b < 6 := by
  by_contra h; push_neg at h
  have : (729:ℤ) ∣ Mz a :=
    (show (729:ℤ) = 3^6 by norm_num) ▸ (pow_dvd_pow 3 h).trans hd
  exact no_729 a ha (Int.emod_eq_zero_of_dvd this)

/-- The exact census for `a < 128`, stated for every legal `b`: slope `≥ 4`
(`16·3^b ≤ 27·2^(a+b)`), equality only at `(1,3)`, slope `≤ 9` only at
`(0,0) (1,1) (1,2) (1,3)`, and the in-family R screen (slope `≤ 9`, signed
endpoint `≡ 9 mod 16`, ternary endpoint `≡ 8 mod 81`, in integer form) only at
`(1,1)`. -/
theorem census (a b : ℕ) (ha : a < 128) (hd : (3:ℤ)^b ∣ Mz a) :
    16*3^b ≤ 27*2^(a+b) ∧
    (16*3^b = 27*2^(a+b) → a = 1 ∧ b = 3) ∧
    (3*2^(a+b) ≤ 4*3^b → (a = 0 ∧ b = 0) ∨ (a = 1 ∧ 1 ≤ b ∧ b ≤ 3)) ∧
    ((3*2^(a+b) ≤ 4*3^b ∧ ((2:ℤ)^b*(1-2^a) - 10*3^b) % 16 = 0 ∧
        ((2:ℤ)^b*(Mz a/3^b) - 9*2^127) % 81 = 0) → a = 1 ∧ b = 1) := by
  have hb := b_le_five a b ha hd
  have hm := Int.emod_eq_zero_of_dvd hd
  refine ⟨table_slope a ha b hb hm, table_eq a ha b hb hm, table_le9 a ha b hb hm, ?_⟩
  rintro ⟨h1, h2, h3⟩
  exact table_R a ha b hb hm h2 h3 h1

/-- Every legal grouped endpoint, for every `a`, has slope `≥ 4`; in
particular the G screen (slope `≤ 1`, i.e. `27·2^(a+b) ≤ 4·3^b`) is empty. -/
theorem slope_ge_four (a b : ℕ) (hd : (3:ℤ)^b ∣ Mz a) : 16*3^b ≤ 27*2^(a+b) := by
  rcases Nat.lt_or_ge a 128 with ha | ha
  · exact (census a b ha hd).1
  · have := slope_large a b ha hd; omega

theorem no_G (a b : ℕ) (hd : (3:ℤ)^b ∣ Mz a) : ¬ 27*2^(a+b) ≤ 4*3^b := by
  have := slope_ge_four a b hd
  have : 0 < 3^b := by positivity
  omega

#print axioms sparse_member
#print axioms sparse_member_size
#print axioms source_size
#print axioms stays
#print axioms grouped_affine
#print axioms slope_large
#print axioms census
#print axioms census_count
#print axioms slope_ge_four
#print axioms no_G
end CollatzConjecture.SparseExponentialFamily
