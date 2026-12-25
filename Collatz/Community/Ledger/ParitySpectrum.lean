import Mathlib
import Collatz.Community.Ledger.RealPlaceD

/-! # The Collatz parity spectrum is the 2-adic walk `V`: `b_{k,j} = Σ_s V_k(s, j - s)`

`F_k(x) = (-1)^{T^k(x)}` on `ℤ/2^{k+1}` with `T` the shortcut Collatz map (`Tc`, `Fk`), and
`c^{(k)}_l` its Fourier coefficients (`coef`, n-91564f6841). With `b_{k,j} = c^{(k)}_{3^j}` for
`j ∈ ℤ` (`3^j` read 2-adically, `lam`, `bk`):

* `Fk_even`, `Fk_odd`, `Fk_periodic`: `F_{k+1}(2y) = F_k(y)`, `F_{k+1}(2y+1) = F_k(3y+2)`,
  period `2^{k+1}`.
* `coef_succ`: the recursion of n-91564f6841 §1,
  `c^{(k+1)}_l = ½ c^{(k)}_l + ½ e^{-2πi(l-4a)/2^{k+2}} c^{(k)}_a` for `3a ≡ l (mod 2^{k+2})`
  (`sum_affine`: `y ↦ 3y+2` permutes `ℤ/2^{k+1}`).
* `bk_succ`, `bk_zero`: `b_{k+1,j} = ½ b_{k,j} + ½ e(3^{j-1}/2^{k+2}) b_{k,j-1}`, `b_{0,j} = 1`.
* `Vf_top`: the top level of the walk `V` of `RealPlaceD` peels off with phase `3^{j-1}/2^{k+2}`.
* **`bk_eq`** (the bridge identity of n-654253c9bb §1): `b_{k,j} = conj Σ_s V_k(s, j-s)`;
  `norm_bk_le`: `|b_{k,j}| ≤ Σ_s |V_k(s, j-s)|`.

So `RealPlaceD.real_place_D` (hypothesis (D)) is a statement about the actual Fourier spectrum of
the Collatz parity function `x ↦ (-1)^{T^k x}`.
-/


namespace CollatzConjecture.ParitySpectrum
open Real CollatzConjecture.RealPlaceFourier CollatzConjecture.RealPlaceDminus

/-! ### The Collatz parity function and its Fourier coefficients -/

/-- The shortcut Collatz map `T(x) = x/2` (even `x`), `(3x+1)/2` (odd `x`). -/
def Tc (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- `F_k(x) = (-1)^{T^k(x)}`. -/
noncomputable def Fk (k x : ℕ) : ℝ := if (Tc^[k] x) % 2 = 0 then 1 else -1

lemma Fk_even (k y : ℕ) : Fk (k + 1) (2 * y) = Fk k y := by
  have h : Tc (2 * y) = y := by unfold Tc; rw [if_pos (by omega)]; omega
  unfold Fk; rw [Function.iterate_succ_apply, h]

lemma Fk_odd (k y : ℕ) : Fk (k + 1) (2 * y + 1) = Fk k (3 * y + 2) := by
  have h : Tc (2 * y + 1) = 3 * y + 2 := by unfold Tc; rw [if_neg (by omega)]; omega
  unfold Fk; rw [Function.iterate_succ_apply, h]

lemma Fk_periodic : ∀ (k x m : ℕ), Fk k (x + m * 2 ^ (k + 1)) = Fk k x := by
  intro k
  induction k with
  | zero =>
    intro x m
    unfold Fk; simp only [Function.iterate_zero, id]
    rw [show x + m * 2 ^ (0 + 1) = x + 2 * m by ring]
    congr 1; simp [Nat.add_mul_mod_self_left]
  | succ k ih =>
    intro x m
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rw [show 2 * y + m * 2 ^ (k + 1 + 1) = 2 * (y + m * 2 ^ (k + 1)) by ring, Fk_even, Fk_even,
        ih]
    · rw [show 2 * y + 1 + m * 2 ^ (k + 1 + 1) = 2 * (y + m * 2 ^ (k + 1)) + 1 by ring, Fk_odd,
        Fk_odd, show 3 * (y + m * 2 ^ (k + 1)) + 2 = 3 * y + 2 + (3 * m) * 2 ^ (k + 1) by ring, ih]

lemma Fk_mod (k x : ℕ) : Fk k x = Fk k (x % 2 ^ (k + 1)) := by
  conv_lhs => rw [← Nat.mod_add_div x (2 ^ (k + 1))]
  rw [show x % 2 ^ (k + 1) + 2 ^ (k + 1) * (x / 2 ^ (k + 1)) =
    x % 2 ^ (k + 1) + (x / 2 ^ (k + 1)) * 2 ^ (k + 1) by ring, Fk_periodic]

/-- `c^{(k)}_l = 2^{-(k+1)} Σ_{x < 2^{k+1}} F_k(x) e^{-2πi l x / 2^{k+1}}` (n-91564f6841). -/
noncomputable def coef (k : ℕ) (l : ℤ) : ℂ :=
  (1 / 2 ^ (k + 1) : ℂ) * ∑ x ∈ Finset.range (2 ^ (k + 1)),
    (Fk k x : ℂ) * ce ((l : ℝ) * x / 2 ^ (k + 1))

lemma ce_congr {N : ℕ} {u v : ℤ} (h : ((N : ℕ) : ℤ) ∣ u - v) (x : ℕ) (hN : (N : ℝ) ≠ 0) :
    ce ((u : ℝ) * x / N) = ce ((v : ℝ) * x / N) := by
  obtain ⟨q, hq⟩ := h
  have : (u : ℝ) * x / N = (v : ℝ) * x / N + ((q * x : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hq; push_cast at this ⊢
    have hu : (u : ℝ) = v + N * q := by linarith
    rw [hu]; field_simp <;> ring
  rw [this, ce_add, ce_int, mul_one]

lemma coef_congr (k : ℕ) {l l' : ℤ} (h : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ l - l') : coef k l = coef k l' := by
  unfold coef
  have hx : ∀ x ∈ Finset.range (2 ^ (k + 1)), (Fk k x : ℂ) * ce ((l : ℝ) * x / 2 ^ (k + 1)) =
      (Fk k x : ℂ) * ce ((l' : ℝ) * x / 2 ^ (k + 1)) := by
    intro x _
    have := ce_congr h x (by positivity)
    push_cast at this
    rw [this]
  rw [Finset.sum_congr rfl hx]

lemma sum_range_two_mul (f : ℕ → ℂ) : ∀ n : ℕ,
    ∑ x ∈ Finset.range (2 * n), f x = ∑ y ∈ Finset.range n, (f (2 * y) + f (2 * y + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- `y ↦ (3y + 2) mod N` permutes `{0, …, N-1}` for `N = 2^{k+1}`. -/
lemma sum_affine (k : ℕ) (G : ℕ → ℂ) :
    ∑ y ∈ Finset.range (2 ^ (k + 1)), G ((3 * y + 2) % 2 ^ (k + 1)) =
      ∑ w ∈ Finset.range (2 ^ (k + 1)), G w := by
  set N := 2 ^ (k + 1) with hN
  haveI : NeZero N := ⟨by positivity⟩
  set ι : ZMod N := (((u3 (k + 1))⁻¹ : (ZMod (2 ^ (k + 1)))ˣ) : ZMod (2 ^ (k + 1))) with hι
  have h3ι : (3 : ZMod N) * ι = 1 := by
    rw [hι, ← u3_coe (k + 1), ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine Finset.sum_nbij' (fun y => (3 * y + 2) % N) (fun w => (((w : ZMod N) - 2) * ι).val)
    (fun y _ => by simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio]; exact Nat.mod_lt _ (by positivity))
    (fun w _ => by simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio]; exact ZMod.val_lt _) ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio] at hy
    have : (((((3 * y + 2) % N : ℕ) : ZMod N) - 2) * ι) = (y : ZMod N) := by
      rw [ZMod.natCast_mod]; push_cast
      linear_combination (y : ZMod N) * h3ι
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hy]
  · intro w hw
    simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio] at hw
    rw [← ZMod.val_natCast]
    have : ((3 * (((w : ZMod N) - 2) * ι).val + 2 : ℕ) : ZMod N) = (w : ZMod N) := by
      push_cast; rw [ZMod.natCast_zmod_val]
      linear_combination ((w : ZMod N) - 2) * h3ι
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hw]

/-- **The recursion of n-91564f6841 §1.** If `3a ≡ l (mod 2^{k+2})`, then
`c^{(k+1)}_l = ½ c^{(k)}_l + ½ e^{-2πi(l-4a)/2^{k+2}} c^{(k)}_a`. -/
theorem coef_succ (k : ℕ) (l a : ℤ) (h : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ l - 3 * a) :
    coef (k + 1) l = (1 / 2 : ℂ) * coef k l +
      (1 / 2 : ℂ) * (ce (((l - 4 * a : ℤ) : ℝ) / 2 ^ (k + 2)) * coef k a) := by
  set N := 2 ^ (k + 1) with hN
  have hN0 : (0 : ℝ) < N := by positivity
  unfold coef
  rw [show 2 ^ (k + 1 + 1) = 2 * N by rw [hN]; ring, sum_range_two_mul, Finset.sum_add_distrib]
  -- even part
  have hev : ∀ y ∈ Finset.range N, (Fk (k + 1) (2 * y) : ℂ) * ce ((l : ℝ) * ((2 * y : ℕ) : ℝ) / 2 ^ (k + 1 + 1)) =
      (Fk k y : ℂ) * ce ((l : ℝ) * y / 2 ^ (k + 1)) := by
    intro y _
    rw [Fk_even]; congr 2; push_cast; rw [pow_succ]; field_simp <;> ring
  -- odd part
  have hod : ∀ y ∈ Finset.range N, (Fk (k + 1) (2 * y + 1) : ℂ) *
      ce ((l : ℝ) * ((2 * y + 1 : ℕ) : ℝ) / 2 ^ (k + 1 + 1)) =
      ce (((l - 4 * a : ℤ) : ℝ) / 2 ^ (k + 2)) *
        ((Fk k ((3 * y + 2) % N) : ℂ) * ce ((a : ℝ) * (((3 * y + 2) % N : ℕ) : ℝ) / 2 ^ (k + 1))) := by
    intro y _
    rw [Fk_odd, Fk_mod k (3 * y + 2)]
    rw [mul_left_comm]
    congr 1
    rw [← ce_add]
    -- `l(2y+1)/2^{k+2} ≡ (l-4a)/2^{k+2} + a·w/2^{k+1}` modulo 1
    obtain ⟨q, hq⟩ := h
    set w := (3 * y + 2) % N with hw
    have hwd : (3 * y + 2 : ℤ) = w + N * ((3 * y + 2) / N : ℕ) := by
      have := Nat.mod_add_div (3 * y + 2) N; rw [← hw] at this; exact_mod_cast this.symm
    set r : ℕ := (3 * y + 2) / N
    set P : ℝ := (2 : ℝ) ^ (k + 1) with hP
    have hP0 : P ≠ 0 := by positivity
    have e1 := congrArg (fun z : ℤ => (z : ℝ)) hq
    have e2 := congrArg (fun z : ℤ => (z : ℝ)) hwd
    push_cast at e1 e2
    rw [hN] at e2
    push_cast at e2
    have hp2 : (2 : ℝ) ^ (k + 2) = 2 * P := by rw [hP]; ring
    rw [hp2] at e1
    have goal' : (l : ℝ) * (2 * y + 1) = (l - 4 * a) + 2 * a * w + 2 * P * (2 * q * y + a * r) := by
      linear_combination (2 * (y : ℝ)) * e1 + (2 * (a : ℝ)) * e2
    have key : (l : ℝ) * ((2 * y + 1 : ℕ) : ℝ) / 2 ^ (k + 1 + 1) =
        ((l - 4 * a : ℤ) : ℝ) / 2 ^ (k + 2) + (a : ℝ) * (w : ℝ) / 2 ^ (k + 1) +
          ((2 * q * y + a * r : ℤ) : ℝ) := by
      have hsum : ((l : ℝ) - 4 * a) / (2 * P) + (a : ℝ) * w / P + (2 * q * y + a * r) =
          ((l - 4 * a) + 2 * a * w + 2 * P * (2 * q * y + a * r)) / (2 * P) := by
        field_simp <;> ring
      push_cast
      rw [show k + 1 + 1 = k + 2 by ring, hp2, ← hP, hsum, ← goal']
    rw [key, ce_add, ce_int, mul_one]
  rw [Finset.sum_congr rfl hev, Finset.sum_congr rfl hod, ← Finset.mul_sum,
    sum_affine k (fun w => (Fk k w : ℂ) * ce ((a : ℝ) * (w : ℝ) / 2 ^ (k + 1)))]
  rw [hN]; push_cast; ring

/-! ### Peeling the top level of `V` -/

/-- The top level of `Vf (L+1) d e`: a pass there has `s - 1` passes below, so phase
`3^{e+s-1}/2^{d+L+1}`. -/
theorem Vf_top : ∀ (L d : ℕ) (e s : ℤ), Vf (L + 1) d e s = (1 / 2 : ℂ) * Vf L d e s +
    (1 / 2 : ℂ) * (ce (ph (e + s - 1) (d + L + 1)) * Vf L d e (s - 1)) := by
  intro L
  induction L with
  | zero =>
    intro d e s
    simp only [Vf]
    by_cases h1 : s = 1
    · subst h1; simp
    · simp [h1, show s - 1 ≠ 0 by omega]
  | succ L ih =>
    intro d e s
    rw [Vf, ih (d + 1) e s, ih (d + 1) (e + 1) (s - 1)]
    conv_rhs => rw [Vf, Vf]
    rw [show e + 1 + (s - 1) - 1 = e + s - 1 by ring, show d + 1 + L + 1 = d + (L + 1) + 1 by ring,
      show s - 1 - 1 = s - 1 - 1 by rfl]
    ring

/-! ### The bridge `b_{k,j} = Σ_s V_k(s, j - s)` -/

/-- `3^j mod 2^d` as an integer (`j : ℤ`, 2-adic). -/
noncomputable def lam (j : ℤ) (d : ℕ) : ℤ := (((u3 d ^ j : (ZMod (2 ^ d))ˣ) : ZMod (2 ^ d)).val : ℤ)

/-- `b_{k,j} = c^{(k)}_{3^j}`. -/
noncomputable def bk (k : ℕ) (j : ℤ) : ℂ := coef k (lam j (k + 1))

lemma lam_cast (j : ℤ) (d : ℕ) :
    ((lam j d : ℤ) : ZMod (2 ^ d)) = ((u3 d ^ j : (ZMod (2 ^ d))ˣ) : ZMod (2 ^ d)) := by
  haveI : NeZero (2 ^ d) := ⟨by positivity⟩
  unfold lam; push_cast; exact ZMod.natCast_zmod_val _

lemma lam_three (j : ℤ) (d : ℕ) : ((2 ^ d : ℕ) : ℤ) ∣ lam j d - 3 * lam (j - 1) d := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  rw [lam_cast, lam_cast, ← u3_coe d, ← Units.val_mul, ← zpow_one_add, show 1 + (j - 1) = j by ring,
    sub_self]

lemma lam_succ (j : ℤ) (d : ℕ) : ((2 ^ d : ℕ) : ℤ) ∣ lam j (d + 1) - lam j d := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  have hdvd : 2 ^ d ∣ 2 ^ (d + 1) := pow_dvd_pow 2 (Nat.le_succ d)
  set f := ZMod.castHom hdvd (ZMod (2 ^ d))
  have hmap : Units.map (f : ZMod (2 ^ (d + 1)) →* ZMod (2 ^ d)) (u3 (d + 1)) = u3 d := by
    ext; simp only [Units.coe_map, u3_coe, MonoidHom.coe_coe]; exact map_ofNat f 3
  have h1 : ((lam j (d + 1) : ℤ) : ZMod (2 ^ d)) = f ((u3 (d + 1) ^ j : (ZMod (2 ^ (d + 1)))ˣ) : ZMod (2 ^ (d + 1))) := by
    rw [← lam_cast, map_intCast]
  rw [h1, lam_cast, ← hmap, ← map_zpow, Units.coe_map, MonoidHom.coe_coe, sub_self]

lemma ph_eq_lam (j : ℤ) (d : ℕ) : ph j d = (lam j d : ℝ) / 2 ^ d := by
  unfold ph lam; push_cast; rfl

theorem bk_succ (k : ℕ) (j : ℤ) : bk (k + 1) j =
    (1 / 2 : ℂ) * bk k j + (1 / 2 : ℂ) * (ce (-ph (j - 1) (k + 2)) * bk k (j - 1)) := by
  unfold bk
  rw [coef_succ k (lam j (k + 1 + 1)) (lam (j - 1) (k + 2)) (by simpa using lam_three j (k + 2))]
  rw [coef_congr k (lam_succ j (k + 1)), coef_congr k (lam_succ (j - 1) (k + 1))]
  congr 3
  -- `(l - 4a)/2^{k+2} ≡ -a/2^{k+2}` modulo 1, since `l ≡ 3a`
  obtain ⟨q, hq⟩ := lam_three j (k + 2)
  rw [ph_eq_lam]
  have : (((lam j (k + 1 + 1) - 4 * lam (j - 1) (k + 2) : ℤ) : ℝ)) / 2 ^ (k + 2) =
      -((lam (j - 1) (k + 2) : ℝ) / 2 ^ (k + 2)) + (q : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hq
    push_cast at this ⊢
    rw [show k + 1 + 1 = k + 2 by ring]
    have hl : (lam j (k + 2) : ℝ) = 3 * lam (j - 1) (k + 2) + 2 ^ (k + 2) * q := by linarith
    rw [hl]; field_simp <;> ring
  rw [this, ce_add, ce_int, mul_one]

lemma ce_half_odd (l : ℤ) (h : l % 2 = 1) : ce ((l : ℝ) * 1 / 2 ^ (0 + 1)) = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = 2 * m + 1 := ⟨l / 2, by omega⟩
  have : ((2 * m + 1 : ℤ) : ℝ) * 1 / 2 ^ (0 + 1) = 1 / 2 + ((m : ℤ) : ℝ) := by push_cast; ring
  rw [this, ce_add, ce_int, mul_one]
  unfold ce
  rw [show (-((2 * π * (1 / 2) : ℝ) : ℂ)) * Complex.I = -(π * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem bk_zero (j : ℤ) : bk 0 j = 1 := by
  unfold bk coef
  have hodd : lam j (0 + 1) % 2 = 1 := by
    have h := lam_cast j 1
    have hu : ((u3 1 ^ j : (ZMod (2 ^ 1))ˣ) : ZMod (2 ^ 1)) = 1 := by
      have : ∀ x : (ZMod 2)ˣ, x = 1 := fun x => Subsingleton.elim x 1
      rw [this (u3 1 ^ j)]; rfl
    rw [hu] at h
    have h2 : ((lam j 1 - 1 : ℤ) : ZMod (2 ^ 1)) = 0 := by push_cast; rw [h]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have h2' : (2 : ℤ) ∣ lam j 1 - 1 := by simpa using h2
    show lam j 1 % 2 = 1
    omega
  rw [show (2 : ℕ) ^ (0 + 1) = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
  have hF0 : Fk 0 0 = 1 := by simp [Fk]
  have hF1 : Fk 0 1 = -1 := by simp [Fk]
  rw [hF0, hF1]
  push_cast
  rw [ce_half_odd _ hodd]
  simp [ce] <;> norm_num

/-- `B_k(j) = Σ_s V_k(s, j - s)`. -/
noncomputable def Bk (k : ℕ) (j : ℤ) : ℂ := ∑' s : ℤ, V k (j - s) s

lemma V_summable (k : ℕ) (j : ℤ) : Summable fun s : ℤ => V k (j - s) s :=
  summable_of_ne_finset_zero (s := Finset.Icc 0 (k : ℤ)) fun s hs => by
    rw [Finset.mem_Icc] at hs
    exact Vf_supp k 1 _ s (by omega)

theorem Bk_succ (k : ℕ) (j : ℤ) : Bk (k + 1) j =
    (1 / 2 : ℂ) * Bk k j + (1 / 2 : ℂ) * (ce (ph (j - 1) (k + 2)) * Bk k (j - 1)) := by
  unfold Bk V
  have hterm : ∀ s : ℤ, Vf (k + 1) 1 (j - s) s = (1 / 2 : ℂ) * Vf k 1 (j - s) s +
      (1 / 2 : ℂ) * ce (ph (j - 1) (k + 2)) * Vf k 1 (j - 1 - (s - 1)) (s - 1) := by
    intro s
    rw [Vf_top, show j - s + s - 1 = j - 1 by ring, show 1 + k + 1 = k + 2 by ring,
      show j - 1 - (s - 1) = j - s by ring]; ring
  simp_rw [hterm]
  have h1 : Summable fun s : ℤ => Vf k 1 (j - s) s := V_summable k j
  have h2 : Summable fun s : ℤ => Vf k 1 (j - 1 - (s - 1)) (s - 1) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 ((k : ℤ) + 1)) fun s hs => by
      rw [Finset.mem_Icc] at hs
      exact Vf_supp k 1 _ (s - 1) (by omega)
  have e := (Equiv.subRight (1 : ℤ)).tsum_eq (fun s => Vf k 1 (j - 1 - s) s)
  simp only [Equiv.subRight_apply] at e
  rw [Summable.tsum_add (h1.mul_left _) (h2.mul_left _), tsum_mul_left, tsum_mul_left, e]
  ring

theorem Bk_zero (j : ℤ) : Bk 0 j = 1 := by
  unfold Bk V
  have : (fun s : ℤ => Vf 0 1 (j - s) s) = fun s => if s = 0 then 1 else 0 := by
    funext s; simp [Vf]
  rw [this, tsum_ite_eq]

lemma conj_ce (x : ℝ) : (starRingEnd ℂ) (ce x) = ce (-x) := by
  unfold ce; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma conj_half : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
  rw [map_div₀, map_one, map_ofNat]

/-- **The bridge identity of n-654253c9bb §1.** The coefficient of the Collatz parity function
`F_k(x) = (-1)^{T^k(x)}` at frequency `3^j` (2-adic, `j ∈ ℤ`) is
`b_{k,j} = Σ_s V_k(s, j - s)` (the complex conjugate in the conventions of `V`). -/
theorem bk_eq : ∀ (k : ℕ) (j : ℤ), bk k j = (starRingEnd ℂ) (Bk k j) := by
  intro k
  induction k with
  | zero => intro j; rw [bk_zero, Bk_zero, map_one]
  | succ k ih =>
    intro j
    rw [bk_succ, Bk_succ, ih j, ih (j - 1)]
    simp only [map_add, map_mul, conj_ce, conj_half]

/-- Hence `|b_{k,j}| ≤ Σ_{s} |V_k(s, j - s)|`. -/
theorem norm_bk_le (k : ℕ) (j : ℤ) : ‖bk k j‖ ≤ ∑' s : ℤ, ‖V k (j - s) s‖ := by
  rw [bk_eq, Complex.norm_conj]
  unfold Bk V
  exact norm_tsum_le_tsum_norm (summable_of_ne_finset_zero (s := Finset.Icc 0 (k : ℤ)) fun s hs => by
    rw [Finset.mem_Icc] at hs; rw [Vf_supp k 1 _ s (by omega), norm_zero])

end CollatzConjecture.ParitySpectrum
