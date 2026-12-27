import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.ZMod.Basic

/-! Steering lemma for affine arms (n-b38a176968), semantic core.
Arms `a + u r`, `b + w r` with `u, w` odd and `9 ∣ u, 9 ∣ w`. Pair-step `i` at `r` is good when
neither `T^(2i) (a+ur)` nor `T^(2i) (b+wr)` is `3 mod 4`. `Steer a u b w R j px`: for every
`r ≡ R (mod 64)` the first `⌈j/2⌉` pair-steps are good and `T^j` of the chosen arm is `1 mod 9`.
`steering_of_cells` reduces `∃ R < 64, ∃ j ≤ 6, ∃ px, Steer ...` to the finite Boolean checks
`cellOK ra rb` (all `ra rb < 9`), proved by kernel computation in the slice files. -/
namespace CollatzConjecture.ModNineSteering
open Function

def st (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem st_eq : st = shortcutStep := by
  funext x
  simp only [st, shortcutStep, Nat.even_iff]

def goodAt (z i : ℕ) : Bool := (st^[2*i] z) % 4 != 3
def okAt (zx zy j : ℕ) (px : Bool) : Bool :=
  (Nat.all ((j+1)/2) fun i _ => goodAt zx i && goodAt zy i) &&
    ((st^[j] (if px then zx else zy)) % 9 == 1)
def winAt (zx zy : ℕ) : Bool := Nat.any 7 fun j _ => okAt zx zy j true || okAt zx zy j false
def crt (r X : ℕ) : ℕ := X + 64 * ((r + 9 - X % 9) % 9)
/-- One `(a mod 9, b mod 9)` cell: every odd `k` and every `c` mod 64 admit a winning digit `X`. -/
def cellOK (ra rb : ℕ) : Bool :=
  Nat.all 32 fun k' _ => Nat.all 64 fun c _ =>
    Nat.any 64 fun X _ => winAt (crt ra X) (crt rb ((c + (2*k'+1)*X) % 64))

theorem all_true : ∀ (n : ℕ) (f : ℕ → Bool), Nat.all n (fun i _ => f i) = true → ∀ i < n, f i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n+1, f, h, i, hi => by
    rw [Nat.all_succ, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact all_true n f h.1 i hi
    · exact h.2

theorem any_true : ∀ (n : ℕ) (f : ℕ → Bool), Nat.any n (fun i _ => f i) = true → ∃ i < n, f i = true
  | 0, _, h => by simp at h
  | n+1, f, h => by
    rw [Nat.any_succ, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := any_true n f h
      exact ⟨i, by omega, e⟩
    · exact ⟨n, by omega, h⟩

/-- The steering property at index `R`, clock `j`, chosen arm `px` (`true`: `a + u r`). -/
def Steer (a u b w R j : ℕ) (px : Bool) : Prop :=
  ∀ r, r % 64 = R →
    (∀ i < (j+1)/2, (shortcutStep^[2*i] (a+u*r)) % 4 ≠ 3 ∧ (shortcutStep^[2*i] (b+w*r)) % 4 ≠ 3) ∧
    (shortcutStep^[j] (if px then a+u*r else b+w*r)) % 9 = 1

theorem mod4_inv {i : ℕ} (hi : i ≤ 2) (z m : ℕ) :
    (shortcutStep^[2*i] (z + 64*m)) % 4 = (shortcutStep^[2*i] z) % 4 := by
  have e : z + 64*m = z + 2^(2*i) * (4 * (2^(4-2*i) * m)) := by
    have : 64 = 2^(2*i) * (4 * 2^(4-2*i)) := by interval_cases i <;> norm_num
    rw [this]; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutSlope (2*i) z * (4 * (2^(4-2*i) * m)) = 4 * (shortcutSlope (2*i) z * (2^(4-2*i) * m))
      by ring, Nat.add_mul_mod_self_left]

theorem mod9_inv {j : ℕ} (hj : j ≤ 6) (z m : ℕ) :
    (shortcutStep^[j] (z + 576*m)) % 9 = (shortcutStep^[j] z) % 9 := by
  have e : z + 576*m = z + 2^j * (9 * (2^(6-j) * m)) := by
    have : 576 = 2^j * (9 * 2^(6-j)) := by
      rw [show 2^j * (9 * 2^(6-j)) = 9 * (2^j * 2^(6-j)) by ring, ← pow_add,
        show j + (6-j) = 6 by omega]; rfl
    rw [this]; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutSlope j z * (9 * (2^(6-j) * m)) = 9 * (shortcutSlope j z * (2^(6-j) * m)) by ring,
    Nat.add_mul_mod_self_left]

theorem crt_spec : ∀ z < 576, crt (z % 9) (z % 64) = z := by decide +kernel

/-- A winning Boolean certificate at the residues of index `R` gives `Steer`. -/
theorem steer_of_ok {a u b w R j : ℕ} {px : Bool} (h9u : 9 ∣ u) (h9w : 9 ∣ w) (hj : j ≤ 6)
    (ok : okAt ((a+u*R) % 576) ((b+w*R) % 576) j px = true) : Steer a u b w R j px := by
  intro r hr
  obtain ⟨u', rfl⟩ := h9u
  obtain ⟨w', rfl⟩ := h9w
  have hrR : r = R + 64 * (r / 64) := by have := Nat.mod_add_div r 64; omega
  have sx : a + 9*u'*r = (a + 9*u'*R) % 576 + 576 * ((a + 9*u'*R) / 576 + u' * (r/64)) := by
    have := Nat.mod_add_div (a + 9*u'*R) 576
    conv_lhs => rw [hrR]
    nlinarith
  have sy : b + 9*w'*r = (b + 9*w'*R) % 576 + 576 * ((b + 9*w'*R) / 576 + w' * (r/64)) := by
    have := Nat.mod_add_div (b + 9*w'*R) 576
    conv_lhs => rw [hrR]
    nlinarith
  simp only [okAt, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨goods', hit⟩ := ok
  have goods := all_true _ _ goods'
  rw [st_eq] at hit
  refine ⟨fun i hi => ?_, ?_⟩
  · have g := goods i hi
    simp only [goodAt, Bool.and_eq_true, bne_iff_ne, ne_eq, st_eq] at g
    have hi2 : i ≤ 2 := by omega
    rw [sx, sy, show ∀ x y : ℕ, x + 576*y = x + 64*(9*y) from fun x y => by ring,
      show ∀ x y : ℕ, x + 576*y = x + 64*(9*y) from fun x y => by ring,
      mod4_inv hi2, mod4_inv hi2]
    exact g
  · cases px
    · simp only [Bool.false_eq_true, if_false] at hit ⊢
      rw [sy, mod9_inv hj]; exact hit
    · simp only [if_true] at hit ⊢
      rw [sx, mod9_inv hj]; exact hit

theorem unit16 : ∀ x : ZMod 64, x.val % 2 = 1 → x^16 = 1 := by decide

/-- The steering lemma, given the 81 finite cells. -/
theorem steering_of_cells (cells : ∀ ra < 9, ∀ rb < 9, cellOK ra rb = true)
    {a u b w : ℕ} (hu : u % 2 = 1) (hw : w % 2 = 1) (h9u : 9 ∣ u) (h9w : 9 ∣ w) :
    ∃ R < 64, ∃ j ≤ 6, ∃ px, Steer a u b w R j px := by
  set K : ZMod 64 := (w : ZMod 64) * (u : ZMod 64)^15 with hK
  set C : ZMod 64 := (b : ZMod 64) - K * (a : ZMod 64) with hC
  have Kodd : K.val % 2 = 1 := by
    have e : K = ((w * u^15 : ℕ) : ZMod 64) := by rw [hK]; push_cast; rfl
    rw [e, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 64), Nat.mul_mod, Nat.pow_mod,
      hu, hw]
  have cell := cells (a % 9) (Nat.mod_lt _ (by norm_num)) (b % 9) (Nat.mod_lt _ (by norm_num))
  simp only [cellOK] at cell
  have c1 := all_true _ _ cell (K.val / 2) (by have := ZMod.val_lt K; omega)
  have c2 := all_true _ _ c1 C.val (ZMod.val_lt C)
  obtain ⟨X, hX, win⟩ := any_true _ _ c2
  rw [show 2 * (K.val / 2) + 1 = K.val by omega] at win
  set R := (((X : ZMod 64) - a) * (u : ZMod 64)^15).val with hR
  have u16 : (u : ZMod 64)^16 = 1 := unit16 _ (by rw [ZMod.val_natCast]; omega)
  have castR : ((R : ℕ) : ZMod 64) = ((X : ZMod 64) - a) * (u : ZMod 64)^15 := ZMod.natCast_zmod_val _
  have ex : (a + u*R) % 64 = X := by
    have : ((a + u*R : ℕ) : ZMod 64) = (X : ZMod 64) := by
      push_cast; rw [castR]
      linear_combination ((X : ZMod 64) - a) * u16
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [this]; exact Nat.mod_eq_of_lt hX
  have ey : (b + w*R) % 64 = (C.val + K.val * X) % 64 := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast; rw [castR, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hC, hK]
    ring
  have zx : (a + u*R) % 576 = crt (a % 9) X := by
    have h := crt_spec ((a + u*R) % 576) (Nat.mod_lt _ (by norm_num))
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 9 ∣ 576), Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 576),
      ex] at h
    have m9 : (a + u*R) % 9 = a % 9 := by
      obtain ⟨u', rfl⟩ := h9u
      rw [show a + 9*u'*R = a + 9*(u'*R) by ring, Nat.add_mul_mod_self_left]
    rw [m9] at h; exact h.symm
  have zy : (b + w*R) % 576 = crt (b % 9) ((C.val + K.val * X) % 64) := by
    have h := crt_spec ((b + w*R) % 576) (Nat.mod_lt _ (by norm_num))
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 9 ∣ 576), Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 576),
      ey] at h
    have m9 : (b + w*R) % 9 = b % 9 := by
      obtain ⟨w', rfl⟩ := h9w
      rw [show b + 9*w'*R = b + 9*(w'*R) by ring, Nat.add_mul_mod_self_left]
    rw [m9] at h; exact h.symm
  rw [← zx, ← zy] at win
  simp only [winAt] at win
  obtain ⟨j, hj, hit'⟩ := any_true _ _ win
  rw [Bool.or_eq_true] at hit'
  have hit := hit'
  refine ⟨R, ZMod.val_lt _, j, by omega, ?_⟩
  rcases hit with h | h
  · exact ⟨true, steer_of_ok h9u h9w (by omega) h⟩
  · exact ⟨false, steer_of_ok h9u h9w (by omega) h⟩

#print axioms steering_of_cells
end CollatzConjecture.ModNineSteering
