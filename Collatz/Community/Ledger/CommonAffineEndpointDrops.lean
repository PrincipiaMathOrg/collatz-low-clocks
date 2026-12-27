import Collatz.Community.Ledger.SparseRequestUniformGaps

/-!
# A common affine endpoint forces simultaneous drops

Deterministic step from note n-0850d8cc68: if every source
`a i + 2^(h i + j) * v i * u` has the same affine shortcut endpoint
`C + W * u` after `h i + j` steps, with `W` odd, then some
`u ∈ [2^m, 2^(m+1))` makes the common endpoint divisible by `2^m`.
The next `m` steps therefore all halve, so each source has at most
`h i + j` odd steps among its first `h i + j + m` steps, and
`SparseRequestUniformGaps.drops_size` applies to every source at once.
No coalescence or probability estimate is formalized here.
-/

namespace CollatzConjecture.CommonAffineEndpointDrops

open SparseRequestUniformGaps TriplingOneFamilySparseRequests

local notation "T" => CollatzConjecture.shortcutStep

theorem oddCount_add : ∀ p m x,
    oddCount (p + m) x = oddCount p x + oddCount m (T^[p] x)
  | 0, m, x => by simp [oddCount]
  | p + 1, m, x => by
      rw [show p + 1 + m = (p + m) + 1 from by ring]
      simp only [oddCount, Function.iterate_succ_apply]
      rw [oddCount_add p m (T x)]
      omega

theorem oddCount_eq_zero_of_dvd : ∀ m y, 2^m ∣ y → oddCount m y = 0
  | 0, y, _ => rfl
  | m + 1, y, hy => by
      obtain ⟨k, rfl⟩ := hy
      have he : Even (2^(m+1) * k) := by
        use 2^m * k; ring
      have hT : T (2^(m+1) * k) = 2^m * k := by
        have h2 := T_even he
        have e : 2^(m+1) * k = 2 * (2^m * k) := by ring
        omega
      simp only [oddCount, he, ↓reduceIte, hT]
      simpa using oddCount_eq_zero_of_dvd m (2^m * k) ⟨k, rfl⟩

theorem exists_u_dvd {m C W : ℕ} (hW : Odd W) :
    ∃ u, 2^m ≤ u ∧ u < 2^(m+1) ∧ 2^m ∣ C + W * u := by
  haveI : NeZero (2^m) := ⟨pow_ne_zero m (by norm_num)⟩
  have hcop : Nat.Coprime W (2^m) := (coprime_two_pow_of_odd m hW).symm
  have hunit : IsUnit (W : ZMod (2^m)) :=
    (ZMod.isUnit_iff_coprime W (2^m)).mpr hcop
  obtain ⟨w, hw⟩ := hunit
  set r := (-(C : ZMod (2^m)) * (↑w⁻¹ : ZMod (2^m))).val with hr
  refine ⟨2^m + r, Nat.le_add_right _ _, ?_, ?_⟩
  · have hrlt : r < 2^m := ZMod.val_lt _
    have : 2^(m+1) = 2^m + 2^m := by ring
    omega
  · have hcast : ((C + W * (2^m + r) : ℕ) : ZMod (2^m)) = 0 := by
      push_cast
      have hmod : ((2^m : ℕ) : ZMod (2^m)) = 0 := ZMod.natCast_self _
      push_cast at hmod
      have hrval : (r : ZMod (2^m)) = -(C : ZMod (2^m)) * (↑w⁻¹ : ZMod (2^m)) := by
        rw [hr, ZMod.natCast_val, ZMod.cast_id]
      rw [hmod, hrval, ← hw]
      have hww : (↑w : ZMod (2^m)) * (↑w⁻¹ : ZMod (2^m)) = 1 := Units.mul_inv w
      linear_combination -(C : ZMod (2^m)) * hww
    have hv := congrArg ZMod.val hcast
    simp only [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv

theorem exists_u_drops {ι : Type*} (a h v : ι → ℕ) (j H m C W : ℕ)
    (ha : ∀ i, 1 ≤ a i) (hv : ∀ i, Odd (v i)) (hh : ∀ i, h i ≤ H)
    (hW : Odd W)
    (hend : ∀ i u, T^[h i + j] (a i + 2^(h i + j) * v i * u) = C + W * u)
    (hp : 2 * 3^(H + j) ≤ 2^(H + j + m)) :
    ∃ u, 2^m ≤ u ∧ u < 2^(m+1) ∧
      ∀ i, drops (a i + 2^(h i + j) * v i * u)
        (Nat.size (a i + 2^(h i + j) * v i * u))
        (a i + 2^(h i + j) * v i * u) = true := by
  obtain ⟨u, hu1, hu2, hdu⟩ := exists_u_dvd (m := m) (C := C) hW
  refine ⟨u, hu1, hu2, fun i => ?_⟩
  apply drops_size (N := h i + j + m)
  · have hv1 : 1 ≤ v i := (hv i).pos
    calc 2^(h i + j + m) = 2^(h i + j) * 2^m := by rw [pow_add]
      _ ≤ 2^(h i + j) * (v i * u) := by
          apply Nat.mul_le_mul_left
          calc 2^m = 1 * 2^m := (one_mul _).symm
            _ ≤ v i * u := Nat.mul_le_mul hv1 hu1
      _ ≤ a i + 2^(h i + j) * v i * u := by
          have e : 2^(h i + j) * (v i * u) = 2^(h i + j) * v i * u := by ring
          omega
  · have hoc : oddCount (h i + j + m) (a i + 2^(h i + j) * v i * u) ≤ h i + j := by
      rw [show h i + j + m = (h i + j) + m from rfl, oddCount_add, hend i u,
        oddCount_eq_zero_of_dvd m (C + W * u) hdu, add_zero]
      exact oddCount_le _ _
    calc 2 * 3^(oddCount (h i + j + m) (a i + 2^(h i + j) * v i * u))
        ≤ 2 * 3^(h i + j) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hoc)
      _ ≤ 2^(h i + j + m) := by
          have := pow_shift (h := h i) (H := H) (b := j) (m := j + m) (hh i) (by
            have e1 : H + (j + m) = H + j + m := by ring
            rwa [e1])
          have e2 : h i + (j + m) = h i + j + m := by ring
          rwa [e2] at this

#print axioms exists_u_drops

end CollatzConjecture.CommonAffineEndpointDrops
