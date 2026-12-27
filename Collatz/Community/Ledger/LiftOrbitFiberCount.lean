import Mathlib
import Collatz.Community.Ledger.LiftOrbitTstarCoset

/-!
# Equal-frequency fibres of the lift orbit

Part `lean-bc8c64ef760b`, the averaging corollary of `LiftOrbitTstarCoset`.

For `nu0 = 2^s * u` with `u` odd and `s ≤ j`, the lift orbit
`m ↦ tstarOrbit j t0 nu0 m` (`m < 2^j`) hits every point of the coset
`t0 + 2^s * ZMod (2^j)` exactly `2^s` times and every other point `0` times.

* `tstarOrbit_eq_iff_modEq`: the exact fibre: `tstarOrbit … m = t0 + 2^s k` iff
  `m ≡ w [MOD 2^(j-s)]`, where `w = (-(k * (c u)⁻¹)).val`.
* `card_fiber_range`, `card_fiber_fin`: fibre cardinality `2^s` (on `range (2^j)` and on
  `Fin (2^j)`).
* `card_fiber_of_not_mem`: points off the coset have empty fibre.
* `sum_fiber_eq` (averaging form): for any `F : ZMod (2^j) → R`,
  `∑_{m < 2^j} F (t*(m)) = 2^s * ∑_{k < 2^(j-s)} F (t0 + 2^s k)`.

`s < j` in the source is relaxed to `s ≤ j` (at `s = j` the coset is `{t0}`).
-/

namespace CollatzConjecture.LiftOrbitFiberCount

open Finset CollatzConjecture.LiftOrbitTstarCoset

/-- `2^s * z = 0` in `ZMod (2^j)` iff `2^(j-s) ∣ z`, for `s ≤ j`. -/
theorem two_pow_mul_intCast_eq_zero_iff {j s : ℕ} (hs : s ≤ j) (z : ℤ) :
    (2 : ZMod (2 ^ j)) ^ s * (z : ZMod (2 ^ j)) = 0 ↔ (2 : ℤ) ^ (j - s) ∣ z := by
  have hcast : (2 : ZMod (2 ^ j)) ^ s * (z : ZMod (2 ^ j))
      = (((2 : ℤ) ^ s * z : ℤ) : ZMod (2 ^ j)) := by push_cast; ring
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hj : (((2 ^ j : ℕ)) : ℤ) = (2 : ℤ) ^ s * 2 ^ (j - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]; push_cast; ring
  rw [hj]
  exact mul_dvd_mul_iff_left (pow_ne_zero s two_ne_zero)

/-- The unit `c * u` of `ZMod (2^j)` (`c = liftC` odd, `u` odd). -/
def stepUnit (j u : ℕ) (hu : Odd u) : (ZMod (2 ^ j))ˣ :=
  ZMod.unitOfCoprime (liftC * u)
    ((Nat.coprime_two_right.mpr (liftC_odd.mul hu)).pow_right j)

theorem stepUnit_val (j u : ℕ) (hu : Odd u) :
    ((stepUnit j u hu : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))
      = (liftC : ZMod (2 ^ j)) * (u : ZMod (2 ^ j)) := by
  simp [stepUnit]

/-- The base residue of the fibre over `t0 + 2^s k`. -/
def fiberBase (j u : ℕ) (hu : Odd u) (k : ZMod (2 ^ j)) : ℕ :=
  (-(k * (((stepUnit j u hu)⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j)))).val

/-- **Exact fibre.** `t*(m) = t0 + 2^s k` iff `m ≡ fiberBase k [MOD 2^(j-s)]`. -/
theorem tstarOrbit_eq_iff_modEq (j s u : ℕ) (hs : s ≤ j) (hu : Odd u)
    (t0 k : ZMod (2 ^ j)) (m : ℕ) :
    tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m = t0 + (2 : ZMod (2 ^ j)) ^ s * k
      ↔ m ≡ fiberBase j u hu k [MOD 2 ^ (j - s)] := by
  have : NeZero (2 ^ j) := ⟨pow_ne_zero j two_ne_zero⟩
  set U := stepUnit j u hu with hUdef
  set w := fiberBase j u hu k with hwdef
  have hUval := stepUnit_val j u hu
  rw [← hUdef] at hUval
  have hw : ((w : ℕ) : ZMod (2 ^ j)) = -(k * ((U⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))) := by
    rw [hwdef, fiberBase, ← hUdef, ZMod.natCast_zmod_val]
  have hwU : ((w : ℕ) : ZMod (2 ^ j)) * (U : ZMod (2 ^ j)) = -k := by
    rw [hw]
    calc -(k * ((U⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))) * (U : ZMod (2 ^ j))
        = -(k * (((U⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j)) * (U : ZMod (2 ^ j)))) := by ring
      _ = -k := by simp
  have hcast : (((2 ^ s * u : ℕ)) : ZMod (2 ^ j))
      = (2 : ZMod (2 ^ j)) ^ s * (u : ZMod (2 ^ j)) := by push_cast; ring
  have hE : tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m
        - (t0 + (2 : ZMod (2 ^ j)) ^ s * k)
      = -((2 : ZMod (2 ^ j)) ^ s * (((m : ℤ) - (w : ℤ) : ℤ) : ZMod (2 ^ j))
          * (U : ZMod (2 ^ j))) := by
    simp only [tstarOrbit, hcast]
    push_cast
    linear_combination (2 : ZMod (2 ^ j)) ^ s * (m : ZMod (2 ^ j)) * hUval
      - (2 : ZMod (2 ^ j)) ^ s * hwU
  rw [← sub_eq_zero, hE, neg_eq_zero, Units.mul_left_eq_zero,
    two_pow_mul_intCast_eq_zero_iff hs, Nat.ModEq.comm, Nat.modEq_iff_dvd]
  push_cast
  rfl

/-- **Fibre cardinality on `range (2^j)`.** Every coset point is hit exactly `2^s` times. -/
theorem card_fiber_range (j s u : ℕ) (hs : s ≤ j) (hu : Odd u) (t0 k : ZMod (2 ^ j)) :
    #{m ∈ range (2 ^ j) |
        tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m
          = t0 + (2 : ZMod (2 ^ j)) ^ s * k} = 2 ^ s := by
  have hr : 0 < 2 ^ (j - s) := pow_pos two_pos _
  have hfilt : {m ∈ range (2 ^ j) |
        tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m
          = t0 + (2 : ZMod (2 ^ j)) ^ s * k}
      = {m ∈ range (2 ^ j) | m ≡ fiberBase j u hu k [MOD 2 ^ (j - s)]} := by
    apply Finset.filter_congr
    intro m _
    exact tstarOrbit_eq_iff_modEq j s u hs hu t0 k m
  rw [hfilt, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hr]
  have hj : 2 ^ j = 2 ^ (j - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [hj, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hr]
  simp

/-- **Fibre cardinality on `Fin (2^j)`** (the source's `m ∈ Fin (2^j)` form). -/
theorem card_fiber_fin (j s u : ℕ) (hs : s ≤ j) (hu : Odd u) (t0 k : ZMod (2 ^ j)) :
    #{m : Fin (2 ^ j) |
        tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m
          = t0 + (2 : ZMod (2 ^ j)) ^ s * k} = 2 ^ s := by
  refine Eq.trans ?_ (card_fiber_range j s u hs hu t0 k)
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hm, h⟩
    exact ⟨⟨m, hm⟩, h, rfl⟩

/-- Points outside the coset `t0 + 2^s * ZMod (2^j)` are never hit. -/
theorem card_fiber_of_not_mem (j s u : ℕ) (t0 x : ZMod (2 ^ j))
    (hx : ∀ k : ZMod (2 ^ j), x ≠ t0 + (2 : ZMod (2 ^ j)) ^ s * k) :
    #{m ∈ range (2 ^ j) | tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m = x} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hm
  have hcast : (((2 ^ s * u : ℕ)) : ZMod (2 ^ j))
      = (2 : ZMod (2 ^ j)) ^ s * (u : ZMod (2 ^ j)) := by push_cast; ring
  obtain ⟨k, hk⟩ := tstarOrbit_mem_coset j s t0 (u : ZMod (2 ^ j)) m
  rw [← hcast] at hk
  exact hx k (hm ▸ hk)

/-- Coset points `t0 + 2^s k`, `k < 2^(j-s)`, are pairwise distinct. -/
theorem coset_injOn (j s : ℕ) (hs : s ≤ j) (t0 : ZMod (2 ^ j)) :
    Set.InjOn (fun k : ℕ => t0 + (2 : ZMod (2 ^ j)) ^ s * (k : ZMod (2 ^ j)))
      (range (2 ^ (j - s))) := by
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  have h0 : (2 : ZMod (2 ^ j)) ^ s * (((a : ℤ) - (b : ℤ) : ℤ) : ZMod (2 ^ j)) = 0 := by
    push_cast
    linear_combination hab
  rw [two_pow_mul_intCast_eq_zero_iff hs] at h0
  have ha' : (a : ℤ) < (2 : ℤ) ^ (j - s) := by exact_mod_cast ha
  have hb' : (b : ℤ) < (2 : ℤ) ^ (j - s) := by exact_mod_cast hb
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have := Int.eq_zero_of_abs_lt_dvd h0 (by
    rw [abs_lt]; constructor <;> linarith)
  omega

/-- **Averaging form.** Any observable of the orbit value averages to its coset average:
`∑_{m < 2^j} F (t*(m)) = 2^s ∑_{k < 2^(j-s)} F (t0 + 2^s k)`. -/
theorem sum_fiber_eq {R : Type*} [AddCommMonoid R] (j s u : ℕ) (hs : s ≤ j) (hu : Odd u)
    (t0 : ZMod (2 ^ j)) (F : ZMod (2 ^ j) → R) :
    ∑ m ∈ range (2 ^ j), F (tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m)
      = 2 ^ s • ∑ k ∈ range (2 ^ (j - s)),
          F (t0 + (2 : ZMod (2 ^ j)) ^ s * (k : ZMod (2 ^ j))) := by
  set g : ℕ → ZMod (2 ^ j) := fun k => t0 + (2 : ZMod (2 ^ j)) ^ s * (k : ZMod (2 ^ j))
  set T := (range (2 ^ (j - s))).image g with hT
  have hmaps : ∀ m ∈ range (2 ^ j),
      tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m ∈ T := by
    intro m _
    have hcast : (((2 ^ s * u : ℕ)) : ZMod (2 ^ j))
        = (2 : ZMod (2 ^ j)) ^ s * (u : ZMod (2 ^ j)) := by push_cast; ring
    obtain ⟨k, hk⟩ := tstarOrbit_mem_coset j s t0 (u : ZMod (2 ^ j)) m
    rw [← hcast] at hk
    rw [hT, mem_image]
    refine ⟨k.val % 2 ^ (j - s), mem_range.mpr (Nat.mod_lt _ (pow_pos two_pos _)), ?_⟩
    rw [hk]
    simp only [g]
    have hsplit : (k.val : ZMod (2 ^ j))
        = ((k.val % 2 ^ (j - s) : ℕ) : ZMod (2 ^ j))
          + (2 : ZMod (2 ^ j)) ^ (j - s) * ((k.val / 2 ^ (j - s) : ℕ) : ZMod (2 ^ j)) := by
      conv_lhs => rw [← Nat.mod_add_div k.val (2 ^ (j - s))]
      push_cast
      ring
    have h2j : (2 : ZMod (2 ^ j)) ^ s * (2 : ZMod (2 ^ j)) ^ (j - s) = 0 := by
      rw [← pow_add, Nat.add_sub_cancel' hs]
      exact_mod_cast ZMod.natCast_self (2 ^ j)
    have : NeZero (2 ^ j) := ⟨pow_ne_zero j two_ne_zero⟩
    have hkk : k = ((k.val % 2 ^ (j - s) : ℕ) : ZMod (2 ^ j))
          + (2 : ZMod (2 ^ j)) ^ (j - s) * ((k.val / 2 ^ (j - s) : ℕ) : ZMod (2 ^ j)) := by
      rw [← hsplit, ZMod.natCast_zmod_val]
    linear_combination (-(2 : ZMod (2 ^ j)) ^ s) * hkk
      - ((k.val / 2 ^ (j - s) : ℕ) : ZMod (2 ^ j)) * h2j
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hinner : ∀ y ∈ T,
      ∑ m ∈ range (2 ^ j) with tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m = y,
        F (tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m) = 2 ^ s • F y := by
    intro y hy
    rw [Finset.sum_congr rfl (fun m hm => by rw [(Finset.mem_filter.mp hm).2]),
      Finset.sum_const]
    congr 1
    rw [hT, mem_image] at hy
    obtain ⟨k, _, rfl⟩ := hy
    exact card_fiber_range j s u hs hu t0 (k : ZMod (2 ^ j))
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, hT,
    Finset.sum_image (coset_injOn j s hs t0)]

end CollatzConjecture.LiftOrbitFiberCount
