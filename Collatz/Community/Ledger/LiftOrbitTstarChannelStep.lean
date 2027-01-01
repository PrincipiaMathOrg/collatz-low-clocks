import Collatz.Community.Ledger.NuStarOrbitPeriod

/-!
# Channel step formula for `t*` (orbit `o ↦ o + 8192`, `j ≤ 15`)

Part `lean-cc848537cc52`, building on the landed
`Collatz/Community/Ledger/LiftOrbitTstarCoset.lean` (audit note
`n-5ae28acc52`: the step derivation from the channel definition was
expressly delegated there) and on
`NuStarOrbitPeriod.three_pow_8192_eq`
(`3^8192 = 1 + 2^15 * liftC`).

With `N = 2^15` and `nb = 2^j`, `j ≤ 15`, the channel definition in
the part goal is

* `L_o = ⌊(3^o * ν₀ mod (nb * N)) / N⌋`,
* `3^o * t*(ν₀, o) = (t_j - k̃) * 9⁻¹ - L_o` in `ZMod nb`,

where `k̃` is the rounding correction at `r = 3^o * ν₀ mod N`
(fixed convention at the tie `r = N / 2`).  We model `k̃` as an
arbitrary function `K` of `r` alone (`K : ℕ → ZMod nb`) and `t_j` as
a fixed `tj : ZMod nb`; every such rounding convention is covered,
and the invariance actually used is proved: `r` does not change
under `o ↦ o + 8192`, because `3^8192 ≡ 1 (mod N)`.

Main results, for every `ν₀` (the hypothesis `v₂(ν₀) < 15` in the
goal is not needed for the step identity at `j ≤ 15`; it is the
coset hypothesis in the landed orbit core):

* `lOf_step_modEq`: `L_{o+8192} ≡ L_o + liftC * (3^o * ν₀) (mod 2^j)`;
* `tstarChannel_step`: `t*(ν₀, o+8192) - t*(ν₀, o) = -liftC * ν₀`
  in `ZMod (2^j)`;
* `tstarChannel_eq_orbit`: hence `t*(ν₀, o₀ + 8192*m)` is the landed
  `tstarOrbit`, via `tstar_eq_orbit`.

This discharges no row-314 callback; it closes the interface
between the channel definition of `t*` and the landed lift-orbit
core, supporting `StepOnS` toward `noDivergentOrbit`.
-/

namespace CollatzConjecture.LiftOrbitTstarChannelStep

/-- `r_o = 3^o * ν₀ mod 2^15`, the low part entering the rounding. -/
def rOf (nu0 o : ℕ) : ℕ := (3 ^ o * nu0) % 2 ^ 15

/-- `L_o = ⌊(3^o * ν₀ mod (2^j * 2^15)) / 2^15⌋`. -/
def lOf (j nu0 o : ℕ) : ℕ := ((3 ^ o * nu0) % (2 ^ j * 2 ^ 15)) / 2 ^ 15

/-- The channel constant `(t_j - K(r_o)) * 9⁻¹` in `ZMod (2^j)`. -/
def chanConst (j : ℕ) (tj : ZMod (2 ^ j)) (K : ℕ → ZMod (2 ^ j))
    (nu0 o : ℕ) : ZMod (2 ^ j) :=
  (tj - K (rOf nu0 o)) * (9 : ZMod (2 ^ j))⁻¹

/-- `3^o` as a unit modulo `2^j`. -/
def threePowUnit (j o : ℕ) : (ZMod (2 ^ j))ˣ :=
  ZMod.unitOfCoprime (3 ^ o) (by
    have hodd : Odd (3 ^ o) := Odd.pow (show Odd (3 : ℕ) from ⟨1, rfl⟩)
    exact (Nat.coprime_two_right.mpr hodd).pow_right j)

/-- The channel-selected lift `t*(ν₀, o)`, defined by
`3^o * t* = chanConst - L_o` in `ZMod (2^j)`. -/
def tstarChannel (j : ℕ) (tj : ZMod (2 ^ j)) (K : ℕ → ZMod (2 ^ j))
    (nu0 o : ℕ) : ZMod (2 ^ j) :=
  (((threePowUnit j o)⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))
    * (chanConst j tj K nu0 o - ((lOf j nu0 o : ℕ) : ZMod (2 ^ j)))

theorem threePowUnit_val (j o : ℕ) :
    ((threePowUnit j o) : ZMod (2 ^ j)) = ((3 ^ o : ℕ) : ZMod (2 ^ j)) := by
  unfold threePowUnit
  rw [ZMod.coe_unitOfCoprime]

/-- The defining equation of `tstarChannel`. -/
theorem three_pow_mul_tstarChannel (j : ℕ) (tj : ZMod (2 ^ j))
    (K : ℕ → ZMod (2 ^ j)) (nu0 o : ℕ) :
    ((3 ^ o : ℕ) : ZMod (2 ^ j)) * tstarChannel j tj K nu0 o
      = chanConst j tj K nu0 o - ((lOf j nu0 o : ℕ) : ZMod (2 ^ j)) := by
  unfold tstarChannel
  rw [← threePowUnit_val, ← mul_assoc, Units.mul_inv, one_mul]

/-- Cancellation by the unit `3^o` in `ZMod (2^j)`. -/
theorem mul_three_pow_cancel {j o : ℕ} {x y : ZMod (2 ^ j)}
    (h : ((3 ^ o : ℕ) : ZMod (2 ^ j)) * x
      = ((3 ^ o : ℕ) : ZMod (2 ^ j)) * y) : x = y := by
  rw [← threePowUnit_val] at h
  calc x = (((threePowUnit j o)⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))
        * (((threePowUnit j o) : ZMod (2 ^ j)) * x) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (((threePowUnit j o)⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))
        * (((threePowUnit j o) : ZMod (2 ^ j)) * y) := by rw [h]
    _ = y := by
        rw [← mul_assoc, Units.inv_mul, one_mul]

/-- Exact identity `3^(o+8192) * ν₀ = 3^o * ν₀ + 2^15 * liftC * (3^o * ν₀)`,
from the landed `3^8192 = 1 + 2^15 * liftC`. -/
theorem x_add_8192 (nu0 o : ℕ) :
    3 ^ (o + 8192) * nu0
      = 3 ^ o * nu0 + 2 ^ 15 * (LiftOrbitTstarCoset.liftC * (3 ^ o * nu0)) := by
  rw [pow_add, NuStarOrbitPeriod.three_pow_8192_eq]
  ring

/-- `r` is invariant along the lift orbit: `3^8192 ≡ 1 (mod 2^15)`. -/
theorem rOf_add_8192 (nu0 o : ℕ) : rOf nu0 (o + 8192) = rOf nu0 o := by
  unfold rOf
  rw [x_add_8192, Nat.add_mul_mod_self_left]

/-- Hence the channel constant is invariant along the lift orbit,
for every rounding rule `K` depending only on `r`. -/
theorem chanConst_add_8192 (j : ℕ) (tj : ZMod (2 ^ j))
    (K : ℕ → ZMod (2 ^ j)) (nu0 o : ℕ) :
    chanConst j tj K nu0 (o + 8192) = chanConst j tj K nu0 o := by
  unfold chanConst
  rw [rOf_add_8192]

/-- Decomposition `X mod (2^j * 2^15) = 2^15 * L_o + r_o`. -/
theorem mod_decomp (j nu0 o : ℕ) :
    (3 ^ o * nu0) % (2 ^ j * 2 ^ 15) = 2 ^ 15 * lOf j nu0 o + rOf nu0 o := by
  have h1 : ((3 ^ o * nu0) % (2 ^ j * 2 ^ 15)) % 2 ^ 15
      = (3 ^ o * nu0) % 2 ^ 15 :=
    Nat.mod_mod_of_dvd _ ⟨2 ^ j, by ring⟩
  have h2 := (Nat.div_add_mod ((3 ^ o * nu0) % (2 ^ j * 2 ^ 15)) (2 ^ 15)).symm
  rw [h1] at h2
  exact h2

/-- Scaling a remainder: `(2^15 * a) mod (2^j * 2^15) = 2^15 * (a mod 2^j)`. -/
theorem mul_mod_scaled (j a : ℕ) :
    (2 ^ 15 * a) % (2 ^ j * 2 ^ 15) = 2 ^ 15 * (a % 2 ^ j) := by
  set q := a / (2 ^ j)
  set s := a % (2 ^ j) with hs
  have ha : a = 2 ^ j * q + s := (Nat.div_add_mod a (2 ^ j)).symm
  have hslt : s < 2 ^ j := Nat.mod_lt a (by positivity)
  have hlt : 2 ^ 15 * s < 2 ^ j * 2 ^ 15 := by
    rw [mul_comm (2 ^ j) (2 ^ 15)]
    exact mul_lt_mul_of_pos_left hslt (by positivity)
  have hmul : 2 ^ 15 * a = 2 ^ 15 * s + (2 ^ j * 2 ^ 15) * q := by
    rw [ha]; ring
  calc (2 ^ 15 * a) % (2 ^ j * 2 ^ 15)
      = (2 ^ 15 * s + (2 ^ j * 2 ^ 15) * q) % (2 ^ j * 2 ^ 15) := by rw [hmul]
    _ = (2 ^ 15 * s) % (2 ^ j * 2 ^ 15) := Nat.add_mul_mod_self_left _ _ _
    _ = 2 ^ 15 * s := Nat.mod_eq_of_lt hlt
    _ = 2 ^ 15 * (a % 2 ^ j) := by rw [hs]

/-- The `L` step: `L_{o+8192} ≡ L_o + liftC * (3^o * ν₀) (mod 2^j)`. -/
theorem lOf_step_modEq (j nu0 o : ℕ) :
    lOf j nu0 (o + 8192)
      ≡ lOf j nu0 o + LiftOrbitTstarCoset.liftC * (3 ^ o * nu0) [MOD 2 ^ j] := by
  have hX' := x_add_8192 nu0 o
  have hr := rOf_add_8192 nu0 o
  have hd := mod_decomp j nu0 o
  have hd' := mod_decomp j nu0 (o + 8192)
  have e1 : (2 ^ 15 * lOf j nu0 (o + 8192) + rOf nu0 (o + 8192))
      ≡ (3 ^ (o + 8192) * nu0) [MOD 2 ^ j * 2 ^ 15] := by
    rw [← hd']; exact Nat.mod_modEq _ _
  have e2 : (3 ^ (o + 8192) * nu0)
      ≡ (3 ^ o * nu0 + 2 ^ 15 * (LiftOrbitTstarCoset.liftC * (3 ^ o * nu0)))
        [MOD 2 ^ j * 2 ^ 15] := by
    rw [hX']
  have e3 : (3 ^ o * nu0)
      ≡ (2 ^ 15 * lOf j nu0 o + rOf nu0 o) [MOD 2 ^ j * 2 ^ 15] := by
    rw [← hd]; exact (Nat.mod_modEq _ _).symm
  have e4 : (3 ^ o * nu0 + 2 ^ 15 * (LiftOrbitTstarCoset.liftC * (3 ^ o * nu0)))
      ≡ ((2 ^ 15 * lOf j nu0 o + rOf nu0 o)
        + 2 ^ 15 * (LiftOrbitTstarCoset.liftC * (3 ^ o * nu0)))
        [MOD 2 ^ j * 2 ^ 15] :=
    e3.add (Nat.ModEq.refl _)
  have hchain := (e1.trans e2).trans e4
  rw [hr] at hchain
  have heq : ((2 ^ 15 * lOf j nu0 o + rOf nu0 o)
        + 2 ^ 15 * (LiftOrbitTstarCoset.liftC * (3 ^ o * nu0)))
      = 2 ^ 15 * (lOf j nu0 o + LiftOrbitTstarCoset.liftC * (3 ^ o * nu0))
        + rOf nu0 o := by ring
  rw [heq] at hchain
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hchain
  simp only [Nat.cast_add, Nat.cast_mul] at hcast
  have hNL := add_right_cancel hcast
  have hmodM : (2 ^ 15 * lOf j nu0 (o + 8192))
      ≡ (2 ^ 15 * (lOf j nu0 o + LiftOrbitTstarCoset.liftC * (3 ^ o * nu0)))
        [MOD 2 ^ j * 2 ^ 15] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_add, Nat.cast_mul]
    exact hNL
  have hmodM' : (2 ^ 15 * lOf j nu0 (o + 8192)) % (2 ^ j * 2 ^ 15)
      = (2 ^ 15 * (lOf j nu0 o + LiftOrbitTstarCoset.liftC * (3 ^ o * nu0)))
        % (2 ^ j * 2 ^ 15) := hmodM
  simp only [mul_mod_scaled] at hmodM'
  show (lOf j nu0 (o + 8192)) % (2 ^ j)
    = (lOf j nu0 o + LiftOrbitTstarCoset.liftC * (3 ^ o * nu0)) % (2 ^ j)
  exact Nat.mul_left_cancel (by positivity) hmodM'

/-- `2^15 = 0` in `ZMod (2^j)` when `j ≤ 15`. -/
theorem pow15_cast_eq_zero {j : ℕ} (hj : j ≤ 15) :
    ((2 ^ 15 : ℕ) : ZMod (2 ^ j)) = 0 := by
  rw [CharP.cast_eq_zero_iff (ZMod (2 ^ j)) (2 ^ j)]
  exact Nat.pow_dvd_pow 2 hj

/-- `3^8192 = 1` in `ZMod (2^j)` when `j ≤ 15`. -/
theorem three_pow_8192_cast_eq_one {j : ℕ} (hj : j ≤ 15) :
    ((3 ^ 8192 : ℕ) : ZMod (2 ^ j)) = 1 := by
  rw [NuStarOrbitPeriod.three_pow_8192_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, pow15_cast_eq_zero hj]
  simp

/-- `3^(o+8192) = 3^o` in `ZMod (2^j)` when `j ≤ 15`. -/
theorem three_pow_add_8192_cast {j : ℕ} (hj : j ≤ 15) (o : ℕ) :
    ((3 ^ (o + 8192) : ℕ) : ZMod (2 ^ j)) = ((3 ^ o : ℕ) : ZMod (2 ^ j)) := by
  rw [pow_add, Nat.cast_mul, three_pow_8192_cast_eq_one hj, mul_one]

/-- **The channel step formula.** For `j ≤ 15`, every fixed `t_j`,
every rounding rule `K(r)`, and every `ν₀`:
`t*(ν₀, o+8192) - t*(ν₀, o) = -liftC * ν₀` in `ZMod (2^j)`. -/
theorem tstarChannel_step (j : ℕ) (hj : j ≤ 15) (tj : ZMod (2 ^ j))
    (K : ℕ → ZMod (2 ^ j)) (nu0 o : ℕ) :
    tstarChannel j tj K nu0 (o + 8192) - tstarChannel j tj K nu0 o
      = -(LiftOrbitTstarCoset.liftC : ZMod (2 ^ j))
        * ((nu0 : ℕ) : ZMod (2 ^ j)) := by
  have hE := three_pow_mul_tstarChannel j tj K nu0 o
  have hE' := three_pow_mul_tstarChannel j tj K nu0 (o + 8192)
  rw [three_pow_add_8192_cast hj, chanConst_add_8192] at hE'
  have hLcast : ((lOf j nu0 (o + 8192) : ℕ) : ZMod (2 ^ j))
      = ((lOf j nu0 o : ℕ) : ZMod (2 ^ j))
        + (LiftOrbitTstarCoset.liftC : ZMod (2 ^ j))
          * ((3 ^ o * nu0 : ℕ) : ZMod (2 ^ j)) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lOf_step_modEq j nu0 o)
    simp only [Nat.cast_add, Nat.cast_mul] at h
    simp only [Nat.cast_mul]
    exact h
  rw [hLcast] at hE'
  apply mul_three_pow_cancel (j := j) (o := o)
  calc ((3 ^ o : ℕ) : ZMod (2 ^ j))
        * (tstarChannel j tj K nu0 (o + 8192) - tstarChannel j tj K nu0 o)
      = ((3 ^ o : ℕ) : ZMod (2 ^ j)) * tstarChannel j tj K nu0 (o + 8192)
        - ((3 ^ o : ℕ) : ZMod (2 ^ j)) * tstarChannel j tj K nu0 o := by ring
    _ = (chanConst j tj K nu0 o
          - (((lOf j nu0 o : ℕ) : ZMod (2 ^ j))
            + (LiftOrbitTstarCoset.liftC : ZMod (2 ^ j))
              * ((3 ^ o * nu0 : ℕ) : ZMod (2 ^ j))))
        - (chanConst j tj K nu0 o - ((lOf j nu0 o : ℕ) : ZMod (2 ^ j))) := by
        rw [hE', hE]
    _ = -((LiftOrbitTstarCoset.liftC : ZMod (2 ^ j))
          * ((3 ^ o * nu0 : ℕ) : ZMod (2 ^ j))) := by ring
    _ = ((3 ^ o : ℕ) : ZMod (2 ^ j))
        * (-(LiftOrbitTstarCoset.liftC : ZMod (2 ^ j))
          * ((nu0 : ℕ) : ZMod (2 ^ j))) := by
        push_cast; ring

/-- Hence the channel `t*` along `o₀ + 8192*m` is the landed
`tstarOrbit`, by the landed interface `tstar_eq_orbit`. -/
theorem tstarChannel_eq_orbit (j : ℕ) (hj : j ≤ 15) (tj : ZMod (2 ^ j))
    (K : ℕ → ZMod (2 ^ j)) (nu0 o0 m : ℕ) :
    tstarChannel j tj K nu0 (o0 + 8192 * m)
      = LiftOrbitTstarCoset.tstarOrbit j (tstarChannel j tj K nu0 o0)
          ((nu0 : ℕ) : ZMod (2 ^ j)) m := by
  apply LiftOrbitTstarCoset.tstar_eq_orbit j (tstarChannel j tj K nu0 o0)
    ((nu0 : ℕ) : ZMod (2 ^ j)) (fun m => tstarChannel j tj K nu0 (o0 + 8192 * m))
  · simp
  · intro m
    have harg : o0 + 8192 * (m + 1) = (o0 + 8192 * m) + 8192 := by ring
    show tstarChannel j tj K nu0 (o0 + 8192 * (m + 1))
        - tstarChannel j tj K nu0 (o0 + 8192 * m)
      = -(LiftOrbitTstarCoset.liftC : ZMod (2 ^ j)) * ((nu0 : ℕ) : ZMod (2 ^ j))
    rw [harg]
    exact tstarChannel_step j hj tj K nu0 (o0 + 8192 * m)

end CollatzConjecture.LiftOrbitTstarChannelStep
