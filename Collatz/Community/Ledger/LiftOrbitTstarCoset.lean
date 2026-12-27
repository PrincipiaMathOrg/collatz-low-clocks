import Mathlib

/-!
Lift-orbit `t*` coset theorem (arithmetic core), for part
`lean-bbf42233b4d7`.

Source statement (sel.md Thm. 1): with `nb = 2^j`, `N = 2^15`,
`nu0 ≠ 0`, `s = v2(nu0)`, the selected lift `t*(nu0, o)` under the
lift orbit `o_m = o + 8192*m` takes exactly the values of the coset
`t*(nu0, o) + 2^s * Z_nb`, each equally often over `m ∈ Z_{2^j}`;
for `j ≤ 15` the step is constant,
`t*(o_{m+1}) - t*(o_m) = -c * nu0 (mod nb)` with
`c = (3^8192 - 1) / N` odd; consequently any quantity depending only
on `t*` (e.g. `A_j`) has period dividing `8192 * 2^j` in `o`.

This file formalizes that arithmetic core abstractly: the orbit in
`ZMod (2^j)` defined by the constant step `-c * nu0`, its coset
range, and its period, plus `c` odd and the invariance
`3^(o+8192) ≡ 3^o (mod 2^15)` behind `r, ktilde, u_s` invariance.
The channel definitions (`w`, `D_j`, `x`, `A_j`) and the derivation
of the step formula from the definition of `t*` are not reproved
here; `tstar_eq_orbit` is the interface: any `tstar` satisfying the
step formula equals this orbit and inherits coset and period.
-/

namespace CollatzConjecture.LiftOrbitTstarCoset

/-- `c = (3^8192 - 1) / 2^15`, the lift step constant. -/
def liftC : ℕ := (3 ^ 8192 - 1) / 2 ^ 15

theorem sq_mod {a r : ℕ} (h : a % 2 ^ 16 = r) :
    (a * a) % 2 ^ 16 = (r * r) % 2 ^ 16 := by
  rw [Nat.mul_mod, h]

theorem three_pow_8192_mod_two_pow_sixteen :
    3 ^ 8192 % 2 ^ 16 = 2 ^ 15 + 1 := by
  have h16 : 3 ^ 16 % 2 ^ 16 = 55105 := by decide
  have h32 : 3 ^ 32 % 2 ^ 16 = 16001 := by
    calc 3 ^ 32 % 2 ^ 16 = (3 ^ 16 * 3 ^ 16) % 2 ^ 16 := by
            rw [← pow_add]
      _ = (55105 * 55105) % 2 ^ 16 := sq_mod h16
      _ = 16001 := by decide
  have h64 : 3 ^ 64 % 2 ^ 16 = 48385 := by
    calc 3 ^ 64 % 2 ^ 16 = (3 ^ 32 * 3 ^ 32) % 2 ^ 16 := by
            rw [← pow_add]
      _ = (16001 * 16001) % 2 ^ 16 := sq_mod h32
      _ = 48385 := by decide
  have h128 : 3 ^ 128 % 2 ^ 16 = 31233 := by
    calc 3 ^ 128 % 2 ^ 16 = (3 ^ 64 * 3 ^ 64) % 2 ^ 16 := by
            rw [← pow_add]
      _ = (48385 * 48385) % 2 ^ 16 := sq_mod h64
      _ = 31233 := by decide
  have h256 : 3 ^ 256 % 2 ^ 16 = 62465 := by
    calc 3 ^ 256 % 2 ^ 16 = (3 ^ 128 * 3 ^ 128) % 2 ^ 16 := by
            rw [← pow_add]
      _ = (31233 * 31233) % 2 ^ 16 := sq_mod h128
      _ = 62465 := by decide
  have h512 : 3 ^ 512 % 2 ^ 16 = 59393 := by
    calc 3 ^ 512 % 2 ^ 16 = (3 ^ 256 * 3 ^ 256) % 2 ^ 16 := by
            rw [← pow_add]
      _ = (62465 * 62465) % 2 ^ 16 := sq_mod h256
      _ = 59393 := by decide
  have h1024 : 3 ^ 1024 % 2 ^ 16 = 53249 := by
    calc 3 ^ 1024 % 2 ^ 16 = (3 ^ 512 * 3 ^ 512) % 2 ^ 16 := by
            rw [← pow_add]
      _ = (59393 * 59393) % 2 ^ 16 := sq_mod h512
      _ = 53249 := by decide
  have h2048 : 3 ^ 2048 % 2 ^ 16 = 40961 := by
    calc 3 ^ 2048 % 2 ^ 16 = (3 ^ 1024 * 3 ^ 1024) % 2 ^ 16 := by
            rw [← pow_add]
      _ = (53249 * 53249) % 2 ^ 16 := sq_mod h1024
      _ = 40961 := by decide
  have h4096 : 3 ^ 4096 % 2 ^ 16 = 16385 := by
    calc 3 ^ 4096 % 2 ^ 16 = (3 ^ 2048 * 3 ^ 2048) % 2 ^ 16 := by
            rw [← pow_add]
      _ = (40961 * 40961) % 2 ^ 16 := sq_mod h2048
      _ = 16385 := by decide
  calc 3 ^ 8192 % 2 ^ 16 = (3 ^ 4096 * 3 ^ 4096) % 2 ^ 16 := by
          rw [← pow_add]
    _ = (16385 * 16385) % 2 ^ 16 := sq_mod h4096
    _ = 2 ^ 15 + 1 := by decide

/-- `c` is odd: `v2(3^8192 - 1) = 15` exactly. -/
theorem liftC_odd : Odd liftC := by
  have h := three_pow_8192_mod_two_pow_sixteen
  have hdiv : 3 ^ 8192 = 2 ^ 16 * (3 ^ 8192 / 2 ^ 16) + (2 ^ 15 + 1) := by
    rw [← h]
    exact (Nat.div_add_mod _ _).symm
  refine ⟨3 ^ 8192 / 2 ^ 16, ?_⟩
  unfold liftC
  omega

/-- Invariance of `r = 3^o * nu0 mod 2^15` along the lift orbit:
`3^(o+8192) ≡ 3^o (mod 2^15)`, since `3^8192 ≡ 1 (mod 2^15)`. -/
theorem three_pow_add_8192_modEq (o : ℕ) :
    3 ^ (o + 8192) ≡ 3 ^ o [MOD 2 ^ 15] := by
  have h1 : 3 ^ 8192 ≡ 1 [MOD 2 ^ 15] := by
    have h := three_pow_8192_mod_two_pow_sixteen
    unfold Nat.ModEq
    omega
  rw [pow_add]
  simpa using Nat.ModEq.mul_left (3 ^ o) h1

/-- The abstract lift orbit in `ZMod (2^j)`: constant step
`-liftC * nu0`, starting at `t0 = t*(nu0, o)`. -/
def tstarOrbit (j : ℕ) (t0 nu0 : ZMod (2 ^ j)) (m : ℕ) : ZMod (2 ^ j) :=
  t0 - (m : ZMod (2 ^ j)) * (liftC : ZMod (2 ^ j)) * nu0

theorem tstarOrbit_zero (j : ℕ) (t0 nu0 : ZMod (2 ^ j)) :
    tstarOrbit j t0 nu0 0 = t0 := by
  simp [tstarOrbit]

/-- Constant step: `t*(o_{m+1}) - t*(o_m) = -c * nu0`. -/
theorem tstarOrbit_step (j : ℕ) (t0 nu0 : ZMod (2 ^ j)) (m : ℕ) :
    tstarOrbit j t0 nu0 (m + 1) - tstarOrbit j t0 nu0 m
      = -(liftC : ZMod (2 ^ j)) * nu0 := by
  simp only [tstarOrbit, Nat.cast_add, Nat.cast_one]
  ring

/-- Period dividing `2^j` in `m` (hence `8192 * 2^j` in `o`). -/
theorem tstarOrbit_period (j : ℕ) (t0 nu0 : ZMod (2 ^ j)) (m : ℕ) :
    tstarOrbit j t0 nu0 (m + 2 ^ j) = tstarOrbit j t0 nu0 m := by
  simp only [tstarOrbit, Nat.cast_add]
  have h : ((2 ^ j : ℕ) : ZMod (2 ^ j)) = 0 := ZMod.natCast_self _
  rw [h]
  simp

/-- Any quantity depending only on the orbit value inherits the
period; this is the `A_j(o + 8192 * 2^j) = A_j(o)` corollary. -/
theorem comp_tstarOrbit_period {α : Type*} (j : ℕ) (t0 nu0 : ZMod (2 ^ j))
    (F : ZMod (2 ^ j) → α) (m : ℕ) :
    F (tstarOrbit j t0 nu0 (m + 2 ^ j)) = F (tstarOrbit j t0 nu0 m) := by
  rw [tstarOrbit_period]

/-- Interface: any sequence satisfying the step formula is the orbit. -/
theorem tstar_eq_orbit (j : ℕ) (t0 nu0 : ZMod (2 ^ j))
    (tstar : ℕ → ZMod (2 ^ j)) (h0 : tstar 0 = t0)
    (hstep : ∀ m, tstar (m + 1) - tstar m
      = -(liftC : ZMod (2 ^ j)) * nu0) (m : ℕ) :
    tstar m = tstarOrbit j t0 nu0 m := by
  induction m with
  | zero => rw [h0, tstarOrbit_zero]
  | succ m ih =>
    have h1 := hstep m
    have h2 := tstarOrbit_step j t0 nu0 m
    have : tstar (m + 1) = tstar m + (-(liftC : ZMod (2 ^ j)) * nu0) := by
      rw [← h1]; abel
    rw [this, ih]
    have : tstarOrbit j t0 nu0 (m + 1)
        = tstarOrbit j t0 nu0 m + (-(liftC : ZMod (2 ^ j)) * nu0) := by
      rw [← h2]; abel
    rw [this]

/-- Coset containment: if `nu0 = 2^s * u` then every orbit value lies
in `t0 + 2^s * ZMod (2^j)`. -/
theorem tstarOrbit_mem_coset (j s : ℕ) (t0 : ZMod (2 ^ j))
    (u : ZMod (2 ^ j)) (m : ℕ) :
    ∃ k : ZMod (2 ^ j),
      tstarOrbit j t0 ((2 : ZMod (2 ^ j)) ^ s * u) m
        = t0 + (2 : ZMod (2 ^ j)) ^ s * k := by
  refine ⟨-(m : ZMod (2 ^ j)) * (liftC : ZMod (2 ^ j)) * u, ?_⟩
  simp only [tstarOrbit]
  ring

/-- Coset surjectivity: if `nu0 = 2^s * u` with `u` odd (so
`s = v2(nu0)` when `s < j`), every point of the coset is hit. -/
theorem tstarOrbit_surj_coset (j s u : ℕ) (hu : Odd u)
    (t0 : ZMod (2 ^ j)) (k : ZMod (2 ^ j)) :
    ∃ m : ℕ,
      tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)) m
        = t0 + (2 : ZMod (2 ^ j)) ^ s * k := by
  haveI : NeZero (2 ^ j) := ⟨pow_ne_zero j two_ne_zero⟩
  have hodd : Odd (liftC * u) := liftC_odd.mul hu
  have hcop : Nat.Coprime (liftC * u) (2 ^ j) :=
    (Nat.coprime_two_right.mpr hodd).pow_right j
  -- `a = liftC * u` is a unit mod `2^j`.
  set U : (ZMod (2 ^ j))ˣ := ZMod.unitOfCoprime (liftC * u) hcop with hU
  have hUval : (U : ZMod (2 ^ j)) = (liftC : ZMod (2 ^ j)) * (u : ZMod (2 ^ j)) := by
    simp [hU]
  set X : ZMod (2 ^ j) := -k * ((U⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j)) with hX
  have hXa : X * ((liftC : ZMod (2 ^ j)) * (u : ZMod (2 ^ j))) = -k := by
    rw [← hUval, hX]
    calc -k * ((U⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j)) * (U : ZMod (2 ^ j))
        = -k * (((U⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))
            * (U : ZMod (2 ^ j))) := by ring
      _ = -k := by simp
  refine ⟨X.val, ?_⟩
  have hm : ((X.val : ℕ) : ZMod (2 ^ j)) = X := ZMod.natCast_zmod_val X
  have hcast : (((2 ^ s * u : ℕ)) : ZMod (2 ^ j))
      = (2 : ZMod (2 ^ j)) ^ s * (u : ZMod (2 ^ j)) := by simp
  simp only [tstarOrbit, hm, hcast]
  have hprod : X * (liftC : ZMod (2 ^ j))
        * ((2 : ZMod (2 ^ j)) ^ s * (u : ZMod (2 ^ j)))
      = (2 : ZMod (2 ^ j)) ^ s
          * (X * ((liftC : ZMod (2 ^ j)) * (u : ZMod (2 ^ j)))) := by ring
  rw [hprod, hXa]
  ring

/-- The orbit range is exactly the coset `t0 + 2^s * ZMod (2^j)`
when `nu0 = 2^s * u` with `u` odd. -/
theorem range_tstarOrbit_eq_coset (j s u : ℕ) (hu : Odd u)
    (t0 : ZMod (2 ^ j)) :
    Set.range (tstarOrbit j t0 (((2 ^ s * u : ℕ)) : ZMod (2 ^ j)))
      = {x | ∃ k : ZMod (2 ^ j), x = t0 + (2 : ZMod (2 ^ j)) ^ s * k} := by
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    have hcast : (((2 ^ s * u : ℕ)) : ZMod (2 ^ j))
        = (2 : ZMod (2 ^ j)) ^ s * (u : ZMod (2 ^ j)) := by simp
    rw [hcast]
    exact tstarOrbit_mem_coset j s t0 (u : ZMod (2 ^ j)) m
  · rintro ⟨k, rfl⟩
    exact tstarOrbit_surj_coset j s u hu t0 k

end CollatzConjecture.LiftOrbitTstarCoset
