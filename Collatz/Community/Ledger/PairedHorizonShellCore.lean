import Collatz.Community.Ledger.PairedHorizonShiftCore

/- Paired horizon obstruction, D = 4 shell
   parameter and residue slice
   (lean-635d9bb055be).  Distinct from
   PairedHorizonCore (arm/phi algebra) and
   PairedHorizonShiftCore (high shift): the
   companion shell parameters `N = n + 12 t`,
   `b = 11 + 3 (N - 16) / 4` for `n = 16, 20, 24`,
   the `D = 4` size floor, and the residue
   separation `L = 3`, `H = -2 (mod 16)`.
   Fixed-shell obstruction, cofinal CRT, the
   exact D = 4 criterion, and merger exclusion
   remain explicit unproved inputs; remainder
   released. -/

namespace PairedHorizonShellCore

/-- Shell parameter `b` on each of the three
    shells: `n = 16` gives `b = 11 + 9 t`,
    `n = 20` gives `b = 14 + 9 t`, `n = 24`
    gives `b = 17 + 9 t`, where
    `b = 11 + 3 (N - 16) / 4`, `N = n + 12 t`.
    In particular `b` is determined by `n mod
    12` and grows with slope 9 in `t`. -/
theorem shell_b (t : Nat) :
    11 + 3 * ((16 + 12 * t) - 16) / 4 = 11 + 9 * t ∧
    11 + 3 * ((20 + 12 * t) - 16) / 4 = 14 + 9 * t ∧
    11 + 3 * ((24 + 12 * t) - 16) / 4 = 17 + 9 * t := by
  refine ⟨by omega, by omega, by omega⟩

/-- Shell separation: at fixed `t` the three
    `b` values are strictly ordered with gaps
    of exactly 3, so no two shells share a
    `b` at the same `t`. -/
theorem shell_b_separated (t : Nat) :
    11 + 9 * t < 14 + 9 * t ∧
    14 + 9 * t < 17 + 9 * t ∧
    (14 + 9 * t) - (11 + 9 * t) = 3 ∧
    (17 + 9 * t) - (14 + 9 * t) = 3 := by
  omega

/-- `D = 4` size floor: `t ≥ 256 + 40 D`
    becomes `t ≥ 416`, and the companion size
    factor `1000 * 6^D` becomes `1296000`. -/
theorem d4_floor {t : Nat} (h : 256 + 40 * 4 ≤ t) :
    416 ≤ t ∧ 1000 * 6 ^ 4 = 1296000 := by
  exact ⟨by omega, by norm_num⟩

/-- `D = 4` residue separation: `L ≡ 3 (mod 16)`
    is odd, `H ≡ -2 (mod 16)` is even, and
    `L - H ≡ 5 (mod 16)`; in particular
    `L ≠ H`, so the two arms cannot merge at
    a common value in this residue regime. -/
theorem d4_residue_separation {L H : Int}
    (hL : L % 16 = 3) (hH : H % 16 = 14) :
    L % 2 = 1 ∧ H % 2 = 0 ∧ (L - H) % 16 = 5 ∧
      L ≠ H := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Horizon window: no drop by `N + 3` with a
    first possible drop at `N + 4` leaves a
    window of exactly one clock; any drop
    clock `c ≤ N + 4` with `c > N + 3` equals
    `N + 4`. -/
theorem horizon_window {N c : Nat}
    (h1 : N + 3 < c) (h2 : c ≤ N + 4) :
    c = N + 4 := by
  omega

/-- Assembly with obstruction/CRT/criterion/
    merger inputs explicit. -/
theorem package
    (obstruction crt criterion merger : Prop)
    (ho : obstruction) (hc : crt)
    (hk : criterion) (hm : merger)
    {L H : Int} (hL : L % 16 = 3)
    (hH : H % 16 = 14) :
    obstruction ∧ crt ∧ criterion ∧ merger ∧
      L ≠ H :=
  ⟨ho, hc, hk, hm,
    (d4_residue_separation hL hH).2.2.2⟩

end PairedHorizonShellCore
