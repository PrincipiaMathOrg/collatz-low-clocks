import Mathlib

namespace CollatzConjecture.MarkedExemptObstruction

/-- Abstract core for lean-e9e810f20af7.
A row `(d, res)` for slope `s` and intercept `c` is *exempt* when
`c + s * res ≠ 2098 [MOD Nat.gcd (s * d) 2304]`.
If `x := c + s * A ≡ 2098 [MOD Nat.gcd (s * L) 2304]`, then every
row with `d ∣ L` and `res ≡ A [MOD L]` is non-exempt; contrapositive,
an exempt accounting row forces
`c + s * A ≠ 2098 [MOD Nat.gcd (s * L) 2304]`.
Identification of `exempt` with PowerDirectPullback's Avoids/exempt
and of `(c, s, A, L)` with the actual obligation data are explicit
unproved links, not established here. -/

def exempt (c s d res : ℕ) : Prop :=
  ¬ (c + s * res ≡ 2098 [MOD Nat.gcd (s * d) 2304])

theorem gcd_dvd_gcd_of_dvd {s d L : ℕ} (hdvd : d ∣ L) :
    Nat.gcd (s * d) 2304 ∣ Nat.gcd (s * L) 2304 := by
  apply Nat.dvd_gcd
  · exact dvd_trans (Nat.gcd_dvd_left _ _)
      (Nat.mul_dvd_mul_left s hdvd)
  · exact Nat.gcd_dvd_right _ _

theorem obstruction_transports {c s A L d res : ℕ}
    (hdvd : d ∣ L) (hres : res ≡ A [MOD L])
    (hx : c + s * A ≡ 2098 [MOD Nat.gcd (s * L) 2304]) :
    c + s * res ≡ 2098 [MOD Nat.gcd (s * d) 2304] := by
  have hmul : s * res ≡ s * A [MOD s * L] :=
    Nat.ModEq.mul_left' s hres
  have h1 : c + s * res ≡ c + s * A [MOD Nat.gcd (s * L) 2304] :=
    Nat.ModEq.add_left c
      (Nat.ModEq.of_dvd (Nat.gcd_dvd_left _ _) hmul)
  have h2 : c + s * res ≡ 2098 [MOD Nat.gcd (s * L) 2304] :=
    h1.trans hx
  exact Nat.ModEq.of_dvd (gcd_dvd_gcd_of_dvd hdvd) h2

theorem non_exempt_of_obstruction {c s A L d res : ℕ}
    (hdvd : d ∣ L) (hres : res ≡ A [MOD L])
    (hx : c + s * A ≡ 2098 [MOD Nat.gcd (s * L) 2304]) :
    ¬ exempt c s d res :=
  fun hex => hex (obstruction_transports hdvd hres hx)

theorem obstruction_ne_of_exempt {c s A L d res : ℕ}
    (hdvd : d ∣ L) (hres : res ≡ A [MOD L])
    (hex : exempt c s d res) :
    ¬ (c + s * A ≡ 2098 [MOD Nat.gcd (s * L) 2304]) :=
  fun hx => non_exempt_of_obstruction hdvd hres hx hex

end CollatzConjecture.MarkedExemptObstruction
