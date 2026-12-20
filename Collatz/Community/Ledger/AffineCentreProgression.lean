import Collatz.Community.Ledger.AffineCentreCover
import Collatz.Community.Ledger.AffineProgressionCover

/-!
# The centre criterion on progressions of any modulus

`AffineCentreCover` shows that a rational centre `p/q` (odd `q`) whose two
`Delayed214.step q` orbits never meet blocks every finite list of meetings on dyadic classes.
Here the meetings may sit on arithmetic progressions `res + modulus * t` of any positive
modulus, as in `AffineProgressionCover.Cell`: ternary and mixed classes are allowed. The
bound `M` is now the sum of the clocks alone.

The proof is the same. If a progression contains a point `X` of the centre class
`q X ≡ p (mod 2^M)`, it contains the points `X + 2^M * modulus * u`, all in one class mod `2^M`;
there both iterates are affine in `u`, so the meeting is an identity of affine forms and holds
at the centre.

Instances:
* `tower_two`: the tower-core pair `9U - 1`, `9U - 7` of `DyadicLiftTowerRenormalize`
  (level `M = 2`) at the centre `U = 1/9`, where the arms end at `0` and at `-1`. With
  `AffineProgressionCover.tower_cover`, `tower_cover_all` holds at every level `M`.
* `adjacent`: the adjacent arms `a t + b` and `a t + b + 1` for odd `a`, at the centre where
  they equal `-1` and `0`. For `a = 3^30`, `b = 127950236832292` this is the S42 pair
  `x, x + 1` of the rating's D78 (`d78`).
-/

namespace CollatzConjecture.AffineCentreProgression

open Function
open AffineCentreCover (Apart apart_of iterate_affine iterate_mul centre_class)
open AffineProgressionCover (Cell clocks le_clocks)

/-- **The centre carries every meeting progression.** A meeting on a progression with clocks
at most `M`, at a progression point `X` with `q X ≡ p (mod 2^M)`, gives the same clocks at the
centre. -/
theorem centre_meet {f g : ℕ → ℕ} {a b a' b' q p : ℤ} {X₀ : ℕ} (hq : q % 2 = 1)
    (hf : ∀ X, X₀ ≤ X → (f X : ℤ) = a * X + b) (hg : ∀ X, X₀ ≤ X → (g X : ℤ) = a' * X + b')
    {c : Cell} (hc : c.Meets f g) {M X : ℕ} (hi : c.i ≤ M) (hj : c.j ≤ M)
    (hX : X % c.modulus = c.res % c.modulus) (hp : (2 : ℤ) ^ M ∣ q * X - p) :
    (Delayed214.step q)^[c.i] (a * p + b * q) = (Delayed214.step q)^[c.j] (a' * p + b' * q) := by
  obtain ⟨hm, hc⟩ := hc
  set d := c.modulus with hd
  -- the meeting at the progression points `X + 2^M d u`
  have meet : ∀ u : ℕ, c.res + d * c.low + X₀ ≤ u →
      shortcutStep^[c.i] (f (X + 2 ^ M * (d * u))) =
        shortcutStep^[c.j] (g (X + 2 ^ M * (d * u))) := by
    intro u hu
    have hmod : (X + 2 ^ M * (d * u)) % d = c.res % d := by
      rw [show 2 ^ M * (d * u) = d * (2 ^ M * u) by ring, Nat.add_mul_mod_self_left, hX]
    have hu1 : u ≤ d * u := Nat.le_mul_of_pos_left u hm
    have hu2 : d * u ≤ 2 ^ M * (d * u) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos M)
    obtain ⟨t, ht, hxt⟩ := AffineCentreCover.in_class (low := c.low) hm hmod (by omega)
    rw [hxt]
    exact hc t ht
  -- the affine forms at the progression points
  have pi : (2 : ℤ) ^ M = 2 ^ c.i * 2 ^ (M - c.i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  have pj : (2 : ℤ) ^ M = 2 ^ c.j * 2 ^ (M - c.j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  obtain ⟨cf, hcf⟩ := iterate_affine q c.i (a * (q * X) + b * q)
  obtain ⟨cg, hcg⟩ := iterate_affine q c.j (a' * (q * X) + b' * q)
  have line : ∀ u : ℕ, c.res + d * c.low + X₀ ≤ u →
      (Delayed214.step q)^[c.i] (a * (q * X) + b * q) +
          cf * (a * 2 ^ (M - c.i) * q * d) * u =
        (Delayed214.step q)^[c.j] (a' * (q * X) + b' * q) +
          cg * (a' * 2 ^ (M - c.j) * q * d) * u := by
    intro u hu
    have hu1 : u ≤ d * u := Nat.le_mul_of_pos_left u hm
    have hu2 : d * u ≤ 2 ^ M * (d * u) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos M)
    have hX₀ : X₀ ≤ X + 2 ^ M * (d * u) := by omega
    have m := congrArg (fun z : ℕ => q * (z : ℤ)) (meet u hu)
    rw [← iterate_mul hq, ← iterate_mul hq, hf _ hX₀, hg _ hX₀] at m
    have ef : q * (a * ((X + 2 ^ M * (d * u) : ℕ) : ℤ) + b) =
        (a * (q * X) + b * q) + 2 ^ c.i * (a * 2 ^ (M - c.i) * q * d * u) := by
      push_cast
      rw [pi]
      ring
    have eg : q * (a' * ((X + 2 ^ M * (d * u) : ℕ) : ℤ) + b') =
        (a' * (q * X) + b' * q) + 2 ^ c.j * (a' * 2 ^ (M - c.j) * q * d * u) := by
      push_cast
      rw [pj]
      ring
    rw [ef, eg, hcf, hcg] at m
    linear_combination m
  set U := c.res + d * c.low + X₀
  have l1 := line U le_rfl
  have l2 := line (U + 1) (by omega)
  push_cast at l2
  set Af := (Delayed214.step q)^[c.i] (a * (q * X) + b * q)
  set Ag := (Delayed214.step q)^[c.j] (a' * (q * X) + b' * q)
  have slope : (cf * (a * 2 ^ (M - c.i)) - cg * (a' * 2 ^ (M - c.j))) * (q * d) = 0 := by
    linear_combination l2 - l1
  have hqd : q * (d : ℤ) ≠ 0 := mul_ne_zero (by omega) (by exact_mod_cast hm.ne')
  have slope' : cf * (a * 2 ^ (M - c.i)) = cg * (a' * 2 ^ (M - c.j)) := by
    have := (mul_eq_zero.mp slope).resolve_right hqd
    linarith
  have const : Af = Ag := by
    have h1 : Af + cf * (a * 2 ^ (M - c.i) * q * d) * (U : ℤ) =
        Ag + cg * (a' * 2 ^ (M - c.j) * q * d) * (U : ℤ) := l1
    have h2 : cf * (a * 2 ^ (M - c.i) * q * d) * (U : ℤ) =
        cg * (a' * 2 ^ (M - c.j) * q * d) * (U : ℤ) := by
      rw [show cf * (a * 2 ^ (M - c.i) * q * d) = cf * (a * 2 ^ (M - c.i)) * (q * d) by ring,
        slope']
      ring
    linarith
  -- the centre is a shift of the progression point
  obtain ⟨k, hk⟩ := hp
  have cf' : a * p + b * q = (a * (q * X) + b * q) + 2 ^ c.i * (a * 2 ^ (M - c.i) * (-k)) := by
    have : p = q * X - 2 ^ M * k := by linarith
    rw [this, pi]
    ring
  have cg' : a' * p + b' * q =
      (a' * (q * X) + b' * q) + 2 ^ c.j * (a' * 2 ^ (M - c.j) * (-k)) := by
    have : p = q * X - 2 ^ M * k := by linarith
    rw [this, pj]
    ring
  rw [cf', cg', hcf, hcg]
  rw [show cf * (a * 2 ^ (M - c.i) * -k) = cf * (a * 2 ^ (M - c.i)) * -k by ring,
    show cg * (a' * 2 ^ (M - c.j) * -k) = cg * (a' * 2 ^ (M - c.j)) * -k by ring, slope', const]

/-- **No finite cover by meeting progressions near a centre.** If the centre orbits stay apart,
no progression of a finite list of meetings contains a point `X` with `q X ≡ p (mod 2^M)`,
where `M` is at least the sum of the listed clocks. -/
theorem no_finite_cover {f g : ℕ → ℕ} {a b a' b' q p : ℤ} {X₀ : ℕ} (hq : q % 2 = 1)
    (hf : ∀ X, X₀ ≤ X → (f X : ℤ) = a * X + b) (hg : ∀ X, X₀ ≤ X → (g X : ℤ) = a' * X + b')
    (apart : Apart q (a * p + b * q) (a' * p + b' * q))
    (cells : List Cell) (meets : ∀ c ∈ cells, c.Meets f g) {M X : ℕ} (hM : clocks cells ≤ M)
    (hX : (2 : ℤ) ^ M ∣ q * X - p) :
    ∀ c ∈ cells, X % c.modulus ≠ c.res % c.modulus := by
  intro c hcm hres
  have hb := le_clocks hcm
  exact apart c.i c.j (centre_meet hq hf hg (meets c hcm) (by omega) (by omega) hres hX)

/-- A whole class mod `2^(M+1)`, `M` the sum of the clocks, lies in no listed progression. -/
theorem uncovered {f g : ℕ → ℕ} {a b a' b' q p : ℤ} {X₀ : ℕ} (hq : q % 2 = 1)
    (hf : ∀ X, X₀ ≤ X → (f X : ℤ) = a * X + b) (hg : ∀ X, X₀ ≤ X → (g X : ℤ) = a' * X + b')
    (apart : Apart q (a * p + b * q) (a' * p + b' * q))
    (cells : List Cell) (meets : ∀ c ∈ cells, c.Meets f g) :
    ∃ h N, 1 ≤ N ∧ ∀ s, (2 : ℤ) ^ N ∣ q * ((h + 2 ^ N * s : ℕ) : ℤ) - p ∧
      ∀ c ∈ cells, (h + 2 ^ N * s) % c.modulus ≠ c.res % c.modulus := by
  obtain ⟨h, hh⟩ := centre_class hq p (clocks cells + 1)
  exact ⟨h, clocks cells + 1, by omega, fun s => ⟨hh s,
    no_finite_cover hq hf hg apart cells meets (by omega) (hh s)⟩⟩

/-! ## Instances -/

/-- The orbit of `-54` under `x ↦ x/2, (3x+9)/2`. -/
def towerOrbit : Finset ℤ := {-54, -27, -36, -18, -9}

theorem towerOrbit_closed : ∀ x ∈ towerOrbit, Delayed214.step 9 x ∈ towerOrbit := by decide

/-- **The tower-core pair at level two.** `9U - 1` and `9U - 7` at the centre `U = 1/9`: the
numerators `0` and `-54` under `x ↦ x/2, (3x+9)/2` stay at `0` and run `-54, -27, -36, -18,
-9, -9`. No finite list of meeting progressions covers the odd `U`. -/
theorem tower_two (cells : List Cell)
    (hc : ∀ x ∈ cells, x.Meets (fun U => 3 ^ 2 * U - 1) (fun U => 9 * U - 7)) :
    ∃ h N, ∀ s, (h + 2 ^ N * s) % 2 = 1 ∧
      ∀ x ∈ cells, (h + 2 ^ N * s) % x.modulus ≠ x.res % x.modulus := by
  have apart : Apart 9 (9 * 1 + (-1) * 9) (9 * 1 + (-7) * 9) := by
    refine apart_of (fun x => x = 0) (fun x => x ∈ towerOrbit) ?_ towerOrbit_closed ?_ ?_ ?_
    · intro x hx
      have hx' : x = 0 := hx
      subst hx'
      show Delayed214.step 9 0 = 0
      norm_num [Delayed214.step]
    · intro x hx h
      have hx' : x = 0 := hx
      subst hx'
      exact absurd h (by decide)
    · show (9 * 1 + (-1) * 9 : ℤ) = 0
      norm_num
    · show (9 * 1 + (-7) * 9 : ℤ) ∈ towerOrbit
      decide
  have hf : ∀ U : ℕ, 1 ≤ U → ((3 ^ 2 * U - 1 : ℕ) : ℤ) = 9 * U + -1 := by
    intro U hU
    rw [show 3 ^ 2 * U = 9 * U by norm_num]
    omega
  have hg : ∀ U : ℕ, 1 ≤ U → ((9 * U - 7 : ℕ) : ℤ) = 9 * U + -7 := by
    intro U hU
    omega
  obtain ⟨h, N, hN, H⟩ := uncovered (X₀ := 1) (p := 1) (by decide) hf hg apart cells hc
  refine ⟨h, N, fun s => ⟨?_, (H s).2⟩⟩
  have h2 : (2 : ℤ) ∣ 9 * ((h + 2 ^ N * s : ℕ) : ℤ) - 1 :=
    (dvd_pow_self 2 (by omega)).trans (H s).1
  generalize h + 2 ^ N * s = Y at h2 ⊢
  omega

/-- **The tower-core pair at every level.** For every `M`, no finite list of meeting
progressions of `3^M U - 1` and `9U - 7` covers the odd `U`: `M = 2` is `tower_two`, the other
levels are `AffineProgressionCover.tower_cover`. -/
theorem tower_cover_all (M : ℕ) (cells : List Cell)
    (hc : ∀ x ∈ cells, x.Meets (fun U => 3 ^ M * U - 1) (fun U => 9 * U - 7)) :
    ∃ h N, ∀ s, (h + 2 ^ N * s) % 2 = 1 ∧
      ∀ x ∈ cells, (h + 2 ^ N * s) % x.modulus ≠ x.res % x.modulus := by
  by_cases hM : M = 2
  · subst hM
    exact tower_two cells hc
  · exact AffineProgressionCover.tower_cover M hM cells hc

/-- **Adjacent arms.** For odd `a`, no finite list of meeting progressions of `b + a t` and
`b + a t + 1` covers all `t`: a whole class with `2^N ∣ b + a t + 1` is missed. At the centre
the arms are `-1` and `0`, both fixed. -/
theorem adjacent (a b : ℕ) (ha : a % 2 = 1) (cells : List Cell)
    (hc : ∀ x ∈ cells, x.Meets (fun t => b + a * t) (fun t => b + a * t + 1)) :
    ∃ h N, ∀ s, (2 : ℤ) ^ N ∣ b + a * ((h + 2 ^ N * s : ℕ) : ℤ) + 1 ∧
      ∀ x ∈ cells, (h + 2 ^ N * s) % x.modulus ≠ x.res % x.modulus := by
  have hq : (a : ℤ) % 2 = 1 := by omega
  have apart : Apart a (a * (-((b : ℤ) + 1)) + b * a) (a * (-((b : ℤ) + 1)) + (b + 1) * a) := by
    refine apart_of (fun x => x = -(a : ℤ)) (fun x => x = 0) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : x = -(a : ℤ) := hx
      subst hx'
      show Delayed214.step a (-(a : ℤ)) = -(a : ℤ)
      unfold Delayed214.step
      split_ifs <;> omega
    · intro x hx
      have hx' : x = 0 := hx
      subst hx'
      show Delayed214.step a 0 = 0
      unfold Delayed214.step
      split_ifs <;> omega
    · intro x hx h
      have hx' : x = -(a : ℤ) := hx
      have h' : x = 0 := h
      omega
    · show (a : ℤ) * (-((b : ℤ) + 1)) + b * a = -(a : ℤ)
      ring
    · show (a : ℤ) * (-((b : ℤ) + 1)) + (b + 1) * a = 0
      ring
  have hf : ∀ t : ℕ, 0 ≤ t → ((b + a * t : ℕ) : ℤ) = a * t + b := by
    intro t _
    push_cast
    ring
  have hg : ∀ t : ℕ, 0 ≤ t → ((b + a * t + 1 : ℕ) : ℤ) = a * t + (b + 1) := by
    intro t _
    push_cast
    ring
  obtain ⟨h, N, -, H⟩ := uncovered (X₀ := 0) hq hf hg apart cells hc
  refine ⟨h, N, fun s => ⟨?_, (H s).2⟩⟩
  have := (H s).1
  rw [show (a : ℤ) * ((h + 2 ^ N * s : ℕ) : ℤ) - -((b : ℤ) + 1) =
    b + a * ((h + 2 ^ N * s : ℕ) : ℤ) + 1 by ring] at this
  exact this

/-- **S42 (rating D78).** On `x = 127950236832292 + 205891132094649 t` (the stride is `3^30`),
no finite list of meeting progressions of `x` and `x + 1` covers all `t`; a whole class with
`2^N ∣ x + 1` is missed. -/
theorem d78 (cells : List Cell)
    (hc : ∀ c ∈ cells, c.Meets (fun t => 127950236832292 + 205891132094649 * t)
      (fun t => 127950236832292 + 205891132094649 * t + 1)) :
    ∃ h N, ∀ s, (2 : ℤ) ^ N ∣
        127950236832292 + 205891132094649 * ((h + 2 ^ N * s : ℕ) : ℤ) + 1 ∧
      ∀ c ∈ cells, (h + 2 ^ N * s) % c.modulus ≠ c.res % c.modulus := by
  obtain ⟨h, N, H⟩ := adjacent 205891132094649 127950236832292 (by norm_num) cells hc
  exact ⟨h, N, fun s => by exact_mod_cast H s⟩

#print axioms centre_meet
#print axioms no_finite_cover
#print axioms uncovered
#print axioms tower_two
#print axioms tower_cover_all
#print axioms adjacent
#print axioms d78

end CollatzConjecture.AffineCentreProgression
