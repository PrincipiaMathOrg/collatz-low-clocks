import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.Delayed214Families

/-!
# A centre whose two orbits stay apart blocks every finite meeting cover

`Delayed214.step q` (the scaled-integer step of `Delayed214Families`, @ryansandford,
n-b28ed17d59) is the `3x+q` shortcut on the integers: `n/2` on even `n`, `(3n+q)/2` on odd `n`.
For odd `q` it carries `q·n` to `q·T(n)` (`iterate_mul`), so the orbit of a rational point `p/q`
under the shortcut map is the `Delayed214.step q` orbit of `p`, scaled by `q`.

Take two arms `f`, `g : ℕ → ℕ` that are affine on large inputs, `f X = a X + b` and
`g X = a' X + b'` with integer coefficients. Call `p/q` (odd `q`) a centre when the
`Delayed214.step q` orbits of `a p + b q` and `a' p + b' q` never meet (`Apart`). Then
`no_finite_cover`: for every finite list of class meetings `T^i (f X) = T^j (g X)` (any
classes, any clocks, any cutoffs), no listed class contains a point of the class
`q X ≡ p (mod 2^M)`, where `M` bounds the listed depths and clocks. That class is never empty
(`centre_class`), so it holds arbitrarily large uncovered `X` (`uncovered`).

The slopes of the two arms may carry the same power of `3`; compare `AffinePairCover`, which
needs different powers. Proof: a meeting on a class of depth at least its clocks is an identity
of affine forms, so it also holds at the centre (`centre_meet`).

Instances:
* `third`: the S41 pair `t, 9t+2` at `t = -1/3` (the arms end at `0` and `-1`);
* `lowest`: the S46 Lowest pair at `t = -1`, with each of `t, 9t+1, 16t-1, 18t+1` against
  `9t+2` (ends `-1`, `-1`, the `-17` cycle and the `-17` cycle, against the cycle `-5, -7, -10`);
* `rows`: `3^n X - 1` against `9X - 5` at `X = 1/3`, for every `n`, including `n = 2`.
-/

namespace CollatzConjecture.AffineCentreCover

open Function

/-- A shift by `2K` keeps the parity and becomes a shift by `K` (even) or `3K` (odd). -/
theorem step_shift (q n K : ℤ) :
    Delayed214.step q (n + 2 * K) = Delayed214.step q n + (if n % 2 = 0 then 1 else 3) * K := by
  unfold Delayed214.step
  split_ifs <;> omega

/-- Parity-word stability on the integers: the `i`-th iterate is affine on each class
mod `2^i`. -/
theorem iterate_affine (q : ℤ) (i : ℕ) : ∀ n : ℤ, ∃ c : ℤ, ∀ s : ℤ,
    (Delayed214.step q)^[i] (n + 2 ^ i * s) = (Delayed214.step q)^[i] n + c * s := by
  induction i with
  | zero => exact fun n => ⟨1, fun s => by simp⟩
  | succ i ih =>
    intro n
    obtain ⟨c, hc⟩ := ih (Delayed214.step q n)
    refine ⟨c * (if n % 2 = 0 then 1 else 3), fun s => ?_⟩
    rw [iterate_succ_apply, iterate_succ_apply,
      show n + 2 ^ (i + 1) * s = n + 2 * (2 ^ i * s) by ring, step_shift,
      show (if n % 2 = 0 then (1 : ℤ) else 3) * (2 ^ i * s) =
        2 ^ i * ((if n % 2 = 0 then 1 else 3) * s) by ring, hc]
    ring

/-- For odd `q`, `Delayed214.step q` carries `q·n` to `q·T(n)`. -/
theorem step_mul {q : ℤ} (hq : q % 2 = 1) (n : ℕ) :
    Delayed214.step q (q * n) = q * (shortcutStep n : ℕ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [shortcutStep_two_mul, show q * ((2 * k : ℕ) : ℤ) = 2 * (q * k) by push_cast; ring]
    generalize q * (k : ℤ) = Y
    unfold Delayed214.step
    split_ifs <;> omega
  · rw [shortcutStep_two_mul_add_one,
      show q * ((2 * k + 1 : ℕ) : ℤ) = 2 * (q * k) + q by push_cast; ring,
      show q * ((3 * k + 2 : ℕ) : ℤ) = 3 * (q * k) + 2 * q by push_cast; ring]
    generalize q * (k : ℤ) = Y
    unfold Delayed214.step
    split_ifs <;> omega

theorem iterate_mul {q : ℤ} (hq : q % 2 = 1) (i : ℕ) : ∀ n : ℕ,
    (Delayed214.step q)^[i] (q * n) = q * (shortcutStep^[i] n : ℕ) := by
  induction i with
  | zero => exact fun n => by simp
  | succ i ih => exact fun n => by rw [iterate_succ_apply, iterate_succ_apply, step_mul hq, ih]

/-- The two `Delayed214.step q` orbits never meet. -/
def Apart (q F G : ℤ) : Prop := ∀ i j : ℕ, (Delayed214.step q)^[i] F ≠ (Delayed214.step q)^[j] G

/-- Two disjoint forward-invariant sets keep the orbits apart. -/
theorem apart_of {q F G : ℤ} (S S' : ℤ → Prop) (hS : ∀ x, S x → S (Delayed214.step q x))
    (hS' : ∀ x, S' x → S' (Delayed214.step q x)) (disj : ∀ x, S x → ¬S' x) (hF : S F) (hG : S' G) :
    Apart q F G := by
  have orbit : ∀ (R : ℤ → Prop), (∀ x, R x → R (Delayed214.step q x)) → ∀ x, R x → ∀ i : ℕ,
      R ((Delayed214.step q)^[i] x) := by
    intro R hR x hx i
    induction i with
    | zero => exact hx
    | succ i ih => rw [iterate_succ_apply']; exact hR _ ih
  intro i j h
  exact disj _ (orbit S hS F hF i) (h ▸ orbit S' hS' G hG j)

/-- A class `res (mod 2^dep)`, with clocks `i` on the first arm and `j` on the second, and a
cutoff `low` on the class parameter. -/
structure Cell where
  res : ℕ
  dep : ℕ
  i : ℕ
  j : ℕ
  low : ℕ

/-- The two arms meet on the class above its cutoff. -/
def Cell.Meets (f g : ℕ → ℕ) (c : Cell) : Prop :=
  ∀ t, c.low ≤ t → shortcutStep^[c.i] (f (c.res + 2 ^ c.dep * t)) =
    shortcutStep^[c.j] (g (c.res + 2 ^ c.dep * t))

/-- A common bound for the depths and clocks of a list of cells. -/
def bound : List Cell → ℕ
  | [] => 0
  | c :: l => c.dep + c.i + c.j + bound l

theorem le_bound {l : List Cell} {c : Cell} (h : c ∈ l) : c.dep + c.i + c.j ≤ bound l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [bound]
      omega
    · have := ih h
      simp only [bound]
      omega

theorem in_class {d x r low : ℕ} (hd : 0 < d) (hx : x % d = r % d) (hle : r + d * low ≤ x) :
    ∃ t, low ≤ t ∧ x = r + d * t := by
  have h0 : (x - r) % d = 0 := Nat.sub_mod_eq_zero_of_mod_eq hx
  have h1 : d * ((x - r) / d) = x - r := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
  refine ⟨(x - r) / d, (Nat.le_div_iff_mul_le hd).mpr ?_, by omega⟩
  rw [Nat.mul_comm]
  omega

/-- **The centre carries every meeting.** A meeting on a class whose depth and clocks are at
most `M`, at a class point `X` with `q X ≡ p (mod 2^M)`, gives the same clocks at the centre. -/
theorem centre_meet {f g : ℕ → ℕ} {a b a' b' q p : ℤ} {X₀ : ℕ} (hq : q % 2 = 1)
    (hf : ∀ X, X₀ ≤ X → (f X : ℤ) = a * X + b) (hg : ∀ X, X₀ ≤ X → (g X : ℤ) = a' * X + b')
    {c : Cell} (hc : c.Meets f g) {M X : ℕ} (hd : c.dep ≤ M) (hi : c.i ≤ M) (hj : c.j ≤ M)
    (hX : X % 2 ^ c.dep = c.res % 2 ^ c.dep) (hp : (2 : ℤ) ^ M ∣ q * X - p) :
    (Delayed214.step q)^[c.i] (a * p + b * q) = (Delayed214.step q)^[c.j] (a' * p + b' * q) := by
  -- the meeting at the class points `X + 2^M u`
  have meet : ∀ u : ℕ, c.res + 2 ^ c.dep * c.low + X₀ ≤ u →
      shortcutStep^[c.i] (f (X + 2 ^ M * u)) = shortcutStep^[c.j] (g (X + 2 ^ M * u)) := by
    intro u hu
    have e : 2 ^ M = 2 ^ c.dep * 2 ^ (M - c.dep) := by
      rw [← pow_add, Nat.add_sub_cancel' hd]
    have hmod : (X + 2 ^ M * u) % 2 ^ c.dep = c.res % 2 ^ c.dep := by
      rw [e, Nat.mul_assoc, Nat.add_mul_mod_self_left, hX]
    have hu' : u ≤ 2 ^ M * u := Nat.le_mul_of_pos_left u (Nat.two_pow_pos M)
    have hpos : 0 < 2 ^ c.dep := by positivity
    obtain ⟨t, ht, hxt⟩ := in_class (low := c.low) hpos hmod (by omega)
    rw [hxt]
    exact hc t ht
  -- the affine forms at the class points
  have pi : (2 : ℤ) ^ M = 2 ^ c.i * 2 ^ (M - c.i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  have pj : (2 : ℤ) ^ M = 2 ^ c.j * 2 ^ (M - c.j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  obtain ⟨cf, hcf⟩ := iterate_affine q c.i (a * (q * X) + b * q)
  obtain ⟨cg, hcg⟩ := iterate_affine q c.j (a' * (q * X) + b' * q)
  have line : ∀ u : ℕ, c.res + 2 ^ c.dep * c.low + X₀ ≤ u →
      (Delayed214.step q)^[c.i] (a * (q * X) + b * q) + cf * (a * 2 ^ (M - c.i) * q) * u =
        (Delayed214.step q)^[c.j] (a' * (q * X) + b' * q) + cg * (a' * 2 ^ (M - c.j) * q) * u := by
    intro u hu
    have hu' : u ≤ 2 ^ M * u := Nat.le_mul_of_pos_left u (Nat.two_pow_pos M)
    have hX₀ : X₀ ≤ X + 2 ^ M * u := by omega
    have m := congrArg (fun z : ℕ => q * (z : ℤ)) (meet u hu)
    rw [← iterate_mul hq, ← iterate_mul hq, hf (X + 2 ^ M * u) hX₀, hg (X + 2 ^ M * u) hX₀] at m
    have ef : q * (a * ((X + 2 ^ M * u : ℕ) : ℤ) + b) =
        (a * (q * X) + b * q) + 2 ^ c.i * (a * 2 ^ (M - c.i) * q * u) := by
      push_cast
      rw [pi]
      ring
    have eg : q * (a' * ((X + 2 ^ M * u : ℕ) : ℤ) + b') =
        (a' * (q * X) + b' * q) + 2 ^ c.j * (a' * 2 ^ (M - c.j) * q * u) := by
      push_cast
      rw [pj]
      ring
    rw [ef, eg, hcf, hcg] at m
    linear_combination m
  set U := c.res + 2 ^ c.dep * c.low + X₀
  have l1 := line U le_rfl
  have l2 := line (U + 1) (by omega)
  push_cast at l2
  set Af := (Delayed214.step q)^[c.i] (a * (q * X) + b * q)
  set Ag := (Delayed214.step q)^[c.j] (a' * (q * X) + b' * q)
  have slope : (cf * (a * 2 ^ (M - c.i)) - cg * (a' * 2 ^ (M - c.j))) * q = 0 := by
    linear_combination l2 - l1
  have hq0 : q ≠ 0 := by omega
  have slope' : cf * (a * 2 ^ (M - c.i)) = cg * (a' * 2 ^ (M - c.j)) := by
    have := (mul_eq_zero.mp slope).resolve_right hq0
    linarith
  have const : Af = Ag := by
    have h1 : Af + cf * (a * 2 ^ (M - c.i) * q) * (U : ℤ) =
        Ag + cg * (a' * 2 ^ (M - c.j) * q) * (U : ℤ) := l1
    have h2 : cf * (a * 2 ^ (M - c.i) * q) * (U : ℤ) =
        cg * (a' * 2 ^ (M - c.j) * q) * (U : ℤ) := by
      rw [show cf * (a * 2 ^ (M - c.i) * q) = cf * (a * 2 ^ (M - c.i)) * q by ring, slope']
      ring
    linarith
  -- the centre is a shift of the class point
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

/-- **No finite meeting cover near a centre.** If the centre orbits stay apart, no class of a
finite list of meetings contains a point `X` with `q X ≡ p (mod 2^M)`, `M` the list bound. -/
theorem no_finite_cover {f g : ℕ → ℕ} {a b a' b' q p : ℤ} {X₀ : ℕ} (hq : q % 2 = 1)
    (hf : ∀ X, X₀ ≤ X → (f X : ℤ) = a * X + b) (hg : ∀ X, X₀ ≤ X → (g X : ℤ) = a' * X + b')
    (apart : Apart q (a * p + b * q) (a' * p + b' * q))
    (cells : List Cell) (meets : ∀ c ∈ cells, c.Meets f g) {X : ℕ}
    (hX : (2 : ℤ) ^ bound cells ∣ q * X - p) :
    ∀ c ∈ cells, X % 2 ^ c.dep ≠ c.res % 2 ^ c.dep := by
  intro c hcm hres
  have hb := le_bound hcm
  exact apart c.i c.j
    (centre_meet hq hf hg (meets c hcm) (by omega) (by omega) (by omega) hres hX)

/-- The centre class is never empty, and it is closed under shifts by `2^M`. -/
theorem centre_class {q : ℤ} (hq : q % 2 = 1) (p : ℤ) (M : ℕ) :
    ∃ X : ℕ, ∀ k : ℕ, (2 : ℤ) ^ M ∣ q * ((X + 2 ^ M * k : ℕ) : ℤ) - p := by
  have h2 : IsCoprime q 2 := ⟨1, -(q / 2), by omega⟩
  obtain ⟨u, v, huv⟩ := h2.pow_right (n := M)
  have hpos : (0 : ℤ) < 2 ^ M := by positivity
  refine ⟨((u * p) % 2 ^ M).toNat, fun k => ?_⟩
  have hX : (((u * p) % 2 ^ M).toNat : ℤ) = (u * p) % 2 ^ M :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  push_cast
  rw [hX]
  refine ⟨q * (-(u * p / 2 ^ M)) + q * k - p * v, ?_⟩
  rw [Int.emod_def]
  linear_combination p * huv

/-- Arbitrarily large points of the centre class lie in no listed class. -/
theorem uncovered {f g : ℕ → ℕ} {a b a' b' q p : ℤ} {X₀ : ℕ} (hq : q % 2 = 1)
    (hf : ∀ X, X₀ ≤ X → (f X : ℤ) = a * X + b) (hg : ∀ X, X₀ ≤ X → (g X : ℤ) = a' * X + b')
    (apart : Apart q (a * p + b * q) (a' * p + b' * q))
    (cells : List Cell) (meets : ∀ c ∈ cells, c.Meets f g) (N : ℕ) :
    ∃ X, N ≤ X ∧ (2 : ℤ) ^ bound cells ∣ q * X - p ∧
      ∀ c ∈ cells, X % 2 ^ c.dep ≠ c.res % 2 ^ c.dep := by
  obtain ⟨X, hX⟩ := centre_class hq p (bound cells)
  have hN : N ≤ X + 2 ^ bound cells * N :=
    le_add_left (Nat.le_mul_of_pos_left N (Nat.two_pow_pos _))
  exact ⟨X + 2 ^ bound cells * N, hN, hX N,
    no_finite_cover hq hf hg apart cells meets (hX N)⟩

/-! ## Instances -/

/-- S41 at `-1/3`: the arms `t` and `9t+2` end at `0` and at `-1`. -/
theorem third (cells : List Cell) (meets : ∀ c ∈ cells, c.Meets (fun t => t) (fun t => 9 * t + 2))
    (N : ℕ) : ∃ X, N ≤ X ∧ (2 : ℤ) ^ bound cells ∣ 3 * X + 1 ∧
      ∀ c ∈ cells, X % 2 ^ c.dep ≠ c.res % 2 ^ c.dep := by
  have apart : Apart 3 (1 * (-1) + 0 * 3) (9 * (-1) + 2 * 3) := by
    refine apart_of (fun x => x = -1 ∨ x = 0) (fun x => x = -3) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl
      · show Delayed214.step 3 (-1) = -1 ∨ Delayed214.step 3 (-1) = 0
        norm_num [Delayed214.step]
      · show Delayed214.step 3 0 = -1 ∨ Delayed214.step 3 0 = 0
        norm_num [Delayed214.step]
    · intro x hx
      have hx' : x = -3 := hx
      subst hx'
      show Delayed214.step 3 (-3) = -3
      norm_num [Delayed214.step]
    · intro x hx h
      have h' : x = -3 := h
      rcases hx with rfl | rfl <;> omega
    · show (1 * (-1) + 0 * 3 : ℤ) = -1 ∨ (1 * (-1) + 0 * 3 : ℤ) = 0
      norm_num
    · show (9 * (-1) + 2 * 3 : ℤ) = -3
      norm_num
  obtain ⟨X, h1, h2, h3⟩ := uncovered (f := fun t => t) (g := fun t => 9 * t + 2)
    (X₀ := 0) (by decide) (fun X _ => by simp) (fun X _ => by simp) apart cells meets N
  exact ⟨X, h1, by simpa using h2, h3⟩

/-- The `-17` cycle of the shortcut map on the integers. -/
def cycle17 : Finset ℤ := {-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}

/-- The `-5` cycle of the shortcut map on the integers. -/
def cycle5 : Finset ℤ := {-5, -7, -10}

/-- The values `-1, -2, -4, -8`, which end at the fixed point `-1`. -/
def toMinusOne : Finset ℤ := {-1, -2, -4, -8}

theorem cycle17_closed : ∀ x ∈ cycle17, Delayed214.step 1 x ∈ cycle17 := by decide

theorem cycle5_closed : ∀ x ∈ cycle5, Delayed214.step 1 x ∈ cycle5 := by decide

theorem toMinusOne_closed : ∀ x ∈ toMinusOne, Delayed214.step 1 x ∈ toMinusOne := by decide

theorem toMinusOne_cycle5 : ∀ x ∈ toMinusOne, x ∉ cycle5 := by decide

theorem cycle17_cycle5 : ∀ x ∈ cycle17, x ∉ cycle5 := by decide

/-- S46 Lowest pair at `t = -1`: each of the paid data `t, 9t+1, 16t-1, 18t+1` against the
rejected `9t+2`. Their centre values `-1, -8, -17, -17` end at `-1` or in the `-17` cycle; the
rejected value `-7` lies in the cycle `-5, -7, -10`. -/
theorem lowest {f : ℕ → ℕ} {a b : ℤ}
    (hab : (a, b) ∈ [((1 : ℤ), (0 : ℤ)), (9, 1), (16, -1), (18, 1)])
    (hf : ∀ X, 1 ≤ X → (f X : ℤ) = a * X + b)
    (cells : List Cell) (meets : ∀ c ∈ cells, c.Meets f (fun t => 9 * t + 2)) (N : ℕ) :
    ∃ X, N ≤ X ∧ (2 : ℤ) ^ bound cells ∣ X + 1 ∧
      ∀ c ∈ cells, X % 2 ^ c.dep ≠ c.res % 2 ^ c.dep := by
  have apart : Apart 1 (a * (-1) + b * 1) (9 * (-1) + 2 * 1) := by
    have hG : (9 * (-1) + 2 * 1 : ℤ) ∈ cycle5 := by decide
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact apart_of (fun x => x ∈ toMinusOne) (fun x => x ∈ cycle5) toMinusOne_closed
        cycle5_closed toMinusOne_cycle5 (show (1 * (-1) + 0 * 1 : ℤ) ∈ toMinusOne by decide) hG
    · exact apart_of (fun x => x ∈ toMinusOne) (fun x => x ∈ cycle5) toMinusOne_closed
        cycle5_closed toMinusOne_cycle5 (show (9 * (-1) + 1 * 1 : ℤ) ∈ toMinusOne by decide) hG
    · exact apart_of (fun x => x ∈ cycle17) (fun x => x ∈ cycle5) cycle17_closed
        cycle5_closed cycle17_cycle5 (show (16 * (-1) + (-1) * 1 : ℤ) ∈ cycle17 by decide) hG
    · exact apart_of (fun x => x ∈ cycle17) (fun x => x ∈ cycle5) cycle17_closed
        cycle5_closed cycle17_cycle5 (show (18 * (-1) + 1 * 1 : ℤ) ∈ cycle17 by decide) hG
  obtain ⟨X, h1, h2, h3⟩ := uncovered (g := fun t => 9 * t + 2) (X₀ := 1) (by decide) hf
    (fun X _ => by simp) apart cells meets N
  exact ⟨X, h1, by simpa using h2, h3⟩

/-- The rows `T^h(3^n X - 1) = T^h(9X - 5)` near `X = 1/3`, for every `n`. The centre values
are `3^n - 3 ≥ -2` and `-6`; the first orbit stays in `[-2, ∞)`, the second at `-6, -3`. -/
theorem rows (n : ℕ) (cells : List Cell)
    (meets : ∀ c ∈ cells, c.Meets (fun X => 3 ^ n * X - 1) (fun X => 9 * X - 5)) (N : ℕ) :
    ∃ X, N ≤ X ∧ (2 : ℤ) ^ bound cells ∣ 3 * X - 1 ∧
      ∀ c ∈ cells, X % 2 ^ c.dep ≠ c.res % 2 ^ c.dep := by
  have apart : Apart 3 (3 ^ n * 1 + (-1) * 3) (9 * 1 + (-5) * 3) := by
    refine apart_of (fun x => -2 ≤ x) (fun x => x = -6 ∨ x = -3) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : -2 ≤ x := hx
      show -2 ≤ Delayed214.step 3 x
      unfold Delayed214.step
      split_ifs <;> omega
    · intro x hx
      rcases hx with rfl | rfl
      · show Delayed214.step 3 (-6) = -6 ∨ Delayed214.step 3 (-6) = -3
        norm_num [Delayed214.step]
      · show Delayed214.step 3 (-3) = -6 ∨ Delayed214.step 3 (-3) = -3
        norm_num [Delayed214.step]
    · intro x hx h
      have hx' : -2 ≤ x := hx
      rcases h with rfl | rfl <;> omega
    · show (-2 : ℤ) ≤ 3 ^ n * 1 + (-1) * 3
      have : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      linarith
    · show (9 * 1 + (-5) * 3 : ℤ) = -6 ∨ (9 * 1 + (-5) * 3 : ℤ) = -3
      norm_num
  have hf : ∀ X : ℕ, 1 ≤ X → ((3 ^ n * X - 1 : ℕ) : ℤ) = 3 ^ n * X + -1 := by
    intro X hX
    have h1 : 1 ≤ 3 ^ n * X := Nat.mul_pos (by positivity) hX
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hg : ∀ X : ℕ, 1 ≤ X → ((9 * X - 5 : ℕ) : ℤ) = 9 * X + -5 := by
    intro X hX
    omega
  exact uncovered (X₀ := 1) (by decide) hf hg apart cells meets N

#print axioms iterate_affine
#print axioms iterate_mul
#print axioms apart_of
#print axioms centre_meet
#print axioms no_finite_cover
#print axioms centre_class
#print axioms uncovered
#print axioms third
#print axioms lowest
#print axioms rows

end CollatzConjecture.AffineCentreCover
