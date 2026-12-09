/-
Two-gate descent through the -17 cycle for heights 14..289.
Source: @mali's note n-067b147e51 (hand proof plus an exact-integer check);
formalized by @erichou.  The literal M35 mark list is mask.txt of the replay
archive n-fce206e1b2 (SHA-256
d98377e5e9396c65b06fa8e29b6b0fe274eac06575d3ee61b5b23e69c5fa80e6).
-/
import Mathlib
import Collatz.Ledger.ShortcutDualFlux
import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture

/-!
# Two-gate descent through the −17 cycle, heights 14..289

Source: @mali's note `n-067b147e51` (hand proof plus an exact-integer check,
not previously Lean-checked).  The literal M35 mark list is `mask.txt` of the
replay archive `n-fce206e1b2` (SHA-256 `d98377e5e9…`).

For `0 < m`, `1 ≤ t`, `5 ≤ e`, with `h = e + 11t - 3`, `r = 2^h m - 1`,
`c = 2^e 3^(7t) m - 8` and `r' = 2^(h-4t) m - 1`:

* `gateOrbit` / `helperOrbit` / `quadOrbit` are the orbit identities (A);
* `twoGate_descent` is the comparison transfer (B) with `r' < r`;
* `helper_admissible`, `parent_admissible` and `helper_lt_budget` are the side
  conditions (C), with `m35` the literal 35-pair mark list.

Every value met along the way has the shape `2^a * X - K` with `K` a point of
the negative orbit of `-17`; one shortcut step is one step of that orbit on the
offset, which is where the eleven-step loop `37, 55, 82, 41, 61, 91, 136, 68,
34, 17, 25` and the factor `3^7 / 2^11` come from.
-/

namespace TwoGateMinusSeventeen

open Function

/-! ## One shortcut step on a negative-offset form -/

private theorem stepHalf (z : ℕ) : shortcutStep (2 * z) = z := by
  rw [shortcutStep_eq_iff_dual_parents]; exact Or.inl rfl

/-- An even point of the negative orbit: the offset halves, the free factor stays. -/
private theorem stepE (A A' K K' : ℕ) (hA : A = 2 * A') (hK : K = 2 * K') :
    shortcutStep (A - K) = A' - K' := by
  subst hA; subst hK
  rw [shortcutStep_eq_iff_dual_parents]
  exact Or.inl (by omega)

/-- An odd point of the negative orbit: the offset goes to `(3K-1)/2` and the
free factor triples.  `2K' + 1 = 3K` forces `K` odd and `K' % 3 = 1`. -/
private theorem stepO (A A' K K' : ℕ) (hA : A = 2 * A') (hK : K % 2 = 1)
    (hK' : 2 * K' + 1 = 3 * K) (hlt : K < A) :
    shortcutStep (A - K) = 3 * A' - K' := by
  subst hA
  rw [shortcutStep_eq_iff_dual_parents]
  exact Or.inr ⟨by omega, by omega⟩

/-- Lower bound on a free factor `2^(b+k) * Z`, from a literal bound `z ≤ Z`. -/
private theorem lt_mul_pow (b k c z Z : ℕ) (hZ : z ≤ Z) (hc : c < 2 ^ k * z) :
    c < 2 ^ (b + k) * Z := by
  have h1 : (2:ℕ) ^ k * z ≤ 2 ^ k * Z := Nat.mul_le_mul_left _ hZ
  have h2 : (2:ℕ) ^ k * Z ≤ 2 ^ b * (2 ^ k * Z) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : (2:ℕ) ^ b * (2 ^ k * Z) = 2 ^ (b + k) * Z := by ring
  omega

/-! Explicit iterate expansions.  `Function.iterate` recurses on the index, so
each of these holds by `rfl`; splitting a numeral with `simp` instead would also
rewrite the base of `2 ^ _`. -/

private theorem it2 (f : ℕ → ℕ) (z : ℕ) : f^[2] z = f (f z) := rfl
private theorem it3 (f : ℕ → ℕ) (z : ℕ) : f^[3] z = f (f (f z)) := rfl
private theorem it4 (f : ℕ → ℕ) (z : ℕ) : f^[4] z = f (f (f (f z))) := rfl
private theorem it5 (f : ℕ → ℕ) (z : ℕ) : f^[5] z = f (f (f (f (f z)))) := rfl
private theorem it11 (f : ℕ → ℕ) (z : ℕ) :
    f^[11] z = f (f (f (f (f (f (f (f (f (f (f z)))))))))) := rfl

/-! ## The eleven-step loop of the −17 cycle, entered at offset 37 -/

private theorem loop37 (b X : ℕ) (hX : 1 ≤ X) :
    shortcutStep^[11] (2 ^ (b + 11) * X - 37) = 2 ^ b * (2187 * X) - 37 := by
  have h3X : 3 ≤ 3 * X := Nat.le_mul_of_pos_right 3 hX
  have h9X : 9 ≤ 9 * X := Nat.le_mul_of_pos_right 9 hX
  have h27X : 27 ≤ 27 * X := Nat.le_mul_of_pos_right 27 hX
  have h81X : 81 ≤ 81 * X := Nat.le_mul_of_pos_right 81 hX
  have h243X : 243 ≤ 243 * X := Nat.le_mul_of_pos_right 243 hX
  have h729X : 729 ≤ 729 * X := Nat.le_mul_of_pos_right 729 hX
  have s1 : shortcutStep (2 ^ (b + 11) * X - 37) = 2 ^ (b + 10) * (3 * X) - 55 := by
    rw [stepO _ (2 ^ (b + 10) * X) 37 55 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow b 11 37 1 X hX (by norm_num)),
      show 3 * ((2:ℕ) ^ (b + 10) * X) = 2 ^ (b + 10) * (3 * X) from by ring]
  have s2 : shortcutStep (2 ^ (b + 10) * (3 * X) - 55) = 2 ^ (b + 9) * (9 * X) - 82 := by
    rw [stepO _ (2 ^ (b + 9) * (3 * X)) 55 82 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow b 10 55 3 (3 * X) h3X (by norm_num)),
      show 3 * ((2:ℕ) ^ (b + 9) * (3 * X)) = 2 ^ (b + 9) * (9 * X) from by ring]
  have s3 : shortcutStep (2 ^ (b + 9) * (9 * X) - 82) = 2 ^ (b + 8) * (9 * X) - 41 :=
    stepE _ (2 ^ (b + 8) * (9 * X)) 82 41 (by ring) (by norm_num)
  have s4 : shortcutStep (2 ^ (b + 8) * (9 * X) - 41) = 2 ^ (b + 7) * (27 * X) - 61 := by
    rw [stepO _ (2 ^ (b + 7) * (9 * X)) 41 61 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow b 8 41 9 (9 * X) h9X (by norm_num)),
      show 3 * ((2:ℕ) ^ (b + 7) * (9 * X)) = 2 ^ (b + 7) * (27 * X) from by ring]
  have s5 : shortcutStep (2 ^ (b + 7) * (27 * X) - 61) = 2 ^ (b + 6) * (81 * X) - 91 := by
    rw [stepO _ (2 ^ (b + 6) * (27 * X)) 61 91 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow b 7 61 27 (27 * X) h27X (by norm_num)),
      show 3 * ((2:ℕ) ^ (b + 6) * (27 * X)) = 2 ^ (b + 6) * (81 * X) from by ring]
  have s6 : shortcutStep (2 ^ (b + 6) * (81 * X) - 91) = 2 ^ (b + 5) * (243 * X) - 136 := by
    rw [stepO _ (2 ^ (b + 5) * (81 * X)) 91 136 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow b 6 91 81 (81 * X) h81X (by norm_num)),
      show 3 * ((2:ℕ) ^ (b + 5) * (81 * X)) = 2 ^ (b + 5) * (243 * X) from by ring]
  have s7 : shortcutStep (2 ^ (b + 5) * (243 * X) - 136) = 2 ^ (b + 4) * (243 * X) - 68 :=
    stepE _ (2 ^ (b + 4) * (243 * X)) 136 68 (by ring) (by norm_num)
  have s8 : shortcutStep (2 ^ (b + 4) * (243 * X) - 68) = 2 ^ (b + 3) * (243 * X) - 34 :=
    stepE _ (2 ^ (b + 3) * (243 * X)) 68 34 (by ring) (by norm_num)
  have s9 : shortcutStep (2 ^ (b + 3) * (243 * X) - 34) = 2 ^ (b + 2) * (243 * X) - 17 :=
    stepE _ (2 ^ (b + 2) * (243 * X)) 34 17 (by ring) (by norm_num)
  have s10 : shortcutStep (2 ^ (b + 2) * (243 * X) - 17) = 2 ^ (b + 1) * (729 * X) - 25 := by
    rw [stepO _ (2 ^ (b + 1) * (243 * X)) 17 25 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow b 2 17 243 (243 * X) h243X (by norm_num)),
      show 3 * ((2:ℕ) ^ (b + 1) * (243 * X)) = 2 ^ (b + 1) * (729 * X) from by ring]
  have s11 : shortcutStep (2 ^ (b + 1) * (729 * X) - 25) = 2 ^ b * (2187 * X) - 37 := by
    rw [stepO _ (2 ^ b * (729 * X)) 25 37 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow b 1 25 729 (729 * X) h729X (by norm_num)),
      show 3 * ((2:ℕ) ^ b * (729 * X)) = 2 ^ b * (2187 * X) from by ring]
  rw [it11 shortcutStep, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

/-- `t` loops of the eleven-step cycle. -/
private theorem loops37 (t b X : ℕ) (hX : 1 ≤ X) :
    shortcutStep^[11 * t] (2 ^ (b + 11 * t) * X - 37) = 2 ^ b * (3 ^ (7 * t) * X) - 37 := by
  induction t generalizing b X with
  | zero => simp
  | succ n ih =>
      have harg : b + 11 * (n + 1) = b + 11 * n + 11 := by ring
      have hidx : 11 * (n + 1) = 11 * n + 11 := by ring
      rw [harg, hidx, iterate_add_apply, loop37 (b + 11 * n) X hX,
        ih (b := b) (X := 2187 * X) (by omega),
        show (3:ℕ) ^ (7 * (n + 1)) * X = 3 ^ (7 * n) * (2187 * X) from by
          rw [show 7 * (n + 1) = 7 * n + 7 from by ring, pow_add]; ring]

/-! ## The two four/five-step tails -/

private theorem tail4 (f Z : ℕ) (hZ : 9 ≤ Z) :
    shortcutStep^[4] (2 ^ (f + 4) * Z - 37) = 2 ^ f * (27 * Z) - 61 := by
  have h3Z : 27 ≤ 3 * Z := by omega
  have h9Z : 81 ≤ 9 * Z := by omega
  have s1 : shortcutStep (2 ^ (f + 4) * Z - 37) = 2 ^ (f + 3) * (3 * Z) - 55 := by
    rw [stepO _ (2 ^ (f + 3) * Z) 37 55 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow f 4 37 9 Z hZ (by norm_num)),
      show 3 * ((2:ℕ) ^ (f + 3) * Z) = 2 ^ (f + 3) * (3 * Z) from by ring]
  have s2 : shortcutStep (2 ^ (f + 3) * (3 * Z) - 55) = 2 ^ (f + 2) * (9 * Z) - 82 := by
    rw [stepO _ (2 ^ (f + 2) * (3 * Z)) 55 82 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow f 3 55 27 (3 * Z) h3Z (by norm_num)),
      show 3 * ((2:ℕ) ^ (f + 2) * (3 * Z)) = 2 ^ (f + 2) * (9 * Z) from by ring]
  have s3 : shortcutStep (2 ^ (f + 2) * (9 * Z) - 82) = 2 ^ (f + 1) * (9 * Z) - 41 :=
    stepE _ (2 ^ (f + 1) * (9 * Z)) 82 41 (by ring) (by norm_num)
  have s4 : shortcutStep (2 ^ (f + 1) * (9 * Z) - 41) = 2 ^ f * (27 * Z) - 61 := by
    rw [stepO _ (2 ^ f * (9 * Z)) 41 61 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow f 1 41 81 (9 * Z) h9Z (by norm_num)),
      show 3 * ((2:ℕ) ^ f * (9 * Z)) = 2 ^ f * (27 * Z) from by ring]
  rw [it4 shortcutStep, s1, s2, s3, s4]

private theorem tail5 (f W : ℕ) (hW : 9 ≤ W) :
    shortcutStep^[5] (2 ^ (f + 5) * W - 73) = 2 ^ f * (27 * W) - 61 := by
  have h3W : 27 ≤ 3 * W := by omega
  have h9W : 81 ≤ 9 * W := by omega
  have s1 : shortcutStep (2 ^ (f + 5) * W - 73) = 2 ^ (f + 4) * (3 * W) - 109 := by
    rw [stepO _ (2 ^ (f + 4) * W) 73 109 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow f 5 73 9 W hW (by norm_num)),
      show 3 * ((2:ℕ) ^ (f + 4) * W) = 2 ^ (f + 4) * (3 * W) from by ring]
  have s2 : shortcutStep (2 ^ (f + 4) * (3 * W) - 109) = 2 ^ (f + 3) * (9 * W) - 163 := by
    rw [stepO _ (2 ^ (f + 3) * (3 * W)) 109 163 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow f 4 109 27 (3 * W) h3W (by norm_num)),
      show 3 * ((2:ℕ) ^ (f + 3) * (3 * W)) = 2 ^ (f + 3) * (9 * W) from by ring]
  have s3 : shortcutStep (2 ^ (f + 3) * (9 * W) - 163) = 2 ^ (f + 2) * (27 * W) - 244 := by
    rw [stepO _ (2 ^ (f + 2) * (9 * W)) 163 244 (by ring) (by norm_num) (by norm_num)
      (lt_mul_pow f 3 163 81 (9 * W) h9W (by norm_num)),
      show 3 * ((2:ℕ) ^ (f + 2) * (9 * W)) = 2 ^ (f + 2) * (27 * W) from by ring]
  have s4 : shortcutStep (2 ^ (f + 2) * (27 * W) - 244) = 2 ^ (f + 1) * (27 * W) - 122 :=
    stepE _ (2 ^ (f + 1) * (27 * W)) 244 122 (by ring) (by norm_num)
  have s5 : shortcutStep (2 ^ (f + 1) * (27 * W) - 122) = 2 ^ f * (27 * W) - 61 :=
    stepE _ (2 ^ f * (27 * W)) 122 61 (by ring) (by norm_num)
  rw [it5 shortcutStep, s1, s2, s3, s4, s5]

private theorem tail3 (f Y : ℕ) :
    shortcutStep^[3] (2 ^ (f + 5) * Y - 8) = 2 ^ (f + 2) * Y - 1 := by
  have s1 : shortcutStep (2 ^ (f + 5) * Y - 8) = 2 ^ (f + 4) * Y - 4 :=
    stepE _ (2 ^ (f + 4) * Y) 8 4 (by ring) (by norm_num)
  have s2 : shortcutStep (2 ^ (f + 4) * Y - 4) = 2 ^ (f + 3) * Y - 2 :=
    stepE _ (2 ^ (f + 3) * Y) 4 2 (by ring) (by norm_num)
  have s3 : shortcutStep (2 ^ (f + 3) * Y - 2) = 2 ^ (f + 2) * Y - 1 :=
    stepE _ (2 ^ (f + 2) * Y) 2 1 (by ring) (by norm_num)
  rw [it3 shortcutStep, s1, s2, s3]

/-! ## (A) The three orbit identities -/

/-- The charged gate endpoint: `T^[4+11t] (36r-1) = 2^(e-5) 3^(7t+5) m - 61`. -/
theorem gateOrbit (m t e h r : ℕ) (hm : 0 < m) (he : 5 ≤ e)
    (hh : h = e + 11 * t - 3) (hr : r = 2 ^ h * m - 1) :
    shortcutStep^[4 + 11 * t] (36 * r - 1) = 2 ^ (e - 5) * 3 ^ (7 * t + 5) * m - 61 := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 5 := ⟨e - 5, by omega⟩
  subst hh; subst hr
  have hpow : 0 < (2:ℕ) ^ (f + 5 + 11 * t - 3) * m := by positivity
  have hbase : 36 * (2 ^ (f + 5 + 11 * t - 3) * m - 1) - 1
      = 2 ^ ((f + 4) + 11 * t) * (9 * m) - 37 := by
    have hx : (f + 5 + 11 * t - 3) + 2 = (f + 4) + 11 * t := by omega
    have hy : (2:ℕ) ^ ((f + 4) + 11 * t) * (9 * m)
        = 36 * (2 ^ (f + 5 + 11 * t - 3) * m) := by
      rw [← hx, pow_add]; ring
    omega
  have hZ : 9 ≤ 3 ^ (7 * t) * (9 * m) := by
    have h1 : 1 * 9 ≤ 3 ^ (7 * t) * (9 * m) :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ (by norm_num)) (Nat.le_mul_of_pos_right 9 hm)
    omega
  rw [hbase, iterate_add_apply, loops37 t (f + 4) (9 * m) (by omega),
    tail4 f (3 ^ (7 * t) * (9 * m)) hZ]
  have : (2:ℕ) ^ f * (27 * (3 ^ (7 * t) * (9 * m))) = 2 ^ (f + 5 - 5) * 3 ^ (7 * t + 5) * m := by
    rw [show f + 5 - 5 = f from by omega, pow_add]; ring
  rw [this]

/-- The free-gate endpoint: `T^[5] (9c-1) = 2^(e-5) 3^(7t+5) m - 61`. -/
theorem gateOrbit' (m t e c : ℕ) (hm : 0 < m) (ht : 1 ≤ t) (he : 5 ≤ e)
    (hc : c = 2 ^ e * 3 ^ (7 * t) * m - 8) :
    shortcutStep^[5] (9 * c - 1) = 2 ^ (e - 5) * 3 ^ (7 * t + 5) * m - 61 := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 5 := ⟨e - 5, by omega⟩
  subst hc
  have hW : 9 ≤ 9 * (3 ^ (7 * t) * m) := by
    have h1 : 9 * 1 ≤ 9 * (3 ^ (7 * t) * m) :=
      Nat.mul_le_mul_left 9 (Nat.one_le_iff_ne_zero.2 (by positivity))
    omega
  have hbig : 8 ≤ (2:ℕ) ^ (f + 5) * 3 ^ (7 * t) * m := by
    have h1 : (2:ℕ) ^ 5 * (1 * 1) ≤ 2 ^ (f + 5) * 3 ^ (7 * t) * m := by
      calc (2:ℕ) ^ 5 * (1 * 1) = 2 ^ 5 * 1 * 1 := by ring
        _ ≤ 2 ^ (f + 5) * 3 ^ (7 * t) * m :=
            Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.one_le_pow _ _ (by norm_num))) hm
    omega
  have hbase : 9 * ((2:ℕ) ^ (f + 5) * 3 ^ (7 * t) * m - 8) - 1
      = 2 ^ (f + 5) * (9 * (3 ^ (7 * t) * m)) - 73 := by
    have hy : (2:ℕ) ^ (f + 5) * (9 * (3 ^ (7 * t) * m))
        = 9 * (2 ^ (f + 5) * 3 ^ (7 * t) * m) := by ring
    omega
  rw [hbase, tail5 f (9 * (3 ^ (7 * t) * m)) hW]
  have : (2:ℕ) ^ f * (27 * (9 * (3 ^ (7 * t) * m))) = 2 ^ (f + 5 - 5) * 3 ^ (7 * t + 5) * m := by
    rw [show f + 5 - 5 = f from by omega, pow_add]; ring
  rw [this]

/-- The helper's own orbit: `T^[e] c = 3^(h-4t) m - 1`. -/
theorem helperOrbit (m t e h c : ℕ) (hm : 0 < m) (ht : 1 ≤ t) (he : 5 ≤ e)
    (hh : h = e + 11 * t - 3) (hc : c = 2 ^ e * 3 ^ (7 * t) * m - 8) :
    shortcutStep^[e] c = 3 ^ (h - 4 * t) * m - 1 := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 5 := ⟨e - 5, by omega⟩
  subst hh; subst hc
  have hY : 0 < (3:ℕ) ^ (7 * t) * m := by positivity
  have hbase : (2:ℕ) ^ (f + 5) * 3 ^ (7 * t) * m - 8
      = 2 ^ (f + 5) * (3 ^ (7 * t) * m) - 8 := by rw [mul_assoc]
  have hsplit : shortcutStep^[f + 5] (2 ^ (f + 5) * (3 ^ (7 * t) * m) - 8)
      = shortcutStep^[f + 2] (shortcutStep^[3] (2 ^ (f + 5) * (3 ^ (7 * t) * m) - 8)) := by
    rw [← iterate_add_apply]
  have hp : (3:ℕ) ^ ((f + 2) + 7 * t) * m = 3 ^ (f + 2) * (3 ^ (7 * t) * m) := by
    rw [pow_add]; ring
  rw [hbase, hsplit, tail3 f (3 ^ (7 * t) * m),
    adaptive_odd_shift (f + 2) (3 ^ (7 * t) * m) hY,
    show f + 5 + 11 * t - 3 - 4 * t = (f + 2) + 7 * t from by omega, hp]

/-- `T^[h-4t] r' = 3^(h-4t) m - 1`: the landed `-1` tower. -/
theorem lowerOrbit (m h' : ℕ) (hm : 0 < m) :
    shortcutStep^[h'] (2 ^ h' * m - 1) = 3 ^ h' * m - 1 :=
  adaptive_odd_shift h' m hm

/-- `T^[2] (4r) = r`. -/
theorem quadOrbit (r : ℕ) : shortcutStep^[2] (4 * r) = r := by
  rw [show 4 * r = 2 * (2 * r) from by ring, it2 shortcutStep, stepHalf, stepHalf]

/-! ## (B) The comparison transfer -/

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- **(B)**  The two gates descend `r` to `r' = 2^(h-4t) m - 1 < r`. -/
theorem twoGate_descent (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    (m t e h r c r' : ℕ) (hm : 0 < m) (ht : 1 ≤ t) (he : 5 ≤ e)
    (hh : h = e + 11 * t - 3) (hr : r = 2 ^ h * m - 1)
    (hc : c = 2 ^ e * 3 ^ (7 * t) * m - 8) (hr' : r' = 2 ^ (h - 4 * t) * m - 1)
    (g1 : P (4 * r) ↔ P (36 * r - 1)) (g2 : P c ↔ P (9 * c - 1)) :
    (P r ↔ P r') ∧ r' < r := by
  have hA3 : P (4 * r) ↔ P r := label hp (quadOrbit r)
  have hA1 : P (36 * r - 1) ↔ P (9 * c - 1) :=
    (label hp (gateOrbit m t e h r hm he hh hr)).trans
      (label hp (gateOrbit' m t e c hm ht he hc)).symm
  have hA2 : P c ↔ P r' := by
    refine (label hp (helperOrbit m t e h c hm ht he hh hc)).trans ?_
    rw [hr']
    exact (label hp (lowerOrbit m (h - 4 * t) hm)).symm
  refine ⟨?_, ?_⟩
  · exact hA3.symm.trans (g1.trans (hA1.trans (g2.symm.trans hA2)))
  · subst hh; subst hr; subst hr'
    have h1 : (2:ℕ) ^ (e + 11 * t - 3 - 4 * t) * m < 2 ^ (e + 11 * t - 3) * m :=
      Nat.mul_lt_mul_of_lt_of_le
        (Nat.pow_lt_pow_right (by norm_num) (by omega)) (le_refl m) hm
    have h2 : 0 < (2:ℕ) ^ (e + 11 * t - 3 - 4 * t) * m := by positivity
    omega

/-! ## (C) Side conditions

`m35` is `mask.txt` of the archive `n-fce206e1b2` (SHA-256
`d98377e5e9396c65b06fa8e29b6b0fe274eac06575d3ee61b5b23e69c5fa80e6`), in the
file's own order. -/

/-- The literal M35 mark list: 35 pairs `(M, rho)`; a value is *off the marks*
when `n % M ≠ rho` for every pair. -/
def m35 : List (ℕ × ℕ) :=
  [(4, 1), (8192, 2031), (262144, 194543),
   (1099511627776, 1099511627759), (1099511627776, 1099511627768),
   (1099511627776, 1099511627775), (1099511627776, 0),
   (72, 55), (128, 0), (16, 9), (16, 3), (32, 6), (32, 2), (64, 4), (64, 44),
   (128, 88), (128, 72), (256, 144), (256, 48), (512, 96), (512, 32),
   (1024, 64), (1024, 704), (1024, 192), (4608, 3520), (4608, 2368),
   (2304, 1504), (2304, 928), (1024, 576), (512, 352), (512, 288),
   (256, 16), (256, 176), (128, 8), (16, 10)]

theorem m35_length : m35.length = 35 := by rfl

/-- Every mark modulus shares at least `gcd M 64` with 64, so `n % 64` alone
decides all but one mark. -/
private theorem ne_of_gcd64 {n M rho s : ℕ} (h64 : n % 64 = s)
    (hr : rho % Nat.gcd M 64 ≠ s % Nat.gcd M 64) : n % M ≠ rho := by
  intro h
  have h1 := Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right M 64)
  have h2 := Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left M 64)
  rw [h64] at h1; rw [h] at h2
  exact hr (h2.trans h1.symm)

/-- `n % 64 = 56` kills 34 of the 35 marks; the surviving one is
`(2^40, 2^40 - 8)`, which is exactly the `-8` zero-class mark. -/
private theorem off_m35_of_56 (n : ℕ) (h56 : n % 64 = 56)
    (h40 : n % 1099511627776 ≠ 1099511627768) : ∀ p ∈ m35, n % p.1 ≠ p.2 := by
  intro p hp
  simp only [m35, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
      | exact h40
      | exact ne_of_gcd64 h56 (by norm_num)

/-- `n % 64 = 60` kills all 35 marks. -/
private theorem off_m35_of_60 (n : ℕ) (h60 : n % 64 = 60) : ∀ p ∈ m35, n % p.1 ≠ p.2 := by
  intro p hp
  simp only [m35, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ne_of_gcd64 h60 (by norm_num)

private theorem nine_dvd (t : ℕ) (ht : 1 ≤ t) : ∃ k, (3:ℕ) ^ (7 * t) = 9 * k := by
  refine ⟨3 ^ (7 * t - 2), ?_⟩
  rw [show (9:ℕ) = 3 ^ 2 from by norm_num, ← pow_add]
  congr 1
  omega

/-- `c ≡ 1 mod 9`. -/
theorem helper_mod_nine (m t e c : ℕ) (hm : 0 < m) (ht : 1 ≤ t) (he : 5 ≤ e)
    (hc : c = 2 ^ e * 3 ^ (7 * t) * m - 8) : c % 9 = 1 := by
  obtain ⟨k, hk⟩ := nine_dvd t ht
  have hK : (2:ℕ) ^ e * 3 ^ (7 * t) * m = 9 * (2 ^ e * k * m) := by rw [hk]; ring
  have hpos : 1 ≤ (2:ℕ) ^ e * k * m := by
    have : 0 < (2:ℕ) ^ e * 3 ^ (7 * t) * m := by positivity
    omega
  omega

/-- `c ≡ 56 mod 64`, which needs `6 ≤ e`. -/
theorem helper_mod_sixtyfour (m t e c : ℕ) (hm : 0 < m) (he : 6 ≤ e)
    (hc : c = 2 ^ e * 3 ^ (7 * t) * m - 8) : c % 64 = 56 := by
  obtain ⟨g, rfl⟩ : ∃ g, e = g + 6 := ⟨e - 6, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, (2:ℕ) ^ g * 3 ^ (7 * t) * m = A := ⟨_, rfl⟩
  have hK : (2:ℕ) ^ (g + 6) * 3 ^ (7 * t) * m = 64 * A := by
    rw [← hA, pow_add]; ring
  have hpos : 1 ≤ A := by rw [← hA]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [hc, hK]
  omega

/-- The one mark that `c % 64 = 56` does not settle.  This is where `e ≤ 39`
and `m` odd are used. -/
theorem helper_off_bigmark (m t e c : ℕ) (hmo : m % 2 = 1) (hm : 0 < m)
    (he6 : 6 ≤ e) (he39 : e ≤ 39) (hc : c = 2 ^ e * 3 ^ (7 * t) * m - 8) :
    c % 1099511627776 ≠ 1099511627768 := by
  intro hbad
  have hpos : 8 ≤ (2:ℕ) ^ e * 3 ^ (7 * t) * m := by
    have h1 : (2:ℕ) ^ 6 * 1 * 1 ≤ 2 ^ e * 3 ^ (7 * t) * m :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he6)
        (Nat.one_le_pow _ _ (by norm_num))) hm
    norm_num at h1
    omega
  have hdvd : (1099511627776:ℕ) ∣ 2 ^ e * (3 ^ (7 * t) * m) := by
    refine ⟨c / 1099511627776 + 1, ?_⟩
    have hq := Nat.div_add_mod c 1099511627776
    have : (2:ℕ) ^ e * (3 ^ (7 * t) * m) = 2 ^ e * 3 ^ (7 * t) * m := by ring
    omega
  have hsplit : (1099511627776:ℕ) = 2 ^ e * 2 ^ (40 - e) := by
    rw [← pow_add, show e + (40 - e) = 40 from by omega]; norm_num
  rw [hsplit] at hdvd
  have hcancel : (2:ℕ) ^ (40 - e) ∣ 3 ^ (7 * t) * m :=
    (mul_dvd_mul_iff_left (a := (2:ℕ) ^ e) (by positivity)).mp hdvd
  have h2 : (2:ℕ) ∣ 3 ^ (7 * t) * m :=
    dvd_trans (dvd_pow_self 2 (by omega : 40 - e ≠ 0)) hcancel
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
    norm_num at this
  · omega

/-- **(C)**, helper side: for odd `m` and `6 ≤ e ≤ 39`, `c ≡ 1 mod 9` and `c`
is off every one of the 35 literal marks. -/
theorem helper_admissible (m t e c : ℕ) (hmo : m % 2 = 1) (hm : 0 < m) (ht : 1 ≤ t)
    (he6 : 6 ≤ e) (he39 : e ≤ 39) (hc : c = 2 ^ e * 3 ^ (7 * t) * m - 8) :
    c % 9 = 1 ∧ ∀ p ∈ m35, c % p.1 ≠ p.2 :=
  ⟨helper_mod_nine m t e c hm ht (by omega) hc,
   off_m35_of_56 c (helper_mod_sixtyfour m t e c hm he6 hc)
     (helper_off_bigmark m t e c hmo hm he6 he39 hc)⟩

/-- `4r ≡ 60 mod 64`. -/
theorem parent_mod_sixtyfour (m t e h r : ℕ) (hm : 0 < m) (ht : 1 ≤ t) (he : 5 ≤ e)
    (hh : h = e + 11 * t - 3) (hr : r = 2 ^ h * m - 1) : (4 * r) % 64 = 60 := by
  subst hh; subst hr
  have hK : (2:ℕ) ^ (e + 11 * t - 3) * m = 16 * (2 ^ (e + 11 * t - 3 - 4) * m) := by
    rw [show (16:ℕ) = 2 ^ 4 from by norm_num, ← mul_assoc, ← pow_add]
    congr 2
    omega
  have hpos : 1 ≤ (2:ℕ) ^ (e + 11 * t - 3 - 4) * m := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- **(C)**, parent side: if `r ≡ 7 mod 9` then `4r ≡ 1 mod 9`, and `4r` is off
every one of the 35 literal marks (unconditionally). -/
theorem parent_admissible (m t e h r : ℕ) (hm : 0 < m) (ht : 1 ≤ t) (he : 5 ≤ e)
    (hh : h = e + 11 * t - 3) (hr : r = 2 ^ h * m - 1) (h7 : r % 9 = 7) :
    (4 * r) % 9 = 1 ∧ ∀ p ∈ m35, (4 * r) % p.1 ≠ p.2 := by
  refine ⟨?_, off_m35_of_60 (4 * r) (parent_mod_sixtyfour m t e h r hm ht he hh hr)⟩
  omega

/-- `8 * 3^(7t) ≤ 37 * 2^(11t)` holds exactly up to `t = 23`. -/
private theorem growth (t : ℕ) (ht : t ≤ 23) : 8 * 3 ^ (7 * t) ≤ 37 * 2 ^ (11 * t) := by
  interval_cases t <;> norm_num

/-- **(C)**, budget: `c < 38 r` for `t ≤ 23`. -/
theorem helper_lt_budget (m t e h r c : ℕ) (hm : 0 < m) (ht : 1 ≤ t) (ht23 : t ≤ 23)
    (he : 5 ≤ e) (hh : h = e + 11 * t - 3) (hr : r = 2 ^ h * m - 1)
    (hc : c = 2 ^ e * 3 ^ (7 * t) * m - 8) : c < 38 * r := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 5 := ⟨e - 5, by omega⟩
  subst hh; subst hr; subst hc
  obtain ⟨N, hN⟩ : ∃ N, (2:ℕ) ^ (f + 2) * m = N := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, (3:ℕ) ^ (7 * t) * N = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, (2:ℕ) ^ (11 * t) * N = B := ⟨_, rfl⟩
  have hNpos : 4 ≤ N := by
    rw [← hN]
    calc (4:ℕ) = 2 ^ 2 * 1 := by norm_num
      _ ≤ 2 ^ (f + 2) * m := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hm
  have hL : (2:ℕ) ^ (f + 5) * 3 ^ (7 * t) * m = 8 * A := by
    rw [← hA, ← hN, show f + 5 = (f + 2) + 3 from by omega, pow_add]; ring
  have hR : (2:ℕ) ^ (f + 5 + 11 * t - 3) * m = B := by
    rw [← hB, ← hN, ← mul_assoc, ← pow_add]
    congr 2
    omega
  have hgrow : 8 * A ≤ 37 * B := by
    rw [← hA, ← hB]
    calc 8 * ((3:ℕ) ^ (7 * t) * N) = 8 * 3 ^ (7 * t) * N := by ring
      _ ≤ 37 * 2 ^ (11 * t) * N := Nat.mul_le_mul_right N (growth t ht23)
      _ = 37 * (2 ^ (11 * t) * N) := by ring
  have hgap : 30 < B := by
    rw [← hB]
    calc (30:ℕ) < 2 ^ 11 * 4 := by norm_num
      _ ≤ 2 ^ (11 * t) * N :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hNpos
  rw [hL, hR]
  omega

end TwoGateMinusSeventeen

end CollatzConjecture
