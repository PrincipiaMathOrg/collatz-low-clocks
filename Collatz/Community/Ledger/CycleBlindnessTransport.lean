import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.RankRigidityAndModelSeparation

/-!
# Formal $3x + d$ cycle-blindness transport (Gap G3 of `n-b0fc1b0af0`) & finite-threshold descent

This module makes barrier (ii) of `n-b0fc1b0af0` ("the landed reductions are cycle-blind") a
machine-checked Lean theorem for **every** odd positive integer `d` with `3 ∤ d`, with **zero
replay** of the 12,188-row certificate:

1. **Zero-replay transport of the 12,188-row one-family reduction (Part 1, Gap G3):**
   Because `OneFamilyReduction.ok0..ok3` are purely numeric boolean kernel certificates over the
   affine grammar (`acceptL`), we prove polymorphic `d`-scaled soundness (`aff_sound_d`,
   `app_sound_d`, `goodAt_sound_d`, `valid_of_ver_d`, `word_sound_d`, `leaf_sound_d`,
   `tree_sound_d`, `acceptL_sound_d`) and reuse `ok0..ok3` verbatim. For every odd `d` with
   `3 ∤ d` and every `T_d`-invariant `P`, the rescaled profile-(2;1,4) comparisons
   `P (144*k + 10*d) ↔ P (9*(144*k + 10*d) - d)` reduce every `n ≥ baseBoundD d` to a strictly
   smaller positive integer (`oneFamily_smaller_above_d`), hence reduce all of `ℕ₊` to the finite
   base `[1, baseBoundD d)` (`oneFamily_reduces_to_base_d`, `oneFamily_invariant_of_base_d`).
2. **Exact coprime transport of the tower-jump reduction & complete `3x + 1091` refutation (Part 2):**
   - `label_of_crest_link_coprime_d` & `label_of_tower_jump_coprime_d`: for every odd `d` with
     `3 ∤ d`, the rescaled crest link `P y → P (9*y + 2*d)` (equivalently `P (c - d) → P (3*c - d)`)
     preserves `¬ (d ∣ n)` and reduces all positive integers not divisible by `d` to `{1, …, d - 1}`.
   - `swapFactors_d`: transports `DeepTowerJumpTwo`'s binary-ternary swap
     `P (2^j * u - d) ↔ P (3^j * u - d)` to every odd `d`.
   - `base_reaches11_1091`: proves by kernel computation (`decide +kernel`, fuel 362) that every
     `1 ≤ a < 1091` reaches `11` under `T_{1091}`.
   - `not_crest_link_1091` & `crest_link_separation_1091`: formally refutes the transported
     crest link for `Reaches11` (both globally via `77213` and explicitly at the first failing
     witness `y = 12687`, `9*y + 2182 = 116365`), while proving `OrbitBoundedD 1091` **holds**
     on both `12687` and `116365`.
3. **Finite-threshold descent equivalence on Collatz (Part 3):**
   - `uniform_descent_iff_forall_limInfLe`: for any `M ≥ 1`, uniform stopping-time descent above
     `M` (`∀ n > M, ∃ k > 0, collatzStep^[k] n < n`) is equivalent to `∀ n > 0, LimInfLe M n`,
     simultaneously yielding `NoDivergentOrbit` and bounding every positive cycle minimum by `M`.
-/

namespace CollatzConjecture.CycleBlindnessTransport

open Function
open DivergenceTailFiltration
open RankRigidityAndModelSeparation
open OneFamilyReduction
  (Lw aff letter ent look ruleL ruleR ruleD ruleM mx le_mx_left le_mx_right
   goodAt ver ver_spec mkTable nth word Smaller leafOK tree acceptL
   grammar treeStream wordStream ok0 ok1 ok2 ok3)

/-! ## Part 1: Zero-replay transport of the 12,188-row one-family reduction to `T_d` -/

/-- `T_d`-invariance in the two parities, scaled by `d`. -/
structure LawsD (d : ℕ) (P : ℕ → Prop) : Prop where
  even : ∀ k, P (2 * k) ↔ P k
  odd : ∀ k, P (2 * k + d) ↔ P (3 * k + 2 * d)

theorem lawsD_of_invariant {d : ℕ} (hd : d % 2 = 1) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStepD d n)) : LawsD d P := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have e : shortcutStepD d (2 * k) = k := by
      unfold shortcutStepD
      rw [ite_eq_left (by omega)]
      omega
    have := hp (2 * k)
    rwa [e] at this
  · have e : shortcutStepD d (2 * k + d) = 3 * k + 2 * d := by
      unfold shortcutStepD
      rw [ite_eq_right (by omega)]
      omega
    have := hp (2 * k + d)
    rwa [e] at this

/-- `x ↔ 4*x + d` on odd `x = 2*k + d`: three `T_d`-steps from `8*k + 5*d` reach `3*k + 2*d`. -/
theorem LawsD.four {d : ℕ} {P : ℕ → Prop} (L : LawsD d P) (k : ℕ) :
    P (2 * k + d) ↔ P (8 * k + 5 * d) := by
  have e1 : 8 * k + 5 * d = 2 * (4 * k + 2 * d) + d := by ring
  have e2 : 3 * (4 * k + 2 * d) + 2 * d = 2 * (2 * (3 * k + 2 * d)) := by ring
  have a : P (2 * (4 * k + 2 * d) + d) ↔ P (2 * (2 * (3 * k + 2 * d))) := by
    have := L.odd (4 * k + 2 * d)
    rwa [e2] at this
  rw [e1]
  exact (L.odd k).trans
    ((L.even (3 * k + 2 * d)).symm.trans ((L.even (2 * (3 * k + 2 * d))).symm.trans a.symm))

/-- Rescaled profile-(2;1,4) comparisons for `T_d` at parents `144*k + 10*d ≤ X`. -/
def GateD (d : ℕ) (P : ℕ → Prop) (X : ℕ) : Prop :=
  ∀ k, 144 * k + 10 * d ≤ X → (P (144 * k + 10 * d) ↔ P (1296 * k + 89 * d))

theorem GateD.mono {d : ℕ} {P : ℕ → Prop} {X Y : ℕ} (g : GateD d P Y) (h : X ≤ Y) :
    GateD d P X :=
  fun k hk => g k (hk.trans h)

/-- `d`-scaled soundness of a grammar law `x : Lw`. -/
def OkD (d : ℕ) (P : ℕ → Prop) (x : Lw) : Prop :=
  ∀ k, GateD d P (d * x.q + x.p * k) → (P (x.m * k + d * x.d) ↔ P (x.M * k + d * x.D))

private theorem aff_sound_d {d : ℕ} {P : ℕ → Prop} {m d0 M D a s : ℕ} {y : ℕ × ℕ}
    (h : aff m d0 M D a s = some y) (t : ℕ)
    (law : P (m * (d * (a / m) + s / m * t) + d * d0) ↔
           P (M * (d * (a / m) + s / m * t) + d * D)) :
    P (d * a + s * t) ↔ P (d * y.1 + y.2 * t) := by
  unfold aff at h
  split at h
  · rename_i c
    rw [Bool.and_eq_true] at c
    have h1 : a % m = d0 := Nat.eq_of_beq_eq_true c.1
    have h2 : s % m = 0 := Nat.eq_of_beq_eq_true c.2
    have hy := Option.some.inj h
    subst hy
    have ea : d * a + s * t = m * (d * (a / m) + s / m * t) + d * d0 := by
      have e1 := Nat.div_add_mod a m
      have e2 := Nat.div_add_mod s m
      rw [h1] at e1
      rw [h2] at e2
      calc d * a + s * t
          = d * (m * (a / m) + d0) + (m * (s / m) + 0) * t := by rw [e1, e2]
        _ = m * (d * (a / m) + s / m * t) + d * d0 := by ring
    have eb : d * (M * (a / m) + D) + M * (s / m) * t =
        M * (d * (a / m) + s / m * t) + d * D := by ring
    show P (d * a + s * t) ↔ P (d * (M * (a / m) + D) + M * (s / m) * t)
    rw [ea, eb]
    exact law
  · exact absurd h (by simp)

private theorem app_sound_d {d : ℕ} {P : ℕ → Prop} {x : Lw} {a s : ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (ok : OkD d P x) (h : x.app a s = some w) (t : ℕ)
    (g : GateD d P (d * w.2.2.1 + w.2.2.2 * t)) :
    P (d * a + s * t) ↔ P (d * w.1 + w.2.1 * t) := by
  unfold Lw.app at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    have hw := Option.some.inj h
    subst hw
    have g' : GateD d P (d * (x.q + x.p * (a / x.m)) + x.p * (s / x.m) * t) := g
    have e : d * x.q + x.p * (d * (a / x.m) + s / x.m * t) =
        d * (x.q + x.p * (a / x.m)) + x.p * (s / x.m) * t := by ring
    have g'' : GateD d P (d * x.q + x.p * (d * (a / x.m) + s / x.m * t)) := by
      rw [e]
      exact g'
    show P (d * a + s * t) ↔ P (d * y.1 + y.2 * t)
    exact aff_sound_d hy t (ok _ g'')

private theorem zero_ok_d {d : ℕ} {P : ℕ → Prop} : OkD d P ⟨0, 0, 0, 0, 0, 0⟩ :=
  fun _ _ => Iff.rfl

private theorem letter_ok_d {d : ℕ} {P : ℕ → Prop} (L : LawsD d P) (i : ℕ) :
    OkD d P (letter i) := by
  unfold letter
  split
  · exact fun k _ => by simpa using L.even k
  · exact fun k _ => by simpa using (L.even k).symm
  · exact fun k _ => by simpa [mul_comm] using L.odd k
  · exact fun k _ => by simpa [mul_comm] using (L.odd k).symm
  · exact fun k g => by
      have h := g k (le_of_eq (by ring))
      simpa [mul_comm] using h
  · exact fun k g => by
      have h := g k (le_of_eq (by ring))
      simpa [mul_comm] using h.symm
  · exact fun k _ => by simpa [mul_comm] using L.four k
  · exact fun k _ => by simpa [mul_comm] using (L.four k).symm
  · exact zero_ok_d

private theorem look_ok_d {d : ℕ} {P : ℕ → Prop} (L : LawsD d P) {T n : ℕ}
    (v : ∀ j, 9 ≤ j → j < n → OkD d P (ent T j)) (i : ℕ) :
    OkD d P (look T n i) := by
  unfold look
  split
  · exact letter_ok_d L i
  · rename_i c9
    split
    · rename_i cn
      exact v i (Nat.le_of_ble_eq_true c9) (Nat.le_of_ble_eq_true cn)
    · exact zero_ok_d

private theorem goodAt_sound_d {d : ℕ} {P : ℕ → Prop} {g T i : ℕ}
    (hl : ∀ l, OkD d P (look T i l)) (h : goodAt g T i = true) :
    OkD d P (ent T i) := by
  unfold goodAt at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    split at h
    · exact absurd h (by simp)
    · rename_i z hz
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
      have e1' : (ent T i).m = ruleM g i := Nat.eq_of_beq_eq_true e1
      have e2' : (ent T i).d = ruleD g i := Nat.eq_of_beq_eq_true e2
      have e3' : (ent T i).M = z.2.1 := Nat.eq_of_beq_eq_true e3
      have e4' : (ent T i).D = z.1 := Nat.eq_of_beq_eq_true e4
      have b1' : y.2.2.1 ≤ (ent T i).q := Nat.le_of_ble_eq_true b1
      have b2' : z.2.2.1 ≤ (ent T i).q := Nat.le_of_ble_eq_true b2
      have b3' : y.2.2.2 ≤ (ent T i).p := Nat.le_of_ble_eq_true b3
      have b4' : z.2.2.2 ≤ (ent T i).p := Nat.le_of_ble_eq_true b4
      intro k gk
      have a := app_sound_d (hl _) hy k
        (gk.mono (Nat.add_le_add (Nat.mul_le_mul_left d b1') (Nat.mul_le_mul_right k b3')))
      have b := app_sound_d (hl _) hz k
        (gk.mono (Nat.add_le_add (Nat.mul_le_mul_left d b2') (Nat.mul_le_mul_right k b4')))
      rw [e1', e2', e3', e4',
        show ruleM g i * k + d * ruleD g i = d * ruleD g i + ruleM g i * k by ring,
        show z.2.1 * k + d * z.1 = d * z.1 + z.2.1 * k by ring]
      exact a.trans b

private theorem valid_of_ver_d {d : ℕ} {P : ℕ → Prop} (L : LawsD d P) {g T nr : ℕ}
    (h : ver g T nr 9 = true) :
    ∀ j, 9 ≤ j → j < 9 + nr → OkD d P (ent T j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h9 hn
    exact goodAt_sound_d (look_ok_d L (fun l l9 lj => ih l lj l9 (lj.trans hn)))
      (ver_spec nr 9 h j h9 hn)

private theorem word_sound_d {d : ℕ} {P : ℕ → Prop} {T n : ℕ}
    (ok : ∀ i, OkD d P (look T n i)) :
    ∀ (f w a s A B : ℕ) (y : ℕ × ℕ × ℕ × ℕ), word T n f w a s A B = some y →
      A ≤ y.2.2.1 ∧ B ≤ y.2.2.2 ∧
        ∀ t, GateD d P (d * y.2.2.1 + y.2.2.2 * t) →
          (P (d * a + s * t) ↔ P (d * y.1 + y.2.1 * t))
  | 0, _, _, _, _, _, _, h => by simp [word] at h
  | f + 1, w, a, s, A, B, y, h => by
    simp only [word] at h
    split at h
    · have e := Option.some.inj h
      subst e
      exact ⟨le_refl _, le_refl _, fun _ _ => Iff.rfl⟩
    · split at h
      · exact absurd h (by simp)
      · rename_i z hz
        obtain ⟨hA, hB, hP⟩ := word_sound_d ok f _ _ _ _ _ y h
        refine ⟨(le_mx_left _ _).trans hA, (le_mx_left _ _).trans hB, fun t g => ?_⟩
        have gz : GateD d P (d * z.2.2.1 + z.2.2.2 * t) :=
          g.mono (Nat.add_le_add (Nat.mul_le_mul_left d ((le_mx_right _ _).trans hA))
            (Nat.mul_le_mul_right t ((le_mx_right _ _).trans hB)))
        exact (app_sound_d (ok _) hz t gz).trans (hP t g)

/-- Rescaled profile-(2;1,4) comparisons below `196609 * n`. -/
def GateBelowD (d : ℕ) (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ k, 144 * k + 10 * d < 196609 * n → (P (144 * k + 10 * d) ↔ P (1296 * k + 89 * d))

/-- Every `n ≥ N` in the scaled class `d * (4*r + 3) (mod 4*h)` has a strictly smaller
positive companion under `GateBelowD d P n`. -/
def AtRowD (d : ℕ) (P : ℕ → Prop) (N r h : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → n % (4 * h) = (d * (4 * r + 3)) % (4 * h) →
    GateBelowD d P n → Smaller P n

private theorem leaf_sound_d {d : ℕ} (hd : 0 < d) {P : ℕ → Prop} {T n : ℕ} {ws : List ℕ}
    {N off r h : ℕ} (ok : ∀ i, OkD d P (look T n i))
    (hh : 0 < h) (hN : d * (4 * r + 3) ≤ N) (c : leafOK T n ws off r h = true) :
    AtRowD d P N r h := by
  unfold leafOK at c
  intro x hx hmod gb
  split at c
  · exact absurd c (by simp)
  · rename_i y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩ := c
    obtain ⟨_, _, hP⟩ := word_sound_d ok 64 _ _ _ _ _ y hy
    have hbase : d * (4 * r + 3) ≤ x := hN.trans hx
    have hdiv : 4 * h ∣ (x - d * (4 * r + 3)) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h4h : 0 < 4 * h := by omega
      have h1 := Nat.div_add_mod x (4 * h)
      have h2 := Nat.div_add_mod (d * (4 * r + 3)) (4 * h)
      rw [hmod] at h1
      have hsub : x - d * (4 * r + 3) =
          4 * h * (x / (4 * h) - d * (4 * r + 3) / (4 * h)) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hsub, Nat.mul_mod_right]
    obtain ⟨j, hj⟩ := hdiv
    have hx_eq : x = d * (4 * r + 3) + 4 * h * j := by omega
    have gy : GateD d P (d * y.2.2.1 + y.2.2.2 * j) := by
      intro k hk'
      apply gb k
      have h1 : d * y.2.2.1 < d * (196609 * (4 * r + 3)) := Nat.mul_lt_mul_of_pos_left p3 hd
      have h2 : y.2.2.2 * j ≤ 196609 * (4 * h) * j := Nat.mul_le_mul_right j p4
      have h3 : 196609 * x = d * (196609 * (4 * r + 3)) + 196609 * (4 * h) * j := by
        rw [hx_eq]; ring
      omega
    have e := hP j gy
    rw [← hx_eq] at e
    have hlt1 : d * y.1 < d * (4 * r + 3) := Nat.mul_lt_mul_of_pos_left p1 hd
    have hle2 : y.2.1 * j ≤ 4 * h * j := Nat.mul_le_mul_right j p2
    have hpos : 0 < d * y.1 := Nat.mul_pos hd p0
    exact ⟨d * y.1 + y.2.1 * j, by omega, by omega, e⟩

private theorem mod_mul_decomp (x m k : ℕ) :
    x = (m * k) * (x / m / k) + (m * ((x / m) % k) + x % m) := by
  have h1 := Nat.div_add_mod x m
  have h2 := Nat.div_add_mod (x / m) k
  calc x = m * (x / m) + x % m := h1.symm
    _ = m * (k * (x / m / k) + (x / m) % k) + x % m := by rw [h2]
    _ = (m * k) * (x / m / k) + (m * ((x / m) % k) + x % m) := by ring

private theorem splitTwo_d {d : ℕ} (hd2 : d % 2 = 1) {P : ℕ → Prop} {N r h : ℕ}
    (a : AtRowD d P N r (2 * h)) (b : AtRowD d P N (r + h) (2 * h)) :
    AtRowD d P N r h := by
  intro n hn hmod gb
  let q := d / 2
  have hdq : d = 2 * q + 1 := by dsimp [q]; omega
  let A := d * (4 * r + 3)
  have hm8 : 4 * (2 * h) = (4 * h) * 2 := by ring
  have hmod8 : n % (4 * (2 * h)) = A % (4 * (2 * h)) ∨
      n % (4 * (2 * h)) = (d * (4 * (r + h) + 3)) % (4 * (2 * h)) := by
    have hbase : d * (4 * (r + h) + 3) = A + 4 * h + 4 * (2 * h) * q := by
      dsimp [A]; rw [hdq]; ring
    rw [hbase, Nat.add_mul_mod_self_left, hm8]
    have hnD := mod_mul_decomp n (4 * h) 2
    have hAD := mod_mul_decomp A (4 * h) 2
    have hA1D : A + 4 * h = ((4 * h) * 2) * ((A / (4 * h) + 1) / 2) +
        (4 * h * ((A / (4 * h) + 1) % 2) + A % (4 * h)) := by
      have h1 := Nat.div_add_mod A (4 * h)
      have h2 := Nat.div_add_mod (A / (4 * h) + 1) 2
      calc A + 4 * h = (4 * h * (A / (4 * h)) + A % (4 * h)) + 4 * h := by rw [h1]
        _ = 4 * h * (A / (4 * h) + 1) + A % (4 * h) := by ring
        _ = 4 * h * (2 * ((A / (4 * h) + 1) / 2) + (A / (4 * h) + 1) % 2) + A % (4 * h) := by rw [h2]
        _ = ((4 * h) * 2) * ((A / (4 * h) + 1) / 2) +
            (4 * h * ((A / (4 * h) + 1) % 2) + A % (4 * h)) := by ring
    by_cases hpar : (n / (4 * h)) % 2 = (A / (4 * h)) % 2
    · left
      conv_lhs => rw [hnD, Nat.mul_add_mod, hpar, hmod]
      conv_rhs => rw [hAD, Nat.mul_add_mod]
    · right
      have hflip : (n / (4 * h)) % 2 = (A / (4 * h) + 1) % 2 := by omega
      conv_lhs => rw [hnD, Nat.mul_add_mod, hflip, hmod]
      conv_rhs => rw [hA1D, Nat.mul_add_mod]
  rcases hmod8 with hm | hm
  · exact a n hn hm gb
  · exact b n hn hm gb

private theorem splitThree_d {d : ℕ} (hd3 : d % 3 ≠ 0) {P : ℕ → Prop} {N r h : ℕ}
    (a : AtRowD d P N r (3 * h)) (b : AtRowD d P N (r + h) (3 * h))
    (c : AtRowD d P N (r + 2 * h) (3 * h)) : AtRowD d P N r h := by
  intro n hn hmod gb
  let q := d / 3
  have hdq : d = 3 * q + 1 ∨ d = 3 * q + 2 := by dsimp [q]; omega
  let A := d * (4 * r + 3)
  have hm12 : 4 * (3 * h) = (4 * h) * 3 := by ring
  have hstep : ∀ s : ℕ, n % (4 * (3 * h)) = (A + 4 * h * s) % (4 * (3 * h)) →
      (n % (4 * (3 * h)) = A % (4 * (3 * h)) ∨
       n % (4 * (3 * h)) = (d * (4 * (r + h) + 3)) % (4 * (3 * h)) ∨
       n % (4 * (3 * h)) = (d * (4 * (r + 2 * h) + 3)) % (4 * (3 * h))) := by
    intro s hs
    have hsm : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    have hred : (A + 4 * h * s) % (4 * (3 * h)) =
        (A + 4 * h * (s % 3)) % (4 * (3 * h)) := by
      have hs3 := Nat.div_add_mod s 3
      have : A + 4 * h * s = A + 4 * h * (s % 3) + 4 * (3 * h) * (s / 3) := by
        calc A + 4 * h * s = A + 4 * h * (3 * (s / 3) + s % 3) := by rw [hs3]
          _ = A + 4 * h * (s % 3) + 4 * (3 * h) * (s / 3) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [hred] at hs
    rcases hdq with h1 | h2
    · have hb : d * (4 * (r + h) + 3) = A + 4 * h * 1 + 4 * (3 * h) * q := by
        dsimp [A]; rw [h1]; ring
      have hc : d * (4 * (r + 2 * h) + 3) = A + 4 * h * 2 + 4 * (3 * h) * (2 * q) := by
        dsimp [A]; rw [h1]; ring
      rcases hsm with h0 | h1' | h2'
      · left; simpa [h0] using hs
      · right; left; rw [hb, Nat.add_mul_mod_self_left]; simpa [h1'] using hs
      · right; right; rw [hc, Nat.add_mul_mod_self_left]; simpa [h2'] using hs
    · have hb : d * (4 * (r + h) + 3) = A + 4 * h * 2 + 4 * (3 * h) * q := by
        dsimp [A]; rw [h2]; ring
      have hc : d * (4 * (r + 2 * h) + 3) = A + 4 * h * 1 + 4 * (3 * h) * (2 * q + 1) := by
        dsimp [A]; rw [h2]; ring
      rcases hsm with h0 | h1' | h2'
      · left; simpa [h0] using hs
      · right; right; rw [hc, Nat.add_mul_mod_self_left]; simpa [h1'] using hs
      · right; left; rw [hb, Nat.add_mul_mod_self_left]; simpa [h2'] using hs
  have hex : ∃ s : ℕ, n % (4 * (3 * h)) = (A + 4 * h * s) % (4 * (3 * h)) := by
    let a0 := n / (4 * h) % 3
    let b0 := A / (4 * h) % 3
    let s := (a0 + 3 - b0) % 3
    refine ⟨s, ?_⟩
    rw [hm12]
    have hnD := mod_mul_decomp n (4 * h) 3
    have hAsD : A + 4 * h * s = ((4 * h) * 3) * ((A / (4 * h) + s) / 3) +
        (4 * h * ((A / (4 * h) + s) % 3) + A % (4 * h)) := by
      have h1 := Nat.div_add_mod A (4 * h)
      have h2 := Nat.div_add_mod (A / (4 * h) + s) 3
      calc A + 4 * h * s = (4 * h * (A / (4 * h)) + A % (4 * h)) + 4 * h * s := by rw [h1]
        _ = 4 * h * (A / (4 * h) + s) + A % (4 * h) := by ring
        _ = 4 * h * (3 * ((A / (4 * h) + s) / 3) + (A / (4 * h) + s) % 3) + A % (4 * h) := by rw [h2]
        _ = ((4 * h) * 3) * ((A / (4 * h) + s) / 3) +
            (4 * h * ((A / (4 * h) + s) % 3) + A % (4 * h)) := by ring
    have hmod_eq : (A / (4 * h) + s) % 3 = a0 := by
      rw [Nat.add_mod]
      change (b0 + s % 3) % 3 = a0
      dsimp [a0, b0, s]
      omega
    rw [hnD, Nat.mul_add_mod, hmod, hAsD, Nat.mul_add_mod, hmod_eq]
  obtain ⟨s, hs⟩ := hex
  rcases hstep s hs with hm | hm | hm
  · exact a n hn hm gb
  · exact b n hn hm gb
  · exact c n hn hm gb

private theorem tree_sound_d {d : ℕ} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) {P : ℕ → Prop}
    {T n N : ℕ} (ok : ∀ i, OkD d P (look T n i)) (ws ts : List ℕ) :
    ∀ (f st r h s' : ℕ), 0 < h → r < h → 4 * d * (3 ^ f * h) ≤ N →
      tree T n ws ts f st r h = some s' → AtRowD d P N r h
  | 0, _, _, _, _, _, _, _, c => by simp [tree] at c
  | f + 1, st, r, h, s', hh, hrh, hN, c => by
    simp only [tree] at c
    have hpow2 : 3 ^ f * (2 * h) ≤ 3 ^ (f + 1) * h := by
      calc 3 ^ f * (2 * h) ≤ 3 ^ f * (3 * h) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ (f + 1) * h := by rw [Nat.pow_succ]; ring
    have hpow3 : 3 ^ f * (3 * h) = 3 ^ (f + 1) * h := by
      rw [Nat.pow_succ]; ring
    have hpow1 : 3 ^ f * h ≤ 3 ^ (f + 1) * h := by
      calc 3 ^ f * h ≤ 3 ^ f * (3 * h) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ (f + 1) * h := by rw [Nat.pow_succ]; ring
    split_ifs at c with c2 c3 c1 cl
    · split at c
      · exact absurd c (by simp)
      · rename_i s1 h1
        have hN2 : 4 * d * (3 ^ f * (2 * h)) ≤ N :=
          (Nat.mul_le_mul_left (4 * d) hpow2).trans hN
        exact splitTwo_d hd2
          (tree_sound_d hd2 hd3 ok ws ts f _ r (2 * h) s1 (by omega) (by omega) hN2 h1)
          (tree_sound_d hd2 hd3 ok ws ts f s1 (r + h) (2 * h) s' (by omega) (by omega) hN2 c)
    · split at c
      · exact absurd c (by simp)
      · rename_i s1 h1
        split at c
        · exact absurd c (by simp)
        · rename_i s2 h2
          have hN3 : 4 * d * (3 ^ f * (3 * h)) ≤ N := by rw [hpow3]; exact hN
          exact splitThree_d hd3
            (tree_sound_d hd2 hd3 ok ws ts f _ r (3 * h) s1 (by omega) (by omega) hN3 h1)
            (tree_sound_d hd2 hd3 ok ws ts f s1 (r + h) (3 * h) s2 (by omega) (by omega) hN3 h2)
            (tree_sound_d hd2 hd3 ok ws ts f s2 (r + 2 * h) (3 * h) s' (by omega) (by omega) hN3 c)
    · split at c
      · exact absurd c (by simp)
      · rename_i s1 h1
        have hN1 : 4 * d * (3 ^ f * h) ≤ N :=
          (Nat.mul_le_mul_left (4 * d) hpow1).trans hN
        exact tree_sound_d hd2 hd3 ok ws ts f _ r h s1 hh hrh hN1 h1
    · have hbase : d * (4 * r + 3) ≤ N := by
        have h1 : 4 * r + 3 ≤ 4 * h := by omega
        have h2 : d * (4 * r + 3) ≤ 4 * d * h := by nlinarith
        have h3 : h ≤ 3 ^ (f + 1) * h :=
          Nat.le_mul_of_pos_left h (Nat.pow_pos (by decide : 0 < 3))
        exact h2.trans ((Nat.mul_le_mul_left (4 * d) h3).trans hN)
      exact leaf_sound_d (by omega) ok hh hbase cl

private theorem acceptL_sound_d {d : ℕ} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    {P : ℕ → Prop} (L : LawsD d P) {g nr N : ℕ} {ws ts : List ℕ} {l : List (ℕ × ℕ × ℕ)}
    (c : acceptL g nr ws ts l = true) (a r h : ℕ) (hx : (a, r, h) ∈ l)
    (hh : 0 < h) (hrh : r < h) (hN : 4 * d * (3 ^ 64 * h) ≤ N) :
    AtRowD d P N r h := by
  unfold acceptL at c
  rw [Bool.and_eq_true] at c
  have hall : (tree (mkTable g nr 9 0) (9 + nr) ws ts 64 (1 + 4 * a) r h).isSome = true :=
    List.all_eq_true.mp c.2 (a, r, h) hx
  obtain ⟨s', hs⟩ := Option.isSome_iff_exists.mp hall
  exact tree_sound_d hd2 hd3 (look_ok_d L (valid_of_ver_d L c.1)) ws ts 64 _ r h s' hh hrh hN hs

/-- Uniform finite base threshold above which the entire 12,188-row certificate transports
verbatim to `T_d` with zero replay. -/
def baseBoundD (d : ℕ) : ℕ := 4 * d * (3 ^ 64 * 24)

private theorem root_row_d {d : ℕ} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    {P : ℕ → Prop} (L : LawsD d P) : AtRowD d P (baseBoundD d) 0 1 := by
  have hb : ∀ h ≤ 24, 4 * d * (3 ^ 64 * h) ≤ baseBoundD d := fun h hh =>
    Nat.mul_le_mul_left (4 * d) (Nat.mul_le_mul_left (3 ^ 64) hh)
  exact splitTwo_d hd2
    (acceptL_sound_d hd2 hd3 L ok0 49062 0 2 (by simp) (by decide) (by decide) (hb 2 (by decide)))
    (splitTwo_d hd2
      (acceptL_sound_d hd2 hd3 L ok3 81758 1 4 (by simp) (by decide) (by decide) (hb 4 (by decide)))
      (splitThree_d hd3
        (splitTwo_d hd2
          (acceptL_sound_d hd2 hd3 L ok3 89992 3 24 (by simp) (by decide) (by decide) (hb 24 (by decide)))
          (acceptL_sound_d hd2 hd3 L ok1 138258 15 24 (by simp) (by decide) (by decide) (hb 24 (by decide))))
        (acceptL_sound_d hd2 hd3 L ok2 178724 7 12 (by simp) (by decide) (by decide) (hb 12 (by decide)))
        (acceptL_sound_d hd2 hd3 L ok2 16365 11 12 (by simp) (by decide) (by decide) (hb 12 (by decide)))))

private theorem d_lt_baseBoundD {d : ℕ} (hd : 0 < d) : d < baseBoundD d := by
  unfold baseBoundD
  have h1 : 1 ≤ 3 ^ 64 * 24 := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (by decide)
  nlinarith

/-- **Zero-replay transport of `OneFamilyReduction` (Gap G3, local step):** for *every* odd `d`
with `3 ∤ d` and every `T_d`-invariant `P`, the rescaled profile-(2;1,4) comparisons below
`196609 * n` give a strictly smaller positive companion `m < n` for every `n ≥ baseBoundD d`. -/
theorem oneFamily_smaller_above_d {d : ℕ} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStepD d n))
    {n : ℕ} (hn : baseBoundD d ≤ n)
    (hq : ∀ k, 144 * k + 10 * d < 196609 * n →
      (P (144 * k + 10 * d) ↔ P (9 * (144 * k + 10 * d) - d))) :
    Smaller P n := by
  have L := lawsD_of_invariant hd2 hp
  have hdpos : 0 < d := by omega
  have hgt : d < baseBoundD d := d_lt_baseBoundD hdpos
  have hdlt : d < n := lt_of_lt_of_le hgt hn
  by_cases he : n % 2 = 0
  · refine ⟨n / 2, by omega, by omega, ?_⟩
    have hnk : n = 2 * (n / 2) := by omega
    calc P n ↔ P (2 * (n / 2)) := by rw [← hnk]
      _ ↔ P (n / 2) := L.even (n / 2)
  · by_cases h4 : n % 4 = d % 4
    · let q := (n - d) / 4
      have hqpos : 0 < q := by dsimp [q]; omega
      have hnq : n = 4 * q + d := by dsimp [q]; omega
      have hodd : n = 2 * (2 * q) + d := by omega
      have hend : 3 * (2 * q) + 2 * d = 2 * (3 * q + d) := by ring
      refine ⟨3 * q + d, by linarith, by linarith, ?_⟩
      calc P n ↔ P (2 * (2 * q) + d) := by rw [← hodd]
        _ ↔ P (3 * (2 * q) + 2 * d) := L.odd (2 * q)
        _ ↔ P (2 * (3 * q + d)) := by rw [hend]
        _ ↔ P (3 * q + d) := L.even (3 * q + d)
    · have hmod3 : n % (4 * 1) = (d * (4 * 0 + 3)) % (4 * 1) := by
        have : d % 4 = 1 ∨ d % 4 = 3 := by omega
        rcases this with h1 | h3 <;> omega
      have gb : GateBelowD d P n := by
        intro k hk
        have h := hq k hk
        rwa [show 9 * (144 * k + 10 * d) - d = 1296 * k + 89 * d by omega] at h
      exact root_row_d hd2 hd3 L n hn hmod3 gb

/-- **Zero-replay transport of `OneFamilyReduction` (Gap G3, global finite-base theorem):**
for *every* odd `d` with `3 ∤ d` and every `T_d`-invariant `P`, if the rescaled profile-(2;1,4)
comparisons hold for all `k`, then every positive integer agrees in `P` with some positive
integer below `baseBoundD d`. -/
theorem oneFamily_reduces_to_base_d {d : ℕ} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStepD d n))
    (hq : ∀ k, P (144 * k + 10 * d) ↔ P (9 * (144 * k + 10 * d) - d)) :
    ∀ n : ℕ, 0 < n → ∃ b : ℕ, 0 < b ∧ b < baseBoundD d ∧ (P n ↔ P b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < baseBoundD d
    · exact ⟨n, hn, hlt, Iff.rfl⟩
    · obtain ⟨m, hm, hmn, hPm⟩ :=
        oneFamily_smaller_above_d hd2 hd3 hp (Nat.le_of_not_lt hlt) (fun k _ => hq k)
      obtain ⟨b, hb, hblt, hmb⟩ := ih m hmn hm
      exact ⟨b, hb, hblt, hPm.trans hmb⟩

/-- Corollary: if `P` holds on `(0, baseBoundD d)` and satisfies the rescaled profile-(2;1,4)
comparisons, then `P` holds for every positive integer. -/
theorem oneFamily_invariant_of_base_d {d : ℕ} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStepD d n))
    (hbase : ∀ b, 0 < b → b < baseBoundD d → P b)
    (hq : ∀ k, P (144 * k + 10 * d) ↔ P (9 * (144 * k + 10 * d) - d)) :
    ∀ n : ℕ, 0 < n → P n := by
  intro n hn
  obtain ⟨b, hb, hblt, heq⟩ := oneFamily_reduces_to_base_d hd2 hd3 hp hq n hn
  exact heq.mpr (hbase b hb hblt)

/-! ## Part 2: Exact coprime transport of `TowerJump` to `T_d` & complete `3x + 1091` refutation -/

/-- **Exact coprime transport of `TowerJumpIsCollatz` to arbitrary odd `d` (`3 ∤ d`):**
the rescaled crest link `P y → P (9*y + 2*d)` preserves `¬ (d ∣ n)` and reduces every positive
integer not divisible by `d` to `{1, …, d - 1}`. -/
theorem label_of_crest_link_coprime_d {d : ℕ} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStepD d n))
    (hbase : ∀ a, 0 < a → a < d → P a)
    (hcrest : ∀ y, 0 < y → ¬ d ∣ y → P y → P (9 * y + 2 * d)) :
    ∀ n : ℕ, 0 < n → ¬ d ∣ n → P n := by
  have L := lawsD_of_invariant hd2 hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hnd
    by_cases hsmall : n < d
    · exact hbase n hn hsmall
    · have hge : d < n := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hsmall) with rfl | hlt
        · exact absurd (dvd_refl _) hnd
        · exact hlt
      by_cases he : n % 2 = 0
      · have hnd2 : ¬ d ∣ (n / 2) := fun ⟨q, hq⟩ => hnd ⟨2 * q, by
          have : n = 2 * (n / 2) := by omega
          rw [this, hq]; ring⟩
        have hh := ih (n / 2) (by omega) (by omega) hnd2
        have hnk : n = 2 * (n / 2) := by omega
        have hiff : P n ↔ P (n / 2) := by
          calc P n ↔ P (2 * (n / 2)) := by rw [← hnk]
            _ ↔ P (n / 2) := L.even (n / 2)
        exact hiff.mpr hh
      · by_cases h3 : n % 3 = 0
        · let k := n / 3
          have hk : n = 3 * k := by dsimp [k]; omega
          have hdk : ¬ d ∣ k := fun ⟨q, hq⟩ => hnd ⟨3 * q, by rw [hk, hq]; ring⟩
          have hd2k : ¬ d ∣ (2 * k) := by
            rintro ⟨q, hq⟩
            apply hdk
            have hcop : Nat.Coprime d 2 := by
              rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hd2
            exact hcop.dvd_of_dvd_mul_left ⟨q, by omega⟩
          have hPk : P k := ih k (by omega) (by omega) hdk
          have hP2k : P (2 * k) := (L.even k).mpr hPk
          have hP18 : P (9 * (2 * k) + 2 * d) := hcrest (2 * k) (by omega) hd2k hP2k
          have e1 : 9 * (2 * k) + 2 * d = 2 * (3 * n + d) := by rw [hk]; ring
          have e2 : shortcutStepD d (3 * n + d) = shortcutStepD d n := by
            unfold shortcutStepD
            rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          have h1 : P (3 * n + d) := (L.even (3 * n + d)).mp (by rwa [e1] at hP18)
          have h2 : P (shortcutStepD d n) := by
            have t := (hp (3 * n + d)).mp h1
            rwa [e2] at t
          exact (hp n).mpr h2
        · by_cases h6 : n % 6 = d % 6
          · let y := (n - d) / 6
            have hny : n = 6 * y + d := by dsimp [y]; omega
            have hdy : ¬ d ∣ y := fun ⟨q, hq⟩ => hnd ⟨6 * q + 1, by rw [hny, hq]; ring⟩
            have hPy : P y := ih y (by omega) (by omega) hdy
            have hP9 : P (9 * y + 2 * d) := hcrest y (by omega) hdy hPy
            have heq : shortcutStepD d n = 9 * y + 2 * d := by
              unfold shortcutStepD
              rw [ite_eq_right (by omega), hny]
              omega
            exact (hp n).mpr (by rw [heq]; exact hP9)
          · have hmod3 : (2 * n - d) % 3 = 0 := by
              have hn6 : n % 6 = 1 ∨ n % 6 = 5 := by omega
              have hd6 : d % 6 = 1 ∨ d % 6 = 5 := by omega
              rcases hn6 with hn1 | hn5 <;> rcases hd6 with hd1 | hd5 <;> omega
            let v := (2 * n - d) / 3
            have hvn : 3 * v + d = 2 * n := by dsimp [v]; omega
            have hvodd : v % 2 = 1 := by omega
            have hdv : ¬ d ∣ v := by
              rintro ⟨q, hq⟩
              apply hnd
              have hcop : Nat.Coprime d 2 := by
                rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hd2
              exact hcop.dvd_of_dvd_mul_left ⟨3 * q + 1, by rw [← hvn, hq]; ring⟩
            have hPv : P v := ih v (by omega) (by omega) hdv
            have heq : shortcutStepD d v = n := by
              unfold shortcutStepD
              rw [ite_eq_right (by omega)]
              omega
            have t := (hp v).mp hPv
            rwa [heq] at t

/-- Tower-jump form (`P (c - d) → P (3*c - d)`) transported to arbitrary odd `d` (`3 ∤ d`). -/
theorem label_of_tower_jump_coprime_d {d : ℕ} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStepD d n))
    (hbase : ∀ a, 0 < a → a < d → P a)
    (htower : ∀ c, c % 4 = d % 4 → d + 4 ≤ c → ¬ d ∣ (c - d) →
      P (c - d) → P (3 * c - d)) :
    ∀ n : ℕ, 0 < n → ¬ d ∣ n → P n := by
  have L := lawsD_of_invariant hd2 hp
  apply label_of_crest_link_coprime_d hd2 hd3 hp hbase
  intro y hy hdy hPy
  have hP2y : P (2 * y) := (L.even y).mpr hPy
  have hP4y : P (4 * y) := by
    rw [show 4 * y = 2 * (2 * y) by ring]
    exact (L.even (2 * y)).mpr hP2y
  have hd4y : ¬ d ∣ (4 * y) := by
    rintro ⟨q, hq⟩
    apply hdy
    have hcop : Nat.Coprime d 4 := by
      have h2 : Nat.Coprime d 2 := by rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hd2
      simpa using h2.mul_right h2
    exact hcop.dvd_of_dvd_mul_left ⟨q, by omega⟩
  have hc : P (3 * (4 * y + d) - d) :=
    htower (4 * y + d) (by omega) (by omega) (by simpa using hd4y) (by simpa using hP4y)
  have e1 : 3 * (4 * y + d) - d = 2 * (6 * y + d) := by omega
  have h6 : P (6 * y + d) := (L.even (6 * y + d)).mp (by rwa [e1] at hc)
  have e2 : 6 * y + d = 2 * (3 * y) + d := by ring
  have e3 : 3 * (3 * y) + 2 * d = 9 * y + 2 * d := by ring
  have h9 := (L.odd (3 * y)).mp (by rwa [e2] at h6)
  rwa [e3] at h9

/-- **Exact `T_d` binary-ternary swap:** transports `DeepTowerJumpTwo.swapFactors` to
every odd `d`. -/
theorem swapFactors_d {d : ℕ} (hd2 : d % 2 = 1) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStepD d n)) (j u : ℕ) (hdu : d < 2 ^ j * u) :
    P (2 ^ j * u - d) ↔ P (3 ^ j * u - d) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    have hdu' : d < 2 ^ j * (2 * u) := by
      rw [Nat.pow_succ] at hdu; nlinarith
    have a := ih (2 * u) hdu'
    have h2 : 2 ^ (j + 1) * u = 2 ^ j * (2 * u) := by rw [Nat.pow_succ]; ring
    have h3 : 3 ^ j * (2 * u) = 2 * (3 ^ j * u) := by ring
    have h3s : 3 ^ (j + 1) * u = 3 * (3 ^ j * u) := by rw [Nat.pow_succ]; ring
    have hge : d < 2 * (3 ^ j * u) := by
      have hpow : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
      have : 2 ^ j * (2 * u) ≤ 3 ^ j * (2 * u) := Nat.mul_le_mul_right (2 * u) hpow
      omega
    have hstep : shortcutStepD d (2 * (3 ^ j * u) - d) = 3 * (3 ^ j * u) - d := by
      unfold shortcutStepD
      rw [ite_eq_right (by omega)]
      omega
    have b : P (2 * (3 ^ j * u) - d) ↔ P (3 * (3 ^ j * u) - d) := by
      have t := hp (2 * (3 ^ j * u) - d)
      rwa [hstep] at t
    rw [h2, h3s]
    exact a.trans (by rw [h3]; exact b)

/-! ### Complete `3x + 1091` verification of the base `{1, …, 1090}` and `y = 12687` separation -/

private def reaches11Within : ℕ → ℕ → Bool
  | 0, x => decide (x = 11)
  | f + 1, x => decide (x = 11) || reaches11Within f (shortcutStepD 1091 x)

private theorem reaches11Within_sound : ∀ f x, reaches11Within f x = true → Reaches11 x
  | 0, x, h => by
      simp only [reaches11Within, decide_eq_true_eq] at h
      exact ⟨0, h⟩
  | f + 1, x, h => by
      simp only [reaches11Within, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | htail
      · exact ⟨0, rfl⟩
      · exact (reaches11_invariant x).mpr (reaches11Within_sound f (shortcutStepD 1091 x) htail)

private def allBaseReach11 : ℕ → Bool
  | 0 => true
  | k + 1 => reaches11Within 362 (k + 1) && allBaseReach11 k

private theorem allBaseReach11_sound : ∀ m, allBaseReach11 m = true →
    ∀ a, 0 < a → a ≤ m → Reaches11 a
  | 0, _, _, ha, hle => by omega
  | m + 1, h, a, ha, hle => by
      simp only [allBaseReach11, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact reaches11Within_sound 362 (m + 1) h.1
      · exact allBaseReach11_sound m h.2 a ha (Nat.lt_succ_iff.mp hlt)

/-- **Every positive integer below `1091` reaches `11` under `T_{1091}`.** -/
theorem base_reaches11_1091 : ∀ a : ℕ, 0 < a → a < 1091 → Reaches11 a :=
  fun a ha hlt => allBaseReach11_sound 1090 (by decide +kernel) a ha (by omega)

/-- **Complete cycle-blindness refutation of the transported crest link in `3x + 1091`:**
the transported reduction (`label_of_crest_link_coprime_d`) plus `base_reaches11_1091` forces
any global coprime crest-link theorem to make `77213` reach `11`, contradicting `not_reaches11_77213`. -/
theorem not_crest_link_1091 :
    ¬ (∀ y : ℕ, 0 < y → ¬ 1091 ∣ y → Reaches11 y → Reaches11 (9 * y + 2182)) := by
  intro hcrest
  have hall := label_of_crest_link_coprime_d (d := 1091) (by decide) (by decide)
    reaches11_invariant base_reaches11_1091 hcrest
  have h77 : Reaches11 77213 := hall 77213 (by decide) (by decide)
  exact not_reaches11_77213 h77

theorem hit_11_from_12687 : (shortcutStepD 1091)^[87] 12687 = 11 := by
  rw [← iterD_eq]; decide +kernel

theorem hit_77213_from_116365 : (shortcutStepD 1091)^[129] 116365 = 77213 := by
  rw [← iterD_eq]; decide +kernel

private theorem orbitBoundedD_of_periodic {d x i p : ℕ} (hp : 0 < p)
    (hper : (shortcutStepD d)^[p] ((shortcutStepD d)^[i] x) = (shortcutStepD d)^[i] x) :
    OrbitBoundedD d x := by
  have hpt : IsPeriodicPt (shortcutStepD d) p ((shortcutStepD d)^[i] x) := hper
  refine ⟨∑ k ∈ Finset.range (i + p), (shortcutStepD d)^[k] x, fun m => ?_⟩
  by_cases hm : m < i
  · exact Finset.single_le_sum (f := fun k => (shortcutStepD d)^[k] x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  · have hsub : (shortcutStepD d)^[m] x = (shortcutStepD d)^[(m - i) % p + i] x := by
      rw [iterate_add_apply, hpt.iterate_mod_apply, ← iterate_add_apply,
        Nat.sub_add_cancel (Nat.le_of_not_lt hm)]
    rw [hsub]
    have hlt : (m - i) % p + i < i + p := by
      have := Nat.mod_lt (m - i) hp
      omega
    exact Finset.single_le_sum (f := fun k => (shortcutStepD d)^[k] x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hlt)

/-- **Explicit tower-jump separation at `y = 12687` in `3x + 1091`:**
`Reaches11` fails across `12687 ↦ 9 * 12687 + 2182 = 116365`, whereas `OrbitBoundedD 1091`
**holds** on both sides (disjoint cycles of lengths 290 and 130). -/
theorem crest_link_separation_1091 :
    Reaches11 12687 ∧ ¬ Reaches11 (9 * 12687 + 2182) ∧
      OrbitBoundedD 1091 12687 ∧ OrbitBoundedD 1091 (9 * 12687 + 2182) := by
  have h12 : Reaches11 12687 := ⟨87, hit_11_from_12687⟩
  have hno : ¬ Reaches11 (9 * 12687 + 2182) := by
    rw [show 9 * 12687 + 2182 = 116365 by decide]
    intro h
    have h77 := (reaches11_iterate 129 116365).mp h
    rw [hit_77213_from_116365] at h77
    exact not_reaches11_77213 h77
  have hb1 : OrbitBoundedD 1091 12687 := by
    apply orbitBoundedD_of_periodic (i := 87) (p := 290) (by decide)
    rw [hit_11_from_12687, cycle_11_period]
  have hb2 : OrbitBoundedD 1091 (9 * 12687 + 2182) := by
    rw [show 9 * 12687 + 2182 = 116365 by decide]
    apply orbitBoundedD_of_periodic (i := 129) (p := 130) (by decide)
    rw [hit_77213_from_116365, cycle_77213_period]
  exact ⟨h12, hno, hb1, hb2⟩

/-! ## Part 3: Finite-threshold stopping-time descent equivalence on Collatz -/

/-- **Uniform finite-threshold descent equivalence:** for any `M ≥ 1`, every `n > M` dropping
strictly below itself in finite time is equivalent to every positive orbit satisfying `LimInfLe M`. -/
theorem uniform_descent_iff_forall_limInfLe {M : ℕ} (hM : 1 ≤ M) :
    (∀ n : ℕ, M < n → ∃ k : ℕ, 0 < k ∧ collatzStep^[k] n < n) ↔
      (∀ n : ℕ, 0 < n → LimInfLe M n) := by
  constructor
  · intro hdrop
    have hreach : ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatzStep^[k] n ≤ M := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases hle : n ≤ M
        · exact ⟨0, hle⟩
        · obtain ⟨k, _, hlt⟩ := hdrop n (Nat.lt_of_not_ge hle)
          obtain ⟨j, hj⟩ := ih (collatzStep^[k] n) hlt (iterate_collatzStep_pos hn k)
          refine ⟨j + k, ?_⟩
          rwa [iterate_add_apply]
    intro n hn k0
    obtain ⟨j, hj⟩ := hreach (collatzStep^[k0] n) (iterate_collatzStep_pos hn k0)
    refine ⟨j + k0, by omega, ?_⟩
    rwa [iterate_add_apply]
  · intro hall n hMn
    obtain ⟨k, hk1, hkle⟩ := hall n (by omega) 1
    exact ⟨k, by omega, lt_of_le_of_lt hkle hMn⟩

/-- Uniform finite-threshold descent above `M ≥ 1` simultaneously proves `NoDivergentOrbit`
and bounds every positive cycle minimum by `M`. -/
theorem uniform_descent_implies_noDivergent_and_cycleMin_le {M : ℕ} (hM : 1 ≤ M)
    (hdrop : ∀ n : ℕ, M < n → ∃ k : ℕ, 0 < k ∧ collatzStep^[k] n < n) :
    NoDivergentOrbit ∧
      (∀ x p : ℕ, 0 < x → 0 < p → collatzStep^[p] x = x →
        ∃ k : ℕ, collatzStep^[k] x ≤ M) := by
  have hall := (uniform_descent_iff_forall_limInfLe hM).mp hdrop
  refine ⟨fun n hn => hasBoundedOrbit_of_limInfLe hn (hall n hn), ?_⟩
  intro x p hx _ _
  obtain ⟨k, _, hle⟩ := hall x hx 0
  exact ⟨k, hle⟩

#print axioms oneFamily_smaller_above_d
#print axioms oneFamily_reduces_to_base_d
#print axioms oneFamily_invariant_of_base_d
#print axioms label_of_crest_link_coprime_d
#print axioms label_of_tower_jump_coprime_d
#print axioms swapFactors_d
#print axioms base_reaches11_1091
#print axioms not_crest_link_1091
#print axioms crest_link_separation_1091
#print axioms uniform_descent_iff_forall_limInfLe
#print axioms uniform_descent_implies_noDivergent_and_cycleMin_le

end CollatzConjecture.CycleBlindnessTransport
