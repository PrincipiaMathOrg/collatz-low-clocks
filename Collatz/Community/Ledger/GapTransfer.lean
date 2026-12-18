import Collatz.Community.Ledger.CatalanDimerPartner

/-!
# Gap transfer and the second certificate of n-edd92bc87e

(a) `transfer`. Let `2^(e_i) x_(i+1) = 3 x_i + 1` and `2^(e_i) q_(i+1) = 3 q_i + 2^(d_i) - c`, with
`e_i ≥ 1` and `e_i + d_(i+1) ≥ d_i + 1`. Then `2^(d_i)` divides `c x_i + q_i` for every `i`, and
`u_i = (c x_i + q_i) / 2^(d_i)` is odd with `2^(f_i) u_(i+1) = 3 u_i + 1`, `f_i = e_i + d_(i+1) - d_i`.
No bound on `d` or `q` is needed: if `2^(d_i)` does not divide `V_i = c x_i + q_i`, the exact
`2`-adic valuation of `V` drops by `e_i ≥ 1` at each later step while staying below `d`, which
cannot go on (`no_low`). `transfer_pos`: a positive start stays positive.

(b) Affine late markers (`AMark`, `bounded`, `stays`, `bad`). If a second start `n` meets
`2^d v = c (y - 1) + p` at arbitrarily late times, with `c, p, d` bounded and `2^(d+2) < p`, then
it has the same bounded/unbounded type and never reaches `1`. This generalizes
`PowerLateMarkers.Returns`, which needs `v = c y` exactly.

Frames, edges, paths and the backward partner are those of `Collatz.Ledger.PowerGapClocks`,
restated here with the same statements (`Frame`, `Edge`, `Path`, `partner`). `Walk` and `Path`
are defined by recursion on the word rather than as inductive families, with `nil` and `cons` as
lemmas. That module reaches
the core copy of `CatalanDimerPartner` through `PowerLateMarkers`, and the community build already
contains the byte-identical community copy, so the two cannot be imported together.

(c) The second certificate: `c = 739`, `q_0 = -285`, 54 states and 58 edges. No least failure
(`CatalanDimerPartner.Least`, any of its classes) has an infinite gap word made of blocks
`1^r 2^s` with `r ≥ 9` and `s ≥ 43`, chosen independently per block (`excludes_blocks`).
A frame `⟨p, d⟩` stores `p = q + 739`. Finite prefixes are stopped at the `d = 1` state `M`
(`q = 5415`), where integrality of the endpoint is automatic since it is odd. The partner is
`(739 m - 285) / 2^10` when the first block has `r ≥ 10` and `(739 m - 285) / 2^19` when `r = 9`.
-/

namespace CollatzConjecture.GapTransfer

open Function
open CatalanDimerPartner (Bad Least price)
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000

/-! ## (a) The transfer -/

theorem two_pow_mul_odd {z : ℤ} (hz : z ≠ 0) : ∃ (a : ℕ) (w : ℤ), Odd w ∧ z = 2 ^ a * w := by
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hz)
  rcases Int.natAbs_eq z with h | h
  · exact ⟨a, m, hm.natCast, by rw [h, he]; push_cast; ring⟩
  · exact ⟨a, -(m : ℤ), hm.natCast.neg, by rw [h, he]; push_cast; ring⟩

section Descent
variable {e d : ℕ → ℕ} {V : ℕ → ℤ}

/-- The valuation descent: an exact power `2^a ‖ V_i` with `a < d_i` is impossible. -/
theorem no_low (he : ∀ i, 0 < e i) (hV : ∀ i, 2 ^ e i * V (i + 1) = 3 * V i + 2 ^ d i)
    (hd : ∀ i, d i + 1 ≤ e i + d (i + 1)) :
    ∀ (a i : ℕ) (w : ℤ), Odd w → V i = 2 ^ a * w → a < d i → False := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro i w hw hVi had
    obtain ⟨k, hk⟩ : ∃ k, d i = a + 1 + k := ⟨d i - a - 1, by clear * - had; omega⟩
    have ho : Odd (3 * w + 2 * 2 ^ k) := by
      obtain ⟨j, rfl⟩ := hw
      exact ⟨3 * j + 1 + 2 ^ k, by ring⟩
    have hrel : 2 ^ e i * V (i + 1) = 2 ^ a * (3 * w + 2 * 2 ^ k) := by
      rw [hV, hVi, hk]; ring
    by_cases hea : e i ≤ a
    · obtain ⟨b, hb⟩ : ∃ b, a = e i + b := ⟨a - e i, by clear * - hea; omega⟩
      have hV' : V (i + 1) = 2 ^ b * (3 * w + 2 * 2 ^ k) := by
        rw [hb, pow_add, mul_assoc] at hrel
        exact mul_left_cancel₀ (by positivity) hrel
      have hba : b < a := by rw [hb]; exact Nat.lt_add_of_pos_left (he i)
      have hbd : b < d (i + 1) := by have hdi := hd i; clear * - had hb hdi; omega
      exact ih b hba (i + 1) _ ho hV' hbd
    · obtain ⟨b, hb⟩ : ∃ b, e i = a + 1 + b := ⟨e i - a - 1, by clear * - hea; omega⟩
      have h3 : (2 : ℤ) ^ a * (2 * (2 ^ b * V (i + 1))) = 2 ^ a * (3 * w + 2 * 2 ^ k) := by
        rw [← hrel, hb]; ring
      have h2 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ a ≠ 0) h3
      obtain ⟨j, hj⟩ := ho
      have h4 : 2 * (2 ^ b * V (i + 1)) = 2 * j + 1 := h2.trans hj
      generalize 2 ^ b * V (i + 1) = X at h4
      clear * - h4
      omega

theorem dvd_all (he : ∀ i, 0 < e i) (hV : ∀ i, 2 ^ e i * V (i + 1) = 3 * V i + 2 ^ d i)
    (hd : ∀ i, d i + 1 ≤ e i + d (i + 1)) (i : ℕ) : (2 : ℤ) ^ d i ∣ V i := by
  by_contra h
  have hne : V i ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
  obtain ⟨a, w, hw, hVw⟩ := two_pow_mul_odd hne
  rcases lt_or_ge a (d i) with had | had
  · exact no_low he hV hd a i w hw hVw had
  · exact h ⟨2 ^ (a - d i) * w, by rw [hVw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' had]⟩

end Descent

/-- The transfer of n-edd92bc87e, with no bound on `d` or `q`. -/
theorem transfer (c : ℤ) (x q : ℕ → ℤ) (e d : ℕ → ℕ) (he : ∀ i, 0 < e i)
    (hx : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    (hq : ∀ i, 2 ^ e i * q (i + 1) = 3 * q i + 2 ^ d i - c)
    (hd : ∀ i, d i + 1 ≤ e i + d (i + 1)) :
    ∃ u : ℕ → ℤ, ∀ i, c * x i + q i = 2 ^ d i * u i ∧
      2 ^ (e i + d (i + 1) - d i) * u (i + 1) = 3 * u i + 1 ∧ Odd (u i) := by
  set V : ℕ → ℤ := fun i => c * x i + q i with hVdef
  have hV : ∀ i, 2 ^ e i * V (i + 1) = 3 * V i + 2 ^ d i := fun i => by
    simp only [hVdef]
    linear_combination c * hx i + hq i
  have hdv := dvd_all he hV hd
  have hVu : ∀ j, V j = 2 ^ d j * (V j / 2 ^ d j) := fun j => (Int.mul_ediv_cancel' (hdv j)).symm
  have hstep : ∀ i, (2 : ℤ) ^ (e i + d (i + 1) - d i) * (V (i + 1) / 2 ^ d (i + 1)) =
      3 * (V i / 2 ^ d i) + 1 := by
    intro i
    apply mul_left_cancel₀ (pow_ne_zero (d i) (two_ne_zero : (2 : ℤ) ≠ 0))
    have hf : d i + (e i + d (i + 1) - d i) = e i + d (i + 1) := by
      have := hd i; clear * - this; omega
    calc (2 : ℤ) ^ d i * (2 ^ (e i + d (i + 1) - d i) * (V (i + 1) / 2 ^ d (i + 1)))
        = 2 ^ e i * (2 ^ d (i + 1) * (V (i + 1) / 2 ^ d (i + 1))) := by
          rw [← mul_assoc, ← pow_add, hf, pow_add, mul_assoc]
      _ = 2 ^ e i * V (i + 1) := by rw [← hVu (i + 1)]
      _ = 3 * V i + 2 ^ d i := hV i
      _ = 2 ^ d i * (3 * (V i / 2 ^ d i) + 1) := by
          conv_lhs => rw [hVu i]
          ring
  refine ⟨fun i => V i / 2 ^ d i, fun i => ⟨hVu i, hstep i, ?_⟩⟩
  have hf1 : 1 ≤ e i + d (i + 1) - d i := by have := hd i; clear * - this; omega
  obtain ⟨f, hf⟩ : ∃ f, e i + d (i + 1) - d i = f + 1 := ⟨_, (Nat.sub_add_cancel hf1).symm⟩
  have h3 := hstep i
  rw [hf, pow_succ] at h3
  have h4 : 3 * (V i / 2 ^ d i) + 1 = 2 * (2 ^ f * (V (i + 1) / 2 ^ d (i + 1))) := by
    rw [← h3]; ring
  show Odd (V i / 2 ^ d i)
  generalize V i / 2 ^ d i = U at h4 ⊢
  generalize 2 ^ f * (V (i + 1) / 2 ^ d (i + 1)) = Y at h4
  rw [Int.odd_iff]
  clear * - h4
  omega

/-- A positive start stays positive: `0 < c x_0 + q_0` gives `0 < c x_i + q_i` for all `i`. -/
theorem transfer_pos (c : ℤ) (x q : ℕ → ℤ) (e d : ℕ → ℕ)
    (hx : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    (hq : ∀ i, 2 ^ e i * q (i + 1) = 3 * q i + 2 ^ d i - c)
    (h0 : 0 < c * x 0 + q 0) : ∀ i, 0 < c * x i + q i := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    have h : 2 ^ e i * (c * x (i + 1) + q (i + 1)) = 3 * (c * x i + q i) + 2 ^ d i := by
      linear_combination c * hx i + hq i
    have hpos : 0 < (2 : ℤ) ^ e i * (c * x (i + 1) + q (i + 1)) := by
      rw [h]; positivity
    exact pos_of_mul_pos_right hpos (by positivity)

/-! ## Frames and paths (restated from `PowerGapClocks`) -/

def Gap (x e y : ℕ) := x % 2 = 1 ∧ 0 < e ∧ 3 * x + 1 = 2 ^ e * y ∧ y % 2 = 1

/-- `PowerGapClocks.Walk`, by recursion on the word instead of as an inductive family. -/
def Walk : ℕ → List ℕ → ℕ → Prop
  | x, [], z => x = z
  | x, e :: w, z => ∃ y, Gap x e y ∧ Walk y w z

theorem Walk.nil (x : ℕ) : Walk x [] x := rfl

theorem Walk.cons {x e y z : ℕ} {w : List ℕ} (g : Gap x e y) (l : Walk y w z) :
    Walk x (e :: w) z := ⟨y, g, l⟩

def AtLeast (x n y : ℕ) := ∃ k : ℕ, n ≤ k ∧ collatzStep^[k] x = y

structure Frame where
  p : ℕ
  d : ℕ
deriving DecidableEq

def val (C : ℕ) (a : Frame) (x : ℕ) := C * (x - 1) + a.p
def Fits (C : ℕ) (a : Frame) (x u : ℕ) := val C a x = 2 ^ a.d * u

def Edge (C : ℕ) (a : Frame) (e : ℕ) (b : Frame) :=
  a.d < e + b.d ∧ 3 * a.p + 2 ^ a.d + 2 ^ e * C = 4 * C + 2 ^ e * b.p
instance (C : ℕ) (a : Frame) (e : ℕ) (b : Frame) : Decidable (Edge C a e b) := by
  unfold Edge; infer_instance

/-- `PowerGapClocks.Path`, by recursion on the word instead of as an inductive family. -/
def Path (C : ℕ) : Frame → List ℕ → Frame → Prop
  | a, [], c => a = c
  | a, e :: w, c => ∃ b, Edge C a e b ∧ Path C b w c

theorem Path.nil {C : ℕ} (a : Frame) : Path C a [] a := rfl

theorem Path.cons {C e : ℕ} {a b c : Frame} {w : List ℕ} (g : Edge C a e b) (p : Path C b w c) :
    Path C a (e :: w) c := ⟨b, g, p⟩

section Paths
variable {C e x y z u v r i : ℕ} {a b c : Frame} {w t : List ℕ}

theorem AtLeast.cons (g : AtLeast x 1 y) (h : AtLeast y i z) : AtLeast x (i + 1) z := by
  obtain ⟨p, k, l⟩ := g
  obtain ⟨q, m, n⟩ := h
  exact ⟨q + p, by omega, by rw [iterate_add_apply, l, n]⟩

theorem halves (e v : ℕ) : collatzStep^[e] (2 ^ e * v) = v := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, show 2 ^ e * 2 * v = 2 * (2 ^ e * v) by ring, iterate_succ_apply]
    have l (n : ℕ) : collatzStep (2 * n) = n := by simp [collatzStep]
    rw [l, ih]

theorem one (p : x % 2 = 1) (g : 3 * x + 1 = 2 ^ e * y) : AtLeast x 1 y := by
  refine ⟨e + 1, by omega, ?_⟩
  have a : collatzStep x = 3 * x + 1 := by simp [collatzStep, Nat.even_iff, p]
  rw [iterate_succ_apply, a, g, halves]

theorem original (l : Walk x w y) : AtLeast x w.length y := by
  induction w generalizing x with
  | nil =>
    obtain rfl : x = y := l
    exact ⟨0, le_rfl, rfl⟩
  | cons f w ih =>
    obtain ⟨z, g, l'⟩ := l
    exact (one g.1 g.2.2.1).cons (ih l')

theorem identity (l : Gap x e y) (g : Edge C a e b) :
    3 * val C a x + 2 ^ a.d = 2 ^ e * val C b y := by
  obtain ⟨o, _, d, h⟩ := l
  have i : x - 1 + 1 = x := by omega
  have j : y - 1 + 1 = y := by omega
  have r := g.2
  have s := congrArg (C * ·) d
  rw [← i, ← j] at s
  unfold val
  linarith only [r, s]

theorem integral (h : a.d < e + b.d) (g : 3 * r + 2 ^ a.d = 2 ^ e * (2 ^ b.d * v)) :
    ∃ u, r = 2 ^ a.d * u ∧ AtLeast u 1 v := by
  rw [← mul_assoc, ← pow_add] at g
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le (le_of_lt h)
  have p : 0 < f := by omega
  rw [hf, pow_add, mul_assoc] at g
  have v0 : 2 ^ a.d ∣ 3 * r :=
    (Nat.dvd_add_iff_left (dvd_refl _ : 2 ^ a.d ∣ 2 ^ a.d)).mpr (by rw [g]; exact dvd_mul_right _ _)
  have cop : Nat.Coprime (2 ^ a.d) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  obtain ⟨u, c⟩ := cop.dvd_of_dvd_mul_left v0
  refine ⟨u, c, ?_⟩
  have q : 3 * u + 1 = 2 ^ f * v := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a.d)
    rw [← g, c]; ring
  apply one _ q
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [pow_succ, show 2 ^ m * 2 * v = 2 * (2 ^ m * v) by ring] at q
  omega

theorem back (g : Edge C a e b) (l : Gap x e y) (h : Fits C b y v) :
    ∃ u, Fits C a x u ∧ AtLeast u 1 v := by
  have f := identity l g
  rw [show val C b y = 2 ^ b.d * v from h] at f
  exact integral g.1 f

/-- The backward partner: integrality at the end of a path forces it at the start. -/
theorem partner (p : Path C a w b) (l : Walk x w y) (h : Fits C b y v) :
    ∃ u, Fits C a x u ∧ AtLeast u w.length v := by
  induction w generalizing a x with
  | nil =>
    obtain rfl : a = b := p
    obtain rfl : x = y := l
    exact ⟨_, h, 0, le_rfl, rfl⟩
  | cons f w ih =>
    obtain ⟨a', g, p'⟩ := p
    obtain ⟨z, r, t⟩ := l
    obtain ⟨n, j, d⟩ := ih p' t
    obtain ⟨m, k, f⟩ := back g r j
    exact ⟨m, k, f.cons d⟩

theorem Path.append (p : Path C a w b) (q : Path C b t c) : Path C a (w ++ t) c := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := p
    exact q
  | cons f w ih =>
    obtain ⟨a', g, p'⟩ := p
    exact .cons g (ih p')

theorem Path.loop (g : Edge C a e a) (n : ℕ) : Path C a (List.replicate n e) a := by
  induction n with
  | zero => exact .nil _
  | succ n ih => rw [List.replicate_succ]; exact .cons g ih

end Paths

/-- From `PowerLateMarkers`: late values below `B` at arbitrarily late times bound the orbit. -/
theorem late_bound {n B : ℕ} (h : ∀ t, ∃ i, t ≤ i ∧ collatzStep^[i] n ≤ B) :
    HasBoundedOrbit n := by
  by_contra a
  obtain ⟨j, _, g⟩ := exists_last_visit_of_unbounded (f := collatzStep) (le_max_left n B)
    ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr a)
  obtain ⟨i, b, c⟩ := h (j + 1)
  have := g i b
  omega

/-! ## (b) Affine late markers -/

/-- At times `i, j ≥ t`, `2^d · U^j(n) = c (U^i(m) - 1) + p` with `c, p, d ≤ B` and `2^(d+2) < p`. -/
def AMark (m n B t : ℕ) : Prop :=
  ∃ i j c p d : ℕ, t ≤ i ∧ t ≤ j ∧ 0 < c ∧ c ≤ B ∧ p ≤ B ∧ d ≤ B ∧ 2 ^ (d + 2) < p ∧
    2 ^ d * collatzStep^[j] n = c * (collatzStep^[i] m - 1) + p

def AReturns (m n B : ℕ) : Prop := ∀ t, AMark m n B t

section Markers
variable {m n B : ℕ} {K : Prop → Prop}

theorem bounded (r : AReturns m n B) : HasBoundedOrbit m ↔ HasBoundedOrbit n := by
  constructor
  · rintro ⟨b, h⟩
    apply late_bound (B := B * b + B)
    intro k
    obtain ⟨i, j, c, p, d, _, hj, _, hc, hp, _, _, g⟩ := r k
    refine ⟨j, hj, ?_⟩
    calc collatzStep^[j] n ≤ 2 ^ d * collatzStep^[j] n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
      _ = c * (collatzStep^[i] m - 1) + p := g
      _ ≤ B * b + B := Nat.add_le_add (Nat.mul_le_mul hc ((Nat.sub_le _ _).trans (h i))) hp
  · rintro ⟨b, h⟩
    apply late_bound (B := 2 ^ B * b + 1)
    intro k
    obtain ⟨i, j, c, p, d, hi, _, hc0, _, _, hd, _, g⟩ := r k
    refine ⟨i, hi, ?_⟩
    have h1 : collatzStep^[i] m - 1 ≤ c * (collatzStep^[i] m - 1) := Nat.le_mul_of_pos_left _ hc0
    have h2 : c * (collatzStep^[i] m - 1) ≤ 2 ^ B * b := by
      calc c * (collatzStep^[i] m - 1) ≤ c * (collatzStep^[i] m - 1) + p := Nat.le_add_right _ _
        _ = 2 ^ d * collatzStep^[j] n := g.symm
        _ ≤ 2 ^ B * b := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hd) (h j)
    generalize collatzStep^[i] m = y at h1 h2 ⊢
    generalize 2 ^ B * b = Q at h2 ⊢
    generalize c * (y - 1) = Z at h1 h2
    omega

theorem stays (r : AReturns m n B) : ¬ReachesOne n := by
  rintro ⟨t, h⟩
  obtain ⟨i, j, c, p, d, _, hj, _, _, _, _, hp, g⟩ := r t
  have e : collatzStep^[j] n = collatzStep^[j - t] 1 := by
    rw [← h, ← iterate_add_apply, Nat.sub_add_cancel hj]
  have u : collatzStep^[j] n ≤ 4 := by
    rw [e]; rcases iterate_one_mem (j - t) with h1 | h1 | h1 <;> omega
  have hle : 2 ^ d * collatzStep^[j] n ≤ 2 ^ (d + 2) := by
    calc 2 ^ d * collatzStep^[j] n ≤ 2 ^ d * 4 := Nat.mul_le_mul_left _ u
      _ = 2 ^ (d + 2) := by rw [pow_add]; norm_num
  have hge : p ≤ c * (collatzStep^[i] m - 1) + p := Nat.le_add_left _ _
  generalize 2 ^ d * collatzStep^[j] n = A at g hle
  generalize 2 ^ (d + 2) = P at hp hle
  generalize c * (collatzStep^[i] m - 1) = Z at g hge
  omega

theorem bad (v : 0 < n) (h : Bad K m) (r : AReturns m n B) : Bad K n := by
  refine ⟨v, stays r, ?_⟩
  rw [← bounded r]
  exact h.2.2

end Markers

/-! ## (c) The second certificate, `c = 739` -/

theorem walk_append {a b c : ℕ} {w t : List ℕ} (l : Walk a w b) (r : Walk b t c) :
    Walk a (w ++ t) c := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := l
    exact r
  | cons f w ih =>
    obtain ⟨y, g, l'⟩ := l
    exact .cons g (ih l')

theorem walk_split {x z : ℕ} {w t : List ℕ} (l : Walk x (w ++ t) z) :
    ∃ y, Walk x w y ∧ Walk y t z := by
  induction w generalizing x with
  | nil => exact ⟨x, .nil _, l⟩
  | cons e w ih =>
    obtain ⟨y', g, l'⟩ := l
    obtain ⟨y, a, b⟩ := ih l'
    exact ⟨y, .cons g a, b⟩

theorem walk_odd {x y : ℕ} {w : List ℕ} (l : Walk x w y) (hx : x % 2 = 1) : y % 2 = 1 := by
  induction w generalizing x with
  | nil =>
    obtain rfl : x = y := l
    exact hx
  | cons f w ih =>
    obtain ⟨z, g, l'⟩ := l
    exact ih l' g.2.2.2

theorem walk_end_odd {x y : ℕ} {w : List ℕ} (l : Walk x w y) (h : w ≠ []) : y % 2 = 1 := by
  cases w with
  | nil => exact absurd rfl h
  | cons f w =>
    obtain ⟨z, g, l'⟩ := l
    exact walk_odd l' g.2.2.2

theorem fits_unique {a : Frame} {x u v : ℕ} (hu : Fits 739 a x u) (hv : Fits 739 a x v) : u = v :=
  Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (hu.symm.trans hv)

def L1 : Frame := ⟨454, 10⟩
def L2 : Frame := ⟨512, 9⟩

def S0 : Frame := ⟨454, 19⟩
def S9 : Frame := ⟨32505856, 20⟩
def M : Frame := ⟨6154, 1⟩
def S47 : Frame := ⟨640, 7⟩
def S48 : Frame := ⟨512, 10⟩
def S51 : Frame := ⟨520, 8⟩

theorem ones9 : Path 739 S0 (List.replicate 9 1) S9 :=
  .cons (b := ⟨262086, 20⟩) (by decide)
      (.cons (b := ⟨916678, 20⟩) (by decide)
      (.cons (b := ⟨1898566, 20⟩) (by decide)
      (.cons (b := ⟨3371398, 20⟩) (by decide)
      (.cons (b := ⟨5580646, 20⟩) (by decide)
      (.cons (b := ⟨8894518, 20⟩) (by decide)
      (.cons (b := ⟨13865326, 20⟩) (by decide)
      (.cons (b := ⟨21321538, 20⟩) (by decide)
      (.cons (b := ⟨32505856, 20⟩) (by decide)
      (.nil _)))))))))

theorem mid30 : Path 739 S9 (List.replicate 30 2) M :=
  .cons (b := ⟨24641536, 19⟩) (by decide)
      (.cons (b := ⟨18612224, 18⟩) (by decide)
      (.cons (b := ⟨14024704, 17⟩) (by decide)
      (.cons (b := ⟨10551296, 16⟩) (by decide)
      (.cons (b := ⟨7929856, 16⟩) (by decide)
      (.cons (b := ⟨5963776, 16⟩) (by decide)
      (.cons (b := ⟨4489216, 15⟩) (by decide)
      (.cons (b := ⟨3375104, 15⟩) (by decide)
      (.cons (b := ⟨2539520, 14⟩) (by decide)
      (.cons (b := ⟨1908736, 13⟩) (by decide)
      (.cons (b := ⟨1433600, 13⟩) (by decide)
      (.cons (b := ⟨1077248, 12⟩) (by decide)
      (.cons (b := ⟨808960, 11⟩) (by decide)
      (.cons (b := ⟨607232, 10⟩) (by decide)
      (.cons (b := ⟨455680, 10⟩) (by decide)
      (.cons (b := ⟨342016, 11⟩) (by decide)
      (.cons (b := ⟨257024, 10⟩) (by decide)
      (.cons (b := ⟨193024, 9⟩) (by decide)
      (.cons (b := ⟨144896, 9⟩) (by decide)
      (.cons (b := ⟨108800, 8⟩) (by decide)
      (.cons (b := ⟨81664, 8⟩) (by decide)
      (.cons (b := ⟨61312, 7⟩) (by decide)
      (.cons (b := ⟨46016, 6⟩) (by decide)
      (.cons (b := ⟨34528, 5⟩) (by decide)
      (.cons (b := ⟨25904, 4⟩) (by decide)
      (.cons (b := ⟨19432, 3⟩) (by decide)
      (.cons (b := ⟨14576, 4⟩) (by decide)
      (.cons (b := ⟨10936, 3⟩) (by decide)
      (.cons (b := ⟨8204, 2⟩) (by decide)
      (.cons (b := ⟨6154, 1⟩) (by decide)
      (.nil _))))))))))))))))))))))))))))))

theorem rest8 : Path 739 M (List.replicate 8 2) S47 :=
  .cons (b := ⟨4616, 3⟩) (by decide)
      (.cons (b := ⟨3464, 3⟩) (by decide)
      (.cons (b := ⟨2600, 3⟩) (by decide)
      (.cons (b := ⟨1952, 5⟩) (by decide)
      (.cons (b := ⟨1472, 6⟩) (by decide)
      (.cons (b := ⟨1120, 5⟩) (by decide)
      (.cons (b := ⟨848, 4⟩) (by decide)
      (.cons (b := ⟨640, 7⟩) (by decide)
      (.nil _))))))))

theorem tail3 : Path 739 S48 (List.replicate 3 2) S51 :=
  .cons (b := ⟨640, 9⟩) (by decide)
      (.cons (b := ⟨608, 8⟩) (by decide)
      (.cons (b := ⟨520, 8⟩) (by decide)
      (.nil _)))

theorem e_L1 : Edge 739 L1 1 L1 := by decide
theorem e_L1S0 : Edge 739 L1 1 S0 := by decide
theorem e_bar : Edge 739 S47 2 S48 := by decide
theorem e_barIn : Edge 739 S47 2 L2 := by decide
theorem e_L2 : Edge 739 L2 2 L2 := by decide
theorem e_barOut : Edge 739 L2 2 S48 := by decide
theorem e_wrapL1 : Edge 739 S51 2 L1 := by decide
theorem e_wrapS0 : Edge 739 S51 2 S0 := by decide

/-- The start state of a block with `r` ones. -/
def start (r : ℕ) : Frame := if 10 ≤ r then L1 else S0

theorem start_mem (r : ℕ) : start r = L1 ∨ start r = S0 := by
  unfold start; split_ifs <;> simp

theorem ones {r : ℕ} (h : 9 ≤ r) : Path 739 (start r) (List.replicate r 1) S9 := by
  unfold start
  split_ifs with h10
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h10
    rw [show 10 + n = n + 1 + 9 by omega, List.replicate_add, List.replicate_add]
    exact ((Path.loop e_L1 n).append (.cons e_L1S0 (.nil _))).append ones9
  · obtain rfl : r = 9 := by omega
    exact ones9

theorem bar (k : ℕ) : Path 739 S47 (List.replicate (k + 1) 2) S48 := by
  cases k with
  | zero => exact .cons e_bar (.nil _)
  | succ k =>
    rw [List.replicate_succ, List.replicate_succ']
    exact .cons e_barIn ((Path.loop e_L2 k).append (.cons e_barOut (.nil _)))

theorem twos {s : ℕ} (h : 43 ≤ s) {b : Frame} (hb : b = L1 ∨ b = S0) :
    Path 739 S9 (List.replicate s 2) b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hw : Path 739 S51 (List.replicate 1 2) b := by
    rcases hb with rfl | rfl
    · exact .cons e_wrapL1 (.nil _)
    · exact .cons e_wrapS0 (.nil _)
  have hl : List.replicate (43 + k) 2 = List.replicate 30 2 ++ List.replicate 8 2 ++
      List.replicate (k + 1) 2 ++ List.replicate 3 2 ++ List.replicate 1 2 := by
    simp only [List.replicate_append_replicate]
    congr 1
    omega
  rw [hl]
  exact (((mid30.append rest8).append (bar k)).append tail3).append hw

/-- A block `1^r 2^s` with `r ≥ 9`, `s ≥ 43`. -/
def Block (w : List ℕ) : Prop :=
  ∃ r s, 9 ≤ r ∧ 43 ≤ s ∧ w = List.replicate r 1 ++ List.replicate s 2

/-- The odd-to-odd path from `m` is an infinite concatenation of blocks, each chosen freely. -/
def Blocks (m : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, x 0 = m ∧ ∀ i, ∃ w, Block w ∧ Walk (x i) w (x (i + 1))

/-- Arbitrarily long prefixes, each ending at the `d = 1` state `M`. -/
theorem long {m : ℕ} (hB : Blocks m) :
    ∃ a, (a = L1 ∨ a = S0) ∧ ∀ t, ∃ v y, t ≤ v.length ∧ Walk m v y ∧ Path 739 a v M := by
  obtain ⟨x, hx0, f⟩ := hB
  choose W hW using f
  choose r s hr hs hws using fun i => (hW i).1
  have h : ∀ i, ∃ v, i ≤ v.length ∧ Walk m v (x i) ∧ Path 739 (start (r 0)) v (start (r i)) := by
    intro i
    induction i with
    | zero => exact ⟨[], le_rfl, hx0 ▸ .nil _, .nil _⟩
    | succ i ih =>
      obtain ⟨v, hv, l, p⟩ := ih
      have pb : Path 739 (start (r i)) (W i) (start (r (i + 1))) := by
        rw [hws i]
        exact (ones (hr i)).append (twos (hs i) (start_mem _))
      have hlen : 1 ≤ (W i).length := by
        rw [hws i, List.length_append, List.length_replicate]
        have := hr i
        omega
      refine ⟨v ++ W i, ?_, walk_append l (hW i).2, p.append pb⟩
      rw [List.length_append]
      omega
  refine ⟨start (r 0), start_mem _, fun t => ?_⟩
  obtain ⟨v, hv, l, p⟩ := h t
  have hsplit : W t = (List.replicate (r t) 1 ++ List.replicate 30 2) ++
      List.replicate (s t - 30) 2 := by
    rw [hws t, List.append_assoc, List.replicate_append_replicate]
    congr 2
    have := hs t
    omega
  have lt := (hW t).2
  rw [hsplit] at lt
  obtain ⟨y, l1, _⟩ := walk_split lt
  refine ⟨v ++ (List.replicate (r t) 1 ++ List.replicate 30 2), y, ?_, walk_append l l1,
    p.append ((ones (hr t)).append mid30)⟩
  rw [List.length_append]
  omega

theorem fitsM {y : ℕ} (hy : y % 2 = 1) : Fits 739 M y ((739 * (y - 1) + 6154) / 2) := by
  simp only [Fits, val, M, pow_one]
  omega

theorem cheaper {a : Frame} (ha : a = L1 ∨ a = S0) {m n : ℕ} (hm : 0 < m) (hn : Fits 739 a m n) :
    0 < n ∧ price n < price m := by
  have key : ∀ D : ℕ, 1024 ≤ D → 739 * (m - 1) + 454 = D * n → 0 < n ∧ price n < price m := by
    intro D hD h
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, Nat.mul_zero] at h; omega
      · exact h0
    have h1 : 1024 * n ≤ 739 * m := by
      have := Nat.mul_le_mul_right n hD
      clear hn; omega
    have h2 : 13 * n < 12 * m := by clear hn h; omega
    clear hn h h1
    unfold price
    exact ⟨hn0, by split_ifs <;> omega⟩
  rcases ha with rfl | rfl
  · exact key 1024 le_rfl (by simpa [Fits, val, L1] using hn)
  · exact key 524288 (by norm_num) (by simpa [Fits, val, S0] using hn)

/-- No least failure, in any class of `CatalanDimerPartner.Bad`, has a gap word made of blocks
`1^r 2^s` with `r ≥ 9`, `s ≥ 43`. -/
theorem excludes_blocks {K : Prop → Prop} {m : ℕ} (hl : Least K m) : ¬Blocks m := by
  intro hB
  obtain ⟨a, ha, hlong⟩ := long hB
  obtain ⟨v0, y0, h0, l0, p0⟩ := hlong 1
  have hy0 := walk_end_odd l0 (List.ne_nil_of_length_pos (by omega))
  obtain ⟨n, hn, _⟩ := partner p0 l0 (fitsM hy0)
  have hR : AReturns m n 6154 := by
    intro t
    obtain ⟨v, y, ht, l, p⟩ := hlong (t + 1)
    have hy := walk_end_odd l (List.ne_nil_of_length_pos (by omega))
    obtain ⟨u, hu, k, hk, hku⟩ := partner p l (fitsM hy)
    obtain rfl : u = n := fits_unique hu hn
    obtain ⟨i, hi, hiy⟩ := original l
    refine ⟨i, k, 739, 6154, 1, by omega, by omega, by norm_num, by norm_num, le_rfl,
      by norm_num, by norm_num, ?_⟩
    rw [hku, hiy, pow_one]
    omega
  have hc := cheaper ha hl.1.1 hn
  exact hc.2.not_ge (hl.2 _ (bad hc.1 hl.1 hR))

/-! ## The two official reductions with this family removed -/

/-- `CatalanDimerPartner.Remaining` with the block family removed. -/
def Remaining (K : Prop → Prop) : Prop :=
  ∃ m t : ℕ, Least K m ∧ ¬Blocks m ∧
    (collatzStep^[t] m % 8 = 5 ∨ collatzStep^[t] m % 8 = 7) ∧
    ∀ j < t, collatzStep^[j] m % 8 ≠ 5 ∧ collatzStep^[j] m % 8 ≠ 7

theorem exact_remaining (K : Prop → Prop) : CatalanDimerPartner.Remaining K ↔ Remaining K := by
  constructor
  · rintro ⟨x, t, a, f⟩
    exact ⟨x, t, a, excludes_blocks a, f⟩
  · rintro ⟨x, t, a, _, f⟩
    exact ⟨x, t, a, f⟩

theorem cycles : NoNontrivialCycle ↔ ¬Remaining (fun b => b) :=
  CatalanDimerPartner.noNontrivialCycle_iff.trans (not_congr (exact_remaining _))

theorem escape : NoDivergentOrbit ↔ ¬Remaining (fun b => ¬b) :=
  CatalanDimerPartner.noDivergentOrbit_iff.trans (not_congr (exact_remaining _))

#print axioms partner
#print axioms no_low
#print axioms dvd_all
#print axioms transfer
#print axioms transfer_pos
#print axioms bounded
#print axioms stays
#print axioms bad
#print axioms ones
#print axioms twos
#print axioms long
#print axioms cheaper
#print axioms excludes_blocks
#print axioms exact_remaining
#print axioms cycles
#print axioms escape

end CollatzConjecture.GapTransfer
