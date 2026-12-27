import Mathlib

/-!
# abc ⇒ DB′: the 2-adic depth bound for `3^J r - s`, conditional on the released abc statement

**Role.** This file supplies the *depth input* of the upper-arm equidistribution argument
(findings n-da854fcc76; paper `uN1/PROOF.md` §6.2, redone with abc in `abcchain/CHAIN_ABC.md`).
In the paper, the Baker-shape bound DB (Bugeaud–Laurent) is not in Mathlib. It is replaced here by DB′,
which follows from abc. The companion file `AbcWhiteChain.lean` turns DB′ into
"every block path has at least `W(L) → ∞` white blocks". That is what the Fourier-decay lemma needs
toward the 1/1000 share and `noDivergentOrbit`.

**abc is a hypothesis, never assumed.** `Released.Statement` below is a verbatim copy of
`AbcInequalityRationals.Statement` from Alpöge's released statement files (statements_only, 7 Dec 2026,
file `AbcInequalityRationals.lean`), with the namespace renamed and the unproved main theorem omitted.
Every theorem that uses it takes `habc : Released.Statement` as an explicit argument.

**DB′ (multiplicative form, no logarithms).** Let `n : ℕ`, so the abc exponent is `ε = 1/(n+1)`, and let
`T n = tower 3 (12n+90)` be the released abc constant. For nonzero integers `r, s`, every `J, e : ℕ`
with `3^J r ≠ s` and `2^e ∣ 3^J r - s` satisfy
`2^(e(n+2)) ≤ T^(n+1) · |s|^(n+1) · (6|r||s|)^(n+2) · (3^J|r| + |s|)`.
Taking `log₂` and dividing by `n+2`:
`v₂(3^J r - s) ≤ (1 + 1/(n+2)) log₂|r| + J log₂3/(n+2) + O_n(log₂|s|) + O_n(1)`,
the Ridout/Subspace shape (δ = 1/(n+2)).
-/

set_option autoImplicit false

namespace Collatz.AbcChain

/-! ## §0. The released abc statement, verbatim (namespace renamed). -/
namespace Released
namespace AbcStatement

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

/-- Verbatim body of `AbcInequalityRationals.Statement` (Alpöge, released statements). -/
def Statement : Prop :=
  AbcStatement.AbcInequality

end Released

open Released.AbcStatement

/-- The released abc constant at exponent `ε = 1/(n+1)`: `2^2^2^(12n+90)`. -/
def abcConst (n : ℕ) : ℕ := tower 3 (12 * n + 90)

/-! ## §1. Radical lemmas. -/

lemma rad_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_le_self {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

lemma rad_zero : naturalRadical 0 = 1 := by simp [naturalRadical]

lemma rad_mul_le (a b : ℕ) : naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul, rad_zero, one_mul]; exact rad_pos b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero, rad_zero, mul_one]; exact rad_pos a
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  have h := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := fun p => p)
  have hi : 0 < ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
        Nat.le_mul_of_pos_right _ hi
    _ = _ := h

lemma rad_le_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : naturalRadical a ≤ naturalRadical b :=
  Nat.le_of_dvd (rad_pos b) (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hb))

lemma rad_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) : naturalRadical (p ^ k) ≤ p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [naturalRadical]; exact hp.one_le
  · simp [naturalRadical, Nat.primeFactors_prime_pow hk.ne' hp]

/-! ## §2. abc with integer exponents (no `rpow`), and for zero-sum integer triples. -/

/-- abc at `ε = 1/(n+1)`, raised to the power `n+1`. -/
theorem abc_pow (habc : Released.Statement) (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (hc : a + b = c) :
    c ^ (n + 1) ≤ abcConst n ^ (n + 1) * naturalRadical (a * b * c) ^ (n + 2) := by
  have h := habc n a b c ha hb hcop hc
  have hR : (0 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have key : ((naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) ^ (n + 1) =
      (naturalRadical (a * b * c) : ℝ) ^ (n + 2) := by
    rw [← Real.rpow_mul_natCast hR]
    have : (1 + 1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [this, Real.rpow_natCast]
  have h2 : (c : ℝ) ^ (n + 1) ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) ^ (n + 1) *
      (naturalRadical (a * b * c) : ℝ) ^ (n + 2) := by
    calc (c : ℝ) ^ (n + 1) ≤ (((tower 3 (12 * n + 90) : ℕ) : ℝ) *
          (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) ^ (n + 1) :=
          pow_le_pow_left₀ hc0 h _
      _ = _ := by rw [mul_pow, key]
  have h3 : ((c ^ (n + 1) : ℕ) : ℝ) ≤
      ((tower 3 (12 * n + 90) ^ (n + 1) * naturalRadical (a * b * c) ^ (n + 2) : ℕ) : ℝ) := by
    push_cast; exact h2
  unfold abcConst
  exact_mod_cast h3

/-- Three-term sign bookkeeping: for nonzero `x, y, x + y`, one absolute value is the sum of the other two. -/
lemma natAbs_cases (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    x.natAbs + y.natAbs = (x + y).natAbs ∨ y.natAbs + (x + y).natAbs = x.natAbs ∨
      x.natAbs + (x + y).natAbs = y.natAbs := by
  rcases Int.natAbs_eq x with h1 | h1 <;> rcases Int.natAbs_eq y with h2 | h2 <;>
    rcases Int.natAbs_eq (x + y) with h3 | h3 <;> omega

/-- abc for a coprime pair of nonzero integers with nonzero sum, bounding `|x + y|`. -/
theorem abc_int_pow (habc : Released.Statement) (n : ℕ) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) (hcop : Int.gcd x y = 1) :
    (x + y).natAbs ^ (n + 1) ≤
      abcConst n ^ (n + 1) * naturalRadical (x.natAbs * y.natAbs * (x + y).natAbs) ^ (n + 2) := by
  have hc : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hc2 : IsCoprime y (x + y) := by
    obtain ⟨u, v, h⟩ := hc
    exact ⟨v - u, u, by linear_combination h⟩
  have hc3 : IsCoprime x (x + y) := by
    obtain ⟨u, v, h⟩ := hc
    exact ⟨u - v, v, by linear_combination h⟩
  have cop : ∀ a b : ℤ, IsCoprime a b → a.natAbs.Coprime b.natAbs := fun a b h => by
    have := Int.isCoprime_iff_gcd_eq_one.mp h
    rwa [Int.gcd_eq_natAbs_gcd_natAbs] at this
  have px : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have py : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have pxy : 0 < (x + y).natAbs := Int.natAbs_pos.mpr hxy
  rcases natAbs_cases x y hx hy hxy with h | h | h
  · exact abc_pow habc n _ _ _ px py (cop _ _ hc) h
  · have := abc_pow habc n _ _ _ py pxy (cop _ _ hc2) h
    have e : y.natAbs * (x + y).natAbs * x.natAbs = x.natAbs * y.natAbs * (x + y).natAbs := by ring
    rw [e] at this
    exact le_trans (Nat.pow_le_pow_left (by omega) _) this
  · have := abc_pow habc n _ _ _ px pxy (cop _ _ hc3) h
    have e : x.natAbs * (x + y).natAbs * y.natAbs = x.natAbs * y.natAbs * (x + y).natAbs := by ring
    rw [e] at this
    exact le_trans (Nat.pow_le_pow_left (by omega) _) this

/-! ## §3. abc ⇒ DB′. -/

/-- **abc ⇒ DB′ (natAbs form).** -/
theorem depth_natAbs_of_abc (habc : Released.Statement) (n J e : ℕ) (r s : ℤ) (hr : r ≠ 0)
    (hs : s ≠ 0) (hne : 3 ^ J * r ≠ s) (hdvd : (2 : ℤ) ^ e ∣ 3 ^ J * r - s) :
    2 ^ (e * (n + 2)) ≤ abcConst n ^ (n + 1) * s.natAbs ^ (n + 1) *
      (6 * r.natAbs * s.natAbs) ^ (n + 2) * (3 ^ J * r.natAbs + s.natAbs) := by
  set X : ℤ := 3 ^ J * r with hXdef
  have hX : X ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hr
  obtain ⟨g, X', s', hg, hcop, hXg, hsg⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left s hX)
  have hX' : X' ≠ 0 := by rintro rfl; simp at hXg; exact hX hXg
  have hs' : s' ≠ 0 := by rintro rfl; simp at hsg; exact hs hsg
  have hD : X - s ≠ 0 := sub_ne_zero.mpr hne
  have hDg : X - s = (X' + -s') * g := by rw [hXg, hsg]; ring
  have hz : X' + -s' ≠ 0 := by rintro h; rw [h, zero_mul] at hDg; exact hD hDg
  have hcop' : Int.gcd X' (-s') = 1 := by rw [Int.gcd_neg]; exact hcop
  have habc1 := abc_int_pow habc n X' (-s') hX' (by simpa using hs') hz hcop'
  -- natural-number data
  set a := r.natAbs
  set b := s.natAbs
  set z := (X' + -s').natAbs
  obtain ⟨m, hm⟩ := hdvd
  set μ := m.natAbs
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hD hm
  have hμ : 0 < μ := Int.natAbs_pos.mpr hm0
  have ha : 0 < a := Int.natAbs_pos.mpr hr
  have hb : 0 < b := Int.natAbs_pos.mpr hs
  have hDabs : (X - s).natAbs = 2 ^ e * μ := by rw [hm, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hDz : (X - s).natAbs = z * g := by rw [hDg, Int.natAbs_mul]; rfl
  have hXabs : X.natAbs = 3 ^ J * a := by rw [hXdef, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hXg' : X.natAbs = X'.natAbs * g := by rw [hXg, Int.natAbs_mul]; rfl
  have hsg' : b = s'.natAbs * g := by show s.natAbs = _; rw [hsg, Int.natAbs_mul]; rfl
  have hgb : g ≤ b := by
    rw [hsg']; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hs')
  -- radical bound
  have hRdvd : X'.natAbs * (-s').natAbs * z ∣ (3 ^ J * a) * b * (2 ^ e * μ) := by
    rw [← hXabs, ← hDabs, hXg', hsg', hDz, Int.natAbs_neg]
    exact ⟨g * g * g, by ring⟩
  have hfull0 : (3 ^ J * a) * b * (2 ^ e * μ) ≠ 0 := by positivity
  have hR : naturalRadical (X'.natAbs * (-s').natAbs * z) ≤ 6 * a * b * μ := by
    refine le_trans (rad_le_of_dvd hRdvd hfull0) ?_
    have h1 := rad_mul_le (3 ^ J * a * b) (2 ^ e * μ)
    have h2 := rad_mul_le (3 ^ J * a) b
    have h3 := rad_mul_le (3 ^ J) a
    have h4 := rad_mul_le (2 ^ e) μ
    have h5 := rad_prime_pow_le Nat.prime_three J
    have h6 := rad_prime_pow_le Nat.prime_two e
    have h7 := rad_le_self ha.ne'
    have h8 := rad_le_self hb.ne'
    have h9 := rad_le_self hμ.ne'
    calc naturalRadical (3 ^ J * a * b * (2 ^ e * μ))
        ≤ naturalRadical (3 ^ J * a * b) * naturalRadical (2 ^ e * μ) := h1
      _ ≤ (naturalRadical (3 ^ J * a) * naturalRadical b) *
            (naturalRadical (2 ^ e) * naturalRadical μ) := Nat.mul_le_mul h2 h4
      _ ≤ ((naturalRadical (3 ^ J) * naturalRadical a) * naturalRadical b) *
            (naturalRadical (2 ^ e) * naturalRadical μ) :=
          Nat.mul_le_mul (Nat.mul_le_mul h3 le_rfl) le_rfl
      _ ≤ ((3 * a) * b) * (2 * μ) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h7) h8) (Nat.mul_le_mul h6 h9)
      _ = 6 * a * b * μ := by ring
  -- combine
  have step1 : z ^ (n + 1) ≤ abcConst n ^ (n + 1) * (6 * a * b * μ) ^ (n + 2) :=
    le_trans habc1 (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hR _))
  have step2 : (2 ^ e * μ) ^ (n + 1) ≤ b ^ (n + 1) * z ^ (n + 1) := by
    rw [← hDabs, hDz, mul_pow, mul_comm (z ^ (n + 1))]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hgb _)
  set Y := abcConst n ^ (n + 1) * b ^ (n + 1) * (6 * a * b) ^ (n + 2)
  have step3 : (2 ^ e) ^ (n + 1) * μ ^ (n + 1) ≤ (Y * μ) * μ ^ (n + 1) := by
    calc (2 ^ e) ^ (n + 1) * μ ^ (n + 1) = (2 ^ e * μ) ^ (n + 1) := by rw [mul_pow]
      _ ≤ b ^ (n + 1) * z ^ (n + 1) := step2
      _ ≤ b ^ (n + 1) * (abcConst n ^ (n + 1) * (6 * a * b * μ) ^ (n + 2)) :=
          Nat.mul_le_mul le_rfl step1
      _ = (Y * μ) * μ ^ (n + 1) := by simp only [Y]; ring
  have step4 : (2 ^ e) ^ (n + 1) ≤ Y * μ :=
    Nat.le_of_mul_le_mul_right step3 (pow_pos hμ _)
  have hDle : 2 ^ e * μ ≤ 3 ^ J * a + b := by
    rw [← hDabs, ← hXabs]; exact Int.natAbs_sub_le _ _
  calc 2 ^ (e * (n + 2)) = (2 ^ e) ^ (n + 1) * 2 ^ e := by
        rw [← pow_mul, ← pow_add, show e * (n + 1) + e = e * (n + 2) by ring]
    _ ≤ (Y * μ) * 2 ^ e := Nat.mul_le_mul_right _ step4
    _ = Y * (2 ^ e * μ) := by ring
    _ ≤ Y * (3 ^ J * a + b) := Nat.mul_le_mul le_rfl hDle
    _ = _ := by simp only [Y]; try ring

/-- **DB′ at abc index `n` with constant `K`** (integer form). Odd `r, s` is the case used by the block model. -/
def DBPrimeAt (n K : ℕ) : Prop :=
  ∀ (J e : ℕ) (r s : ℤ), Odd r → Odd s → 3 ^ J * r ≠ s → (2 : ℤ) ^ e ∣ 3 ^ J * r - s →
    (2 : ℤ) ^ (e * (n + 2)) ≤ (K : ℤ) ^ (n + 1) * |s| ^ (n + 1) * (6 * |r| * |s|) ^ (n + 2) *
      (3 ^ J * |r| + |s|)

/-- **DB′**: for every `n` some constant works. This is the hypothesis consumed by `AbcWhiteChain`. -/
def DBPrime : Prop := ∀ n : ℕ, ∃ K : ℕ, DBPrimeAt n K

/-- **abc ⇒ DB′**, with the explicit released constant `K = tower 3 (12n+90)`. -/
theorem dbPrimeAt_of_abc (habc : Released.Statement) (n : ℕ) : DBPrimeAt n (abcConst n) := by
  intro J e r s hr hs hne hdvd
  have h := depth_natAbs_of_abc habc n J e r s (by rintro rfl; simp at hr) (by rintro rfl; simp at hs)
    hne hdvd
  have h' : ((2 ^ (e * (n + 2)) : ℕ) : ℤ) ≤ ((abcConst n ^ (n + 1) * s.natAbs ^ (n + 1) *
      (6 * r.natAbs * s.natAbs) ^ (n + 2) * (3 ^ J * r.natAbs + s.natAbs) : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at h'
  simpa only [Int.natCast_natAbs] using h'

theorem dbPrime_of_abc (habc : Released.Statement) : DBPrime :=
  fun n => ⟨abcConst n, dbPrimeAt_of_abc habc n⟩

/-! ## §4. Sanity: DB′ is not vacuous.

DB′ itself is not provable without abc or Ridout. Its conclusion does hold *unconditionally* on the whole
range where `3^J|r| + |s| ≤ K`, because `2^e ≤ |3^J r - s| ≤ 3^J|r| + |s|`. For the released constant
that range is astronomically large. So `DBPrimeAt n K` asserts nothing new there, and it is not
contradictory, for any `K ≥ 1`. -/

theorem dbPrimeAt_of_small (n K : ℕ) (J e : ℕ) (r s : ℤ) (hr : Odd r) (hs : Odd s)
    (hne : 3 ^ J * r ≠ s) (hdvd : (2 : ℤ) ^ e ∣ 3 ^ J * r - s)
    (hsmall : 3 ^ J * |r| + |s| ≤ (K : ℤ)) :
    (2 : ℤ) ^ (e * (n + 2)) ≤ (K : ℤ) ^ (n + 1) * |s| ^ (n + 1) * (6 * |r| * |s|) ^ (n + 2) *
      (3 ^ J * |r| + |s|) := by
  have hr1 : 1 ≤ |r| := Int.one_le_abs (by rintro rfl; simp at hr)
  have hs1 : 1 ≤ |s| := Int.one_le_abs (by rintro rfl; simp at hs)
  have hD : (3 : ℤ) ^ J * r - s ≠ 0 := sub_ne_zero.mpr hne
  have h2e : (2 : ℤ) ^ e ≤ 3 ^ J * |r| + |s| := by
    calc (2 : ℤ) ^ e ≤ |3 ^ J * r - s| := Int.le_of_dvd (abs_pos.mpr hD) ((dvd_abs _ _).mpr hdvd)
      _ ≤ |3 ^ J * r| + |s| := abs_sub _ _
      _ = 3 ^ J * |r| + |s| := by rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 3 ^ J)]
  set D : ℤ := 3 ^ J * |r| + |s|
  have hD1 : 1 ≤ D := by have : (0:ℤ) ≤ 3 ^ J * |r| := by positivity
                         linarith
  have h2e0 : (0 : ℤ) ≤ 2 ^ e := by positivity
  have hrs : (1 : ℤ) ≤ |s| ^ (n + 1) * (6 * |r| * |s|) ^ (n + 2) := by
    have : (1 : ℤ) ≤ 6 * |r| * |s| := by nlinarith
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) (one_le_pow₀ this)
  calc (2 : ℤ) ^ (e * (n + 2)) = ((2 : ℤ) ^ e) ^ (n + 1) * 2 ^ e := by
        rw [← pow_mul, ← pow_add, show e * (n + 1) + e = e * (n + 2) by ring]
    _ ≤ (K : ℤ) ^ (n + 1) * D := by
        apply mul_le_mul (pow_le_pow_left₀ h2e0 (le_trans h2e hsmall) _) h2e h2e0 (by positivity)
    _ = (K : ℤ) ^ (n + 1) * 1 * D := by ring
    _ ≤ (K : ℤ) ^ (n + 1) * (|s| ^ (n + 1) * (6 * |r| * |s|) ^ (n + 2)) * D := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hrs (by positivity)
    _ = _ := by ring

/-- A concrete instance: at `n = 0`, `K = 1000`, `J = 2`, `r = 1`, `s = 1`, `e = 3` (`3^2 - 1 = 8`). -/
example : (2 : ℤ) ^ (3 * (0 + 2)) ≤ ((1000 : ℕ) : ℤ) ^ (0 + 1) * |(1:ℤ)| ^ (0 + 1) *
    (6 * |(1:ℤ)| * |(1:ℤ)|) ^ (0 + 2) * (3 ^ 2 * |(1:ℤ)| + |(1:ℤ)|) := by norm_num

end Collatz.AbcChain
