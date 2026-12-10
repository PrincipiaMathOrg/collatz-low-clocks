import Collatz.Community.Ledger.TriplingSparseExponentialTerminals

/-!
# A funded refinement in every ternary column of the explicit exponential family

Part lean-09a743edcced (final paragraph of n-1f100be869). Family: `L = 37+162t`,
`B = (2^L-2)/27`, `Z = 32B-6`, price `67240278` (the original one-family interval).

* `lift`: if `g = 1+3^e u` (`3 ∤ u`, `e ≥ 1`), `3 ∤ V` and `W ≡ V (mod 3^e)`, then some `m < 3^n`
  has `g^m W ≡ V (mod 3^(e+n))`; `pow_three_pow`: `g^(3^k) = 1+3^(e+k)u'`, `3 ∤ u'`.
* `v3_two162`, `two_pow_column`: exact precision transfer, `2^(162·3^j) = 1+3^(5+j)u`, `3 ∤ u`
  (from `v₃(2^162-1) = 5`). With `27 Z = 2^(42+162t) - 226` (`Zt_eq`), `Z mod 3^b` is fixed by
  `t mod 3^(b-2)` (the two-place shift).
* `column`: for all `s`, `t₀ < 3^s` there are `a, b, r, d` with `s ≤ d`, `r < 3^d`,
  `r ≡ t₀ (mod 3^s)`, `67240278·32·2^(a+b) ≤ 3^b`, and `3^b ∣ 2^a Z + 1` for every `t ≡ r (mod 3^d)`.
* `funded_labels`: the inverse tower `Y = 2^b q - 1` reaches `T²(9B-1)` after `a+b+7` steps at
  price `67240278·Y < B`; with the checked `lower_trace` both labels follow.
* `column_labels`, `column_return`: per column, `P B ↔ P (9B-1)` from the lower labels, resp. from
  the single original `TriplingAgreementBelowWith V P B` (as in `original_return`).
-/

namespace CollatzConjecture.TriplingExponentialColumns

/-- Cubing raises the ternary valuation of `g - 1` by exactly one. -/
theorem cube_step (e : ℕ) (he : 1 ≤ e) (g u : ℤ) (hg : g = 1 + 3^e*u) :
    ∃ u' : ℤ, g^3 = 1 + 3^(e+1)*u' ∧ u' % 3 = u % 3 := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e-1, by omega⟩
  refine ⟨u + 3^(f+1)*u^2 + 3^(2*f+1)*u^3, ?_, ?_⟩
  · subst hg; ring
  · have : (3:ℤ)^(f+1)*u^2 + 3^(2*f+1)*u^3 = 3*(3^f*u^2 + 3^(2*f)*u^3) := by ring
    rw [add_assoc, this]; omega

theorem pow_three_pow (k : ℕ) : ∀ (e : ℕ) (g u : ℤ), 1 ≤ e → g = 1 + 3^e*u → u % 3 ≠ 0 →
    ∃ u' : ℤ, g^(3^k) = 1 + 3^(e+k)*u' ∧ u' % 3 ≠ 0 := by
  induction k with
  | zero => intro e g u _ hg hu; exact ⟨u, by simpa using hg, hu⟩
  | succ k ih =>
    intro e g u he hg hu
    obtain ⟨u', h3, hu'⟩ := cube_step e he g u hg
    obtain ⟨v, hv, hv3⟩ := ih (e+1) (g^3) u' (by omega) h3 (by omega)
    refine ⟨v, ?_, hv3⟩
    rw [pow_succ, mul_comm, pow_mul, hv]; ring_nf

/-- One ternary digit of lifting. -/
theorem lift_digit (e : ℕ) (he : 1 ≤ e) (g u W V : ℤ) (hg : g = 1 + 3^e*u) (hu : u % 3 ≠ 0)
    (hV : V % 3 ≠ 0) (hW : W ≡ V [ZMOD 3^e]) :
    ∃ m0 : ℕ, m0 < 3 ∧ g^m0 * W ≡ V [ZMOD 3^(e+1)] := by
  obtain ⟨c, hc⟩ : (3:ℤ)^e ∣ W - V := (Int.ModEq.dvd hW.symm)
  have key : ∀ m0 : ℕ, m0 < 3 → (c + u*V*m0) % 3 = 0 → g^m0 * W ≡ V [ZMOD 3^(e+1)] := by
    intro m0 hm hz
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e-1, by omega⟩
    obtain ⟨w, hw⟩ : (3:ℤ) ∣ c + u*V*m0 := Int.dvd_of_emod_eq_zero hz
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have hW' : W = V + 3^(f+1)*c := by linarith
    interval_cases m0
    · refine ⟨w, ?_⟩
      push_cast at hw
      rw [hW', pow_zero, one_mul]; linear_combination (3:ℤ)^(f+1) * hw
    · refine ⟨w + c*u*3^f, ?_⟩
      push_cast at hw
      rw [hW', hg, pow_one]; linear_combination (3:ℤ)^(f+1) * hw
    · refine ⟨w + (2*c*u + u^2*V)*3^f + (c*u^2)*3^(2*f+1), ?_⟩
      push_cast at hw
      rw [hW', hg]; linear_combination (3:ℤ)^(f+1) * hw
  have huv : (u*V) % 3 = 1 ∨ (u*V) % 3 = 2 := by
    have h1 : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have h2 : V % 3 = 1 ∨ V % 3 = 2 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [Int.mul_emod, h1, h2]
  obtain ⟨q, hq⟩ : ∃ q, u*V = 3*q + (u*V) % 3 := ⟨(u*V)/3, by omega⟩
  have hm : ∃ m0 : ℕ, m0 < 3 ∧ (c + u*V*m0) % 3 = 0 := by
    rw [hq]
    rcases huv with h | h <;> rw [h]
    · have : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases this with h3 | h3 | h3
      · exact ⟨0, by norm_num, by push_cast; omega⟩
      · exact ⟨2, by norm_num, by push_cast; omega⟩
      · exact ⟨1, by norm_num, by push_cast; omega⟩
    · have : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases this with h3 | h3 | h3
      · exact ⟨0, by norm_num, by push_cast; omega⟩
      · exact ⟨1, by norm_num, by push_cast; omega⟩
      · exact ⟨2, by norm_num, by push_cast; omega⟩
  obtain ⟨m0, hm0, hz⟩ := hm
  exact ⟨m0, hm0, key m0 hm0 hz⟩

/-- **Lift.** If `g = 1 + 3^e u` with `3 ∤ u`, `3 ∤ V` and `W ≡ V (mod 3^e)`, then some
`m < 3^n` has `g^m W ≡ V (mod 3^(e+n))`. -/
theorem lift (n : ℕ) : ∀ (e : ℕ) (g u W V : ℤ), 1 ≤ e → g = 1 + 3^e*u → u % 3 ≠ 0 →
    V % 3 ≠ 0 → W ≡ V [ZMOD 3^e] → ∃ m : ℕ, m < 3^n ∧ g^m * W ≡ V [ZMOD 3^(e+n)] := by
  induction n with
  | zero => intro e g u W V _ _ _ _ hW; exact ⟨0, by norm_num, by simpa using hW⟩
  | succ n ih =>
    intro e g u W V he hg hu hV hW
    obtain ⟨m0, hm0, h0⟩ := lift_digit e he g u W V hg hu hV hW
    obtain ⟨u', h3, hu'⟩ := cube_step e he g u hg
    obtain ⟨m', hm', h'⟩ := ih (e+1) (g^3) u' (g^m0 * W) V (by omega) h3 (by omega) hV h0
    refine ⟨m0 + 3*m', by rw [pow_succ]; omega, ?_⟩
    rw [show g^(m0 + 3*m') * W = (g^3)^m' * (g^m0 * W) by ring, show e + (n+1) = e + 1 + n by ring]
    exact h'


/-! ## The explicit family: precision transfer and one funded column -/

open Function TriplingSparseExponentialTerminals

/-- `2^162 = 1 + 3^5 u₀` with `3 ∤ u₀`, i.e. `v₃(2^162 - 1) = 5`. -/
theorem v3_two162 : ∃ u : ℤ, (2:ℤ)^162 = 1 + 3^5*u ∧ u % 3 ≠ 0 :=
  ⟨((2:ℤ)^162 - 1) / 3^5, by norm_num, by norm_num⟩

/-- Exact precision transfer: `2^(162·3^j) = 1 + 3^(5+j) u` with `3 ∤ u`. -/
theorem two_pow_column (j : ℕ) : ∃ u : ℤ, (2:ℤ)^(162*3^j) = 1 + 3^(5+j)*u ∧ u % 3 ≠ 0 := by
  obtain ⟨u, hu, h3⟩ := v3_two162
  rw [pow_mul]
  exact pow_three_pow j 5 _ u (by norm_num) hu h3

theorem two_pow_mod_three (a : ℕ) : (2:ℤ)^a % 3 = 1 ∨ (2:ℤ)^a % 3 = 2 := by
  induction a with
  | zero => left; norm_num
  | succ a ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- `Z = 32B - 6` with `B = (2^(37+162t) - 2)/27`, as an integer. -/
def Zt (t : ℕ) : ℤ := ((32*((2^(37+162*t)-2)/27)-6 : ℕ) : ℤ)

theorem Zt_eq (t : ℕ) : 27 * Zt t = 2^(42+162*t) - 226 ∧ Zt t % 3 = 2 := by
  obtain ⟨k, shape⟩ := chart t
  have Bf : (2^(37+162*t)-2)/27 = 10+144*k := by rw [shape]; omega
  have e : 32*(10+144*k)-6 = 314+4608*k := by omega
  have s2 : ((2^(37+162*t) : ℕ) : ℤ) = 27*(10+144*k)+2 := by exact_mod_cast shape
  push_cast at s2
  unfold Zt
  rw [Bf, e]
  push_cast
  refine ⟨?_, by omega⟩
  rw [show 42+162*t = 5+(37+162*t) by ring, pow_add, s2]; ring

/-- The doubling count: `3^(s+2) ∣ 2^a Z(t₀) + 1`. -/
theorem choose_a (s t₀ : ℕ) : ∃ a : ℕ, (3:ℤ)^(s+2) ∣ 2^a * Zt t₀ + 1 := by
  have hz := (Zt_eq t₀).2
  obtain ⟨m, -, hm⟩ := lift (s+1) 1 4 1 (Zt t₀) (-1) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by rw [Int.ModEq]; norm_num; omega)
  refine ⟨2*m, ?_⟩
  have := hm.symm.dvd
  rw [show 1 + (s+1) = s+2 by ring] at this
  rw [pow_mul]; norm_num at this ⊢; simpa [sub_neg_eq_add] using this

theorem bernoulli (b : ℕ) : 2^b*(2+b) ≤ 2*3^b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [pow_succ, pow_succ]
    have : 2^b*(2+(b+1))*2 ≤ 3*(2^b*(2+b)) := by nlinarith [Nat.one_le_two_pow (n := b)]
    nlinarith

/-- The price: `C·2^b ≤ 3^b` for some `b ≥ s+2`. -/
theorem choose_b (C s : ℕ) : ∃ b : ℕ, s+2 ≤ b ∧ C*2^b ≤ 3^b := by
  refine ⟨2*C+s+2, by omega, ?_⟩
  have h := bernoulli (2*C+s+2)
  have : C*2^(2*C+s+2)*2 ≤ 2^(2*C+s+2)*(2+(2*C+s+2)) := by nlinarith [Nat.one_le_two_pow (n := 2*C+s+2)]
  omega

/-- **Funded columns (arithmetic).** For every ternary column `t ≡ t₀ (mod 3^s)` there are a
doubling count `a`, an inverse count `b` with `67240278·32·2^(a+b) ≤ 3^b`, and a refinement
`r ≡ t₀ (mod 3^s)` at precision `d ≥ s`, such that `3^b ∣ 2^a Z + 1` for every `t ≡ r (mod 3^d)`,
where `B = (2^(37+162t)-2)/27`, `Z = 32B-6`. -/
theorem column (s t₀ : ℕ) (ht : t₀ < 3^s) :
    ∃ a b r d : ℕ, s ≤ d ∧ r < 3^d ∧ r % 3^s = t₀ ∧ 67240278*32*2^(a+b) ≤ 3^b ∧
      ∀ t : ℕ, t % 3^d = r → 3^b ∣ 2^a*(32*((2^(37+162*t)-2)/27)-6)+1 := by
  obtain ⟨a, ha⟩ := choose_a s t₀
  obtain ⟨b, hb, price⟩ := choose_b (67240278*32*2^a) s
  obtain ⟨n, rfl⟩ : ∃ n, b = s+2+n := ⟨b-(s+2), by omega⟩
  obtain ⟨u, hg, hu⟩ := two_pow_column s
  have hV : (226*2^a - 27 : ℤ) % 3 ≠ 0 := by
    rcases two_pow_mod_three a with h | h <;> omega
  have hW : (2:ℤ)^a * 2^(42+162*t₀) ≡ 226*2^a - 27 [ZMOD 3^(5+s)] := by
    apply Int.ModEq.symm; rw [Int.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := ha
    refine ⟨c, ?_⟩
    have z := (Zt_eq t₀).1
    rw [show 5+s = 3+(s+2) by ring, pow_add]
    linear_combination (-(2:ℤ)^a) * z + 27*hc
  obtain ⟨m, hm, hlift⟩ := lift n (5+s) _ u _ _ (by omega) hg hu hV hW
  refine ⟨a, s+2+n, t₀ + 3^s*m, s+n, by omega, ?_, ?_, ?_, ?_⟩
  · rw [pow_add]; nlinarith
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  · rw [pow_add]; nlinarith [price]
  · intro t htr
    -- 2^(162 t) ≡ 2^(162 r) modulo 3^(5+s+n)
    obtain ⟨v, hv, -⟩ := two_pow_column (s+n)
    have tq : t = (t₀ + 3^s*m) + 3^(s+n)*(t/3^(s+n)) := by
      have := Nat.mod_add_div t (3^(s+n)); omega
    have per : (2:ℤ)^(42+162*t) ≡ 2^(42+162*(t₀+3^s*m)) [ZMOD 3^(5+(s+n))] := by
      obtain ⟨q, hq'⟩ : ∃ q, t = (t₀+3^s*m) + 3^(s+n)*q := ⟨_, tq⟩
      rw [hq', show 42+162*((t₀+3^s*m) + 3^(s+n)*q) =
        (42+162*(t₀+3^s*m)) + 162*3^(s+n)*q by ring, pow_add (2:ℤ) (42+162*(t₀+3^s*m)),
        pow_mul (2:ℤ) (162*3^(s+n)) q, hv]
      have one : (1 + 3^(5+(s+n))*v : ℤ) ≡ 1 [ZMOD 3^(5+(s+n))] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-v, by ring⟩
      have := (one.pow q).mul_left ((2:ℤ)^(42+162*(t₀+3^s*m)))
      simpa using this
    have hr : (2:ℤ)^a * 2^(42+162*(t₀+3^s*m)) ≡ 226*2^a - 27 [ZMOD 3^(5+(s+n))] := by
      have e : ((2:ℤ)^(162*3^s))^m * (2^a * 2^(42+162*t₀)) =
          2^a * 2^(42+162*(t₀+3^s*m)) := by
        rw [← pow_mul]; ring
      have := hlift
      rw [e] at this
      rw [show 5+(s+n) = 5+s+n by ring]; exact this
    have ht' := (per.mul_left ((2:ℤ)^a)).trans hr
    obtain ⟨c, hc⟩ := ht'.symm.dvd
    have z := (Zt_eq t).1
    have key : (3:ℤ)^(s+2+n) ∣ 2^a * Zt t + 1 := by
      refine ⟨c, ?_⟩
      have : (27:ℤ) * (2^a * Zt t + 1) = 27 * (3^(s+2+n) * c) := by
        rw [show (27:ℤ) * (3^(s+2+n) * c) = 3^(5+(s+n)) * c by
          rw [show 5+(s+n) = 3+(s+2+n) by ring, pow_add]; ring]
        linear_combination (2:ℤ)^a * z + hc
      exact mul_left_cancel₀ (by norm_num) this
    unfold Zt at key
    have : (((3^(s+2+n) : ℕ) : ℤ)) ∣ ((2^a*(32*((2^(37+162*t)-2)/27)-6)+1 : ℕ) : ℤ) := by
      push_cast; exact key
    exact Int.natCast_dvd_natCast.mp this

/-! ## Labels: the inverse tower and the checked lower trace -/

theorem halve (a z : ℕ) : shortcutStep^[a] (2^a*z) = z := by
  induction a generalizing z with
  | zero => simp
  | succ a ih =>
    rw [iterate_succ_apply, show 2^(a+1)*z = 2*(2^a*z) by ring]
    have : shortcutStep (2*(2^a*z)) = 2^a*z := by
      unfold shortcutStep; simp only [even_two_mul, ite_true]; omega
    rw [this, ih]

theorem labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d x : ℕ) :
    P x ↔ P (shortcutStep^[d] x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- **One funded comparison.** If `3^b ∣ 2^a Z + 1` and `67240278·32·2^(a+b) ≤ 3^b` at a
positive exponential coordinate `t`, then both labels of `B` are paid below the price
`67240278`: the lower arm by the checked 127-step trace, the upper arm by the inverse tower
`Y = 2^b q - 1` with `T^[a+b+7] Y = T²(9B-1)`. -/
theorem funded_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b : ℕ)
    (pos : 1 ≤ t) (div : 3^b ∣ 2^a*(32*((2^(37+162*t)-2)/27)-6)+1)
    (price : 67240278*32*2^(a+b) ≤ 3^b) :
    let B := (2^(37+162*t)-2)/27
    (∀ x, 0 < x → 67240278*x < B → (P x ↔ P 1)) → (P B ↔ P (9*B-1)) := by
  dsimp only
  intro low
  obtain ⟨k, shape⟩ := chart t
  have Bf : (2^(37+162*t)-2)/27 = 10+144*k := by rw [shape]; omega
  rw [Bf] at div low ⊢
  have lt := lower_trace (37+162*t) (10+144*k) (by omega) shape.symm
  have ut := upper_trace k
  dsimp only at ut
  obtain ⟨q, hq⟩ := div
  have qp : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  -- the upper arm
  have tw := TriplingSparseWitness.tower b q qp
  have reach : shortcutStep^[7+a+b] (2^b*q-1) = shortcutStep^[2] (9*(10+144*k)-1) := by
    rw [iterate_add_apply, iterate_add_apply, tw, ← hq, Nat.add_sub_cancel, halve, ut.1]
  have A1 : 1 ≤ 2^a := Nat.one_le_two_pow
  have yprice : 67240278*(2^b*q-1) < 10+144*k := by
    have e1 : 2^a*(32*(10+144*k)-6) + 2^a*6 = 32*2^a*(10+144*k) := by
      rw [← Nat.mul_add, show 32*(10+144*k)-6+6 = 32*(10+144*k) by omega]; ring
    have h1 : 3^b*q < 32*2^a*(10+144*k) := by omega
    have h2 : 67240278*32*2^(a+b)*q ≤ 3^b*q := Nat.mul_le_mul_right q price
    have h3 : 32*2^a*(67240278*(2^b*q)) < 32*2^a*(10+144*k) := by
      calc 32*2^a*(67240278*(2^b*q)) = 67240278*32*2^(a+b)*q := by rw [pow_add]; ring
        _ ≤ 3^b*q := h2
        _ < _ := h1
    have h4 := Nat.lt_of_mul_lt_mul_left h3
    calc 67240278*(2^b*q-1) ≤ 67240278*(2^b*q) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < _ := h4
  have ypos : 0 < 2^b*q-1 := by
    have : 2 ≤ 2^b*q ∨ 2^b*q = 1 := by
      rcases Nat.lt_or_ge (2^b*q) 2 with h | h
      · right; have : 1 ≤ 2^b*q := Nat.mul_pos (by positivity) qp; omega
      · left; exact h
    rcases this with h | h
    · omega
    · exfalso
      obtain ⟨h1, h2⟩ := mul_eq_one.mp h
      have hb0 : b = 0 := by rcases Nat.pow_eq_one.mp h1 with h | h <;> omega
      rw [hb0, h2] at hq
      have h0 : 2^a*(32*(10+144*k)-6) = 0 := by simpa using hq
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · exact absurd h (by positivity)
      · omega
  have lb := labels hp 127 (10+144*k)
  rw [lt.2.1] at lb
  have ub := labels hp 2 (9*(10+144*k)-1)
  rw [← reach] at ub
  exact (lb.trans (low _ (by positivity) lt.2.2)).trans
    (ub.trans ((labels hp _ _).symm.trans (low _ ypos yprice))).symm

/-- **Funded refinement in every ternary column.** For every `s` and `t₀ < 3^s` there are
`r ≡ t₀ (mod 3^s)` and `d ≥ s` with `r < 3^d` such that, for every shortcut-invariant `P` and
every positive `t ≡ r (mod 3^d)`, the original lower labels below price `67240278` give
`P B ↔ P (9B-1)` at `B = (2^(37+162t)-2)/27`. -/
theorem column_labels (s t₀ : ℕ) (ht : t₀ < 3^s) :
    ∃ a b r d : ℕ, s ≤ d ∧ r < 3^d ∧ r % 3^s = t₀ ∧ 67240278*32*2^(a+b) ≤ 3^b ∧
      ∀ t : ℕ, 0 < t → t % 3^d = r →
        3^b ∣ 2^a*(32*((2^(37+162*t)-2)/27)-6)+1 ∧
        ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
          let B := (2^(37+162*t)-2)/27
          (∀ x, 0 < x → 67240278*x < B → (P x ↔ P 1)) → (P B ↔ P (9*B-1)) := by
  obtain ⟨a, b, r, d, hd, hr, hrt, price, hdiv⟩ := column s t₀ ht
  exact ⟨a, b, r, d, hd, hr, hrt, price, fun t tp htr =>
    ⟨hdiv t htr, fun P hp => funded_labels hp t a b tp (hdiv t htr) price⟩⟩

/-- The same at the original rank: both labels from the single original `Below` at `B`. -/
theorem column_return (s t₀ : ℕ) (ht : t₀ < 3^s) :
    ∃ r d : ℕ, s ≤ d ∧ r < 3^d ∧ r % 3^s = t₀ ∧
      ∀ t : ℕ, 0 < t → t % 3^d = r →
        ∀ (P : ℕ → Prop) (V : ℕ → ℕ), (∀ n, P n ↔ P (shortcutStep n)) →
          let B := (2^(37+162*t)-2)/27
          (∀ c, V c ≤ 1769481*c) → B ≤ V B → TriplingAgreementBelowWith V P B →
            (P B ↔ P (9*B-1)) := by
  obtain ⟨a, b, r, d, hd, hr, hrt, -, hall⟩ := column_labels s t₀ ht
  refine ⟨r, d, hd, hr, hrt, fun t tp htr P V hp => ?_⟩
  dsimp only
  intro cap floor below
  exact (hall t tp htr).2 P hp (fun x hx cost =>
    TriplingOneFamilyOriginalBelowInterval.one_family_interval hp cap floor below hx cost)
#print axioms lift
#print axioms pow_three_pow
#print axioms two_pow_column
#print axioms column
#print axioms funded_labels
#print axioms column_labels
#print axioms column_return
end CollatzConjecture.TriplingExponentialColumns
