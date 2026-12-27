import Collatz.Community.Ledger.TriplingDeepRowZeroWindow
import Collatz.Community.Ledger.OneFamilyBoundedRank

/-! # Original Step on an unbounded family with an affordable upper doubling count

Part lean-4c14b6785673 (from n-36bd34a777, @edwinhou). Notation: `T = shortcutStep`,
`K = 196609`, `B = 10+144k`, `t = 17+243k = 2^a w`, `Z = 6B-1`, `H = 2d+34`.

`Fam a w d u k`: `a ≥ 81`, `243k+17 = 2^a w`, `8·2^a w < 3^(a+2)`, `d ≥ 40`,
`3^H u = 2^d Z + 1`. On every such parent:

* `sparse`: `B ∈ S`, because the row-0 source `4B-1` never drops inside its bit-length
  window (tower `3^j 2^(a+2-j) w - 1`, then at most halving, and `8·2^a w < 3^(a+2)`).
* `lower_paid`: `0 < T^81 B` and `K·T^81 B ≤ B` (the first 81 parities of `B` are fixed by
  `B ≡ -2/27 (mod 2^81)`; `T^81 B = c + 3^40 q`).
* `upper_meet`, `upper_paid`: `y = 2^H u - 1` has `K y ≤ B` and `T^(3d+35) y = 9B-1`
  (odd tower of length `H`, `d` halvings to `Z`, one odd step to `9B-1`).
* `step`: the literal `OneFamilyBoundedRank.Step P k` for every shortcut-invariant `P`.
* `exists_family`: for every `d ≥ 40` with `27 ∣ 59·2^d+1` and every `N` there is such a
  parent with `k > N`; `step_on_unbounded_family`: this holds for `d = 2·3^r-14`, `r ≥ 3`.

Not proved here: uniqueness of the affordable exponent (`∀A, … ↔ A = d`), failure of the
forward upper test through bit-length, and the bit-length bounds of n-36bd34a777. -/

namespace CollatzConjecture.TriplingAffordableDoublingStep

open Function TriplingOneFamilySparseRequests TriplingDeepRowZeroWindow

private theorem step_mod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  show (if Even n then n / 2 else (3 * n + 1) / 2) = _
  simp only [Nat.even_iff]

theorem halfLe (x : ℕ) : x ≤ 2 * shortcutStep x := by rw [step_mod]; split <;> omega

theorem iterLower (x : ℕ) : ∀ m, x ≤ 2^m * shortcutStep^[m] x
  | 0 => by simp
  | m+1 => by
    rw [iterate_succ_apply', pow_succ]
    have h1 := iterLower x m
    have h2 := halfLe (shortcutStep^[m] x)
    calc x ≤ 2^m * shortcutStep^[m] x := h1
      _ ≤ 2^m * (2 * shortcutStep (shortcutStep^[m] x)) := Nat.mul_le_mul_left _ h2
      _ = 2^m * 2 * shortcutStep (shortcutStep^[m] x) := by ring

theorem halve (z : ℕ) : ∀ d, shortcutStep^[d] (2^d * z) = z
  | 0 => by simp
  | d+1 => by
    have e : 2^(d+1)*z = 2*(2^d*z) := by rw [pow_succ]; ring
    rw [iterate_succ_apply, e, stepEven (x := 2*(2^d*z)) (by omega),
      show 2*(2^d*z)/2 = 2^d*z by omega]
    exact halve z d

theorem invIter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ j x, P x ↔ P (shortcutStep^[j] x)
  | 0, _ => Iff.rfl
  | j+1, x => by rw [iterate_succ_apply]; exact (hp x).trans (invIter hp j _)

/-! ## Lower arm: a fixed 81-step parity block -/

/-- Number of odd steps among the first `j` iterates. -/
def oc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, x => x % 2 + oc j (shortcutStep x)

theorem stepAffine (x m q : ℕ) :
    shortcutStep (x + 2^(m+1)*q) = shortcutStep x + 2^m*(3^(x%2)*q) := by
  have e : 2^(m+1)*q = 2*(2^m*q) := by rw [pow_succ]; ring
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h, pow_zero, one_mul, stepEven (x := x + 2*(2^m*q)) (by omega), stepEven h]
    generalize 2^m*q = R; omega
  · rw [h, pow_one, stepOdd (x := x + 2*(2^m*q)) (by omega), stepOdd h]
    have : 2^m*(3*q) = 3*(2^m*q) := by ring
    rw [this]; generalize 2^m*q = R; omega

theorem affine : ∀ j m x q, j ≤ m →
    shortcutStep^[j] (x + 2^m*q) = shortcutStep^[j] x + 3^(oc j x) * (2^(m-j) * q)
  | 0, m, x, q, _ => by simp [oc]
  | j+1, m, x, q, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
    rw [iterate_succ_apply, iterate_succ_apply, stepAffine, affine j m' _ _ (by omega)]
    simp only [oc]
    rw [show m'+1-(j+1) = m'-j by omega, pow_add]
    ring

/-- `-2/27` modulo `2^81`. -/
def beta : ℕ := 2238751517804868842048474

set_option maxRecDepth 20000 in
theorem beta_run : shortcutStep^[81] beta = 11257097647274934076 := by decide

set_option maxRecDepth 20000 in
theorem beta_oc : oc 81 beta = 40 := by decide

theorem lower_run {B : ℕ} (h : B % 2^81 = beta) :
    shortcutStep^[81] B = 11257097647274934076 + 3^40 * (B / 2^81) := by
  have e : B = beta + 2^81 * (B / 2^81) := by rw [← h]; exact (Nat.mod_add_div B (2^81)).symm
  have := affine 81 81 beta (B / 2^81) le_rfl
  rw [← e, beta_run, beta_oc, Nat.sub_self, pow_zero, one_mul] at this
  exact this

theorem lower_paid_of_mod {B : ℕ} (h : B % 2^81 = beta) :
    0 < shortcutStep^[81] B ∧ 196609 * shortcutStep^[81] B ≤ B := by
  have e : B = beta + 2^81 * (B / 2^81) := by rw [← h]; exact (Nat.mod_add_div B (2^81)).symm
  rw [lower_run h]
  refine ⟨by positivity, ?_⟩
  generalize B / 2^81 = q at e ⊢
  rw [e]
  norm_num [beta]
  omega

set_option maxHeartbeats 400000 in
theorem B_mod {a w k : ℕ} (ha : 77 ≤ a) (hk : 243*k+17 = 2^a*w) :
    (10+144*k) % 2^81 = beta := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2^(a-77)*w := ⟨_, rfl⟩
  have e : 2^a*w = 2^77 * Q := by
    rw [hQ, ← mul_assoc, ← pow_add]; congr 2; omega
  rw [e] at hk
  have h1 : 27*(10+144*k)+2 = 2^81*Q := by
    rw [show (2:ℕ)^81 = 16*2^77 by norm_num, mul_assoc, ← hk]; ring
  have h2 : 27*(10+144*k) ≡ 27*beta [MOD 2^81] := by
    apply (Nat.modEq_iff_dvd).mpr
    refine ⟨25 - (Q:ℤ), ?_⟩
    have h1' : (27:ℤ)*(10+144*k)+2 = 2^81*Q := by exact_mod_cast h1
    unfold beta
    push_cast
    linear_combination (-1:ℤ)*h1'
  have hcop : Nat.Coprime (2^81) 27 := by norm_num
  have h3 := Nat.ModEq.cancel_left_of_coprime hcop h2
  exact (show (10+144*k) % 2^81 = beta % 2^81 from h3).trans
    (Nat.mod_eq_of_lt (by unfold beta; norm_num))

/-! ## Upper arm: the affordable doubling count -/

theorem price : ∀ d, 40 ≤ d → 196609*6*2^(3*d+34) ≤ 3^(2*d+34) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d _ ih =>
    rw [show 3*(d+1)+34 = (3*d+34)+3 by ring, show 2*(d+1)+34 = (2*d+34)+2 by ring,
      pow_add (2:ℕ) (3*d+34) 3, pow_add (3:ℕ) (2*d+34) 2]
    generalize 2^(3*d+34) = X at ih ⊢
    generalize 3^(2*d+34) = Y at ih ⊢
    norm_num
    omega

theorem upper_meet {B d u : ℕ} (hB : 1 ≤ B) (hu : 3^(2*d+34)*u = 2^d*(6*B-1)+1) :
    0 < u ∧ shortcutStep^[3*d+35] (2^(2*d+34)*u - 1) = 9*B-1 := by
  have upos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hu; omega)
  refine ⟨upos, ?_⟩
  have t1 := oddTower u (2*d+34) upos (2*d+34) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at t1
  have e : 3^(2*d+34)*u - 1 = 2^d*(6*B-1) := by omega
  rw [e] at t1
  have t2 := halve (6*B-1) d
  have t3 : shortcutStep (6*B-1) = 9*B-1 := by
    rw [stepOdd (x := 6*B-1) (by omega)]; omega
  rw [show 3*d+35 = 1+(d+(2*d+34)) by ring, iterate_add_apply, iterate_add_apply, t1, t2,
    iterate_one, t3]

set_option maxHeartbeats 400000 in
theorem upper_paid {B d u : ℕ} (hd : 40 ≤ d) (hB : 1 ≤ B)
    (hu : 3^(2*d+34)*u = 2^d*(6*B-1)+1) :
    196609 * (2^(2*d+34)*u - 1) ≤ B := by
  have e1 : 3^(2*d+34)*u ≤ 2^d*(6*B) := by
    have p : 1 ≤ 2^d := Nat.one_le_two_pow
    obtain ⟨Z, hZ⟩ : ∃ Z, 6*B = Z+1 := ⟨6*B-1, by omega⟩
    rw [show 6*B-1 = Z by omega] at hu
    rw [hZ, mul_add_one]
    omega
  have e2 := price d hd
  have key : 3^(2*d+34) * (196609*(2^(2*d+34)*u)) ≤ 3^(2*d+34) * B := by
    calc 3^(2*d+34) * (196609*(2^(2*d+34)*u))
        = 196609*2^(2*d+34)*(3^(2*d+34)*u) := by ring
      _ ≤ 196609*2^(2*d+34)*(2^d*(6*B)) := Nat.mul_le_mul_left _ e1
      _ = (196609*6*2^(3*d+34))*B := by
          rw [show 3*d+34 = (2*d+34)+d by ring, pow_add (2:ℕ) (2*d+34) d]; ring
      _ ≤ 3^(2*d+34)*B := Nat.mul_le_mul_right _ e2
  have h1 := Nat.le_of_mul_le_mul_left key (by positivity)
  have h2 : 196609*(2^(2*d+34)*u - 1) ≤ 196609*(2^(2*d+34)*u) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

/-! ## Membership in `S` through the row-0 source -/

theorem live {a w k : ℕ} (ha : 8 ≤ a) (hk : 243*k+17 = 2^a*w)
    (hlive : 8*(2^a*w) < 3^(a+2)) :
    drops (4*(10+144*k)-1) (Nat.size (4*(10+144*k)-1)) (4*(10+144*k)-1) = false := by
  have wpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp at hk
    · exact h
  have n_eq : 4*(10+144*k)-1 = 39+576*k := by omega
  rw [n_eq, dropsFalseIff]
  rintro i hi ⟨_, lt⟩
  have s1 : shortcutStep (39+576*k) = 59+864*k := by rw [step_mod]; split <;> omega
  have s2 : shortcutStep (59+864*k) = 89+1296*k := by rw [step_mod]; split <;> omega
  have s3 : shortcutStep (89+1296*k) = 134+1944*k := by rw [step_mod]; split <;> omega
  have s4 : shortcutStep (134+1944*k) = 67+972*k := by rw [step_mod]; split <;> omega
  have p4 : 2^(a+2)*w = 4*(2^a*w) := by ring
  have i4 : shortcutStep^[4] (39+576*k) = 2^(a+2)*w - 1 := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (39+576*k)))) = _
    rw [s1, s2, s3, s4]; omega
  have A : ∀ j ≤ a+2, shortcutStep^[4+j] (39+576*k) = 3^j*2^(a+2-j)*w - 1 := by
    intro j hj
    rw [show 4+j = j+4 by omega, iterate_add_apply, i4, oddTower w (a+2) wpos j hj]
  have low1 : ∀ j ≤ a+2, 39+576*k ≤ 3^j*2^(a+2-j)*w - 1 := by
    intro j hj
    have t1 := towerGe j (a+2-j) w
    rw [show j + (a+2-j) = a+2 by omega] at t1
    omega
  rcases (show i ≤ 3 ∨ (4 ≤ i ∧ i ≤ a+6) ∨ a+7 ≤ i by omega) with h | ⟨h1, h2⟩ | h
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · change 39+576*k < 39+576*k at lt; omega
    · change shortcutStep (39+576*k) < 39+576*k at lt; rw [s1] at lt; omega
    · change shortcutStep (shortcutStep (39+576*k)) < 39+576*k at lt
      rw [s1, s2] at lt; omega
    · change shortcutStep (shortcutStep (shortcutStep (39+576*k))) < 39+576*k at lt
      rw [s1, s2, s3] at lt; omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4+j := ⟨i-4, by omega⟩
    rw [A j (by omega)] at lt
    have := low1 j (by omega)
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, i = (m+1)+(a+6) := ⟨i-(a+7), by omega⟩
    rw [iterate_add_apply] at lt
    have x0e : shortcutStep^[a+6] (39+576*k) = 3^(a+2)*w - 1 := by
      rw [show a+6 = 4+(a+2) by omega, A _ le_rfl, Nat.sub_self, pow_zero, mul_one]
    rw [x0e] at lt
    have hl := iterLower (3^(a+2)*w - 1) (m+1)
    generalize shortcutStep^[m+1] (3^(a+2)*w - 1) = X at lt hl
    have hsz : 2^(m+a+6) ≤ 39+576*k := Nat.lt_size.mp (by omega)
    have e2 : 2^(m+a+6) = 2^(m+1) * (32 * 2^a) := by
      rw [show (32:ℕ) = 2^5 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    rw [e2] at hsz
    have Ppos : 0 < 2^(m+1) := by positivity
    have Apos : 0 < 2^a := by positivity
    have h243 : 243*(39+576*k) < 576*(2^a*w) := by omega
    have hPw : 2^(m+1) < w := by
      have : 2^a * (7776*2^(m+1)) < 2^a * (576*w) := by
        calc 2^a * (7776*2^(m+1)) = 243*(2^(m+1)*(32*2^a)) := by ring
          _ ≤ 243*(39+576*k) := Nat.mul_le_mul_left _ hsz
          _ < 576*(2^a*w) := h243
          _ = 2^a*(576*w) := by ring
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have f1 : 2^(m+1) * X < 2^(m+1) * (39+576*k) := Nat.mul_lt_mul_of_pos_left lt Ppos
    have f2 : 2^(m+1) * (39+576*k) ≤ w * (39+576*k) := Nat.mul_le_mul_right _ hPw.le
    have hn4 : 39+576*k < 4*(2^a*w) := by omega
    have f3 : w * (39+576*k) < w * (4*(2^a*w)) := Nat.mul_lt_mul_of_pos_left hn4 wpos
    have f4 : w * (8*(2^a*w)) < w * 3^(a+2) := Nat.mul_lt_mul_of_pos_left hlive wpos
    have f5 : w * (8*(2^a*w)) = 2 * (w * (4*(2^a*w))) := by ring
    have f6 : w * 3^(a+2) = 3^(a+2)*w := by ring
    have f7 : 0 < w * (4*(2^a*w)) := Nat.mul_pos wpos (by positivity)
    omega

theorem kpos {a w k : ℕ} (ha : 1 ≤ a) (hk : 243*k+17 = 2^a*w) : 1 ≤ k := by
  have : 2^a = 2*2^(a-1) := by rw [← pow_succ']; congr 1; omega
  rw [this, mul_assoc] at hk
  generalize 2^(a-1)*w = Y at hk
  omega

/-! ## The family and the Step -/

structure Fam (a w d u k : ℕ) : Prop where
  ha : 81 ≤ a
  hk : 243*k+17 = 2^a*w
  hlive : 8*(2^a*w) < 3^(a+2)
  hd : 40 ≤ d
  hu : 3^(2*d+34)*u = 2^d*(6*(10+144*k)-1)+1

variable {a w d u k : ℕ}

theorem sparse (F : Fam a w d u k) : TriplingMersenneSupport.S (10+144*k) := by
  have k1 := kpos (by have := F.ha; omega) F.hk
  exact TriplingMersenneSupport.sparse_of_row_zero _ (by omega) (by omega)
    (live (by have := F.ha; omega) F.hk F.hlive)

theorem lower_paid (F : Fam a w d u k) :
    0 < shortcutStep^[81] (10+144*k) ∧ 196609 * shortcutStep^[81] (10+144*k) ≤ 10+144*k :=
  lower_paid_of_mod (B_mod (by have := F.ha; omega) F.hk)

theorem upper (F : Fam a w d u k) :
    0 < 2^(2*d+34)*u - 1 ∧ 196609 * (2^(2*d+34)*u - 1) ≤ 10+144*k ∧
      shortcutStep^[3*d+35] (2^(2*d+34)*u - 1) = 9*(10+144*k)-1 := by
  obtain ⟨upos, meet⟩ := upper_meet (B := 10+144*k) (by omega) F.hu
  refine ⟨?_, upper_paid F.hd (by omega) F.hu, meet⟩
  have : 2 ≤ 2^(2*d+34)*u := by
    have h1 : 2 ≤ 2^(2*d+34) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(2*d+34) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  omega

/-- **The literal Step at the original wallet.** -/
theorem step (F : Fam a w d u k) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    OneFamilyBoundedRank.Step P k := by
  intro _ lab
  obtain ⟨lpos, lpaid⟩ := lower_paid F
  obtain ⟨ypos, ypaid, meet⟩ := upper F
  show P (10+144*k) ↔ P (9*(10+144*k)-1)
  calc P (10+144*k) ↔ P (shortcutStep^[81] (10+144*k)) := invIter hp 81 _
    _ ↔ P 1 := lab _ lpos lpaid
    _ ↔ P (2^(2*d+34)*u - 1) := (lab _ ypos ypaid).symm
    _ ↔ P (shortcutStep^[3*d+35] (2^(2*d+34)*u - 1)) := invIter hp _ _
    _ ↔ P (9*(10+144*k)-1) := by rw [meet]

/-! ## Existence: an unbounded family -/

theorem growth : ∀ n, 2 ≤ n → 16*48^n ≤ 9*81^n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    generalize 48^n = X at ih ⊢
    generalize 81^n = Y at ih ⊢
    omega

theorem ltPow : ∀ N : ℕ, N < 2^N
  | 0 => by norm_num
  | N+1 => by have := ltPow N; rw [pow_succ]; omega

set_option maxHeartbeats 1000000 in
theorem exists_family (d : ℕ) (hd : 40 ≤ d) (h27 : 27 ∣ 59*2^d+1) (N : ℕ) :
    ∃ a w u k, N < k ∧ Fam a w d u k := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2*d+36 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4*n + (N+81) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = a+d+5 := ⟨_, rfl⟩
  have h3odd : 3^n % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
  obtain ⟨i2, two_i2⟩ : ∃ i2, 2*i2 = 3^n+1 := ⟨(3^n+1)/2, by omega⟩
  have h9 : 9 ≤ 13*2^d := by
    have : 1 ≤ 2^d := Nat.one_le_two_pow
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = 13*2^d - 9 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (i2^c * X) % 3^n + 3^n := ⟨_, rfl⟩
  have npos : 0 < 3^n := by positivity
  have wpos : 0 < w := by omega
  have wlt : w < 2*3^n := by have := Nat.mod_lt (i2^c * X) npos; omega
  have cong : 2^c * w ≡ X [MOD 3^n] := by
    have h1 : w ≡ i2^c * X [MOD 3^n] := by
      unfold Nat.ModEq
      rw [hw, Nat.add_mod_right, Nat.mod_mod]
    have h2 : 3^n + 1 ≡ 1 [MOD 3^n] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_left]
    calc 2^c * w ≡ 2^c * (i2^c * X) [MOD 3^n] := Nat.ModEq.mul_left _ h1
      _ = (3^n+1)^c * X := by rw [← two_i2, mul_pow]; ring
      _ ≡ 1^c * X [MOD 3^n] := Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)
      _ = X := by rw [one_pow, one_mul]
  have D1 : ((3^n : ℕ) : ℤ) ∣ (X : ℤ) - ((2^c * w : ℕ) : ℤ) := (Nat.modEq_iff_dvd).mp cong
  rw [hX] at D1
  push_cast [Nat.cast_sub h9] at D1
  have hdvd243 : (243:ℤ) ∣ 3^n := by
    rw [hn]; exact ⟨3^(2*d+31), by ring⟩
  have h27' : (27:ℤ) ∣ 59*2^d+1 := by exact_mod_cast h27
  have D2 : (243:ℤ) ∣ (2^a*w - 17) * 2^(d+5) := by
    have e : ((2:ℤ)^a*w - 17) * 2^(d+5) =
        -((13*2^d-9) - 2^c*w) - 9*(59*2^d+1) := by
      rw [hc]; ring
    rw [e]
    apply dvd_sub (dvd_neg.mpr (dvd_trans hdvd243 D1))
    obtain ⟨q, hq⟩ := h27'
    exact ⟨q, by rw [hq]; ring⟩
  have cop : IsCoprime (243:ℤ) (2^(d+5)) := IsCoprime.pow_right ⟨1, -121, by norm_num⟩
  have D3 : (243:ℤ) ∣ 2^a*w - 17 := cop.dvd_of_dvd_mul_right D2
  have h17 : 17 ≤ 2^a*w := by
    have : 32 ≤ 2^a := by
      calc 32 = 2^5 := by norm_num
        _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have D3n : 243 ∣ 2^a*w - 17 := by
    have : ((243:ℕ):ℤ) ∣ ((2^a*w - 17 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h17]; push_cast; exact D3
    exact Int.natCast_dvd_natCast.mp this
  obtain ⟨k, hk0⟩ := D3n
  have hk : 243*k+17 = 2^a*w := by omega
  have six : 6*(10+144*k)-1 = 59+864*k := by omega
  have D4 : (9:ℤ) * 3^(2*d+34) ∣ 9 * ((2^d*(59+864*k) + 1 : ℕ) : ℤ) := by
    have e1 : (9:ℤ) * 3^(2*d+34) = 3^n := by rw [hn]; ring
    have hk' : ((243*k+17 : ℕ) : ℤ) = ((2^a*w : ℕ) : ℤ) := by rw [hk]
    push_cast at hk' ⊢
    have e2 : (9:ℤ) * (2^d*(59+864*k) + 1) = -((13*2^d-9) - 2^c*w) := by
      have h2c : (2:ℤ)^c*w = 2^d*32*(2^a*w) := by rw [hc]; ring
      rw [h2c, show (2:ℤ)^a*w = 243*k+17 by linarith]
      ring
    rw [e1, e2]
    exact dvd_neg.mpr D1
  have D5 := (mul_dvd_mul_iff_left (by norm_num : (9:ℤ) ≠ 0)).mp D4
  have D5n : 3^(2*d+34) ∣ 2^d*(59+864*k) + 1 := by exact_mod_cast D5
  obtain ⟨u, hu0⟩ := D5n
  refine ⟨a, w, u, k, ?_, ⟨by omega, hk, ?_, hd, by rw [six, hu0]⟩⟩
  · have hNa : 2^(N+81) ≤ 2^a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hN : N < 2^N := ltPow N
    have e : 2^(N+81) = 2^N * 2^81 := pow_add _ _ _
    have : 2^a ≤ 2^a*w := Nat.le_mul_of_pos_right _ wpos
    norm_num at e
    omega
  · have g1 := growth n (by omega)
    have g2 : 2^(N+81) ≤ 3^(N+81) := Nat.pow_le_pow_left (by norm_num) _
    have e1 : 2^a = 16^n * 2^(N+81) := by
      rw [ha, pow_add (2:ℕ) (4*n) (N+81), pow_mul]; norm_num
    have e2 : 3^(a+2) = 9 * 81^n * 3^(N+81) := by
      rw [ha, pow_add (3:ℕ) (4*n+(N+81)) 2, pow_add (3:ℕ) (4*n) (N+81), pow_mul]
      norm_num <;> ring
    have e3 : (16:ℕ)^n * 3^n = 48^n := by rw [← mul_pow]; norm_num
    rw [e1, e2]
    calc 8*(16^n*2^(N+81)*w) < 8*(16^n*2^(N+81)*(2*3^n)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left wlt (by positivity))
            (by norm_num)
      _ = (16*(16^n*3^n))*2^(N+81) := by ring
      _ = (16*48^n)*2^(N+81) := by rw [e3]
      _ ≤ (9*81^n)*3^(N+81) := Nat.mul_le_mul g1 g2
      _ = 9 * 81^n * 3^(N+81) := by ring

theorem d_good (r : ℕ) (hr : 3 ≤ r) : 40 ≤ 2*3^r-14 ∧ 27 ∣ 59*2^(2*3^r-14)+1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s+2 := ⟨r-2, by omega⟩
  have e : 3^(s+2) = 9*3^s := by ring
  have h3 : 3 ≤ 3^s := by
    calc 3 = 3^1 := by norm_num
      _ ≤ 3^s := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨by omega, ?_⟩
  have hd : 2*3^(s+2)-14 = 4 + 18*(3^s-1) := by omega
  rw [hd, pow_add, pow_mul]
  generalize 3^s - 1 = M
  have h1 : (2^18)^M % 27 = 1 := by rw [Nat.pow_mod]; norm_num
  generalize (2^18)^M = X at h1 ⊢
  rw [show (2:ℕ)^4 = 16 by norm_num]
  omega

/-- **Original Step on an unbounded subfamily of `S`.** For every `r ≥ 3` and every `N`
there is `k > N` with `B = 10+144k ∈ S`, the lower arm paid at `T^81 B`, a paid `y`
(`K y ≤ B`) reaching `9B-1` in `3d+35` steps with `d = 2·3^r-14`, and the literal
`OneFamilyBoundedRank.Step P k` for every shortcut-invariant `P`. -/
theorem step_on_unbounded_family (r : ℕ) (hr : 3 ≤ r) (N : ℕ) :
    ∃ k, N < k ∧ TriplingMersenneSupport.S (10+144*k) ∧
      (0 < shortcutStep^[81] (10+144*k) ∧
        196609 * shortcutStep^[81] (10+144*k) ≤ 10+144*k) ∧
      (∃ H u y, H = 2*(2*3^r-14)+34 ∧ y+1 = 2^H*u ∧
        3^H*u = 2^(2*3^r-14)*(6*(10+144*k)-1)+1 ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
        shortcutStep^[3*(2*3^r-14)+35] y = 9*(10+144*k)-1) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → OneFamilyBoundedRank.Step P k := by
  obtain ⟨hd, h27⟩ := d_good r hr
  obtain ⟨a, w, u, k, hN, F⟩ := exists_family _ hd h27 N
  obtain ⟨ypos, ypaid, meet⟩ := upper F
  refine ⟨k, hN, sparse F, lower_paid F, ⟨2*(2*3^r-14)+34, u, 2^(2*(2*3^r-14)+34)*u - 1, rfl,
    by omega, F.hu, ypos, ypaid, meet⟩,
    fun P hp => step F hp⟩

#print axioms sparse
#print axioms lower_paid
#print axioms upper
#print axioms step
#print axioms exists_family
#print axioms step_on_unbounded_family
end CollatzConjecture.TriplingAffordableDoublingStep
