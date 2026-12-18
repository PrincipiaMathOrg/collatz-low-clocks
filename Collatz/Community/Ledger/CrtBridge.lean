set_option maxRecDepth 10000
/- CRT bridge for coprime-modulus catalogues.

Dyadic merged classes live modulo `2^d`, ternary helper classes
modulo `3^e`.  OverlapBridge counts their union at a common
modulus once both are refined there, but it does not use that the
two moduli are coprime.  This file is the coprime interface.
Catalogues `a` modulo `m` and `b` modulo `n` are lifted to the
common modulus `m * n` by `r ↦ a (r % m)` and `r ↦ b (r % n)`.
Then, exactly:

* `lift_count_left` / `lift_count_right`: the lifted counts are
  `n * count a m` and `m * count b n` (each class lifts to that
  many classes; refinement creates no coverage);
* `crt_exists` (given an inverse `u` of `m` modulo `n`) and
  `crt_unique` (given `Nat.Coprime m n`): a class modulo `m` and
  a class modulo `n` meet in exactly one class modulo `m * n`;
* `union_full_iff`: the lifted union covers every class modulo
  `m * n` iff `a` already covers every class modulo `m` or `b`
  already covers every class modulo `n`.  Two coprime catalogues
  cannot jointly finish a row unless one of them already does;
  `exists_residual_of_not_full` exhibits the surviving class
  modulo `m * n` lying in neither catalogue when neither is full;
* `q_of_crt_union_full` / `q_guarded_of_crt_union_full`: if the
  union is full and each catalogue class that occurs is paid
  (arrival / merged / helper, as in MixedCatalogueBridge), the
  comparison `Q` holds for every parameter;
* dyadic/ternary instance: `coprime_two_pow_three_pow`, an
  explicit inverse of `2^d` modulo `3^e`
  (`exists_inv_two_pow_mod_three_pow`, via `((3^e+1)/2)^d`), and
  `dyadic_ternary_union_full_iff` / `dyadic_ternary_residual`.

`hinv` is an explicit binder on every theorem that needs it (no
`variable (inv ...)`).

This is an assembly/counting interface only.  It exhibits no
payment for any class, pays no residue class, does not prove
Guarded 40/40 or Unified 40/40, discharges neither callback, and
does not prove Collatz.  Mixed-mode assembly is
MixedCatalogueBridge, refinement is RefinementBridge, common-
modulus inclusion-exclusion is OverlapBridge; the concrete dyadic
and ternary class lists are the inputs this interface combines. -/

namespace CrtBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- The three catalogue payment modes for one buyer `B`
(as in MixedCatalogueBridge). -/
def Paid (B : Nat) : Prop :=
  ((∃ a : Nat, iter a B = 1) ∧ (∃ b : Nat, iter b (9 * B - 1) = 1)) ∨
  (∃ k : Nat, iter k B = iter k (9 * B - 1)) ∨
  (∃ H a c b d : Nat,
    iter a B = iter c H ∧ iter b (9 * B - 1) = iter d H)

/-- Invariance propagates along iterates. -/
theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P (iter k n) ↔ P n := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact (hinv (iter k n)).symm.trans ih

/-- Meeting values agree. -/
theorem p_agree_of_meet {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {x y a c : Nat}
    (h : iter a x = iter c y) : P x ↔ P y := by
  have hx : P x ↔ P (iter a x) := (p_iter hinv a x).symm
  have hy : P y ↔ P (iter c y) := (p_iter hinv c y).symm
  rw [h] at hx
  exact hx.trans hy.symm

/-- Any one payment mode gives the comparison. -/
theorem q_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat}
    (h : Paid B) : Q P B := by
  unfold Q
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ |
    ⟨H, a, c, b, d, ha, hb⟩
  · exact (p_agree_of_meet hinv (x := B) (y := 1)
        (a := a) (c := 0) ha).trans
      (p_agree_of_meet hinv (x := 9 * B - 1) (y := 1)
        (a := b) (c := 0) hb).symm
  · exact p_agree_of_meet hinv hk
  · exact (p_agree_of_meet hinv ha).trans
      (p_agree_of_meet hinv hb).symm

/-- `count p L` is the number of residues `r < L` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => count p L + (if p L then 1 else 0)

theorem count_congr {p q : Nat → Bool} (h : ∀ r, p r = q r) :
    ∀ L, count p L = count q L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih => unfold count; rw [ih, h L]

theorem count_congr_lt {p q : Nat → Bool} :
    ∀ {L : Nat}, (∀ r, r < L → p r = q r) →
      count p L = count q L := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro h
    unfold count
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)),
      h L (Nat.lt_succ_self L)]

/-- Splitting a count at a block boundary. -/
theorem count_add (p : Nat → Bool) (L₁ : Nat) : ∀ L₂,
    count p (L₁ + L₂) =
      count p L₁ + count (fun r => p (L₁ + r)) L₂ := by
  intro L₂
  induction L₂ with
  | zero => simp [count]
  | succ L₂ ih =>
    have h1 : L₁ + (L₂ + 1) = (L₁ + L₂) + 1 := by omega
    have step : ∀ (p : Nat → Bool) (L : Nat),
        count p (L + 1) = count p L + (if p L then 1 else 0) :=
      fun p L => rfl
    rw [h1, step p (L₁ + L₂), step (fun r => p (L₁ + r)) L₂, ih]
    show count p L₁ + count (fun r => p (L₁ + r)) L₂ +
          (if p (L₁ + L₂) then 1 else 0) =
        count p L₁ + (count (fun r => p (L₁ + r)) L₂ +
          (if p (L₁ + L₂) then 1 else 0))
    omega

/-- A catalogue lifted from modulo `m` to modulo `m * n` counts
`n` times its original count: each class lifts to `n` classes. -/
theorem lift_count_left (a : Nat → Bool) (m : Nat) : ∀ n,
    count (fun r => a (r % m)) (m * n) = n * count a m := by
  intro n
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h1 : m * (n + 1) = m * n + m := by
      rw [Nat.mul_succ]
    rw [h1, count_add, ih]
    have hshift :
        count (fun r => (fun s => a (s % m)) (m * n + r)) m =
          count a m := by
      apply count_congr_lt
      intro r hr
      show a ((m * n + r) % m) = a r
      have hmod : (m * n + r) % m = r % m := by
        rw [Nat.mul_comm m n, Nat.add_comm (n * m) r]
        exact Nat.add_mul_mod_self_right r n m
      rw [hmod, Nat.mod_eq_of_lt hr]
    rw [hshift, Nat.succ_mul]

/-- A catalogue lifted from modulo `n` to modulo `m * n` counts
`m` times its original count. -/
theorem lift_count_right (b : Nat → Bool) (n : Nat) : ∀ m,
    count (fun r => b (r % n)) (m * n) = m * count b n := by
  intro m
  induction m with
  | zero => simp [count]
  | succ m ih =>
    have h1 : (m + 1) * n = m * n + n := by
      rw [Nat.succ_mul]
    rw [h1, count_add, ih]
    have hshift :
        count (fun r => (fun s => b (s % n)) (m * n + r)) n =
          count b n := by
      apply count_congr_lt
      intro r hr
      show b ((m * n + r) % n) = b r
      have hmod : (m * n + r) % n = r % n := by
        rw [Nat.add_comm (m * n) r]
        exact Nat.add_mul_mod_self_right r m n
      rw [hmod, Nat.mod_eq_of_lt hr]
    rw [hshift, Nat.succ_mul]

theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih => unfold count; split <;> omega

/-- A full count covers every residue. -/
theorem count_eq_imp_all {p : Nat → Bool} {L : Nat}
    (h : count p L = L) : ∀ r : Nat, r < L → p r = true := by
  induction L with
  | zero => intro r hr; omega
  | succ L ih =>
    have hle := count_le p L
    unfold count at h
    cases hp : p L with
    | false => simp [hp] at h; omega
    | true =>
      simp [hp] at h
      have hL : count p L = L := by omega
      intro r hr
      by_cases hrn : r = L
      · rw [hrn]; exact hp
      · exact ih hL r (by omega)

/-- Every residue covered gives a full count. -/
theorem count_eq_of_all {p : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = true) : count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)),
      h L (Nat.lt_succ_self L)]
    simp

/-- A short count exhibits an uncovered residue. -/
theorem exists_uncovered_of_count_lt {p : Nat → Bool} {L : Nat}
    (h : count p L < L) : ∃ r : Nat, r < L ∧ p r = false := by
  induction L with
  | zero => simp [count] at h
  | succ L ih =>
    unfold count at h
    cases hp : p L with
    | false => exact ⟨L, Nat.lt_succ_self L, hp⟩
    | true =>
      simp [hp] at h
      obtain ⟨r, hr, hpr⟩ := ih (by
        have := count_le p L; omega)
      exact ⟨r, Nat.lt_succ_of_lt hr, hpr⟩

/-- An uncovered residue makes the count short. -/
theorem count_lt_of_exists_uncovered {p : Nat → Bool} {r : Nat} :
    ∀ {L : Nat}, r < L → p r = false → count p L < L := by
  intro L
  induction L with
  | zero => intro hr _; omega
  | succ L ih =>
    intro hr hp
    unfold count
    by_cases hrn : r = L
    · subst hrn
      rw [hp]
      simp
      have := count_le p r
      omega
    · have hr' : r < L := by omega
      have hlt := ih hr' hp
      cases p L <;> simp <;> omega

/-- CRT existence: given an inverse `u` of `m` modulo `n`
(`(u * m) % n = 1 % n`), every pair of classes, one modulo `m`
and one modulo `n`, meets in a class modulo `m * n`. -/
theorem crt_exists {m n u : Nat} (_hm : 0 < m) (hn : 0 < n)
    (hu : (u * m) % n = 1 % n) {a b : Nat} (ha : a < m) :
    ∃ r : Nat, r < m * n ∧ r % m = a ∧ r % n = b % n := by
  -- `d ≡ b - a (mod n)`, kept nonnegative.
  obtain ⟨d, hd⟩ : ∃ d, d = b + n * a - a := ⟨_, rfl⟩
  have hd_eq : d + a = b + n * a := by
    have hle : a ≤ n * a := by
      calc a = 1 * a := (Nat.one_mul a).symm
        _ ≤ n * a := Nat.mul_le_mul_right a hn
    rw [hd]
    omega
  obtain ⟨k, hk⟩ : ∃ k, k = (d * u) % n := ⟨_, rfl⟩
  refine ⟨a + m * k, ?_, ?_, ?_⟩
  · -- bound
    have hk_lt : k < n := by rw [hk]; exact Nat.mod_lt _ hn
    cases n with
    | zero => omega
    | succ n =>
      have hmul : m * k ≤ m * n :=
        Nat.mul_le_mul_left m (by omega)
      have hmn : m * (n + 1) = m * n + m := Nat.mul_succ m n
      omega
  · -- modulo m
    rw [Nat.mul_comm m k, Nat.add_mul_mod_self_right a k m,
      Nat.mod_eq_of_lt ha]
  · -- modulo n: m * k ≡ d, so a + m * k ≡ a + d = b + n * a ≡ b
    have hmk : (m * k) % n = d % n := by
      rw [hk]
      calc (m * ((d * u) % n)) % n
          = (m * (d * u)) % n := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (d * (u * m)) % n := by
            congr 1
            ac_rfl
        _ = (d * ((u * m) % n)) % n := by
            rw [Nat.mul_mod]
            have h := Nat.mul_mod d ((u * m) % n) n
            rw [Nat.mod_mod] at h
            exact h.symm
        _ = (d * (1 % n)) % n := by rw [hu]
        _ = d % n := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            simp
    calc (a + m * k) % n
        = (a % n + d % n) % n := by
          rw [Nat.add_mod, hmk]
      _ = (a + d) % n := by rw [← Nat.add_mod]
      _ = (b + n * a) % n := by
          congr 1
          omega
      _ = b % n := Nat.add_mul_mod_self_left b n a

/-- CRT uniqueness: coprime moduli determine a class modulo
`m * n` from its two reductions. -/
theorem crt_unique {m n : Nat} (hcop : Nat.Coprime m n)
    {r s : Nat} (hr : r < m * n) (hs : s < m * n)
    (hm : r % m = s % m) (hn : r % n = s % n) : r = s := by
  -- Both moduli divide the difference, in whichever order.
  have hdvd : ∀ x y : Nat, x % m = y % m → x % n = y % n →
      x ≤ y → m * n ∣ y - x := by
    intro x y hxm hxn hxy
    have hdm : m ∣ y - x := by
      refine ⟨y / m - x / m, ?_⟩
      have hy := Nat.div_add_mod y m
      have hx := Nat.div_add_mod x m
      rw [Nat.mul_sub_left_distrib]
      omega
    have hdn : n ∣ y - x := by
      refine ⟨y / n - x / n, ?_⟩
      have hy := Nat.div_add_mod y n
      have hx := Nat.div_add_mod x n
      rw [Nat.mul_sub_left_distrib]
      omega
    exact hcop.mul_dvd_of_dvd_of_dvd hdm hdn
  by_cases hle : r ≤ s
  · obtain ⟨c, hc⟩ := hdvd r s hm hn hle
    cases c with
    | zero => simp at hc; omega
    | succ c =>
      have : m * n ≤ s - r := by
        rw [hc, Nat.mul_succ]
        omega
      omega
  · have hle' : s ≤ r := by omega
    obtain ⟨c, hc⟩ := hdvd s r hm.symm hn.symm hle'
    cases c with
    | zero => simp at hc; omega
    | succ c =>
      have : m * n ≤ r - s := by
        rw [hc, Nat.mul_succ]
        omega
      omega

/-- The two classes meet in exactly one class modulo `m * n`. -/
theorem crt_exists_unique {m n u : Nat} (hm : 0 < m) (hn : 0 < n)
    (hu : (u * m) % n = 1 % n) (hcop : Nat.Coprime m n)
    {a b : Nat} (ha : a < m) (hb : b < n) :
    ∃ r : Nat, r < m * n ∧ r % m = a ∧ r % n = b ∧
      ∀ s : Nat, s < m * n → s % m = a → s % n = b → s = r := by
  obtain ⟨r, hr, hrm, hrn⟩ := crt_exists hm hn hu ha (b := b)
  rw [Nat.mod_eq_of_lt hb] at hrn
  exact ⟨r, hr, hrm, hrn, fun s hs hsm hsn =>
    crt_unique hcop hs hr (by rw [hsm, hrm]) (by rw [hsn, hrn])⟩

/-- If neither coprime catalogue is full, some class modulo
`m * n` lies in neither lift: the residual is nonempty. -/
theorem exists_residual_of_not_full {m n u : Nat}
    (hm : 0 < m) (hn : 0 < n) (hu : (u * m) % n = 1 % n)
    {a b : Nat → Bool}
    (ha : count a m < m) (hb : count b n < n) :
    ∃ r : Nat, r < m * n ∧ a (r % m) = false ∧ b (r % n) = false := by
  obtain ⟨a₀, ha₀, haa⟩ := exists_uncovered_of_count_lt ha
  obtain ⟨b₀, hb₀, hbb⟩ := exists_uncovered_of_count_lt hb
  obtain ⟨r, hr, hrm, hrn⟩ :=
    crt_exists hm hn hu ha₀ (b := b₀)
  rw [Nat.mod_eq_of_lt hb₀] at hrn
  exact ⟨r, hr, by rw [hrm]; exact haa, by rw [hrn]; exact hbb⟩

/-- The lifted union is full iff one side already is.  Coprime
catalogues cannot jointly finish unless one already does. -/
theorem union_full_iff {m n u : Nat}
    (hm : 0 < m) (hn : 0 < n) (hu : (u * m) % n = 1 % n)
    {a b : Nat → Bool} :
    count (fun r => a (r % m) || b (r % n)) (m * n) = m * n ↔
      count a m = m ∨ count b n = n := by
  refine ⟨fun hfull => ?_, fun h => ?_⟩
  · by_cases ha_full : count a m = m
    · exact Or.inl ha_full
    · by_cases hb_full : count b n = n
      · exact Or.inr hb_full
      · exfalso
        have ha : count a m < m := by
          have := count_le a m; omega
        have hb : count b n < n := by
          have := count_le b n; omega
        obtain ⟨r, hr, hra, hrb⟩ :=
          exists_residual_of_not_full hm hn hu ha hb
        have hlt := count_lt_of_exists_uncovered hr
          (p := fun r => a (r % m) || b (r % n)) (by simp [hra, hrb])
        omega
  · apply count_eq_of_all
    intro r hr
    rcases h with ha | hb
    · have htrue : a (r % m) = true :=
        count_eq_imp_all ha _ (Nat.mod_lt r hm)
      simp [htrue]
    · have htrue : b (r % n) = true :=
        count_eq_imp_all hb _ (Nat.mod_lt r hn)
      simp [htrue]

/-- Assembly: a full lifted union, with every occurring
catalogue class paid, gives `Q` for every parameter of any
family `f`. -/
theorem q_of_crt_union_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    {a b : Nat → Bool} {f : Nat → Nat}
    (hfull :
      count (fun r => a (r % m) || b (r % n)) (m * n) = m * n)
    (hpa : ∀ t, a (t % m) = true → Paid (f t))
    (hpb : ∀ t, b (t % n) = true → Paid (f t)) :
    ∀ t, Q P (f t) := by
  intro t
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hcov := count_eq_imp_all hfull (t % (m * n))
    (Nat.mod_lt t hmn)
  have hmodm : (t % (m * n)) % m = t % m :=
    Nat.mod_mod_of_dvd t (Nat.dvd_mul_right m n)
  have hmodn : (t % (m * n)) % n = t % n :=
    Nat.mod_mod_of_dvd t ⟨m, by rw [Nat.mul_comm]⟩
  change a ((t % (m * n)) % m) || b ((t % (m * n)) % n) = true at hcov
  rw [hmodm, hmodn] at hcov
  cases ha : a (t % m) with
  | true => exact q_of_paid hinv (hpa t ha)
  | false =>
    have hb : b (t % n) = true := by
      cases hb : b (t % n) with
      | true => rfl
      | false => simp [ha, hb] at hcov
    exact q_of_paid hinv (hpb t hb)

/-- Guarded-family assembly, `B = 82 + 576 * t`. -/
theorem q_guarded_of_crt_union_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    {a b : Nat → Bool}
    (hfull :
      count (fun r => a (r % m) || b (r % n)) (m * n) = m * n)
    (hpa : ∀ t, a (t % m) = true → Paid (82 + 576 * t))
    (hpb : ∀ t, b (t % n) = true → Paid (82 + 576 * t)) :
    ∀ t, Q P (82 + 576 * t) :=
  q_of_crt_union_full hinv hm hn hfull hpa hpb

/-- Positive bases have positive powers. -/
theorem pow_pos {a : Nat} (ha : 0 < a) : ∀ d : Nat, 0 < a ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

/-- Dyadic and ternary moduli are coprime. -/
theorem coprime_two_pow_three_pow (d e : Nat) :
    Nat.Coprime (2 ^ d) (3 ^ e) :=
  (Nat.Coprime.pow_left d (by decide : Nat.Coprime 2 3)).pow_right e

/-- `3^e` is odd. -/
theorem three_pow_mod_two (e : Nat) : 3 ^ e % 2 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- `(3^e + 1)^d ≡ 1 (mod 3^e)`. -/
theorem three_pow_add_one_pow_mod (d e : Nat) :
    (3 ^ e + 1) ^ d % 3 ^ e = 1 % 3 ^ e := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    have h1 : (3 ^ e + 1) % 3 ^ e = 1 % 3 ^ e := by
      rw [Nat.add_comm]
      exact Nat.add_mod_right 1 (3 ^ e)
    rw [h1, ← Nat.mul_mod]

/-- An explicit inverse of `2^d` modulo `3^e`:
`u = ((3^e + 1) / 2)^d`, since `2 * ((3^e+1)/2) = 3^e + 1`. -/
theorem exists_inv_two_pow_mod_three_pow (d e : Nat) :
    ∃ u : Nat, (u * 2 ^ d) % 3 ^ e = 1 % 3 ^ e := by
  refine ⟨((3 ^ e + 1) / 2) ^ d, ?_⟩
  have hodd := three_pow_mod_two e
  have h2u : 2 * ((3 ^ e + 1) / 2) = 3 ^ e + 1 := by
    have h := Nat.div_add_mod (3 ^ e + 1) 2
    have hmod : (3 ^ e + 1) % 2 = 0 := by
      rw [Nat.add_mod, hodd]
    omega
  have heq : ((3 ^ e + 1) / 2) ^ d * 2 ^ d = (3 ^ e + 1) ^ d := by
    rw [← Nat.mul_pow]
    congr 1
    omega
  rw [heq]
  exact three_pow_add_one_pow_mod d e

/-- Dyadic/ternary union-full criterion: a dyadic catalogue
modulo `2^d` and a ternary catalogue modulo `3^e` jointly cover
every class modulo `2^d * 3^e` iff one already covers its own
modulus. -/
theorem dyadic_ternary_union_full_iff (d e : Nat)
    {a b : Nat → Bool} :
    count (fun r => a (r % 2 ^ d) || b (r % 3 ^ e))
        (2 ^ d * 3 ^ e) = 2 ^ d * 3 ^ e ↔
      count a (2 ^ d) = 2 ^ d ∨ count b (3 ^ e) = 3 ^ e := by
  obtain ⟨u, hu⟩ := exists_inv_two_pow_mod_three_pow d e
  exact union_full_iff (pow_pos (by decide) d)
    (pow_pos (by decide) e) hu

/-- Dyadic/ternary residual: if neither catalogue is full, a
class modulo `2^d * 3^e` lies in neither. -/
theorem dyadic_ternary_residual (d e : Nat)
    {a b : Nat → Bool}
    (ha : count a (2 ^ d) < 2 ^ d)
    (hb : count b (3 ^ e) < 3 ^ e) :
    ∃ r : Nat, r < 2 ^ d * 3 ^ e ∧
      a (r % 2 ^ d) = false ∧ b (r % 3 ^ e) = false := by
  obtain ⟨u, hu⟩ := exists_inv_two_pow_mod_three_pow d e
  exact exists_residual_of_not_full
    (pow_pos (by decide) d)
    (pow_pos (by decide) e) hu ha hb

end CrtBridge
