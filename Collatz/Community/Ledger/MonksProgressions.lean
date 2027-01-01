import Mathlib
import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.ParadoxicalSequences
import Collatz.Community.Ledger.SmoothProgressions

/-! # Every arithmetic progression is a sufficient set (Monks 2006)

K. M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture*, Proc. AMS 134
(2006): if every member of one arithmetic progression `A + B ℕ` reaches `1`, every positive
integer does. `SmoothProgressions` has the case `B = 2^a 3^b`; this file proves the theorem for
all `B ≥ 1` (`arithmetic_progression_sufficient`), and in two more general forms:

* for every shortcut label `P` in place of "reaches `1`" (`label_of_arithmetic_progression`; a
  label is a property with `P n ↔ P (T n)`);
* for every property that is only preserved by the step, `P n → P (T n)`, with the conclusion
  on the starts prime to `3` (`forward_of_arithmetic_progression`).

Taking "no iterate equals `x`" in the second form gives `exists_iterate_eq_in_progression`:
every `x` prime to `3` is reached from some member of every arithmetic progression, that is,
its predecessor set meets every residue class. The coalescence form
`exists_meet_in_progression` follows: the orbit of every positive `x` meets the orbit of some
member of every arithmetic progression. (For the moduli `2^k` and for unit classes modulo `3^j`
the ledger has density forms: `SampledClass.bad_dyadic_class_lower_density`,
`SampledClass.bad_class_lower_density`.)

Proof, for `d` prime to `6`. Call a class `c (mod 3^M d)` *reaching* when all its positive
members have `P` (`ClassReaches P d M c`). The reaching classes form a *transported*
family (`Transport`, `classReaches_transport`): a class passes to every class a `2^e`-multiple
of which it is, and the class of `c` modulo `3^M d` passes to that of `(3 c + 1) / 2` modulo
`3^(M+1) d`, because an odd `y` with `2 z = 3 y + 1` is one shortcut step before `z`. The rest
of the argument uses only these two closure properties, so it is stated for any transported
family `S` (`transport_level`, `transport_all`) and can be reused for other families.

* A transported family is closed under `c ↦ 2^a c` (`transport_two_pow_mul`) and under
  `c ↦ 3 c + 2^a`, which raises `M` by one (`transport_three_mul_add`).
* Modulo `d` alone these maps act transitively: `r ↦ 3 r + 1` has finite order, so `r` is
  `3 r' + 1` for a residue `r'` that is met, and then `3 r' + 2 = r + 1` is met (`steer_succ`).
* Applying `c ↦ 3 c + 1` `G` times and `c ↦ 3 c + 2^a` once wipes the memory modulo `3^(G+1)`,
  so a class of the family can be placed on any unit residue modulo `3^(G+1)` and modulo `d`
  (`exists_near`), using that `2` is a primitive root modulo `3^(G+1)`.
* `E = 4^φ(d)` is `1` modulo `d` and `1 + 3^(g+1) c` with `3 ∤ c`; its powers run through every
  residue `≡ 1 (mod 3^(g+1))` modulo any power of `3` (`exists_pow_mul_sub`). For `3 ∤ x` take a
  class of the family near `x` modulo `3^(g+1)` and `d`; some `E^k x` lies in it, so the class
  of `x` is in the family.

For a general progression, `a` shortcut steps carry `A + 2^a 3^b d ℕ` onto the members
`≥ T^a A` of a class modulo `3^(q+b) d`.
-/

namespace CollatzConjecture.MonksProgressions

open CollatzConjecture
open scoped Nat

variable {P : ℕ → Prop}

/-! ## Reaching classes -/

/-- Every positive member of the class of `c` modulo `3^M d` reaches `1`. -/
def ClassReaches (P : ℕ → Prop) (d M c : ℕ) : Prop :=
  ∀ z, 0 < z → z ≡ c [MOD 3 ^ M * d] → P z

theorem coprime_two {d : ℕ} (hd : d % 2 = 1) (M : ℕ) : Nat.Coprime 2 (3 ^ M * d) := by
  have h1 : Nat.Coprime 2 (3 ^ M) := Nat.Coprime.pow_right M (by decide)
  have h2 : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  first | exact Nat.Coprime.mul_right h1 h2 | exact Nat.coprime_mul_iff_right.2 ⟨h1, h2⟩

theorem modulus_pos {d : ℕ} (hd : d % 2 = 1) (M : ℕ) : 0 < 3 ^ M * d :=
  Nat.mul_pos (by positivity) (by omega)

/-- Modulo an odd number, `2^a` has an inverse that is a power of `2`. -/
theorem exists_two_pow_inv {n : ℕ} (hn : Nat.Coprime 2 n) (hpos : 0 < n) (a : ℕ) :
    ∃ e, 2 ^ e * 2 ^ a ≡ 1 [MOD n] := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero
    (fun h0 => hpos.ne' (Nat.totient_eq_zero.1 h0))
  refine ⟨p * a, ?_⟩
  have h1 := (Nat.ModEq.pow_totient hn).pow a
  rw [one_pow, hp, ← pow_mul] at h1
  have e : 2 ^ (p * a) * 2 ^ a = 2 ^ ((p + 1) * a) := by ring
  rw [e]
  exact h1

/-- Modulo an odd number, arbitrarily large powers of `2` are `1`. -/
theorem exists_two_pow_modEq_one_gt {n : ℕ} (hn : Nat.Coprime 2 n) (hpos : 0 < n) (L : ℕ) :
    ∃ e, 2 ^ e ≡ 1 [MOD n] ∧ L < 2 ^ e := by
  have hφ : 1 ≤ Nat.totient n :=
    Nat.pos_of_ne_zero (fun h0 => hpos.ne' (Nat.totient_eq_zero.1 h0))
  refine ⟨Nat.totient n * L, ?_, ?_⟩
  · have h1 := (Nat.ModEq.pow_totient hn).pow L
    rw [one_pow, ← pow_mul] at h1
    exact h1
  · have h1 : L < 2 ^ L := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self L
        | exact Nat.lt_pow_self (by norm_num)
    have h2 := Nat.mul_le_mul_right L hφ
    rw [Nat.one_mul] at h2
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)

/-- A property preserved by the shortcut step is preserved along the orbit. -/
theorem forward_iterate (hP : ∀ n, P n → P (shortcutStep n)) (k n : ℕ) (h : P n) :
    P (shortcutStep^[k] n) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hP _ ih

theorem forward_two_pow_mul (hP : ∀ n, P n → P (shortcutStep n)) (e z : ℕ)
    (h : P (2 ^ e * z)) : P z := by
  have h1 := forward_iterate hP e _ h
  rw [shortcutIterate_two_pow_mul] at h1
  exact h1

/-- A class is reaching when a `2^e`-multiple of it is. -/
theorem classReaches_of_two_pow_mul (hP : ∀ n, P n → P (shortcutStep n))
    {d M c : ℕ} (h : ClassReaches P d M c) (e c' : ℕ)
    (hc : 2 ^ e * c' ≡ c [MOD 3 ^ M * d]) : ClassReaches P d M c' := by
  intro z hz hzc
  have h1 : P (2 ^ e * z) :=
    h _ (Nat.mul_pos (by positivity) hz) ((hzc.mul_left (2 ^ e)).trans hc)
  exact forward_two_pow_mul hP e z h1

/-- The arithmetic of one odd step read backwards: a member `z` of the class of `c1` modulo
`3^(M+1) d`, where `2 c1 ≡ 3 c + 1`, is `(3 y + 1) / 2` for `y = (2 z - 1) / 3`, and `y` lies in
the class of `c` modulo `3^M d`. -/
theorem odd_pred_modEq {d M c c1 z : ℕ} (hc : 2 * c1 ≡ 3 * c + 1 [MOD 3 ^ (M + 1) * d])
    (hz : z ≡ c1 [MOD 3 ^ (M + 1) * d]) :
    2 * z = 3 * ((2 * z - 1) / 3) + 1 ∧ (2 * z - 1) / 3 ≡ c [MOD 3 ^ M * d] := by
  have e : 3 ^ (M + 1) * d = 3 * (3 ^ M * d) := by ring
  have h2 : 2 * z ≡ 3 * c + 1 [MOD 3 * (3 ^ M * d)] := by
    rw [← e]
    exact (hz.mul_left 2).trans hc
  have h3 : 2 * z ≡ 3 * c + 1 [MOD 3] := h2.of_dvd (dvd_mul_right 3 _)
  have h3' : (2 * z) % 3 = (3 * c + 1) % 3 := h3
  obtain ⟨y, hy⟩ : ∃ y, y = (2 * z - 1) / 3 := ⟨_, rfl⟩
  rw [← hy]
  have hyz : 2 * z = 3 * y + 1 := by omega
  refine ⟨hyz, ?_⟩
  rw [hyz] at h2
  exact Nat.ModEq.mul_left_cancel' (by norm_num) (Nat.ModEq.add_right_cancel' 1 h2)

/-- One odd shortcut step: the class of `c` modulo `3^M d` is carried onto the class of
`(3 c + 1) / 2` modulo `3^(M+1) d`. -/
theorem classReaches_succ (hP : ∀ n, P n → P (shortcutStep n))
    {d M c : ℕ} (h : ClassReaches P d M c) (c1 : ℕ)
    (hc : 2 * c1 ≡ 3 * c + 1 [MOD 3 ^ (M + 1) * d]) : ClassReaches P d (M + 1) c1 := by
  intro z hz hzc
  obtain ⟨hy, hyc⟩ := odd_pred_modEq hc hzc
  have hT : shortcutStep ((2 * z - 1) / 3) = z :=
    shortcutStep_eq_iff.mpr (Or.inr ⟨by omega, by omega⟩)
  have hr := hP _ (h _ (by omega) hyc)
  rw [hT] at hr
  exact hr

/-! ## Transported families of classes -/

/-- A family `S M c` of residue classes `c (mod 3^M d)` is *transported* when it is closed under
the two moves of the shortcut map read backwards: a class passes to every class a `2^e`-multiple
of which it is, and the class of `c` modulo `3^M d` passes to the class of `(3 c + 1) / 2`
modulo `3^(M+1) d`. -/
def Transport (d : ℕ) (S : ℕ → ℕ → Prop) : Prop :=
  (∀ M c e c', S M c → 2 ^ e * c' ≡ c [MOD 3 ^ M * d] → S M c') ∧
    ∀ M c c1, S M c → 2 * c1 ≡ 3 * c + 1 [MOD 3 ^ (M + 1) * d] → S (M + 1) c1

/-- The classes on which a property preserved by the shortcut step holds are transported. -/
theorem classReaches_transport (hP : ∀ n, P n → P (shortcutStep n)) (d : ℕ) :
    Transport d (ClassReaches P d) :=
  ⟨fun _ _ e c' h hc => classReaches_of_two_pow_mul hP h e c' hc,
    fun _ _ c1 h hc => classReaches_succ hP h c1 hc⟩

variable {d : ℕ} {S : ℕ → ℕ → Prop}

theorem transport_congr (hS : Transport d S) {M c c' : ℕ} (h : S M c)
    (hc : c' ≡ c [MOD 3 ^ M * d]) : S M c' := by
  refine hS.1 M c 0 c' h ?_
  rw [pow_zero, one_mul]
  exact hc

/-- A transported family is closed under multiplication by powers of `2`. -/
theorem transport_two_pow_mul (hS : Transport d S) (hd : d % 2 = 1) {M c : ℕ} (h : S M c)
    (a : ℕ) : S M (2 ^ a * c) := by
  obtain ⟨e, he⟩ := exists_two_pow_inv (coprime_two hd M) (modulus_pos hd M) a
  have h1 := he.mul_right c
  rw [one_mul, mul_assoc] at h1
  exact hS.1 M c e _ h h1

/-- A transported family is closed under `c ↦ 3 c + 2^a`, one level up. -/
theorem transport_three_mul_add (hS : Transport d S) (hd : d % 2 = 1) {M c : ℕ} (h : S M c)
    (a : ℕ) : S (M + 1) (3 * c + 2 ^ a) := by
  obtain ⟨K, hK⟩ :=
    exists_two_pow_inv (coprime_two hd (M + 1)) (modulus_pos hd (M + 1)) (a + 1)
  have hc' : S M (2 ^ (K + 1) * c) := transport_two_pow_mul hS hd h (K + 1)
  have h3 := hK.add_left (3 * (2 ^ (K + 1) * c))
  have h1 : 2 * (2 ^ K * (3 * c + 2 ^ a)) ≡ 3 * (2 ^ (K + 1) * c) + 1
      [MOD 3 ^ (M + 1) * d] := by
    have e2 : 2 * (2 ^ K * (3 * c + 2 ^ a)) =
        3 * (2 ^ (K + 1) * c) + 2 ^ K * 2 ^ (a + 1) := by ring
    rw [e2]
    exact h3
  exact hS.1 (M + 1) _ K (3 * c + 2 ^ a) (hS.2 M _ _ hc' h1) (Nat.ModEq.refl _)

/-! ## The map `c ↦ 3 c + 1` -/

/-- `n` applications of `c ↦ 3 c + 1`. -/
def affIter : ℕ → ℕ → ℕ
  | 0, c => c
  | n + 1, c => 3 * affIter n c + 1

theorem affIter_spec (n c : ℕ) : 2 * affIter n c + 1 = 3 ^ n * (2 * c + 1) := by
  induction n with
  | zero => simp [affIter]
  | succ n ih =>
    calc 2 * affIter (n + 1) c + 1 = 3 * (2 * affIter n c + 1) := by
          show 2 * (3 * affIter n c + 1) + 1 = 3 * (2 * affIter n c + 1)
          ring
      _ = 3 * (3 ^ n * (2 * c + 1)) := by rw [ih]
      _ = 3 ^ (n + 1) * (2 * c + 1) := by ring

theorem affIter_eq (n c : ℕ) : affIter n c = 3 ^ n * c + affIter n 0 := by
  induction n with
  | zero => simp [affIter]
  | succ n ih =>
    show 3 * affIter n c + 1 = 3 ^ (n + 1) * c + (3 * affIter n 0 + 1)
    rw [ih]
    ring

theorem transport_affIter (hS : Transport d S) (hd : d % 2 = 1) {M c : ℕ} (h : S M c) (n : ℕ) :
    S (M + n) (affIter n c) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 := transport_three_mul_add hS hd ih 0
    rw [pow_zero] at h1
    exact h1

/-! ## Steering modulo `d` -/

/-- Some class of the family has residue `r` modulo `d`. -/
def Steer (d : ℕ) (S : ℕ → ℕ → Prop) (r : ℕ) : Prop := ∃ M c, S M c ∧ c ≡ r [MOD d]

theorem steer_congr {r r' : ℕ} (h : Steer d S r) (hr : r ≡ r' [MOD d]) : Steer d S r' := by
  obtain ⟨M, c, hC, hc⟩ := h
  exact ⟨M, c, hC, hc.trans hr⟩

theorem steer_three_mul_add (hS : Transport d S) (hd : d % 2 = 1) {r : ℕ} (h : Steer d S r)
    (a : ℕ) : Steer d S (3 * r + 2 ^ a) := by
  obtain ⟨M, c, hC, hc⟩ := h
  exact ⟨M + 1, 3 * c + 2 ^ a, transport_three_mul_add hS hd hC a,
    (hc.mul_left 3).add_right (2 ^ a)⟩

theorem steer_affIter (hS : Transport d S) (hd : d % 2 = 1) {r : ℕ} (h : Steer d S r) (n : ℕ) :
    Steer d S (affIter n r) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 := steer_three_mul_add hS hd ih 0
    rw [pow_zero] at h1
    exact h1

/-- The residues modulo `d` met by a transported family are closed under `r ↦ r + 1`: the map
`r ↦ 3 r + 1` has finite order modulo `d`, so `r = 3 r' + 1` for a residue `r'` that is met, and
`3 r' + 2 = r + 1`. -/
theorem steer_succ (hS : Transport d S) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) {r : ℕ}
    (h : Steer d S r) : Steer d S (r + 1) := by
  have hdpos : 0 < d := by omega
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero
    (fun h0 => hdpos.ne' (Nat.totient_eq_zero.1 h0))
  have h3 : Nat.Coprime 3 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  have h2 : Nat.Coprime d 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
  have hfix : affIter (p + 1) r ≡ r [MOD d] := by
    have e1 := (Nat.ModEq.pow_totient h3).mul_right (2 * r + 1)
    rw [one_mul, hp, ← affIter_spec] at e1
    exact Nat.ModEq.cancel_left_of_coprime h2 (Nat.ModEq.add_right_cancel' 1 e1)
  have hs := steer_three_mul_add hS hd2 (steer_affIter hS hd2 h p) 1
  refine steer_congr hs ?_
  have e : affIter (p + 1) r = 3 * affIter p r + 1 := rfl
  have e' : 3 * affIter p r + 2 ^ 1 = affIter (p + 1) r + 1 := by
    rw [e]
    norm_num
  rw [e']
  exact hfix.add_right 1

/-- A transported family that is not empty meets every residue modulo `d`. -/
theorem steer_all (hS : Transport d S) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) {r0 : ℕ}
    (h : Steer d S r0) (r : ℕ) : Steer d S r := by
  have hadd : ∀ n, Steer d S (r0 + n) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact steer_succ hS hd2 hd3 ih
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  refine steer_congr (hadd (r + d' * r0)) ?_
  have e : r0 + (r + d' * r0) = r + (d' + 1) * r0 := by ring
  rw [e]
  exact Nat.add_mul_mod_self_left r (d' + 1) r0

/-- A class of a transported family can be placed on any residue prime to `3` modulo `3^(G+1)`
and on any residue modulo `d`. -/
theorem exists_near (hS : Transport d S) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) {M0 c0 : ℕ}
    (h0 : S M0 c0) (G v : ℕ) (hv : v % 3 ≠ 0) :
    ∃ M c, G + 1 ≤ M ∧ S M c ∧ c ≡ v [MOD 3 ^ (G + 1)] ∧ c ≡ v [MOD d] := by
  have hσ := affIter_spec G 0
  rw [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hσ
  have hG3 : 3 ^ (G + 1) = 3 * 3 ^ G := by ring
  have ht : (v + 3 * (3 ^ G - affIter G 0)) % 3 ≠ 0 := by
    rw [Nat.add_mul_mod_self_left]
    exact hv
  obtain ⟨a, m, ham⟩ :=
    SmoothProgressions.exists_two_pow_mul_eq (G + 1) 1 (v + 3 * (3 ^ G - affIter G 0))
      (by norm_num) ht
  have hκ : 3 * affIter G 0 + 2 ^ a = v + 3 ^ (G + 1) + 3 ^ (G + 1) * m := by omega
  have hst : Steer d S c0 := ⟨M0, c0, h0, Nat.ModEq.refl _⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨M1, c1, hC1, hc1⟩ := steer_all hS hd2 hd3 hst (d' * (m + 1))
  have hC := transport_three_mul_add hS hd2 (transport_affIter hS hd2 hC1 G) a
  have hc' : 3 * affIter G c1 + 2 ^ a = v + 3 ^ (G + 1) * (c1 + (m + 1)) := by
    rw [affIter_eq G c1]
    calc 3 * (3 ^ G * c1 + affIter G 0) + 2 ^ a
        = 3 ^ (G + 1) * c1 + (3 * affIter G 0 + 2 ^ a) := by ring
      _ = 3 ^ (G + 1) * c1 + (v + 3 ^ (G + 1) + 3 ^ (G + 1) * m) := by rw [hκ]
      _ = v + 3 ^ (G + 1) * (c1 + (m + 1)) := by ring
  refine ⟨M1 + G + 1, 3 * affIter G c1 + 2 ^ a, by omega, hC, ?_, ?_⟩
  · rw [hc']
    exact Nat.add_mul_mod_self_left v (3 ^ (G + 1)) (c1 + (m + 1))
  · have hz : c1 + (m + 1) ≡ 0 [MOD d' + 1] := by
      have h1 := hc1.add_right (m + 1)
      have e : d' * (m + 1) + (m + 1) = (d' + 1) * (m + 1) := by ring
      rw [e] at h1
      exact h1.trans ((Nat.modEq_zero_iff_dvd).2 (dvd_mul_right _ _))
    have h2 := (hz.mul_left (3 ^ (G + 1))).add_left v
    rw [Nat.mul_zero, Nat.add_zero] at h2
    rw [hc']
    exact h2

/-! ## Powers of a number `1 + 3^(g+1) c` with `3 ∤ c` -/

theorem pow_three_pow_form (E g c : ℕ) (hE : E = 1 + 3 ^ (g + 1) * c) (hc : c % 3 ≠ 0)
    (n : ℕ) : ∃ c' : ℕ, E ^ 3 ^ n = 1 + 3 ^ (g + 1 + n) * c' ∧ c' % 3 ≠ 0 := by
  induction n with
  | zero => exact ⟨c, by simpa using hE, hc⟩
  | succ n ih =>
    obtain ⟨c', hc', hc3⟩ := ih
    refine ⟨c' + 3 * (3 ^ (g + n) * c' ^ 2 + (3 ^ (g + n)) ^ 2 * c' ^ 3), ?_, ?_⟩
    · have e : E ^ 3 ^ (n + 1) = (E ^ 3 ^ n) ^ 3 := by
        rw [← pow_mul, pow_succ]
      rw [e, hc']
      ring
    · rw [Nat.add_mul_mod_self_left]
      exact hc3

theorem one_add_pow_form (Y c i : ℕ) :
    ∃ d : ℕ, (1 + 3 * Y * c) ^ i = 1 + 3 * Y * (i * c) + 3 * (3 * Y) * d := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + Y * (i * c ^ 2) + 3 * Y * (d * c), ?_⟩
    rw [pow_succ, hd]
    ring

/-- The powers of `E = 1 + 3^(g+1) c`, `3 ∤ c`, carry `u` onto any `t ≡ u (mod 3^(g+1))` prime to
`3`, modulo every power of `3`. -/
theorem exists_pow_mul_sub (E g c : ℕ) (hE : E = 1 + 3 ^ (g + 1) * c) (hc : c % 3 ≠ 0)
    (u t : ℕ) (ht : t % 3 ≠ 0) (s0 : ℤ) (h0 : (u : ℤ) - (t : ℤ) = 3 ^ (g + 1) * s0) (n : ℕ) :
    ∃ (k : ℕ) (s : ℤ), (E : ℤ) ^ k * (u : ℤ) - (t : ℤ) = 3 ^ (g + 1 + n) * s := by
  induction n with
  | zero => exact ⟨0, s0, by simpa using h0⟩
  | succ n ih =>
    obtain ⟨k, s, hs⟩ := ih
    obtain ⟨cn, hcn, hcn3⟩ := pow_three_pow_form E g c hE hc n
    have hw : (cn * t) % 3 = 1 ∨ (cn * t) % 3 = 2 := by
      have h1 : cn % 3 = 1 ∨ cn % 3 = 2 := by omega
      have h2 : t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [Nat.mul_mod, h1, h2] <;> decide
    obtain ⟨i, m, hm⟩ : ∃ (i : ℕ) (m : ℤ), s + (i : ℤ) * ((cn * t : ℕ) : ℤ) = 3 * m := by
      generalize cn * t = w at hw ⊢
      have h3 : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases hw with hw | hw <;> rcases h3 with h3 | h3 | h3
      · exact ⟨0, (s + (0 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨2, (s + (2 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨1, (s + (1 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨0, (s + (0 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨1, (s + (1 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
      · exact ⟨2, (s + (2 : ℤ) * (w : ℤ)) / 3, by push_cast; omega⟩
    obtain ⟨dd, hdd⟩ := one_add_pow_form (3 ^ (g + n)) cn i
    have h4 : (E : ℤ) ^ (3 ^ n * i) =
        1 + 3 * 3 ^ (g + n) * ((i : ℤ) * (cn : ℤ)) + 3 * (3 * 3 ^ (g + n)) * (dd : ℤ) := by
      have e : E ^ (3 ^ n * i) = (1 + 3 * 3 ^ (g + n) * cn) ^ i := by
        have hb : 3 ^ (g + 1 + n) = 3 * 3 ^ (g + n) := by ring
        rw [pow_mul, hcn, hb]
      have e2 := congrArg (Nat.cast : ℕ → ℤ) (e.trans hdd)
      push_cast at e2
      first | exact e2 | linarith [e2]
    have hp : (E : ℤ) ^ (k + 3 ^ n * i) = (E : ℤ) ^ k * (E : ℤ) ^ (3 ^ n * i) := pow_add _ _ _
    push_cast at hm
    refine ⟨k + 3 ^ n * i,
      m + 3 ^ (g + n) * ((i : ℤ) * (cn : ℤ) * s) + (dd : ℤ) * ((t : ℤ) + 3 ^ (g + 1 + n) * s), ?_⟩
    rw [hp, h4]
    linear_combination
      (1 + 3 * 3 ^ (g + n) * ((i : ℤ) * (cn : ℤ)) + 3 * (3 * 3 ^ (g + n)) * (dd : ℤ)) * hs +
        3 ^ (g + 1 + n) * hm

/-! ## Every class prime to `3` -/

/-- **Transport theorem.** A transported family modulo `3^M d`, `d` prime to `6`, that is not
empty contains, for a fixed `g` and every `v` prime to `3`, at one level `M` all the classes
inside the class of `v` modulo `3^(g+1) d`. -/
theorem transport_level (hS : Transport d S) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) {M0 c0 : ℕ}
    (h0 : S M0 c0) :
    ∃ g, ∀ v, v % 3 ≠ 0 → ∃ M, ∀ x, x ≡ v [MOD 3 ^ (g + 1) * d] → S M x := by
  have hdpos : 0 < d := by omega
  have hφ : 1 ≤ Nat.totient d :=
    Nat.pos_of_ne_zero (fun h => hdpos.ne' (Nat.totient_eq_zero.1 h))
  have h4d : Nat.Coprime 4 d := by
    have h2d : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    first
      | exact Nat.Coprime.pow_left 2 h2d
      | (show Nat.Coprime (2 ^ 2) d; exact Nat.Coprime.pow_left 2 h2d)
  have h3d : Nat.Coprime 3 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  have hE1 : 4 ^ Nat.totient d ≡ 1 [MOD d] := Nat.ModEq.pow_totient h4d
  have hE3 : (4 ^ Nat.totient d) % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hEge : 4 ^ 1 ≤ 4 ^ Nat.totient d := Nat.pow_le_pow_right (by norm_num) hφ
  rw [pow_one] at hEge
  obtain ⟨e, c, hc, hEc⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show 4 ^ Nat.totient d - 1 ≠ 0 by omega) 3 (by norm_num)
  cases e with
  | zero =>
    exfalso
    rw [pow_zero, one_mul] at hEc
    exact hc (Nat.dvd_of_mod_eq_zero (by omega))
  | succ g =>
    have hE : 4 ^ Nat.totient d = 1 + 3 ^ (g + 1) * c := by omega
    have hc3 : c % 3 ≠ 0 := fun h => hc (Nat.dvd_of_mod_eq_zero h)
    refine ⟨g, fun v hv => ?_⟩
    obtain ⟨M, c2, hM, hC, h3v, hdv⟩ := exists_near hS hd2 hd3 h0 g v hv
    refine ⟨M, fun x hxv => ?_⟩
    have h3 : c2 ≡ x [MOD 3 ^ (g + 1)] := h3v.trans (hxv.of_dvd (dvd_mul_right _ _)).symm
    have hdm : c2 ≡ x [MOD d] := hdv.trans (hxv.of_dvd (dvd_mul_left _ _)).symm
    have h31 : c2 ≡ v [MOD 3] := h3v.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero g))
    have h32 : c2 % 3 = v % 3 := h31
    obtain ⟨s0, hs0⟩ := (Nat.modEq_iff_dvd).1 h3
    push_cast at hs0
    obtain ⟨k, s, hs⟩ :=
      exists_pow_mul_sub (4 ^ Nat.totient d) g c hE hc3 x c2 (by omega) s0 hs0 M
    push_cast at hs
    have hz3 : (4 ^ Nat.totient d) ^ k * x ≡ c2 [MOD 3 ^ M] := by
      apply (Nat.modEq_iff_dvd).2
      refine ⟨-(3 ^ (g + 1) * s), ?_⟩
      push_cast
      linear_combination -hs
    have hzd : (4 ^ Nat.totient d) ^ k * x ≡ c2 [MOD d] := by
      have h1 := (hE1.pow k).mul_right x
      rw [one_pow, one_mul] at h1
      exact h1.trans hdm.symm
    have hz : (4 ^ Nat.totient d) ^ k * x ≡ c2 [MOD 3 ^ M * d] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left M h3d)).1 ⟨hz3, hzd⟩
    have e4 : (4 ^ Nat.totient d) ^ k = 2 ^ (2 * Nat.totient d * k) := by
      first
        | norm_num [pow_mul]
        | (rw [pow_mul, pow_mul]; norm_num)
        | rw [pow_mul, pow_mul]
    rw [e4] at hz
    exact hS.1 M c2 _ x hC hz

/-- A transported family modulo `3^M d`, `d` prime to `6`, that is not empty contains the class
of every `x` prime to `3` at some level. -/
theorem transport_all (hS : Transport d S) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) {M0 c0 : ℕ}
    (h0 : S M0 c0) {x : ℕ} (hx : x % 3 ≠ 0) : ∃ M, S M x := by
  obtain ⟨g, hg⟩ := transport_level hS hd2 hd3 h0
  obtain ⟨M, hM⟩ := hg x hx
  exact ⟨M, hM x (Nat.ModEq.refl _)⟩

/-! ## The theorem for odd moduli -/

/-- A shortcut label that holds on the starts prime to `3` holds on all positive starts. -/
theorem label_of_units (hP : ∀ n, P n ↔ P (shortcutStep n)) (h : ∀ x, x % 3 ≠ 0 → P x) :
    ∀ n, 0 < n → P n := by
  intro n hn
  obtain ⟨i, -, hi⟩ := ParadoxicalSequences.exists_odd_step hn 0
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one hi
  have h3 : P (shortcutStep^[i + 1] n) := by
    rw [Function.iterate_succ_apply']
    exact h _ (by omega)
  exact (invariantLabel_iterate hP (i + 1) n).2 h3

/-- One reaching class modulo `3^M d`, `d` prime to `6`, puts a property preserved by the
shortcut step on every start prime to `3`. -/
theorem forward_of_classReaches (hP : ∀ n, P n → P (shortcutStep n)) {d M0 c0 : ℕ}
    (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) (h0 : ClassReaches P d M0 c0) {x : ℕ}
    (hx : x % 3 ≠ 0) : P x := by
  obtain ⟨M, hM⟩ := transport_all (classReaches_transport hP d) hd2 hd3 h0 hx
  exact hM x (by omega) (Nat.ModEq.refl _)

/-- A shortcut label that holds on the positive members of one class modulo `3^N d`, with `d`
prime to `6`, holds on all positive starts. -/
theorem label_of_odd_class (hP : ∀ n, P n ↔ P (shortcutStep n)) {d : ℕ} (hd2 : d % 2 = 1)
    (hd3 : d % 3 ≠ 0) (N c : ℕ) (h : ∀ z, 0 < z → z ≡ c [MOD 3 ^ N * d] → P z) :
    ∀ n, 0 < n → P n :=
  label_of_units hP fun _ hx =>
    forward_of_classReaches (fun n => (hP n).1) (M0 := N) (c0 := c) hd2 hd3 h hx

/-! ## Monks' theorem -/

/-- Monks' argument for a property `P` preserved by the shortcut step (`P n → P (T n)`): if `P`
holds on one arithmetic progression `A + B ℕ`, `B ≥ 1`, it holds on every `x` prime to `3`. -/
theorem forward_of_arithmetic_progression (hP : ∀ n, P n → P (shortcutStep n)) (A B : ℕ)
    (hB : 0 < B) (h : ∀ v, P (A + B * v)) : ∀ x, x % 3 ≠ 0 → P x := by
  obtain ⟨a, B1, hB1, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB.ne' 2 (by norm_num)
  have hB1' : B1 ≠ 0 := by
    rintro rfl
    exact hB1 (dvd_zero 2)
  obtain ⟨b, d, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB1' 3 (by norm_num)
  have hd2 : d % 2 = 1 := by
    by_contra hne
    exact hB1 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _)
  have hd3 : d % 3 ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
  intro x hx
  refine forward_of_classReaches hP (M0 := shortcutOddCount a A + b)
    (c0 := shortcutStep^[a] A) hd2 hd3 ?_ hx
  intro z hz hzc
  obtain ⟨e, he1, he2⟩ := exists_two_pow_modEq_one_gt
    (coprime_two hd2 (shortcutOddCount a A + b)) (modulus_pos hd2 (shortcutOddCount a A + b))
    (shortcutStep^[a] A)
  have hmod : shortcutStep^[a] A ≡ 2 ^ e * z [MOD 3 ^ (shortcutOddCount a A + b) * d] := by
    have h1 := he1.mul_right z
    rw [one_mul] at h1
    exact (h1.trans hzc).symm
  have hle : shortcutStep^[a] A ≤ 2 ^ e * z := by
    have h1 := Nat.mul_le_mul_left (2 ^ e) (show 1 ≤ z from hz)
    rw [Nat.mul_one] at h1
    exact le_trans (le_of_lt he2) h1
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
  have hzm : 2 ^ e * z = shortcutStep^[a] A + 3 ^ (shortcutOddCount a A + b) * d * m := by
    omega
  have hy : shortcutStep^[a] (A + 2 ^ a * (3 ^ b * d) * m) = 2 ^ e * z := by
    rw [show A + 2 ^ a * (3 ^ b * d) * m = A + 2 ^ a * (3 ^ b * d * m) by ring,
      shortcutIterate_add_two_pow_mul, hzm]
    ring
  have h5 := forward_iterate hP a _ (h m)
  rw [hy] at h5
  exact forward_two_pow_mul hP e z h5

/-- Monks' theorem for an arbitrary shortcut label `P` (a property with `P n ↔ P (T n)`): if
`P` holds on one arithmetic progression `A + B ℕ`, `B ≥ 1`, it holds on all positive starts. -/
theorem label_of_arithmetic_progression (hP : ∀ n, P n ↔ P (shortcutStep n)) (A B : ℕ)
    (hB : 0 < B) (h : ∀ v, P (A + B * v)) : ∀ n, 0 < n → P n :=
  label_of_units hP (forward_of_arithmetic_progression (fun n => (hP n).1) A B hB h)

/-- **Monks 2006.** Every arithmetic progression is a sufficient set: if every `A + B v` reaches
`1` (`B ≥ 1`), every positive start reaches `1`. -/
theorem arithmetic_progression_sufficient (A B : ℕ) (hB : 0 < B)
    (h : ∀ v, ReachesOne (A + B * v)) : ∀ n, 0 < n → ReachesOne n :=
  label_of_arithmetic_progression reachesOne_shortcutStep A B hB h

/-- Every residue class is a sufficient set. -/
theorem residue_class_sufficient (B r : ℕ) (hB : 0 < B)
    (h : ∀ n, 0 < n → n % B = r % B → ReachesOne n) : ∀ n, 0 < n → ReachesOne n := by
  refine arithmetic_progression_sufficient (r % B + B) B hB ?_
  intro v
  refine h _ (by omega) ?_
  rw [Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_mod]

/-- A start that does not reach `1` forces one in every arithmetic progression. -/
theorem exists_not_reachesOne_in_progression {n : ℕ} (hn : 0 < n) (hno : ¬ ReachesOne n)
    (A B : ℕ) (hB : 0 < B) : ∃ v, ¬ ReachesOne (A + B * v) := by
  by_contra hall
  push Not at hall
  exact hno (arithmetic_progression_sufficient A B hB hall n hn)

/-- Monks' theorem in the form of the official statement. -/
theorem collatz_of_arithmetic_progression (A B : ℕ) (hB : 0 < B)
    (h : ∀ v, ∃ i, collatzStep^[i] (A + B * v) = 1) :
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 :=
  arithmetic_progression_sufficient A B hB h

/-- The official statement is equivalent to its restriction to any one arithmetic progression
`A + B ℕ` with `A, B ≥ 1`. -/
theorem arithmetic_progression_iff_collatz (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    (∀ v, ∃ i, collatzStep^[i] (A + B * v) = 1) ↔
      ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 :=
  ⟨collatz_of_arithmetic_progression A B hB, fun h v => h _ (Nat.add_pos_left hA _)⟩

/-- **Predecessors in every progression.** Every `x` prime to `3` is reached, along the
shortcut map, from some member of every arithmetic progression `A + B ℕ`, `B ≥ 1`. -/
theorem exists_iterate_eq_in_progression {x : ℕ} (hx : x % 3 ≠ 0) (A B : ℕ) (hB : 0 < B) :
    ∃ v i, shortcutStep^[i] (A + B * v) = x := by
  by_contra hno
  have hfw : ∀ n, (¬ ∃ i, shortcutStep^[i] n = x) →
      ¬ ∃ i, shortcutStep^[i] (shortcutStep n) = x := by
    rintro n hn ⟨i, hi⟩
    refine hn ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hi
  have hall : ∀ v, ¬ ∃ i, shortcutStep^[i] (A + B * v) = x :=
    fun v ⟨i, h⟩ => hno ⟨v, i, h⟩
  exact forward_of_arithmetic_progression
    (P := fun n => ¬ ∃ i, shortcutStep^[i] n = x) hfw A B hB hall x hx ⟨0, rfl⟩

/-- **Coalescence form of Monks' theorem.** The orbit of every positive `x` meets the orbit of
some member of every arithmetic progression. -/
theorem exists_meet_in_progression {x : ℕ} (hx : 0 < x) (A B : ℕ) (hB : 0 < B) :
    ∃ v i j, shortcutStep^[i] (A + B * v) = shortcutStep^[j] x := by
  obtain ⟨j, -, hj⟩ := ParadoxicalSequences.exists_odd_step hx 0
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one hj
  have h3 : shortcutStep^[j + 1] x % 3 ≠ 0 := by
    rw [Function.iterate_succ_apply']
    omega
  obtain ⟨v, i, hi⟩ := exists_iterate_eq_in_progression h3 A B hB
  exact ⟨v, i, j + 1, hi⟩

end CollatzConjecture.MonksProgressions
