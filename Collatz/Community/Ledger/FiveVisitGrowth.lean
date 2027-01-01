import Mathlib

/-!
# Universal growth of single affine comparisons on paired streams (§§2–5)

**Mathematics: anton**, research note n-8bd1355d5c, "The 5/2 visitor and the universal
growth theorem", §§2–5. The bounded-offset predecessor of the classification is
**alfredrossi**'s n-cdf4ef85e9 (five states on the trit lattice). This file only
formalises their statements; the §1 construction (anton's local `FiveVisit`) is not redone.

Setup. `T` is the shortcut map. A paired letter is `H = 110` or `L = 101`; we encode a word
as a `List Bool` in departure order (`false = H`, `true = L`, so `q = 0, 1`). With
`V = (Y + 5) / 2`, one letter is `8 V' = 9 V + q`; `follows s V` says that `V` realises
the word `s` in this sense (all formal streams are allowed). The helper is `W = A V - c`,
and `oddCount (3 n) W = J` counts its odd departures through `n` triples, so the gain is
`G_n = 3 ^ J / 8 ^ n` and the grade is `h_n = J - 2 n`.

Contents.
* (a) §3 finite test. `Good k A c` says every word of length `≤ k` ends with grade `≥ 0`.
  `good_iff` reduces it to a computable test on residues modulo `8 ^ k`, and the sets
  `P k` of residue pairs are certified by kernel `decide` (lifting each level from the
  previous one): `card_P1` … `card_P8` give `|P_k| = 6, 28, 42, 30, 18, 18, 18, 16`, and
  `proj_P8` gives the projection `{(3,7), (5,5), (-3,10), (-5,10)}` modulo `8 ^ 7`.
  `P_char` is the statement for integer `A > 0` and `c`. Corollaries: `lifting_eight` and
  `nonneg_grade_box` (`0 < A < 8^7 - 5`, `|c| ≤ 2^20`: only `(3,7)` and `(5,5)`).
* (b) The lifting induction: `lifting_induction` (`8 f' = 9 f + q e` with `8 ^ 7` at depth
  `N` gives `8 ^ (N + 7)` dividing `f` and `e`), `j_eq_two` (both children of a grade-zero
  node keep grade `≥ 0` only with `j = 2`), the triple rule `triple_rule`
  (`8 T³ w = 3 ^ j w + B`, anton's `(j, B)` table) and the fixed references.
* (c) §5: `nine_pow_lt` (`9^91 < 8^91 3^10`), `decay_base`, `stage_coefficient`,
  `two_pow_dvd_of_dvd_three_pow_sub_one` (order of 3 modulo `2^s`) and `stage_count`
  (at most `1 + D / 2^(s-2)` of `i ≤ D` have `2^s ∣ p - q b 3^i`).
* (d) The four states `(3,7), (9,18), (9,19), (5,5)`: `four_step` (successor table) and
  `four_gain` / `four_gain_real` (`G_n ≥ (9/8)^n / 3` on every word, so `G_n` is unbounded
  on every stream). The finite "only these four" check for a box of integer states is in
  the companion file `FiveVisitGrowthBox`.
-/

namespace CollatzConjecture.FiveVisitGrowth

/-- The shortcut map `T`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd departures among the first `m` shortcut steps from `w`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, w => w % 2 + oddCount m (T w)

/-- `V` realises the paired word `s` (departure order): `8 V' = 9 V + q` stays integral. -/
def follows : List Bool → ℕ → Bool
  | [], _ => true
  | q :: s, V => (9 * V + q.toNat) % 8 == 0 && follows s ((9 * V + q.toNat) / 8)

/-- §3: every word of length at most `k` ends with nonnegative grade, for every
realisation `V` and every helper value `W = A V - c`. -/
def Good (k : ℕ) (A c : ℤ) : Prop :=
  ∀ s : List Bool, s.length ≤ k → ∀ V W : ℕ, follows s V = true →
    (W : ℤ) = A * V - c → 2 * s.length ≤ oddCount (3 * s.length) W

/-! ### Congruence lemmas -/

theorem T_modEq {m w w' : ℕ} (h : w ≡ w' [MOD 2 ^ (m + 1)]) : T w ≡ T w' [MOD 2 ^ m] := by
  have h2 : w ≡ w' [MOD 2] := Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero m)) h
  unfold Nat.ModEq at h2
  rw [Nat.modEq_iff_dvd] at h ⊢
  obtain ⟨k, hk⟩ := h
  unfold T
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' w <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' w'
  · have e1 : 2 * a / 2 = a := by omega
    have e2 : 2 * b / 2 = b := by omega
    simp only [Nat.mul_mod_right, ite_true, e1, e2]
    refine ⟨k, ?_⟩
    push_cast at hk ⊢
    rw [pow_succ] at hk
    linarith
  · omega
  · omega
  · have e1 : (3 * (2 * a + 1) + 1) / 2 = 3 * a + 2 := by omega
    have e2 : (3 * (2 * b + 1) + 1) / 2 = 3 * b + 2 := by omega
    have o1 : (2 * a + 1) % 2 = 1 := by omega
    have o2 : (2 * b + 1) % 2 = 1 := by omega
    simp only [o1, o2, e1, e2, one_ne_zero, ite_false]
    refine ⟨3 * k, ?_⟩
    push_cast at hk ⊢
    rw [pow_succ] at hk
    linarith

theorem oddCount_modEq : ∀ (m : ℕ) {w w' : ℕ}, w ≡ w' [MOD 2 ^ m] →
    oddCount m w = oddCount m w'
  | 0, _, _, _ => rfl
  | m + 1, w, w', h => by
    have h2 : w ≡ w' [MOD 2] := Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero m)) h
    simp only [oddCount]
    rw [h2, oddCount_modEq m (T_modEq h)]

theorem oddCount_add : ∀ (a b w : ℕ), oddCount (a + b) w = oddCount a w + oddCount b (T^[a] w)
  | 0, b, w => by simp [oddCount]
  | a + 1, b, w => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [oddCount, Function.iterate_succ_apply]
    rw [oddCount_add a b (T w)]
    ring

theorem follows_cons (q : Bool) (s : List Bool) (V : ℕ) :
    follows (q :: s) V = true ↔
      (9 * V + q.toNat) % 8 = 0 ∧ follows s ((9 * V + q.toNat) / 8) = true := by
  simp [follows]

theorem follows_modEq : ∀ (s : List Bool) {V V' : ℕ}, follows s V = true →
    V ≡ V' [MOD 8 ^ s.length] → follows s V' = true
  | [], _, _, _, _ => rfl
  | q :: s, V, V', h, hm => by
    rw [follows_cons] at h ⊢
    obtain ⟨h8, hs⟩ := h
    have hm8 : V ≡ V' [MOD 8] :=
      Nat.ModEq.of_dvd (dvd_pow_self 8 (by simp)) hm
    unfold Nat.ModEq at hm8
    have h8' : (9 * V' + q.toNat) % 8 = 0 := by omega
    refine ⟨h8', follows_modEq s hs ?_⟩
    rw [Nat.modEq_iff_dvd] at hm ⊢
    obtain ⟨k, hk⟩ := hm
    refine ⟨9 * k, ?_⟩
    have e1 : 8 * ((9 * V + q.toNat) / 8) = 9 * V + q.toNat := by omega
    have e2 : 8 * ((9 * V' + q.toNat) / 8) = 9 * V' + q.toNat := by omega
    have e1' : (8 : ℤ) * ((9 * V + q.toNat) / 8 : ℕ) = 9 * V + q.toNat := by exact_mod_cast e1
    have e2' : (8 : ℤ) * ((9 * V' + q.toNat) / 8 : ℕ) = 9 * V' + q.toNat := by exact_mod_cast e2
    simp only [List.length_cons] at hk
    push_cast at hk
    rw [pow_succ] at hk
    have : (8 : ℤ) * (((9 * V' + q.toNat) / 8 : ℕ) - ((9 * V + q.toNat) / 8 : ℕ)) =
        8 * (8 ^ s.length * (9 * k)) := by linear_combination e2' - e1' + 9 * hk
    exact mul_left_cancel₀ (by norm_num) this

theorem modEq_of_follows : ∀ (s : List Bool) {V V' : ℕ}, follows s V = true →
    follows s V' = true → V ≡ V' [MOD 8 ^ s.length]
  | [], _, _, _, _ => by simp [Nat.ModEq, Nat.mod_one]
  | q :: s, V, V', h, h' => by
    rw [follows_cons] at h h'
    have ih := modEq_of_follows s h.2 h'.2
    have e1 : 8 * ((9 * V + q.toNat) / 8) = 9 * V + q.toNat := by omega
    have e2 : 8 * ((9 * V' + q.toNat) / 8) = 9 * V' + q.toNat := by omega
    have h8 := Nat.ModEq.mul_left' 8 ih
    rw [e1, e2, ← pow_succ'] at h8
    have h9 : 9 * V ≡ 9 * V' [MOD 8 ^ (s.length + 1)] := Nat.ModEq.add_right_cancel' _ h8
    exact Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 8 9)) h9

/-! ### The computable test -/

/-- `9⁻¹` modulo `8 ^ k`. -/
def inv9 (k : ℕ) : ℕ := (1 + (if k % 2 = 0 then 8 else 1) * 8 ^ k) / 9

/-- The residue modulo `8 ^ |s|` of every `V` realising `s` (pulled back letter by letter). -/
def rep : List Bool → ℕ
  | [] => 0
  | q :: s => ((8 * rep s + 8 ^ (s.length + 1) - q.toNat) * inv9 (s.length + 1)) %
      8 ^ (s.length + 1)

/-- All words of length `j`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | j + 1 => (words j).flatMap (fun s => [false :: s, true :: s])

theorem mem_words : ∀ (j : ℕ) (s : List Bool), s ∈ words j ↔ s.length = j
  | 0, s => by cases s <;> simp [words]
  | j + 1, s => by
    cases s with
    | nil => simp [words]
    | cons q t =>
      simp only [words, List.mem_flatMap, List.mem_cons, List.length_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro ⟨u, hu, h | h⟩ <;>
        · simp only [List.cons.injEq] at h
          rw [h.2, (mem_words j u).1 hu]
      · intro h
        refine ⟨t, (mem_words j t).2 (by omega), ?_⟩
        cases q <;> simp

/-- A natural representative of `A V - c` modulo `8 ^ j` (for `c` a residue). -/
def wv (j a c r : ℕ) : ℕ := (a * r + (8 ^ j - 1) * c) % 8 ^ j

/-- Words of exact length `j` all end with grade `≥ 0` (residue test). -/
def gexact (j a c : ℕ) : Bool :=
  (words j).all (fun s => Nat.ble (2 * j) (oddCount (3 * j) (wv j a c (rep s))))

/-- All lengths `≤ k`. -/
def gall (k a c : ℕ) : Bool := (List.range (k + 1)).all (fun j => gexact j a c)

theorem rep_follows_check :
    (List.range 13).all (fun j => (words j).all (fun s => follows s (rep s))) = true := by
  decide +kernel

theorem rep_follows (s : List Bool) (hs : s.length ≤ 12) : follows s (rep s) = true := by
  have h := rep_follows_check
  simp only [List.all_eq_true, List.mem_range] at h
  exact h s.length (by omega) s ((mem_words _ _).2 rfl)

theorem helper_modEq {j k : ℕ} (hjk : j ≤ k) (A c : ℤ) (V W r : ℕ)
    (hW : (W : ℤ) = A * V - c) (hV : V ≡ r [MOD 8 ^ j]) :
    W ≡ wv j (A % 8 ^ k).toNat (c % 8 ^ k).toNat r [MOD 8 ^ j] := by
  have hk : (0 : ℤ) < 8 ^ k := by positivity
  have ha : (((A % 8 ^ k).toNat : ℕ) : ℤ) = A % 8 ^ k := Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne')
  have hc : (((c % 8 ^ k).toNat : ℕ) : ℤ) = c % 8 ^ k := Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne')
  have hdvd : (8 : ℤ) ^ j ∣ 8 ^ k := pow_dvd_pow 8 hjk
  have h1 : ((8 ^ j - 1 : ℕ) : ℤ) = 8 ^ j - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; ring
  rw [← Int.natCast_modEq_iff]
  have hV' : (V : ℤ) ≡ r [ZMOD ((8 ^ j : ℕ) : ℤ)] := Int.natCast_modEq_iff.2 hV
  unfold wv
  push_cast [h1, ha, hc] at hV' ⊢
  have hA : A % 8 ^ k ≡ A [ZMOD 8 ^ j] := (Int.mod_modEq A _).of_dvd hdvd
  have hc' : c % 8 ^ k ≡ c [ZMOD 8 ^ j] := (Int.mod_modEq c _).of_dvd hdvd
  have h0 : (8 : ℤ) ^ j ≡ 0 [ZMOD 8 ^ j] := Int.modEq_zero_iff_dvd.2 dvd_rfl
  have key : A % 8 ^ k * r + (8 ^ j - 1) * (c % 8 ^ k) ≡ A * V + (0 - 1) * c [ZMOD 8 ^ j] :=
    (hA.mul hV'.symm).add ((h0.sub_right 1).mul hc')
  rw [hW]
  refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
  refine Int.ModEq.trans ?_ key.symm
  ring_nf
  rfl

theorem oddCount_eq_wv {j k : ℕ} (hjk : j ≤ k) (A c : ℤ) (V W r : ℕ)
    (hW : (W : ℤ) = A * V - c) (hV : V ≡ r [MOD 8 ^ j]) :
    oddCount (3 * j) W = oddCount (3 * j) (wv j (A % 8 ^ k).toNat (c % 8 ^ k).toNat r) := by
  apply oddCount_modEq
  rw [pow_mul]
  exact helper_modEq hjk A c V W r hW hV

/-- **Reduction of `Good` to the residue test** (words up to length 12). -/
theorem good_iff {k : ℕ} (hk : k ≤ 12) (A c : ℤ) (hA : 0 < A) :
    Good k A c ↔ gall k (A % 8 ^ k).toNat (c % 8 ^ k).toNat = true := by
  constructor
  · intro hG
    simp only [gall, gexact, List.all_eq_true, List.mem_range, Nat.ble_eq]
    intro j hj s hs
    rw [mem_words] at hs
    subst hs
    set V : ℕ := rep s + 8 ^ s.length * c.natAbs with hVdef
    have hpow : 1 ≤ 8 ^ s.length := Nat.one_le_pow _ _ (by norm_num)
    have hVc : (c.natAbs : ℤ) ≤ V := by
      have : c.natAbs ≤ V := by
        rw [hVdef]; nlinarith
      exact_mod_cast this
    have hcle : c ≤ (c.natAbs : ℤ) := Int.le_natAbs
    have hnn : 0 ≤ A * V - c := by nlinarith
    have hV : V ≡ rep s [MOD 8 ^ s.length] := by
      show (rep s + 8 ^ s.length * c.natAbs) % 8 ^ s.length = rep s % 8 ^ s.length
      simp [Nat.add_mul_mod_self_left]
    have hf : follows s V = true := follows_modEq s (rep_follows s (by omega)) hV.symm
    have hW : (((A * V - c).toNat : ℕ) : ℤ) = A * V - c := Int.toNat_of_nonneg hnn
    have := hG s (by omega) V (A * V - c).toNat hf hW
    rwa [oddCount_eq_wv (j := s.length) (k := k) (by omega) A c V _ (rep s) hW hV] at this
  · intro h s hs V W hf hW
    simp only [gall, gexact, List.all_eq_true, List.mem_range, Nat.ble_eq] at h
    have hV : V ≡ rep s [MOD 8 ^ s.length] := modEq_of_follows s hf (rep_follows s (by omega))
    rw [oddCount_eq_wv hs A c V W (rep s) hW hV]
    exact h s.length (by omega) s ((mem_words _ _).2 rfl)

/-! ### The residue sets `P k` and their certificates -/

/-- Residue pairs `(a, c)` modulo `8 ^ k`, `a` odd, passing the test. -/
def inP (k a c : ℕ) : Prop := a < 8 ^ k ∧ c < 8 ^ k ∧ a % 2 = 1 ∧ gall k a c = true

/-- anton's `P_k`. -/
def P (k : ℕ) : Set (ℕ × ℕ) := {p | inP k p.1 p.2}

theorem gexact_mod {j m : ℕ} (hjm : j ≤ m) (a c : ℕ) :
    gexact j (a % 8 ^ m) (c % 8 ^ m) = gexact j a c := by
  have hd : 8 ^ j ∣ 8 ^ m := pow_dvd_pow 8 hjm
  have hw : ∀ r, wv j (a % 8 ^ m) (c % 8 ^ m) r = wv j a c r := fun r =>
    (((show a % 8 ^ m ≡ a [MOD 8 ^ j] from Nat.mod_mod_of_dvd a hd).mul_right r).add
      ((show c % 8 ^ m ≡ c [MOD 8 ^ j] from Nat.mod_mod_of_dvd c hd).mul_left _))
  simp only [gexact, hw]

/-- All lifts modulo `8 ^ k` of a list of pairs modulo `8 ^ (k - 1)`. -/
def lifts (k : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.flatMap (fun p => (List.range 8).flatMap (fun i => (List.range 8).map
    (fun j => (p.1 + 8 ^ (k - 1) * i, p.2 + 8 ^ (k - 1) * j))))

/-- Every odd lift passing the exact-length test is listed. -/
def liftCheck (k : ℕ) (Lp Lk : List (ℕ × ℕ)) : Bool :=
  (lifts k Lp).all (fun p => !(p.1 % 2 == 1 && gexact k p.1 p.2) || Lk.contains p)

/-- Every listed pair is in `P k`. -/
def soundCheck (k : ℕ) (Lk : List (ℕ × ℕ)) : Bool :=
  Lk.all (fun p => decide (p.1 < 8 ^ k) && decide (p.2 < 8 ^ k) && p.1 % 2 == 1 &&
    gall k p.1 p.2)

theorem inP_of_sound {k : ℕ} {Lk : List (ℕ × ℕ)} (hs : soundCheck k Lk = true) {a c : ℕ}
    (h : (a, c) ∈ Lk) : inP k a c := by
  simp only [soundCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs _ h
  exact ⟨h1, h2, h3, h4⟩

theorem mem_lifts {k : ℕ} (hk : 1 ≤ k) {Lp : List (ℕ × ℕ)} {a c : ℕ} (ha : a < 8 ^ k)
    (hc : c < 8 ^ k) (hp : (a % 8 ^ (k - 1), c % 8 ^ (k - 1)) ∈ Lp) : (a, c) ∈ lifts k Lp := by
  have hk' : 8 ^ k = 8 * 8 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hM : 0 < 8 ^ (k - 1) := by positivity
  simp only [lifts, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨_, hp, a / 8 ^ (k - 1), ?_, c / 8 ^ (k - 1), ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hM]; omega
  · rw [Nat.div_lt_iff_lt_mul hM]; omega
  · simp only [Prod.mk.injEq]
    constructor <;> exact Nat.mod_add_div _ _

theorem inP_step {k : ℕ} (hk : 2 ≤ k) {Lp Lk : List (ℕ × ℕ)}
    (hp : ∀ a c, inP (k - 1) a c ↔ (a, c) ∈ Lp) (hc : liftCheck k Lp Lk = true)
    (hs : soundCheck k Lk = true) : ∀ a c, inP k a c ↔ (a, c) ∈ Lk := by
  intro a c
  refine ⟨fun h => ?_, inP_of_sound hs⟩
  obtain ⟨ha, hc', hodd, hg⟩ := h
  have hd2 : 2 ∣ 8 ^ (k - 1) := dvd_pow (by norm_num) (by omega)
  have hprev : inP (k - 1) (a % 8 ^ (k - 1)) (c % 8 ^ (k - 1)) := by
    refine ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd a hd2]; exact hodd
    · simp only [gall, List.all_eq_true, List.mem_range] at hg ⊢
      intro j hj
      rw [gexact_mod (by omega)]
      exact hg j (by omega)
  have hl := mem_lifts (by omega) ha hc' ((hp _ _).1 hprev)
  simp only [liftCheck, List.all_eq_true] at hc
  have := hc _ hl
  simp only [gall, List.all_eq_true, List.mem_range] at hg
  have hge : gexact k a c = true := hg k (by omega)
  simp only [hodd, hge, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] at this
  exact this

/-- The certified residue pairs of depth 1: 6 pairs modulo `8 ^ 1`. -/
def L1 : List (ℕ × ℕ) :=
  [(1, 1), (3, 2), (3, 7), (5, 2), (5, 5), (7, 2)]

/-- The certified residue pairs of depth 2: 28 pairs modulo `8 ^ 2`. -/
def L2 : List (ℕ × ℕ) :=
  [(1, 9), (3, 7), (3, 31), (5, 5), (5, 45), (7, 10), (9, 1), (15, 10), (17, 57), (19, 50), (21, 10), (25, 49), (27, 7), (29, 45), (35, 10), (37, 34), (39, 10), (43, 31), (45, 5), (47, 10), (49, 25), (55, 10), (57, 17), (59, 10), (59, 50), (61, 10), (61, 34), (63, 10)]

/-- The certified residue pairs of depth 3: 42 pairs modulo `8 ^ 3`. -/
def L3 : List (ℕ × ℕ) :=
  [(3, 7), (3, 199), (5, 5), (5, 325), (9, 1), (15, 10), (57, 465), (65, 457), (79, 10), (121, 401), (143, 10), (175, 10), (185, 337), (187, 330), (189, 10), (195, 7), (197, 325), (199, 10), (207, 10), (241, 281), (249, 273), (263, 10), (271, 10), (305, 217), (313, 209), (315, 10), (317, 202), (323, 199), (325, 5), (327, 10), (337, 185), (369, 153), (391, 10), (433, 89), (447, 10), (455, 10), (497, 25), (503, 10), (507, 10), (507, 330), (509, 10), (509, 202)]

/-- The certified residue pairs of depth 4: 30 pairs modulo `8 ^ 4`. -/
def L4 : List (ℕ × ℕ) :=
  [(3, 7), (3, 1543), (5, 5), (5, 2565), (9, 1), (121, 3985), (1081, 3025), (1199, 10), (1295, 10), (1531, 2570), (1533, 10), (1539, 7), (1541, 2565), (1593, 2513), (1991, 10), (2105, 2001), (2503, 10), (2555, 10), (2557, 1546), (2563, 1543), (2565, 5), (2801, 1305), (2897, 1209), (3015, 10), (3975, 10), (4087, 10), (4091, 10), (4091, 2570), (4093, 10), (4093, 1546)]

/-- The certified residue pairs of depth 5: 18 pairs modulo `8 ^ 5`. -/
def L5 : List (ℕ × ℕ) :=
  [(3, 7), (3, 12295), (5, 5), (5, 20485), (9, 1), (12283, 20490), (12285, 10), (12291, 7), (12293, 20485), (20475, 10), (20477, 12298), (20483, 12295), (20485, 5), (32759, 10), (32763, 10), (32763, 20490), (32765, 10), (32765, 12298)]

/-- The certified residue pairs of depth 6: 18 pairs modulo `8 ^ 6`. -/
def L6 : List (ℕ × ℕ) :=
  [(3, 7), (3, 98311), (5, 5), (5, 163845), (9, 1), (98299, 163850), (98301, 10), (98307, 7), (98309, 163845), (163835, 10), (163837, 98314), (163843, 98311), (163845, 5), (262135, 10), (262139, 10), (262139, 163850), (262141, 10), (262141, 98314)]

/-- The certified residue pairs of depth 7: 18 pairs modulo `8 ^ 7`. -/
def L7 : List (ℕ × ℕ) :=
  [(3, 7), (3, 786439), (5, 5), (5, 1310725), (9, 1), (786427, 1310730), (786429, 10), (786435, 7), (786437, 1310725), (1310715, 10), (1310717, 786442), (1310723, 786439), (1310725, 5), (2097143, 10), (2097147, 10), (2097147, 1310730), (2097149, 10), (2097149, 786442)]

/-- The certified residue pairs of depth 8: 16 pairs modulo `8 ^ 8`. -/
def L8 : List (ℕ × ℕ) :=
  [(3, 7), (3, 6291463), (5, 5), (5, 10485765), (6291451, 10485770), (6291453, 10), (6291459, 7), (6291461, 10485765), (10485755, 10), (10485757, 6291466), (10485763, 6291463), (10485765, 5), (16777211, 10), (16777211, 10485770), (16777213, 10), (16777213, 6291466)]

set_option maxRecDepth 100000 in
theorem inP_one : ∀ a c, inP 1 a c ↔ (a, c) ∈ L1 := by
  have hb0 : (List.range 8).all (fun a => (List.range 8).all (fun c =>
      (a % 2 == 1 && gall 1 a c) == L1.contains (a, c))) = true := by decide +kernel
  have hb : ∀ a < 8, ∀ c < 8, (a % 2 = 1 ∧ gall 1 a c = true) ↔ (a, c) ∈ L1 := by
    intro a ha c hc
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hb0
    have := hb0 a ha c hc
    rw [← List.contains_iff_mem, ← this]
    simp
  have hs : soundCheck 1 L1 = true := by decide +kernel
  intro a c
  refine ⟨fun ⟨ha, hc, h1, h2⟩ => (hb a ha c hc).1 ⟨h1, h2⟩, inP_of_sound hs⟩

set_option maxRecDepth 100000 in
theorem lift2 : liftCheck 2 L1 L2 = true ∧ soundCheck 2 L2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lift3 : liftCheck 3 L2 L3 = true ∧ soundCheck 3 L3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lift4 : liftCheck 4 L3 L4 = true ∧ soundCheck 4 L4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lift5 : liftCheck 5 L4 L5 = true ∧ soundCheck 5 L5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lift6 : liftCheck 6 L5 L6 = true ∧ soundCheck 6 L6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lift7 : liftCheck 7 L6 L7 = true ∧ soundCheck 7 L7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lift8 : liftCheck 8 L7 L8 = true ∧ soundCheck 8 L8 = true := by decide +kernel

theorem inP_two : ∀ a c, inP 2 a c ↔ (a, c) ∈ L2 := inP_step le_rfl inP_one lift2.1 lift2.2
theorem inP_three : ∀ a c, inP 3 a c ↔ (a, c) ∈ L3 := inP_step (by norm_num) inP_two lift3.1 lift3.2
theorem inP_four : ∀ a c, inP 4 a c ↔ (a, c) ∈ L4 := inP_step (by norm_num) inP_three lift4.1 lift4.2
theorem inP_five : ∀ a c, inP 5 a c ↔ (a, c) ∈ L5 := inP_step (by norm_num) inP_four lift5.1 lift5.2
theorem inP_six : ∀ a c, inP 6 a c ↔ (a, c) ∈ L6 := inP_step (by norm_num) inP_five lift6.1 lift6.2
theorem inP_seven : ∀ a c, inP 7 a c ↔ (a, c) ∈ L7 := inP_step (by norm_num) inP_six lift7.1 lift7.2
theorem inP_eight : ∀ a c, inP 8 a c ↔ (a, c) ∈ L8 := inP_step (by norm_num) inP_seven lift8.1 lift8.2

/-- The certified list at depth `k` (`1 ≤ k ≤ 8`). -/
def Lcert : ℕ → List (ℕ × ℕ)
  | 1 => L1 | 2 => L2 | 3 => L3 | 4 => L4 | 5 => L5 | 6 => L6 | 7 => L7 | 8 => L8 | _ => []

theorem inP_iff {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 8) (a c : ℕ) : inP k a c ↔ (a, c) ∈ Lcert k := by
  interval_cases k
  exacts [inP_one a c, inP_two a c, inP_three a c, inP_four a c, inP_five a c, inP_six a c,
    inP_seven a c, inP_eight a c]

theorem P_eq {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 8) : P k = ↑(Lcert k).toFinset := by
  ext ⟨a, c⟩
  simp [P, inP_iff hk1 hk]

theorem card_P1 : (P 1).ncard = 6 := by rw [P_eq le_rfl (by norm_num), Set.ncard_coe_finset]; decide
theorem card_P2 : (P 2).ncard = 28 := by
  rw [P_eq (by norm_num) (by norm_num), Set.ncard_coe_finset]; decide
theorem card_P3 : (P 3).ncard = 42 := by
  rw [P_eq (by norm_num) (by norm_num), Set.ncard_coe_finset]; decide
theorem card_P4 : (P 4).ncard = 30 := by
  rw [P_eq (by norm_num) (by norm_num), Set.ncard_coe_finset]; decide
theorem card_P5 : (P 5).ncard = 18 := by
  rw [P_eq (by norm_num) (by norm_num), Set.ncard_coe_finset]; decide
theorem card_P6 : (P 6).ncard = 18 := by
  rw [P_eq (by norm_num) (by norm_num), Set.ncard_coe_finset]; decide
theorem card_P7 : (P 7).ncard = 18 := by
  rw [P_eq (by norm_num) (by norm_num), Set.ncard_coe_finset]; decide
theorem card_P8 : (P 8).ncard = 16 := by
  rw [P_eq (by norm_num) le_rfl, Set.ncard_coe_finset]; decide

/-- The four references modulo `8 ^ 7`: `(3,7), (5,5), (-3,10), (-5,10)`. -/
def refs : List (ℕ × ℕ) := [(3, 7), (5, 5), (8 ^ 7 - 3, 10), (8 ^ 7 - 5, 10)]

/-- **Projection of `P_8` modulo `8 ^ 7`** is exactly the four references. -/
theorem proj_P8 :
    (∀ p ∈ P 8, (p.1 % 8 ^ 7, p.2 % 8 ^ 7) ∈ refs) ∧
    (∀ r ∈ refs, ∃ p ∈ P 8, (p.1 % 8 ^ 7, p.2 % 8 ^ 7) = r) := by
  rw [P_eq (by norm_num) le_rfl]
  simp only [Finset.mem_coe, List.mem_toFinset]
  constructor
  · intro p hp
    have h : L8.all (fun p => refs.contains (p.1 % 8 ^ 7, p.2 % 8 ^ 7)) = true := by decide
    simp only [List.all_eq_true, List.contains_iff_mem] at h
    exact h p hp
  · intro r hr
    have h : refs.all (fun r => L8.any (fun p => (p.1 % 8 ^ 7, p.2 % 8 ^ 7) == r)) = true := by
      decide
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
    exact h r hr

/-- **§3 for integer data.** For `A > 0`, oddness of `A` together with `Good k A c` holds
exactly when the residues of `(A, c)` modulo `8 ^ k` lie in the certified list. -/
theorem P_char {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 8) (A c : ℤ) (hA : 0 < A) :
    (Odd A ∧ Good k A c) ↔ ((A % 8 ^ k).toNat, (c % 8 ^ k).toNat) ∈ Lcert k := by
  rw [← inP_iff hk1 hk, good_iff (by omega) A c hA]
  have hpos : (0 : ℤ) < 8 ^ k := by positivity
  have ha : (((A % 8 ^ k).toNat : ℕ) : ℤ) = A % 8 ^ k :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hc : (((c % 8 ^ k).toNat : ℕ) : ℤ) = c % 8 ^ k :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have h2 : (A % 8 ^ k) % 2 = A % 2 := Int.emod_emod_of_dvd A (dvd_pow (by norm_num) (by omega))
  have hlt1 : (A % 8 ^ k).toNat < 8 ^ k := by
    have : (((A % 8 ^ k).toNat : ℕ) : ℤ) < ((8 ^ k : ℕ) : ℤ) := by
      rw [ha]; push_cast; exact Int.emod_lt_of_pos A hpos
    exact_mod_cast this
  have hlt2 : (c % 8 ^ k).toNat < 8 ^ k := by
    have : (((c % 8 ^ k).toNat : ℕ) : ℤ) < ((8 ^ k : ℕ) : ℤ) := by
      rw [hc]; push_cast; exact Int.emod_lt_of_pos c hpos
    exact_mod_cast this
  have hodd : Odd A ↔ (A % 8 ^ k).toNat % 2 = 1 := by
    rw [Int.odd_iff]
    generalize A % 8 ^ k = X at ha h2
    omega
  rw [hodd]
  unfold inP
  tauto

/-- **Lifting at depth 8.** A positive odd slope whose grade never falls below zero during
eight triples agrees modulo `8 ^ 7` with one of the four references. -/
theorem lifting_eight (A c : ℤ) (hA : 0 < A) (hodd : Odd A) (hG : Good 8 A c) :
    (A ≡ 3 [ZMOD 8 ^ 7] ∧ c ≡ 7 [ZMOD 8 ^ 7]) ∨ (A ≡ 5 [ZMOD 8 ^ 7] ∧ c ≡ 5 [ZMOD 8 ^ 7]) ∨
    (A ≡ -3 [ZMOD 8 ^ 7] ∧ c ≡ 10 [ZMOD 8 ^ 7]) ∨
    (A ≡ -5 [ZMOD 8 ^ 7] ∧ c ≡ 10 [ZMOD 8 ^ 7]) := by
  have hm := (P_char (k := 8) (by norm_num) le_rfl A c hA).1 ⟨hodd, hG⟩
  have hpos : (0 : ℤ) < 8 ^ 8 := by positivity
  have hP : ((A % 8 ^ 8).toNat, (c % 8 ^ 8).toNat) ∈ P 8 := by
    rw [P_eq (by norm_num) le_rfl]; simpa using hm
  have hr := proj_P8.1 _ hP
  have ha : (((A % 8 ^ 8).toNat : ℕ) : ℤ) = A % 8 ^ 8 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hc : (((c % 8 ^ 8).toNat : ℕ) : ℤ) = c % 8 ^ 8 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hd : (8 : ℤ) ^ 7 ∣ 8 ^ 8 := pow_dvd_pow 8 (by norm_num)
  have eA : A % 8 ^ 7 = (((A % 8 ^ 8).toNat % 8 ^ 7 : ℕ) : ℤ) := by
    simp only [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, ha, Int.emod_emod_of_dvd A hd]
  have eC : c % 8 ^ 7 = (((c % 8 ^ 8).toNat % 8 ^ 7 : ℕ) : ℤ) := by
    simp only [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, hc, Int.emod_emod_of_dvd c hd]
  simp only [Int.ModEq, eA, eC]
  simp only [refs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num

/-- **Nonnegative grade in a box.** An integer comparison `W = A V - c` with odd
`0 < A < 8^7 - 5` and `|c| ≤ 2^20` whose grade stays `≥ 0` on all words of length `≤ 8`
is `TY = 3V - 7` or `F = 5V - 5`. -/
theorem nonneg_grade_box (A c : ℤ) (hA : 0 < A) (hA' : A < 8 ^ 7 - 5) (hc : |c| ≤ 2 ^ 20)
    (hodd : Odd A) (hG : Good 8 A c) : (A = 3 ∧ c = 7) ∨ (A = 5 ∧ c = 5) := by
  have h := lifting_eight A c hA hodd hG
  rw [abs_le] at hc
  simp only [Int.ModEq] at h
  norm_num at h hA' hc
  omega

/-! ### (b) The lifting induction and the forced exponent `j = 2` -/

/-- **Lifting induction (§3).** Differences `e, f` from a reference along a binary tree of
depth `N`, with `e` unchanged and `8 f' = 9 f + q e` on each edge (`q = 1` for `L`), and both
divisible by `8 ^ 7` at depth `N`, satisfy `8 ^ (N + 7) ∣ f` and, if `N ≥ 1`, `8 ^ (N + 7) ∣ e`.
(Rational `e, f` with odd denominators reduce to this after clearing one odd denominator.) -/
theorem lifting_induction (N : ℕ) (E F : List Bool → ℤ)
    (_hE : ∀ w q, w.length < N → E (w ++ [q]) = E w)
    (hF : ∀ w q, w.length < N → 8 * F (w ++ [q]) = 9 * F w + (if q then E w else 0))
    (hend : ∀ w, w.length = N → 8 ^ 7 ∣ E w ∧ 8 ^ 7 ∣ F w) :
    8 ^ (N + 7) ∣ F [] ∧ (1 ≤ N → 8 ^ (N + 7) ∣ E []) := by
  have runH : ∀ m u, u.length + m ≤ N →
      8 ^ m * F (u ++ List.replicate m false) = 9 ^ m * F u := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ m ih =>
      intro u hu
      rw [List.replicate_succ', ← List.append_assoc, pow_succ, mul_assoc,
        hF _ _ (by simp; omega)]
      simp only [Bool.false_eq_true, ite_false, add_zero]
      rw [mul_left_comm, ih u (by omega)]
      ring
  have cop : ∀ n m : ℕ, IsCoprime ((8 : ℤ) ^ n) (9 ^ m) := fun n m =>
    IsCoprime.pow (by refine ⟨-1, 1, by norm_num⟩)
  have hFroot : 8 ^ (N + 7) ∣ F [] := by
    have h1 := runH N [] (by simp)
    have h2 := (hend ([] ++ List.replicate N false) (by simp)).2
    have : (8 : ℤ) ^ (N + 7) ∣ 9 ^ N * F [] := by
      rw [← h1, pow_add]
      exact mul_dvd_mul_left _ h2
    exact (cop _ _).dvd_of_dvd_mul_left this
  refine ⟨hFroot, fun hN => ?_⟩
  have h1 := runH (N - 1) [true] (by simp; omega)
  have h2 := (hend ([true] ++ List.replicate (N - 1) false) (by simp; omega)).2
  have hL : (8 : ℤ) ^ (N + 6) ∣ F [true] := by
    have : (8 : ℤ) ^ (N + 6) ∣ 9 ^ (N - 1) * F [true] := by
      rw [← h1, show N + 6 = (N - 1) + 7 by omega, pow_add]
      exact mul_dvd_mul_left _ h2
    exact (cop _ _).dvd_of_dvd_mul_left this
  have hstep := hF [] true (by simp; omega)
  simp only [List.nil_append, ite_true] at hstep
  have h8 : (8 : ℤ) ^ (N + 7) ∣ 8 * F [true] := by
    rw [show N + 7 = (N + 6) + 1 by omega, pow_succ']
    exact mul_dvd_mul_left _ hL
  rw [hstep] at h8
  have := (Int.dvd_add_right (Dvd.dvd.mul_left hFroot 9)).1 h8
  exact this

/-- anton's exponent table `j` for `8 T³ W = 3 ^ j W + B`, indexed by `W mod 8`. -/
def jt : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 2 | _ => 3

/-- anton's offset table `B`, indexed by `W mod 8`. -/
def Bt : ℕ → ℕ
  | 0 => 0 | 1 => 7 | 2 => 2 | 3 => 5 | 4 => 4 | 5 => 1 | 6 => 10 | _ => 19

/-- **The triple rule (§3):** `8 T³ w = 3 ^ j w + B` with `j = oddCount 3 w`, by the table. -/
theorem triple_rule (w : ℕ) :
    oddCount 3 w = jt (w % 8) ∧ 8 * T^[3] w = 3 ^ jt (w % 8) * w + Bt (w % 8) := by
  have h : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨ w % 8 = 4 ∨ w % 8 = 5 ∨
      w % 8 = 6 ∨ w % 8 = 7 := by omega
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, oddCount]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> simp only [jt, Bt] <;> norm_num <;>
    simp only [T] <;> split_ifs <;> omega

/-- **Forced `j = 2` (§3).** If the two helper residues of a grade-zero node (for `H` and `L`,
so they differ by the slope `a ≡ 3, 5 mod 8`) both keep the grade `≥ 0` after one triple,
then both triples have exactly two odd departures. -/
theorem j_eq_two (w0 w1 a : ℕ) (ha : a % 8 = 3 ∨ a % 8 = 5) (hd : (w1 + a) % 8 = w0 % 8)
    (h0 : 2 ≤ oddCount 3 w0) (h1 : 2 ≤ oddCount 3 w1) :
    oddCount 3 w0 = 2 ∧ oddCount 3 w1 = 2 := by
  rw [(triple_rule w0).1] at h0 ⊢
  rw [(triple_rule w1).1] at h1 ⊢
  have tab : ∀ r : ℕ, r < 8 → (jt r = 0 ∧ r = 0) ∨ (jt r = 2 ∧ (r = 1 ∨ r = 3 ∨ r = 6)) ∨
      (jt r = 1 ∧ (r = 2 ∨ r = 4 ∨ r = 5)) ∨ (jt r = 3 ∧ r = 7) := by
    intro r hr; interval_cases r <;> simp [jt]
  have t0 := tab (w0 % 8) (Nat.mod_lt _ (by norm_num))
  have t1 := tab (w1 % 8) (Nat.mod_lt _ (by norm_num))
  omega

/-! ### (d) The four states and their unbounded gain -/

/-- The four states of the classification: `(A, c) = (3,7), (9,18), (9,19), (5,5)`. -/
def Four (A c : ℤ) : Prop := (A = 3 ∧ c = 7) ∨ (A = 9 ∧ c = 18) ∨ (A = 9 ∧ c = 19) ∨ (A = 5 ∧ c = 5)

/-- Grade offset of a state: `1` at slope 9, else `0`. -/
def g (A : ℤ) : ℕ := if A = 9 then 1 else 0

/-- **Successor table (§2).** One triple maps each of the four states to one of them, as in
anton's table, with `oddCount 3 W + g A = 2 + g A'`. -/
theorem four_step (A c : ℤ) (h : Four A c) (q : Bool) (V W : ℕ)
    (hV : (9 * V + q.toNat) % 8 = 0) (hW : (W : ℤ) = A * V - c) :
    ∃ A' c', Four A' c' ∧ ((T^[3] W : ℕ) : ℤ) = A' * ((9 * V + q.toNat) / 8 : ℕ) - c' ∧
      oddCount 3 W + g A = 2 + g A' := by
  obtain ⟨h1, h2⟩ := triple_rule W
  have e3 : T^[3] W = T (T (T W)) := rfl
  rw [e3] at h2 ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases q <;>
    simp only [Bool.toNat_false, Bool.toNat_true] at hV ⊢
  · have hr : W % 8 = 1 := by omega
    rw [hr] at h1 h2; simp only [jt, Bt] at h1 h2; norm_num at h2
    exact ⟨3, 7, Or.inl ⟨rfl, rfl⟩, by omega, by simp [g, h1]⟩
  · have hr : W % 8 = 6 := by omega
    rw [hr] at h1 h2; simp only [jt, Bt] at h1 h2; norm_num at h2
    exact ⟨3, 7, Or.inl ⟨rfl, rfl⟩, by omega, by simp [g, h1]⟩
  · have hr : W % 8 = 6 := by omega
    rw [hr] at h1 h2; simp only [jt, Bt] at h1 h2; norm_num at h2
    exact ⟨9, 19, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by omega, by simp [g, h1]⟩
  · have hr : W % 8 = 5 := by omega
    rw [hr] at h1 h2; simp only [jt, Bt] at h1 h2; norm_num at h2
    exact ⟨3, 7, Or.inl ⟨rfl, rfl⟩, by omega, by simp [g, h1]⟩
  · have hr : W % 8 = 5 := by omega
    rw [hr] at h1 h2; simp only [jt, Bt] at h1 h2; norm_num at h2
    exact ⟨3, 7, Or.inl ⟨rfl, rfl⟩, by omega, by simp [g, h1]⟩
  · have hr : W % 8 = 4 := by omega
    rw [hr] at h1 h2; simp only [jt, Bt] at h1 h2; norm_num at h2
    exact ⟨3, 7, Or.inl ⟨rfl, rfl⟩, by omega, by simp [g, h1]⟩
  · have hr : W % 8 = 3 := by omega
    rw [hr] at h1 h2; simp only [jt, Bt] at h1 h2; norm_num at h2
    exact ⟨5, 5, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by omega, by simp [g, h1]⟩
  · have hr : W % 8 = 6 := by omega
    rw [hr] at h1 h2; simp only [jt, Bt] at h1 h2; norm_num at h2
    exact ⟨5, 5, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by omega, by simp [g, h1]⟩

/-- **Unbounded gain at the four states.** On every word, for every realisation, the helper
has at least `2 n - 1` odd departures in `n` triples (at least `2 n` from `(3,7)` and `(5,5)`). -/
theorem four_gain : ∀ (s : List Bool) (A c : ℤ) (V W : ℕ), Four A c → follows s V = true →
    (W : ℤ) = A * V - c → 2 * s.length ≤ oddCount (3 * s.length) W + g A
  | [], _, _, _, _, _, _, _ => by simp
  | q :: s, A, c, V, W, h, hf, hW => by
    rw [follows_cons] at hf
    obtain ⟨A', c', h', hW', hj⟩ := four_step A c h q V W hf.1 hW
    have ih := four_gain s A' c' _ _ h' hf.2 hW'
    simp only [List.length_cons]
    rw [show 3 * (s.length + 1) = 3 + 3 * s.length by ring, oddCount_add]
    omega

theorem g_le (A : ℤ) : g A ≤ 1 := by unfold g; split_ifs <;> omega

/-- The gain form: `G_n = 3 ^ J / 8 ^ n ≥ (9/8) ^ n / 3`, hence unbounded on every stream. -/
theorem four_gain_real (s : List Bool) (A c : ℤ) (V W : ℕ) (h : Four A c)
    (hf : follows s V = true) (hW : (W : ℤ) = A * V - c) :
    (9 / 8 : ℝ) ^ s.length / 3 ≤ (3 : ℝ) ^ oddCount (3 * s.length) W / 8 ^ s.length := by
  have h1 := four_gain s A c V W h hf hW
  have h2 := g_le A
  have h3 : (9 : ℝ) ^ s.length ≤ 3 ^ (oddCount (3 * s.length) W + 1) := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at h3
  rw [div_pow, div_div, le_div_iff₀ (by positivity)]
  have h8 : (0 : ℝ) < 8 ^ s.length := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### (c) §5: the growth threshold and the stage count -/

theorem nine_pow_lt : (9 : ℕ) ^ 91 < 8 ^ 91 * 3 ^ 10 := by norm_num

/-- anton's integer form of the stage coefficient `8 + (2/3)(2^-16 + 8/5) < 91/10`. -/
theorem stage_coefficient_int : 10 * (8 * 15 * 2 ^ 16 + 10 + 16 * 2 ^ 16) < 91 * 15 * 2 ^ 16 := by
  norm_num

/-- The stage-length bound (4): `8(D+1) + (2/3)(2^-16 D + 8D/5) ≤ (91/10) D + 8`. -/
theorem stage_coefficient (D : ℝ) (hD : 0 ≤ D) :
    8 * (D + 1) + 2 / 3 * (D / 2 ^ 16 + 8 / 5 * D) ≤ 91 / 10 * D + 8 := by
  norm_num
  nlinarith

/-- The decay base: `(9/8) · 3 ^ (-10/91) < 1`. -/
theorem decay_base : (9 / 8 : ℝ) * (3 : ℝ) ^ (-(10 / 91 : ℝ)) < 1 := by
  have hx : 0 ≤ (9 / 8 : ℝ) * (3 : ℝ) ^ (-(10 / 91 : ℝ)) := by positivity
  rw [← pow_lt_one_iff_of_nonneg hx (by norm_num : (91 : ℕ) ≠ 0), mul_pow,
    ← Real.rpow_natCast ((3 : ℝ) ^ (-(10 / 91 : ℝ))), ← Real.rpow_mul (by norm_num)]
  rw [show (-(10 / 91 : ℝ) * ((91 : ℕ) : ℝ)) = -((10 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  norm_num

/-- The order of `3` modulo `2 ^ s` divides `2 ^ (s - 2)`: if `2 ^ s ∣ 3 ^ d - 1` then
`2 ^ (s - 2) ∣ d` (`s ≥ 2`). -/
theorem two_pow_dvd_of_dvd_three_pow_sub_one {s d : ℕ} (hs : 2 ≤ s) (h : 2 ^ s ∣ 3 ^ d - 1) :
    2 ^ (s - 2) ∣ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact dvd_zero _
  rcases Nat.even_or_odd d with he | ho
  · have hlte := Nat.multiplicity_pow_two_sub_one (x := 3) (by norm_num) (by norm_num)
      hd.ne' he
    have h4 : multiplicity 2 (3 + 1) = 2 := by
      rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num]
      exact multiplicity_pow_self_of_prime Nat.prime_two.prime 2
    have h2 : multiplicity 2 (3 - 1) = 1 := by
      rw [show (3 - 1 : ℕ) = 2 ^ 1 by norm_num]
      exact multiplicity_pow_self_of_prime Nat.prime_two.prime 1
    have hpos : 0 < 3 ^ d - 1 := by
      have : 3 ≤ 3 ^ d := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have hfin : FiniteMultiplicity 2 (3 ^ d - 1) := Nat.finiteMultiplicity_iff.2 ⟨by norm_num, hpos⟩
    have hle := hfin.le_multiplicity_of_pow_dvd h
    apply pow_dvd_of_le_multiplicity
    omega
  · exfalso
    obtain ⟨e, rfl⟩ := ho
    have h9 : 3 ^ (2 * e + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have h4' : 4 ∣ 2 ^ s := by
      have := pow_dvd_pow 2 hs; simpa using this
    have h4 : 4 ∣ 3 ^ (2 * e + 1) - 1 := h4'.trans h
    generalize 3 ^ (2 * e + 1) = X at h9 h4
    omega

/-- Elements of `[0, D]` that are pairwise congruent modulo `m` number at most `D / m + 1`. -/
theorem card_le_of_modEq (m D : ℕ) (_hm : 0 < m) (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ D)
    (hmod : ∀ i ∈ S, ∀ i' ∈ S, i ≡ i' [MOD m]) : S.card ≤ D / m + 1 := by
  have := Finset.card_le_card_of_injOn (fun i => i / m) (t := Finset.range (D / m + 1))
    (fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (hS i hi)))
    (fun i hi i' hi' hii => by
      have h1 := Nat.mod_add_div i m
      have h2 := Nat.mod_add_div i' m
      have h3 : i % m = i' % m := hmod i hi i' hi'
      simp only at hii
      rw [← h1, ← h2, h3, hii])
  simpa using this

/-- **The stage-counting step (§5).** For odd `q₀, b` and `s ≥ 2`, at most
`D / 2^(s-2) + 1` exponents `i ≤ D` have `2 ^ s ∣ p - q₀ b 3 ^ i`. -/
theorem stage_count (p q b : ℤ) (hq : Odd q) (hb : Odd b) (s D : ℕ) (hs : 2 ≤ s) :
    ((Finset.range (D + 1)).filter (fun i => (2 : ℤ) ^ s ∣ p - q * b * 3 ^ i)).card ≤
      D / 2 ^ (s - 2) + 1 := by
  apply card_le_of_modEq _ _ (by positivity)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    omega
  · have key : ∀ i i', i ≤ i' → (2 : ℤ) ^ s ∣ p - q * b * 3 ^ i →
        (2 : ℤ) ^ s ∣ p - q * b * 3 ^ i' → i ≡ i' [MOD 2 ^ (s - 2)] := by
      intro i i' hii h1 h2
      have hdiff : (2 : ℤ) ^ s ∣ q * b * 3 ^ i * (3 ^ (i' - i) - 1) := by
        have : q * b * 3 ^ i * (3 ^ (i' - i) - 1) = (p - q * b * 3 ^ i) - (p - q * b * 3 ^ i') := by
          rw [show i' = i + (i' - i) by omega, pow_add]; simp; ring
        rw [this]; exact dvd_sub h1 h2
      have hodd : Odd (q * b * 3 ^ i) := (hq.mul hb).mul (Odd.pow (by decide))
      have hcop : IsCoprime ((2 : ℤ) ^ s) (q * b * 3 ^ i) :=
        IsCoprime.pow_left (Int.isCoprime_two_left.2 hodd)
      have h3 : (2 : ℤ) ^ s ∣ 3 ^ (i' - i) - 1 := hcop.dvd_of_dvd_mul_left hdiff
      have h4 : 2 ^ s ∣ 3 ^ (i' - i) - 1 := by
        have : (((3 ^ (i' - i) - 1 : ℕ)) : ℤ) = 3 ^ (i' - i) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; ring
        rw [← this] at h3
        exact_mod_cast h3
      have h5 := two_pow_dvd_of_dvd_three_pow_sub_one hs h4
      exact (Nat.modEq_iff_dvd' hii).2 h5
    intro i hi i' hi'
    simp only [Finset.mem_filter] at hi hi'
    rcases le_total i i' with h | h
    · exact key i i' h hi.2 hi'.2
    · exact (key i' i h hi'.2 hi.2).symm

end CollatzConjecture.FiveVisitGrowth
