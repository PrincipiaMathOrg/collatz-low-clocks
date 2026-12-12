import Collatz.Community.Ledger.TriplingOriginalSymmetricResidual

/-! Mirror lemma for the −8 cells of `TriplingSymmetricResidual.pairSearch`.

Statement asked for by @pragyaangaur (part lean-224b795ef849), from the hand proof
in n-1a7702136a §2 (@pragyaangaur), building on the −8 family of @polarisli
(n-3399945cf9) and the negative lift of @kelvinleung (n-5cfb83a6c3).

Inverse words over ℤ: a letter `false` is x ↦ 2x, a letter `true` is
x ↦ (2x−1)/3, admissible only when x % 3 = 2. If B + 8 = 3^Q m and a word has
fewer than Q odd letters, it is admissible from B iff from −8, and its endpoint
from B is its endpoint from −8 plus 2^j 3^(Q−a) m. Corollary: if every admissible
word of length ≤ clock B from −8 is light (3^a ≤ 196609·2^j), B is large
(2^22·3^c·2^c < 2^H ≤ B with c = clock B) and clock B < Q, then the B arm of
pairSearch is false. -/
namespace CollatzConjecture.TriplingMinusEightMirror
open Function TriplingShortAncestorResidual TriplingSymmetricResidual

/-- One inverse letter. -/
def istep (b : Bool) (x : ℤ) : ℤ := if b then (2*x-1)/3 else 2*x

/-- The endpoint of an inverse word read from `x`, first letter first. -/
def endpt : List Bool → ℤ → ℤ
  | [], x => x
  | b :: w, x => endpt w (istep b x)

/-- Admissibility: each odd letter is applied at a state ≡ 2 mod 3. -/
def Adm : List Bool → ℤ → Prop
  | [], _ => True
  | b :: w, x => (b = true → x % 3 = 2) ∧ Adm w (istep b x)

theorem mirror_gen : ∀ (w : List Bool) (x z d : ℤ) (R : ℕ), w.count true < R →
    x = z + d * 3^R →
    (Adm w x ↔ Adm w z) ∧ endpt w x = endpt w z + d * 2^w.length * 3^(R - w.count true)
  | [], x, z, d, R, _, h => by
      refine ⟨⟨fun _ => trivial, fun _ => trivial⟩, ?_⟩
      simp [endpt, h]
  | false :: w, x, z, d, R, hc, h => by
      have hc' : w.count true < R := by simpa using hc
      obtain ⟨h1, h2⟩ := mirror_gen w (2*x) (2*z) (2*d) R hc' (by rw [h]; ring)
      have e1 : istep false x = 2*x := rfl
      have e2 : istep false z = 2*z := rfl
      have cnt : (false :: w).count true = w.count true := by simp
      refine ⟨?_, ?_⟩
      · show ((false = true → x % 3 = 2) ∧ Adm w (istep false x)) ↔
          ((false = true → z % 3 = 2) ∧ Adm w (istep false z))
        rw [e1, e2, h1]
        simp
      · show endpt w (istep false x) = endpt w (istep false z) + _
        rw [e1, e2, h2, cnt, List.length_cons]
        ring
  | true :: w, x, z, d, R, hc, h => by
      have cnt : (true :: w).count true = w.count true + 1 := by simp
      rw [cnt] at hc
      obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      have hc' : w.count true < R' := by omega
      have hmod : x % 3 = z % 3 := by
        rw [h, pow_succ, show d * (3^R' * 3) = (d * 3^R') * 3 by ring, Int.add_mul_emod_self_right]
      have hdiv : (2*x-1)/3 = (2*z-1)/3 + 2*d*3^R' := by
        rw [h, pow_succ, show 2*(z + d*(3^R'*3)) - 1 = (2*z-1) + 3*(2*d*3^R') by ring,
          Int.add_mul_ediv_left _ _ (by norm_num)]
      obtain ⟨h1, h2⟩ := mirror_gen w _ _ (2*d) R' hc' hdiv
      have e1 : istep true x = (2*x-1)/3 := rfl
      have e2 : istep true z = (2*z-1)/3 := rfl
      refine ⟨?_, ?_⟩
      · show ((true = true → x % 3 = 2) ∧ Adm w (istep true x)) ↔
          ((true = true → z % 3 = 2) ∧ Adm w (istep true z))
        rw [e1, e2, h1, hmod]
      · show endpt w (istep true x) = endpt w (istep true z) + _
        rw [e1, e2, h2, cnt, List.length_cons,
          show R' + 1 - (w.count true + 1) = R' - w.count true by omega]
        ring

/-- **Mirror lemma.** -/
theorem mirror {B Q m : ℕ} (hB : B + 8 = 3^Q * m) (hm : 0 < m) (w : List Bool)
    (ha : w.count true < Q) :
    (Adm w (B:ℤ) ↔ Adm w (-8)) ∧
      endpt w (B:ℤ) = endpt w (-8) + 2^w.length * 3^(Q - w.count true) * m := by
  have _ := hm
  have hB' : ((B + 8 : ℕ) : ℤ) = ((3^Q * m : ℕ) : ℤ) := by rw [hB]
  push_cast at hB'
  have h : (B:ℤ) = -8 + (m:ℤ) * 3^Q := by linarith
  obtain ⟨h1, h2⟩ := mirror_gen w _ _ (m:ℤ) Q ha h
  exact ⟨h1, by rw [h2]; ring⟩

/-- From a nonpositive start, admissible words lose at most a factor 2 per letter. -/
theorem neg_bound : ∀ (w : List Bool) (x : ℤ), x ≤ 0 → Adm w x → 2^w.length * x ≤ endpt w x
  | [], x, _, _ => by simp [endpt]
  | false :: w, x, hx, h => by
      have e1 : istep false x = 2*x := rfl
      have h' : (false = true → x % 3 = 2) ∧ Adm w (istep false x) := h
      have ha : Adm w (2*x) := by rw [← e1]; exact h'.2
      have := neg_bound w (2*x) (by omega) ha
      show _ ≤ endpt w (istep false x)
      rw [e1, List.length_cons, pow_succ]
      linarith
  | true :: w, x, hx, h => by
      have e1 : istep true x = (2*x-1)/3 := rfl
      have h' : (true = true → x % 3 = 2) ∧ Adm w (istep true x) := h
      have hm : x % 3 = 2 := h'.1 rfl
      have ha : Adm w ((2*x-1)/3) := by rw [← e1]; exact h'.2
      have z1 : x ≤ (2*x-1)/3 := by omega
      have z2 : (2*x-1)/3 ≤ 0 := by omega
      have := neg_bound w _ z2 ha
      show _ ≤ endpt w (istep true x)
      rw [e1, List.length_cons, pow_succ]
      have p : (0:ℤ) < 2^w.length := by positivity
      nlinarith [mul_le_mul_of_nonneg_left z1 p.le, mul_le_mul_of_nonneg_left hx p.le]

/-- A forward orbit `T^[j] y = x` is an admissible inverse word of length j from x. -/
theorem word_of_orbit (y : ℕ) : ∀ (j x : ℕ), shortcutStep^[j] y = x →
    ∃ w : List Bool, w.length = j ∧ Adm w (x:ℤ) ∧ endpt w (x:ℤ) = y
  | 0, x, h => by
      simp only [iterate_zero, id_eq] at h
      subst h
      exact ⟨[], rfl, trivial, rfl⟩
  | j+1, x, h => by
      rw [iterate_succ_apply'] at h
      obtain ⟨w, hl, ha, he⟩ := word_of_orbit y j (shortcutStep^[j] y) rfl
      generalize shortcutStep^[j] y = u at h ha he
      by_cases ev : Even u
      · rw [shortcutStep, if_pos ev] at h
        rw [Nat.even_iff] at ev
        have e : istep false (x:ℤ) = (u:ℤ) := by
          show 2*(x:ℤ) = u
          omega
        refine ⟨false :: w, by simp [hl], ?_, ?_⟩
        · show (false = true → (x:ℤ) % 3 = 2) ∧ Adm w (istep false (x:ℤ))
          exact ⟨fun hf => absurd hf (by decide), by rw [e]; exact ha⟩
        · show endpt w (istep false (x:ℤ)) = y
          rw [e]; exact he
      · rw [shortcutStep, if_neg ev] at h
        rw [Nat.even_iff] at ev
        have e : istep true (x:ℤ) = (u:ℤ) := by
          show (2*(x:ℤ)-1)/3 = u
          omega
        refine ⟨true :: w, by simp [hl], ?_, ?_⟩
        · show (true = true → (x:ℤ) % 3 = 2) ∧ Adm w (istep true (x:ℤ))
          exact ⟨fun _ => by omega, by rw [e]; exact ha⟩
        · show endpt w (istep true (x:ℤ)) = y
          rw [e]; exact he

/-- **Corollary (n-1a7702136a §2).** On a −8 cell with ternary depth beyond the clock,
if −8 has no heavy admissible inverse word of length ≤ clock B, the B arm of
`pairSearch` is false. -/
theorem search_false {B Q m H : ℕ} (hB : B + 8 = 3^Q * m) (hm : 0 < m)
    (hH : 2^22 * 3^(clock B) * 2^(clock B) < 2^H) (hHB : 2^H ≤ B) (hQ : clock B < Q)
    (noHeavy : ∀ w : List Bool, w.length ≤ clock B → Adm w (-8) →
      ¬ 3^(w.count true) > 196609 * 2^w.length) :
    search B (clock B) B = false := by
  by_contra hs0
  have hs : search B (clock B) B = true := by simpa using hs0
  obtain ⟨y, l, _, fee, hl, orb⟩ := (search_iff _ _ _).mp hs
  obtain ⟨w, wl, wa, we⟩ := word_of_orbit y l B orb
  have hal : w.count true ≤ l := by rw [← wl]; exact List.count_le_length ..
  have haQ : w.count true < Q := by omega
  obtain ⟨madm, mend⟩ := mirror hB hm w haQ
  have adm8 := madm.mp wa
  have nb := neg_bound w (-8) (by norm_num) adm8
  have nh := noHeavy w (by omega) adm8
  rw [wl] at nb nh mend
  rw [we] at mend
  generalize ha : w.count true = a at hal haQ mend nh
  -- abbreviations
  have hAX : 3^a * (3^(Q-a) * m) = B + 8 := by
    rw [hB, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' haQ.le]
  have hlt : 3^a + 1 ≤ 196609 * 2^l := by
    have hle : 3^a ≤ 196609 * 2^l := not_lt.mp nh
    have hne : 3^a ≠ 196609 * 2^l := by
      cases l with
      | zero =>
        have : a = 0 := by omega
        subst this; norm_num
      | succ l =>
        intro heq
        have o : Odd (3^a) := Odd.pow (by decide)
        rw [heq, pow_succ] at o
        exact absurd o (by rw [Nat.not_odd_iff_even]; exact ⟨196609 * 2^l, by ring⟩)
    exact Nat.lt_of_le_of_ne hle hne
  -- lower bound on X = 3^(Q-a) m
  have big : 2^22 * 3^a * 2^l < 3^a * (3^(Q-a) * m) := by
    have c1 : 3^a ≤ 3^(clock B) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c2 : 2^l ≤ 2^(clock B) := Nat.pow_le_pow_right (by norm_num) hl
    calc 2^22 * 3^a * 2^l ≤ 2^22 * 3^(clock B) * 2^(clock B) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ c1) c2
      _ < 2^H := hH
      _ ≤ B := hHB
      _ < _ := by rw [hAX]; omega
  have bigX : 2^22 * 2^l < 3^(Q-a) * m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3^a)
    calc 3^a * (2^22 * 2^l) = 2^22 * 3^a * 2^l := by ring
      _ < _ := big
  -- upper bound on X from the fee
  have mul1 : (3^a + 1) * (3^(Q-a) * m) ≤ 196609 * 2^l * (3^(Q-a) * m) :=
    Nat.mul_le_mul_right _ hlt
  have fz : (196609:ℤ) * y ≤ B := by exact_mod_cast fee
  have mulz : ((3:ℤ)^a + 1) * (3^(Q-a) * m) ≤ 196609 * 2^l * (3^(Q-a) * m) := by
    exact_mod_cast mul1
  have axz : (3:ℤ)^a * (3^(Q-a) * m) = B + 8 := by exact_mod_cast hAX
  have bxz : (2:ℤ)^22 * 2^l < 3^(Q-a) * m := by exact_mod_cast bigX
  have : (y:ℤ) ≥ 2^l * 3^(Q-a) * m - 8 * 2^l := by linarith
  have p : (0:ℤ) < 2^l := by positivity
  linarith

end CollatzConjecture.TriplingMinusEightMirror
