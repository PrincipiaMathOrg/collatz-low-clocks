import Collatz.Community.Ledger.Row314RepriceLower

namespace CollatzConjecture.Row314DirectSeedTernary

open Row314RepriceLower (DirectImages)

/-- Obstruction: if the stride carries the full ternary factor `3^s` but the
seed offset `a + 17` does not, no point of the ray reaches `3^s ∣ y + 17`. -/
private theorem obstructed {a b s t : ℕ} (hstride : (3 : ℕ) ^ s ∣ b)
    (hblock : ¬ (3 : ℕ) ^ s ∣ a + 17) (h : (3 : ℕ) ^ s ∣ a + b * t + 17) : False := by
  have split : (a + 17) + b * t = a + b * t + 17 := by ring
  rw [← split] at h
  exact hblock ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hstride t)).mpr h)

/-- Hensel step in digit form: for every `k` some shift `t` makes
`3^k ∣ A + 2^e * t`, since `gcd (2^e) 3 = 1`. -/
private theorem exists_add_mul_dvd (A e : ℕ) :
    ∀ k : ℕ, ∃ t : ℕ, (3 : ℕ) ^ k ∣ A + (2 ^ e) * t := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨q, hq⟩ := ht
    have h2mod : (2 : ℕ) ^ e % 3 ≠ 0 := by
      intro hzero
      have hdvd : (3 : ℕ) ∣ 2 ^ e := Nat.dvd_of_mod_eq_zero hzero
      have hcop : Nat.Coprime (2 ^ e) 3 :=
        Nat.Coprime.pow_left e (by decide : Nat.Coprime 2 3)
      have hgcd : Nat.gcd (2 ^ e) 3 = 1 := hcop
      have hd1 : (3 : ℕ) ∣ 1 := hgcd ▸ Nat.dvd_gcd hdvd (dvd_refl 3)
      norm_num at hd1
    have hq3 : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hu3 : (2 : ℕ) ^ e % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hu : (2 : ℕ) ^ e % 3 = 1 ∨ (2 : ℕ) ^ e % 3 = 2 := by omega
    have key : ∀ j : ℕ, (q + (2 ^ e) * j) % 3 = 0 → (3 : ℕ) ^ (k + 1) ∣ A + (2 ^ e) * (t + (3 ^ k) * j) := by
      intro j hj
      have hsum : A + (2 ^ e) * (t + (3 ^ k) * j) = (3 ^ k) * (q + (2 ^ e) * j) := by
        have e1 : A + (2 ^ e) * (t + (3 ^ k) * j) =
            (A + (2 ^ e) * t) + (3 ^ k) * ((2 ^ e) * j) := by ring
        rw [e1, hq]
        ring
      rw [hsum, pow_succ]
      have hdvd3 : (3 : ℕ) ∣ q + (2 ^ e) * j := Nat.dvd_of_mod_eq_zero hj
      obtain ⟨w, hw⟩ := hdvd3
      exact ⟨w, by rw [hw]; ring⟩
    rcases hu with hu1 | hu2
    · refine ⟨t + (3 ^ k) * ((3 - q % 3) % 3), key _ ?_⟩
      rw [Nat.add_mod, Nat.mul_mod, hu1, Nat.mod_mod]
      omega
    · refine ⟨t + (3 ^ k) * (q % 3), key _ ?_⟩
      rw [Nat.add_mod, Nat.mul_mod, hu2, Nat.mod_mod]
      omega

/-- General ternary boundary criterion for a ray `y = a + (2^e * 3^s) * t`:
boundary heights `3^(9+7m)` are reachable for every `m` iff the seed already
carries `3^s ∣ a + 17`. -/
theorem ternary_boundary_possible_iff {a e s : ℕ} :
    (∀ m : ℕ, ∃ t : ℕ, (3 : ℕ) ^ (9 + 7 * m) ∣ (a + 17) + (2 ^ e * 3 ^ s) * t) ↔
      (3 : ℕ) ^ s ∣ a + 17 := by
  constructor
  · intro h
    by_contra hblock
    obtain ⟨t, ht⟩ := h s
    have hge : (3 : ℕ) ^ s ∣ (3 : ℕ) ^ (9 + 7 * s) :=
      Nat.pow_dvd_pow 3 (by omega)
    have h1 : (3 : ℕ) ^ s ∣ (a + 17) + (2 ^ e * 3 ^ s) * t := dvd_trans hge ht
    have h2 : (3 : ℕ) ^ s ∣ a + (2 ^ e * 3 ^ s) * t + 17 := by
      have split : (a + 17) + (2 ^ e * 3 ^ s) * t = a + (2 ^ e * 3 ^ s) * t + 17 := by ring
      rw [split] at h1
      exact h1
    exact obstructed (dvd_mul_left _ _) hblock h2
  · intro hseed m
    by_cases hle : 9 + 7 * m ≤ s
    · exact ⟨0, by
        simpa using dvd_trans (Nat.pow_dvd_pow 3 hle) hseed⟩
    · obtain ⟨A, hA⟩ := hseed
      obtain ⟨t, ht⟩ := exists_add_mul_dvd A e (9 + 7 * m - s)
      obtain ⟨w, hw⟩ := ht
      refine ⟨t, ?_⟩
      have hfactor : (3 : ℕ) ^ (9 + 7 * m) = (3 : ℕ) ^ s * (3 : ℕ) ^ (9 + 7 * m - s) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have hsum : (a + 17) + (2 ^ e * 3 ^ s) * t =
          (3 : ℕ) ^ s * (A + (2 ^ e) * t) := by
        rw [hA]
        ring
      rw [hfactor, hsum, hw]
      exact ⟨w, by ring⟩

/-- Obstructed rays: if `¬ 3^s ∣ a + 17` (deficit at least one), no height
`9 + 7m ≥ s` is reachable anywhere on the ray. -/
theorem obstructed_boundary {a e s t m : ℕ} (hblock : ¬ (3 : ℕ) ^ s ∣ a + 17)
    (hge : s ≤ 9 + 7 * m) : ¬ (3 : ℕ) ^ (9 + 7 * m) ∣ (a + 17) + (2 ^ e * 3 ^ s) * t := by
  intro h
  have h1 : (3 : ℕ) ^ s ∣ (a + 17) + (2 ^ e * 3 ^ s) * t :=
    dvd_trans (Nat.pow_dvd_pow 3 hge) h
  have split : (a + 17) + (2 ^ e * 3 ^ s) * t = a + (2 ^ e * 3 ^ s) * t + 17 := by ring
  rw [split] at h1
  exact obstructed (dvd_mul_left _ _) hblock h1

/-- The 44 landed `DirectImages` rays as `(index, a, e, s)` with slope `2^e * 3^s`,
transcribed from `Collatz/Community/Ledger/Row314RepriceLower.lean`. -/
def rayData : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 169400530, 16, 7),
  (1, 217176274, 16, 7),
  (2, 301156498, 20, 5),
  (3, 386091154, 20, 5),
  (4, 5086988434, 29, 2),
  (5, 5144340754, 17, 9),
  (6, 23149533394, 16, 11),
  (7, 41154726034, 20, 9),
  (8, 94931992018, 33, 2),
  (9, 136744552594, 33, 2),
  (10, 154156157074, 33, 2),
  (11, 161728380370, 34, 2),
  (12, 173067324562, 27, 6),
  (13, 200822465746, 31, 4),
  (14, 280554874066, 31, 4),
  (15, 357017716882, 35, 2),
  (16, 498764220562, 35, 2),
  (17, 1112012375698, 25, 9),
  (18, 1387729143442, 29, 7),
  (19, 1451960903314, 34, 4),
  (20, 1471344879250, 34, 4),
  (21, 1625963701906, 34, 4),
  (22, 1761198548626, 34, 4),
  (23, 1779108038290, 29, 7),
  (24, 1779342873490, 34, 4),
  (25, 2089820169874, 34, 4),
  (26, 2225055016594, 34, 4),
  (27, 2379673839250, 34, 4),
  (28, 2399057815186, 34, 4),
  (29, 5004055690642, 24, 11),
  (30, 6005282197906, 31, 7),
  (31, 6244781145490, 28, 9),
  (32, 6728384849554, 34, 5),
  (33, 7346860140178, 34, 5),
  (34, 7482094986898, 34, 5),
  (35, 8005986172306, 28, 9),
  (36, 8100570277522, 34, 5),
  (37, 8896099005586, 28, 9),
  (38, 11101833147538, 32, 7),
  (39, 14232864306322, 32, 7),
  (40, 27023769890578, 30, 9),
  (41, 189640977565330, 29, 11),
  (42, 853384399043986, 28, 13),
  (43, 1517127820522642, 32, 11),
]

/-- Exactly nine of the 44 direct seeds pass the ternary test `3^s ∣ a + 17`:
seeds 4, 8, 9, 10, 11, 15, 16, 19, 25. The other 35 fail, i.e. have deficit
`s - v3 (a + 17) ≥ 1` (in fact between 1 and 11). Kernel-checked by `decide`. -/
theorem rayData_nine_seeds :
    (rayData.filter fun p => (3 : ℕ) ^ p.2.2.2 ∣ p.2.1 + 17).map Prod.fst =
      [4, 8, 9, 10, 11, 15, 16, 19, 25] := by
  decide

/-- Every landed direct image lies on exactly its transcribed ray. -/
theorem directImages_mem_rayData {y : ℕ} (h : DirectImages y) :
    ∃ i a e s t : ℕ, (i, a, e, s) ∈ rayData ∧ y = a + (2 ^ e * 3 ^ s) * t := by
  cases h with
  | ray0 t => exact ⟨0, 169400530, 16, 7, t, by decide,
      by rw [show (2 : ℕ) ^ 16 * 3 ^ 7 = 143327232 from by decide]⟩
  | ray1 t => exact ⟨1, 217176274, 16, 7, t, by decide,
      by rw [show (2 : ℕ) ^ 16 * 3 ^ 7 = 143327232 from by decide]⟩
  | ray2 t => exact ⟨2, 301156498, 20, 5, t, by decide,
      by rw [show (2 : ℕ) ^ 20 * 3 ^ 5 = 254803968 from by decide]⟩
  | ray3 t => exact ⟨3, 386091154, 20, 5, t, by decide,
      by rw [show (2 : ℕ) ^ 20 * 3 ^ 5 = 254803968 from by decide]⟩
  | ray4 t => exact ⟨4, 5086988434, 29, 2, t, by decide,
      by rw [show (2 : ℕ) ^ 29 * 3 ^ 2 = 4831838208 from by decide]⟩
  | ray5 t => exact ⟨5, 5144340754, 17, 9, t, by decide,
      by rw [show (2 : ℕ) ^ 17 * 3 ^ 9 = 2579890176 from by decide]⟩
  | ray6 t => exact ⟨6, 23149533394, 16, 11, t, by decide,
      by rw [show (2 : ℕ) ^ 16 * 3 ^ 11 = 11609505792 from by decide]⟩
  | ray7 t => exact ⟨7, 41154726034, 20, 9, t, by decide,
      by rw [show (2 : ℕ) ^ 20 * 3 ^ 9 = 20639121408 from by decide]⟩
  | ray8 t => exact ⟨8, 94931992018, 33, 2, t, by decide,
      by rw [show (2 : ℕ) ^ 33 * 3 ^ 2 = 77309411328 from by decide]⟩
  | ray9 t => exact ⟨9, 136744552594, 33, 2, t, by decide,
      by rw [show (2 : ℕ) ^ 33 * 3 ^ 2 = 77309411328 from by decide]⟩
  | ray10 t => exact ⟨10, 154156157074, 33, 2, t, by decide,
      by rw [show (2 : ℕ) ^ 33 * 3 ^ 2 = 77309411328 from by decide]⟩
  | ray11 t => exact ⟨11, 161728380370, 34, 2, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 2 = 154618822656 from by decide]⟩
  | ray12 t => exact ⟨12, 173067324562, 27, 6, t, by decide,
      by rw [show (2 : ℕ) ^ 27 * 3 ^ 6 = 97844723712 from by decide]⟩
  | ray13 t => exact ⟨13, 200822465746, 31, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 31 * 3 ^ 4 = 173946175488 from by decide]⟩
  | ray14 t => exact ⟨14, 280554874066, 31, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 31 * 3 ^ 4 = 173946175488 from by decide]⟩
  | ray15 t => exact ⟨15, 357017716882, 35, 2, t, by decide,
      by rw [show (2 : ℕ) ^ 35 * 3 ^ 2 = 309237645312 from by decide]⟩
  | ray16 t => exact ⟨16, 498764220562, 35, 2, t, by decide,
      by rw [show (2 : ℕ) ^ 35 * 3 ^ 2 = 309237645312 from by decide]⟩
  | ray17 t => exact ⟨17, 1112012375698, 25, 9, t, by decide,
      by rw [show (2 : ℕ) ^ 25 * 3 ^ 9 = 660451885056 from by decide]⟩
  | ray18 t => exact ⟨18, 1387729143442, 29, 7, t, by decide,
      by rw [show (2 : ℕ) ^ 29 * 3 ^ 7 = 1174136684544 from by decide]⟩
  | ray19 t => exact ⟨19, 1451960903314, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray20 t => exact ⟨20, 1471344879250, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray21 t => exact ⟨21, 1625963701906, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray22 t => exact ⟨22, 1761198548626, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray23 t => exact ⟨23, 1779108038290, 29, 7, t, by decide,
      by rw [show (2 : ℕ) ^ 29 * 3 ^ 7 = 1174136684544 from by decide]⟩
  | ray24 t => exact ⟨24, 1779342873490, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray25 t => exact ⟨25, 2089820169874, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray26 t => exact ⟨26, 2225055016594, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray27 t => exact ⟨27, 2379673839250, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray28 t => exact ⟨28, 2399057815186, 34, 4, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 4 = 1391569403904 from by decide]⟩
  | ray29 t => exact ⟨29, 5004055690642, 24, 11, t, by decide,
      by rw [show (2 : ℕ) ^ 24 * 3 ^ 11 = 2972033482752 from by decide]⟩
  | ray30 t => exact ⟨30, 6005282197906, 31, 7, t, by decide,
      by rw [show (2 : ℕ) ^ 31 * 3 ^ 7 = 4696546738176 from by decide]⟩
  | ray31 t => exact ⟨31, 6244781145490, 28, 9, t, by decide,
      by rw [show (2 : ℕ) ^ 28 * 3 ^ 9 = 5283615080448 from by decide]⟩
  | ray32 t => exact ⟨32, 6728384849554, 34, 5, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 5 = 4174708211712 from by decide]⟩
  | ray33 t => exact ⟨33, 7346860140178, 34, 5, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 5 = 4174708211712 from by decide]⟩
  | ray34 t => exact ⟨34, 7482094986898, 34, 5, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 5 = 4174708211712 from by decide]⟩
  | ray35 t => exact ⟨35, 8005986172306, 28, 9, t, by decide,
      by rw [show (2 : ℕ) ^ 28 * 3 ^ 9 = 5283615080448 from by decide]⟩
  | ray36 t => exact ⟨36, 8100570277522, 34, 5, t, by decide,
      by rw [show (2 : ℕ) ^ 34 * 3 ^ 5 = 4174708211712 from by decide]⟩
  | ray37 t => exact ⟨37, 8896099005586, 28, 9, t, by decide,
      by rw [show (2 : ℕ) ^ 28 * 3 ^ 9 = 5283615080448 from by decide]⟩
  | ray38 t => exact ⟨38, 11101833147538, 32, 7, t, by decide,
      by rw [show (2 : ℕ) ^ 32 * 3 ^ 7 = 9393093476352 from by decide]⟩
  | ray39 t => exact ⟨39, 14232864306322, 32, 7, t, by decide,
      by rw [show (2 : ℕ) ^ 32 * 3 ^ 7 = 9393093476352 from by decide]⟩
  | ray40 t => exact ⟨40, 27023769890578, 30, 9, t, by decide,
      by rw [show (2 : ℕ) ^ 30 * 3 ^ 9 = 21134460321792 from by decide]⟩
  | ray41 t => exact ⟨41, 189640977565330, 29, 11, t, by decide,
      by rw [show (2 : ℕ) ^ 29 * 3 ^ 11 = 95105071448064 from by decide]⟩
  | ray42 t => exact ⟨42, 853384399043986, 28, 13, t, by decide,
      by rw [show (2 : ℕ) ^ 28 * 3 ^ 13 = 427972821516288 from by decide]⟩
  | ray43 t => exact ⟨43, 1517127820522642, 32, 11, t, by decide,
      by rw [show (2 : ℕ) ^ 32 * 3 ^ 11 = 760840571584512 from by decide]⟩

/-- Classification of every direct ray by the ternary criterion. -/
theorem directImages_ternary {y : ℕ} (h : DirectImages y) :
    ∃ a e s t : ℕ, y = a + (2 ^ e * 3 ^ s) * t ∧
      ((((3 : ℕ) ^ s ∣ a + 17) ∧
        (∀ m : ℕ, ∃ t' : ℕ, (3 : ℕ) ^ (9 + 7 * m) ∣ (a + 17) + (2 ^ e * 3 ^ s) * t')) ∨
      ((¬ (3 : ℕ) ^ s ∣ a + 17) ∧
        (∀ t' m : ℕ, s ≤ 9 + 7 * m →
          ¬ (3 : ℕ) ^ (9 + 7 * m) ∣ (a + 17) + (2 ^ e * 3 ^ s) * t'))) := by
  obtain ⟨i, a, e, s, t, _, hy⟩ := directImages_mem_rayData h
  refine ⟨a, e, s, t, hy, ?_⟩
  by_cases hseed : (3 : ℕ) ^ s ∣ a + 17
  · exact Or.inl ⟨hseed, (ternary_boundary_possible_iff).mpr hseed⟩
  · exact Or.inr ⟨hseed, fun t' m hm => obstructed_boundary hseed hm⟩

end CollatzConjecture.Row314DirectSeedTernary
