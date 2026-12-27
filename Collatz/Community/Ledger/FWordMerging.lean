import Collatz.Community.Ledger.ParityCylinder

/-! F-word merging for zero-sleeve clearing (n-11be9b619e, secs 1-3; after Kelvin n-9e02285d86).

Words are `Fin t → Fin 2` (0 = even step). `F` adds `2^t` when a 0 is appended at
position `t` and triples when a 1 is appended. The 2-adic point `x_l = 3^-l - 1` is
modelled modulo `2^K` by any natural `x` with `3^l (x+1) ≡ 1 [MOD 2^K]`. -/

namespace CollatzConjecture.FWordMerging
open ParityCylinder

/-- The F functional. -/
def F : (t : ℕ) → (Fin t → Fin 2) → ℕ
  | 0, _ => 0
  | t + 1, w => if w (Fin.last t) = 0 then F t (Fin.init w) + 2 ^ t else 3 * F t (Fin.init w)

/-- Number of odd letters. -/
def ones : (t : ℕ) → (Fin t → Fin 2) → ℕ
  | 0, _ => 0
  | t + 1, w => ones t (Fin.init w) + if w (Fin.last t) = 0 then 0 else 1

lemma init_code (t x : ℕ) : Fin.init (parityCode (t + 1) x) = parityCode t x := rfl

/-- `2^t (T^t x + 1) = 3^o (x+1) + F(w)` for the parity word `w` of `x`. -/
theorem identity (t x : ℕ) :
    2 ^ t * (shortcutStep^[t] x + 1) =
      3 ^ ones t (parityCode t x) * (x + 1) + F t (parityCode t x) := by
  induction t with
  | zero => simp [F, ones]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.even_or_odd (shortcutStep^[t] x) with he | ho
    · have hl : parityCode (t + 1) x (Fin.last t) = 0 :=
        Fin.ext (by show shortcutStep^[t] x % 2 = 0; exact Nat.even_iff.mp he)
      simp only [F, ones, hl, ↓reduceIte, init_code, add_zero]
      have hs : shortcutStep (shortcutStep^[t] x) = shortcutStep^[t] x / 2 :=
        if_pos he
      rw [hs]
      obtain ⟨k, hk⟩ := he
      rw [hk] at ih ⊢
      rw [show (k + k) / 2 = k by omega, pow_succ]
      nlinarith [ih]
    · have hl : parityCode (t + 1) x (Fin.last t) ≠ 0 := fun h => by
        have := congrArg Fin.val h
        change shortcutStep^[t] x % 2 = 0 at this
        exact Nat.not_even_iff_odd.mpr ho (Nat.even_iff.mpr this)
      simp only [F, ones, hl, ↓reduceIte, init_code]
      have hs : shortcutStep (shortcutStep^[t] x) = (3 * shortcutStep^[t] x + 1) / 2 :=
        if_neg (Nat.not_even_iff_odd.mpr ho)
      rw [hs]
      obtain ⟨k, hk⟩ := ho
      rw [hk] at ih ⊢
      rw [show (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 by omega, pow_succ, pow_succ]
      nlinarith [ih]

lemma key (t l y : ℕ) (hl : ones t (parityCode t y) ≤ l) :
    2 ^ t ∣ 3 ^ l * (y + 1) + F t (parityCode t y) * 3 ^ (l - ones t (parityCode t y)) := by
  refine ⟨3 ^ (l - ones t (parityCode t y)) * (shortcutStep^[t] y + 1), ?_⟩
  have h := congrArg (· * 3 ^ (l - ones t (parityCode t y))) (identity t y)
  rw [show 3 ^ l = 3 ^ ones t (parityCode t y) * 3 ^ (l - ones t (parityCode t y)) by
    rw [← pow_add]; congr 1; omega]
  nlinarith [h]

lemma cop (t l : ℕ) : Nat.gcd (2 ^ t) (3 ^ l) = 1 :=
  Nat.Coprime.pow t l (by norm_num)

/-- Realizability: `w` (with `o ≤ l` ones) is the length-`t` parity prefix of `x_l`
iff `2^t ∣ 1 + F(w) 3^(l-o)`. -/
theorem realize {t l x : ℕ} (w : Fin t → Fin 2) (ho : ones t w ≤ l)
    (hx : 3 ^ l * (x + 1) ≡ 1 [MOD 2 ^ t]) :
    parityCode t x = w ↔ 2 ^ t ∣ 1 + F t w * 3 ^ (l - ones t w) := by
  constructor
  · rintro rfl
    have k := (Nat.modEq_zero_iff_dvd.mpr (key t l x ho))
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right _ hx).symm.trans k)
  · intro h
    obtain ⟨r, hr⟩ := parityCode_residue_surjective t w
    simp only at hr
    have k := Nat.modEq_zero_iff_dvd.mpr (key t l r.val (hr ▸ ho))
    rw [hr] at k
    have h1 : 3 ^ l * (r.val + 1) ≡ 1 [MOD 2 ^ t] :=
      Nat.ModEq.add_right_cancel' _ (k.trans (Nat.modEq_zero_iff_dvd.mpr h).symm)
    have h2 := Nat.ModEq.add_right_cancel' 1
      (Nat.ModEq.cancel_left_of_coprime (cop t l) (h1.trans hx.symm))
    rw [← hr, ← parityCode_mod_pow t x, ← parityCode_mod_pow t r.val]
    exact congrArg _ h2.symm

/-- Merging: equal `F`, ones `o` and `o + d`: `w` is realized at `l` iff `w'` is at `l + d`. -/
theorem merge {t l d x x' : ℕ} (w w' : Fin t → Fin 2) (hF : F t w' = F t w)
    (hd : ones t w' = ones t w + d) (hl : ones t w ≤ l)
    (hx : 3 ^ l * (x + 1) ≡ 1 [MOD 2 ^ t]) (hx' : 3 ^ (l + d) * (x' + 1) ≡ 1 [MOD 2 ^ t]) :
    parityCode t x = w ↔ parityCode t x' = w' := by
  rw [realize w hl hx, realize w' (by omega) hx', hF, hd,
    show l + d - (ones t w + d) = l - ones t w by omega]

/-- The merged states agree modulo `2^(K-t)`: after `t` steps the two orbits coincide
2-adically, so all later parity letters (hence `n` and `h`) agree. -/
theorem state_merge {t K l d x x' : ℕ} (w w' : Fin t → Fin 2) (hF : F t w' = F t w)
    (hd : ones t w' = ones t w + d) (hl : ones t w ≤ l) (htK : t ≤ K)
    (hx : 3 ^ l * (x + 1) ≡ 1 [MOD 2 ^ K]) (hx' : 3 ^ (l + d) * (x' + 1) ≡ 1 [MOD 2 ^ K])
    (hw : parityCode t x = w) :
    parityCode t x' = w' ∧ shortcutStep^[t] x ≡ shortcutStep^[t] x' [MOD 2 ^ (K - t)] := by
  have dv : 2 ^ t ∣ 2 ^ K := pow_dvd_pow 2 htK
  have hw' := (merge w w' hF hd hl (hx.of_dvd dv) (hx'.of_dvd dv)).mp hw
  refine ⟨hw', ?_⟩
  subst hw hw'
  have i1 := identity t x
  have i2 := identity t x'
  set o := ones t (parityCode t x)
  set e := 3 ^ (l - o)
  have p1 : 3 ^ l = 3 ^ o * e := by rw [← pow_add]; congr 1; omega
  have p2 : 3 ^ (l + d) = 3 ^ (o + d) * e := by rw [← pow_add]; congr 1; omega
  have a1 : 2 ^ t * (e * (shortcutStep^[t] x + 1)) = 3 ^ l * (x + 1) + F t (parityCode t x) * e := by
    rw [p1]; nlinarith [i1]
  have a2 : 2 ^ t * (e * (shortcutStep^[t] x' + 1)) =
      3 ^ (l + d) * (x' + 1) + F t (parityCode t x) * e := by
    rw [p2, ← hF, ← hd]; nlinarith [i2]
  have m : 2 ^ t * (e * (shortcutStep^[t] x + 1)) ≡ 2 ^ t * (e * (shortcutStep^[t] x' + 1))
      [MOD 2 ^ t * 2 ^ (K - t)] := by
    rw [← pow_add, show t + (K - t) = K by omega, a1, a2]
    exact Nat.ModEq.add_right _ (hx.trans hx'.symm)
  have m2 := Nat.ModEq.mul_left_cancel' (by positivity) m
  exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime (cop _ _) m2)

end CollatzConjecture.FWordMerging
