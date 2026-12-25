import Mathlib
import Collatz.Community.Ledger.TrivialCycleLadder

/-!
# The failed-helper Profile214 progression is one same-cofactor tower comparison

Part think-2ba7c550b3be. With `T = shortcutStep`, `B = 47019283786 + 61917364224 t` (the
failed-price progression of `CofactorOriginalShares`) and `q = 538093 + 708588 t`:

* `B_orbit`: `T^[18] B = 3^13 q - 1`.
* `C_orbit`: `T^[18] (9 B - 1) = 3^10 q - 1`, through `m = 11664 q - 1 = T^[14] (9 B - 1)`.
* `callback_iff`: for shortcut-invariant `P`, `(P B ↔ P (9 B - 1)) ↔ (P (3^13 q - 1) ↔ P (3^10 q - 1))`.
* `secondary_iff`: the comparison left after the row-189 purchase,
  `P m ↔ P (16 m - 1)`, is `P (3^10 q - 1) ↔ P (3^4 m - 1)`, and `P m ↔ P (9 B - 1)`.

These are exact identities. They prove no comparison: they state the whole callback on the
progression as the tower comparison of grades 13 and 10 at the cofactor `q`.
-/

namespace CollatzConjecture.FailedHelperTowerForm

open Function

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem se (k x : ℕ) (h : x = 2 * k) : shortcutStep x = k := by
  subst h; rw [step_def, if_pos (by rw [Nat.even_iff]; omega)]; omega

private theorem so (k x : ℕ) (h : x = 2 * k + 1) : shortcutStep x = 3 * k + 2 := by
  subst h; rw [step_def, if_neg (by rw [Nat.even_iff]; omega)]; omega

/-- The odd tower: `T^[k] (2^k y - 1) = 3^k y - 1` for `y > 0`. -/
theorem tower : ∀ (k y : ℕ), 0 < y → shortcutStep^[k] (2 ^ k * y - 1) = 3 ^ k * y - 1
  | 0, y, _ => by simp
  | k + 1, y, hy => by
    rw [Function.iterate_succ_apply]
    have hpos : 0 < 2 ^ k * y := Nat.mul_pos (by positivity) hy
    have hZ : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by ring
    have e1 : shortcutStep (2 ^ (k + 1) * y - 1) = 2 ^ k * (3 * y) - 1 := by
      have h2 : 2 ^ (k + 1) * y - 1 = 2 * (2 ^ k * y - 1) + 1 := by omega
      rw [h2, so (2 ^ k * y - 1) _ rfl, show 2 ^ k * (3 * y) = 3 * (2 ^ k * y) by ring]
      omega
    rw [e1, tower k (3 * y) (by omega)]
    congr 1; ring

theorem B_nine (t : ℕ) :
    shortcutStep^[9] (47019283786 + 61917364224 * t) = 22315792895 + 29386561536 * t := by
  have h1 : shortcutStep (47019283786 + 61917364224 * t) = 23509641893 + 30958682112 * t :=
    se (23509641893 + 30958682112 * t) _ (by ring)
  have h2 : shortcutStep (23509641893 + 30958682112 * t) = 35264462840 + 46438023168 * t := by
    rw [so (11754820946 + 15479341056 * t) (23509641893 + 30958682112 * t) (by ring)]; ring
  have h3 : shortcutStep (35264462840 + 46438023168 * t) = 17632231420 + 23219011584 * t :=
    se (17632231420 + 23219011584 * t) _ (by ring)
  have h4 : shortcutStep (17632231420 + 23219011584 * t) = 8816115710 + 11609505792 * t :=
    se (8816115710 + 11609505792 * t) _ (by ring)
  have h5 : shortcutStep (8816115710 + 11609505792 * t) = 4408057855 + 5804752896 * t :=
    se (4408057855 + 5804752896 * t) _ (by ring)
  have h6 : shortcutStep (4408057855 + 5804752896 * t) = 6612086783 + 8707129344 * t := by
    rw [so (2204028927 + 2902376448 * t) (4408057855 + 5804752896 * t) (by ring)]; ring
  have h7 : shortcutStep (6612086783 + 8707129344 * t) = 9918130175 + 13060694016 * t := by
    rw [so (3306043391 + 4353564672 * t) (6612086783 + 8707129344 * t) (by ring)]; ring
  have h8 : shortcutStep (9918130175 + 13060694016 * t) = 14877195263 + 19591041024 * t := by
    rw [so (4959065087 + 6530347008 * t) (9918130175 + 13060694016 * t) (by ring)]; ring
  have h9 : shortcutStep (14877195263 + 19591041024 * t) = 22315792895 + 29386561536 * t := by
    rw [so (7438597631 + 9795520512 * t) (14877195263 + 19591041024 * t) (by ring)]; ring
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep ((47019283786 + 61917364224 * t)))))))))) = _
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem C_six (t : ℕ) :
    shortcutStep^[6] (423173554073 + 557256278016 * t) = 178526343125 + 235092492288 * t := by
  have h1 : shortcutStep (423173554073 + 557256278016 * t) = 634760331110 + 835884417024 * t := by
    rw [so (211586777036 + 278628139008 * t) (423173554073 + 557256278016 * t) (by ring)]; ring
  have h2 : shortcutStep (634760331110 + 835884417024 * t) = 317380165555 + 417942208512 * t :=
    se (317380165555 + 417942208512 * t) _ (by ring)
  have h3 : shortcutStep (317380165555 + 417942208512 * t) = 476070248333 + 626913312768 * t := by
    rw [so (158690082777 + 208971104256 * t) (317380165555 + 417942208512 * t) (by ring)]; ring
  have h4 : shortcutStep (476070248333 + 626913312768 * t) = 714105372500 + 940369969152 * t := by
    rw [so (238035124166 + 313456656384 * t) (476070248333 + 626913312768 * t) (by ring)]; ring
  have h5 : shortcutStep (714105372500 + 940369969152 * t) = 357052686250 + 470184984576 * t :=
    se (357052686250 + 470184984576 * t) _ (by ring)
  have h6 : shortcutStep (357052686250 + 470184984576 * t) = 178526343125 + 235092492288 * t :=
    se (178526343125 + 235092492288 * t) _ (by ring)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep ((423173554073 + 557256278016 * t))))))) = _
  rw [h1, h2, h3, h4, h5, h6]

theorem C_seven (t : ℕ) :
    shortcutStep^[7] (178526343125 + 235092492288 * t) = 4184211167 + 5509980288 * t := by
  have h1 : shortcutStep (178526343125 + 235092492288 * t) = 267789514688 + 352638738432 * t := by
    rw [so (89263171562 + 117546246144 * t) (178526343125 + 235092492288 * t) (by ring)]; ring
  have h2 : shortcutStep (267789514688 + 352638738432 * t) = 133894757344 + 176319369216 * t :=
    se (133894757344 + 176319369216 * t) _ (by ring)
  have h3 : shortcutStep (133894757344 + 176319369216 * t) = 66947378672 + 88159684608 * t :=
    se (66947378672 + 88159684608 * t) _ (by ring)
  have h4 : shortcutStep (66947378672 + 88159684608 * t) = 33473689336 + 44079842304 * t :=
    se (33473689336 + 44079842304 * t) _ (by ring)
  have h5 : shortcutStep (33473689336 + 44079842304 * t) = 16736844668 + 22039921152 * t :=
    se (16736844668 + 22039921152 * t) _ (by ring)
  have h6 : shortcutStep (16736844668 + 22039921152 * t) = 8368422334 + 11019960576 * t :=
    se (8368422334 + 11019960576 * t) _ (by ring)
  have h7 : shortcutStep (8368422334 + 11019960576 * t) = 4184211167 + 5509980288 * t :=
    se (4184211167 + 5509980288 * t) _ (by ring)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep ((178526343125 + 235092492288 * t)))))))) = _
  rw [h1, h2, h3, h4, h5, h6, h7]

theorem C_thirteen (t : ℕ) :
    shortcutStep^[13] (423173554073 + 557256278016 * t) = 4184211167 + 5509980288 * t := by
  rw [show 13 = 7 + 6 from rfl, Function.iterate_add_apply, C_six, C_seven]

theorem B_orbit (t : ℕ) :
    shortcutStep^[18] (47019283786 + 61917364224 * t) = 3 ^ 13 * (538093 + 708588 * t) - 1 := by
  rw [show 18 = 9 + 9 from rfl, Function.iterate_add_apply, B_nine]
  have e : 22315792895 + 29386561536 * t = 2 ^ 9 * (81 * (538093 + 708588 * t)) - 1 := by ring_nf; omega
  rw [e, tower 9 _ (by positivity)]; congr 1; ring

theorem C_fourteen (t : ℕ) :
    shortcutStep^[14] (9 * (47019283786 + 61917364224 * t) - 1) = 11664 * (538093 + 708588 * t) - 1 := by
  have e0 : 9 * (47019283786 + 61917364224 * t) - 1 = 423173554073 + 557256278016 * t := by omega
  rw [e0, show 14 = 1 + 13 from rfl, Function.iterate_add_apply, C_thirteen]
  have e : 4184211167 + 5509980288 * t = 2 ^ 1 * (3888 * (538093 + 708588 * t)) - 1 := by ring_nf; omega
  rw [e, tower 1 _ (by positivity)]; congr 1; ring

theorem m_tower (q : ℕ) (hq : 0 < q) : shortcutStep^[4] (11664 * q - 1) = 3 ^ 10 * q - 1 := by
  have e : 11664 * q - 1 = 2 ^ 4 * (729 * q) - 1 := by congr 1; ring
  rw [e, tower 4 _ (by positivity)]; congr 1; ring

theorem C_orbit (t : ℕ) :
    shortcutStep^[18] (9 * (47019283786 + 61917364224 * t) - 1) = 3 ^ 10 * (538093 + 708588 * t) - 1 := by
  rw [show 18 = 4 + 14 from rfl, Function.iterate_add_apply, C_fourteen, m_tower (538093 + 708588 * t) (by omega)]

/-- The whole callback on the failed-price progression is one same-cofactor tower comparison. -/
theorem callback_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (47019283786 + 61917364224 * t) ↔ P (9 * (47019283786 + 61917364224 * t) - 1)) ↔
      (P (3 ^ 13 * (538093 + 708588 * t) - 1) ↔ P (3 ^ 10 * (538093 + 708588 * t) - 1)) := by
  rw [TrivialCycleLadder.label_iterate hp 18 (47019283786 + 61917364224 * t), B_orbit,
    TrivialCycleLadder.label_iterate hp 18 (9 * (47019283786 + 61917364224 * t) - 1), C_orbit]

/-- The comparison left after the row-189 purchase, in tower form. -/
theorem secondary_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (11664 * (538093 + 708588 * t) - 1) ↔ P (9 * (47019283786 + 61917364224 * t) - 1)) ∧
    ((P (11664 * (538093 + 708588 * t) - 1) ↔ P (16 * (11664 * (538093 + 708588 * t) - 1) - 1)) ↔
      (P (3 ^ 10 * (538093 + 708588 * t) - 1) ↔
        P (3 ^ 4 * (11664 * (538093 + 708588 * t) - 1) - 1))) := by
  refine ⟨?_, ?_⟩
  · rw [TrivialCycleLadder.label_iterate hp 14 (9 * (47019283786 + 61917364224 * t) - 1), C_fourteen]
  · have hm : 0 < 11664 * (538093 + 708588 * t) - 1 := by omega
    rw [TrivialCycleLadder.label_iterate hp 4 (11664 * (538093 + 708588 * t) - 1),
      m_tower (538093 + 708588 * t) (by omega),
      TrivialCycleLadder.label_iterate hp 4 (16 * (11664 * (538093 + 708588 * t) - 1) - 1),
      show 16 * (11664 * (538093 + 708588 * t) - 1) - 1 =
        2 ^ 4 * (11664 * (538093 + 708588 * t) - 1) - 1 by norm_num,
      tower 4 _ hm]

end CollatzConjecture.FailedHelperTowerForm
