import Collatz.Ledger.MixedResiduesMore

/-!
# Height-one seed `C(p)`: the two orbit contacts and the residue class (note n-a532506d47)

For every `p` (shortcut map `T`), with `C(p) = 130655890 + 20639121408 p` (slope `2^20·3^9`)
and the helper `H(p) = 35237302066 + 5566277615616 p` (slope `2^36·3^4`):

* `T C = T^17 H = 65327945 + 10319560704 p`;
* `T^2 (9C − 1) = T^18 (9H − 1) = 881927257 + 139314069504 p`;
* `C(p) ≡ 1 (mod 9)`, `C(p) ≡ 82 (mod 288)`, and `h = (C − 82)/288 = 453666 + 2^15·3^7 p`,
  so `h ≡ 27682 (mod 32768)` for every `p` (in particular on `p ≡ 12480 mod 177147`).

Consequently every shortcut-invariant label agrees on `C` and `H`, and on `9C − 1` and `9H − 1`.
The Shield / audit / Live / Paid certification from the book catalogues is not claimed here.
-/

namespace CollatzConjecture.HeightOneSeedContacts

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- The height-one seed. -/
def C (p : ℕ) : ℕ := 130655890 + 20639121408 * p
/-- Its helper. -/
def H (p : ℕ) : ℕ := 35237302066 + 5566277615616 * p

theorem slopes : (20639121408 : ℕ) = 2 ^ 20 * 3 ^ 9 ∧ (5566277615616 : ℕ) = 2 ^ 36 * 3 ^ 4 := by
  norm_num

theorem contacts (p : ℕ) :
    (shortcutStep^[1] (C p) = 65327945 + 10319560704 * p ∧
      shortcutStep^[17] (H p) = 65327945 + 10319560704 * p) ∧
    (shortcutStep^[2] (9 * C p - 1) = 881927257 + 139314069504 * p ∧
      shortcutStep^[18] (9 * H p - 1) = 881927257 + 139314069504 * p) := by
  unfold C H
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show 130655890 + 20639121408 * p = 130655890 + 2 ^ 1 * (10319560704 * p) by ring]
    exact reach (by decide) (by decide) p
  · rw [show 35237302066 + 5566277615616 * p = 35237302066 + 2 ^ 17 * (42467328 * p) by ring]
    exact reach (by decide) (by decide) p
  · rw [show 9 * (130655890 + 20639121408 * p) - 1 = 1175903009 + 2 ^ 2 * (46438023168 * p) by
      omega]
    exact reach (by decide) (by decide) p
  · rw [show 9 * (35237302066 + 5566277615616 * p) - 1 =
      317135718593 + 2 ^ 18 * (191102976 * p) by omega]
    exact reach (by decide) (by decide) p

theorem paid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (p : ℕ) :
    (P (C p) ↔ P (H p)) ∧ (P (9 * C p - 1) ↔ P (9 * H p - 1)) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := contacts p
  constructor
  · rw [inv_iter hp 1 (C p), inv_iter hp 17 (H p), h1, h2]
  · rw [inv_iter hp 2 (9 * C p - 1), inv_iter hp 18 (9 * H p - 1), h3, h4]

theorem residues (p : ℕ) :
    C p % 9 = 1 ∧ C p % 288 = 82 ∧ (C p - 82) / 288 = 453666 + 71663616 * p ∧
      (C p - 82) / 288 % 32768 = 27682 := by
  unfold C
  omega

end CollatzConjecture.HeightOneSeedContacts
