import Collatz.Community.Ledger.Row314MiddleCell15TwoHelper

/-!
# Cell 15, Kept class `q ≡ 322609177229 (mod 892616806656)`, subclass `k ≡ 9216 (mod 65536)`:
a closed two-helper chain

With `B(k) = 12178088662421887282 + 33695156183620386816 k` (that is `B 15 q` on this class) and
the helpers `D`, `E` of n-f662fa3440, put `k = 9216 + 65536 t`:

* `b t = 310546737476907906783538 + 2208245755649745670373376 t`,
* `d t = 4158690877089385945364987106666130 + 29571753202124135478115092375011328 t`,
* `e t = 5544921169452514593819983362602706 + 39429004269498847304153456500015104 t`.

Three exact contacts, for every `t` (`contacts`):
`T^59 d = b`, `T^3 (9b − 1) = T^64 (9e − 1)`, and the third one, not in the source note,
`T^105 (9d − 1) = T^107 e`. They close the chain
`P b ↔ P d ↔ P (9d − 1) ↔ P e ↔ P (9e − 1) ↔ P (9b − 1)`, so `buy` proves `Q P b` from `Below`
at any weight `W`, given only `W d < W b` and `W e < W b`. Those two weight comparisons (Shield of
`d`, `e` via the gates `b81_19[0]` / `b243_223[19]` and tickets) are explicit hypotheses here.
`residues` records the side conditions the landed Middle-weight comparison
(`Row314MiddleFull19.wlt`) consumes: `b ≡ 2098 (mod 2304)`, `d, e ≡ 82 (mod 576)`,
`d, e ≡ 1 (mod 9)`, and `2^30·d, 2^30·e < 2^65·b`.
-/

namespace CollatzConjecture.Cell15Subclass153Buy

open ThreeLowPairRank (Q)

set_option maxRecDepth 100000

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

private theorem label_of_meet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (h : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  rw [inv_iter hp i x, inv_iter hp j y, h]

/-- The caller on the subclass. -/
def b (t : ℕ) : ℕ := 310546737476907906783538 + 2208245755649745670373376 * t
/-- The first helper. -/
def d (t : ℕ) : ℕ := 4158690877089385945364987106666130 + 29571753202124135478115092375011328 * t
/-- The second helper. -/
def e (t : ℕ) : ℕ := 5544921169452514593819983362602706 + 39429004269498847304153456500015104 * t

theorem b_eq (t : ℕ) :
    b t = Original54Crossed.B 15 (322609177229 + 892616806656 * (9216 + 65536 * t)) := by
  show _ = 27154738 + 37748736 * (322609177229 + 892616806656 * (9216 + 65536 * t))
  unfold b; ring

private theorem lin (a c t : ℕ) (non : 0 < a) : 9 * (a + c * t) - 1 = (9 * a - 1) + (9 * c) * t := by
  rw [Nat.mul_add, ← Nat.mul_assoc]; omega

theorem contacts (t : ℕ) :
    shortcutStep^[59] (d t) = b t ∧
    shortcutStep^[3] (9 * b t - 1) = shortcutStep^[64] (9 * e t - 1) ∧
    shortcutStep^[105] (9 * d t - 1) = shortcutStep^[107] (e t) := by
  unfold b d e
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4158690877089385945364987106666130 + 29571753202124135478115092375011328 * t =
      4158690877089385945364987106666130 + 2 ^ 59 * (51298814505517056 * t) by ring]
    exact reach (by decide) (by decide) t
  · have x : shortcutStep^[3] (9 * (310546737476907906783538 + 2208245755649745670373376 * t) - 1) =
        3144285716953692556183322 + 22358488275953674912530432 * t := by
      rw [lin 310546737476907906783538 2208245755649745670373376 t (by norm_num),
        show 9 * 2208245755649745670373376 * t =
        2 ^ 3 * (2484276475105963879170048 * t) by ring]
      exact reach (by decide) (by decide) t
    have y : shortcutStep^[64]
        (9 * (5544921169452514593819983362602706 + 39429004269498847304153456500015104 * t) - 1) =
        3144285716953692556183322 + 22358488275953674912530432 * t := by
      rw [lin 5544921169452514593819983362602706 39429004269498847304153456500015104 t
        (by norm_num), show 9 * 39429004269498847304153456500015104 * t =
        2 ^ 64 * (19237055439568896 * t) by ring]
      exact reach (by decide) (by decide) t
    exact x.trans y.symm
  · have x : shortcutStep^[105]
        (9 * (4158690877089385945364987106666130 + 29571753202124135478115092375011328 * t) - 1) =
        2725875817223211936786170 + 19383245667680019896796723 * t := by
      rw [lin 4158690877089385945364987106666130 29571753202124135478115092375011328 t
        (by norm_num), show 9 * 29571753202124135478115092375011328 * t =
        2 ^ 105 * (6561 * t) by ring]
      exact reach (by decide) (by decide) t
    have y : shortcutStep^[107]
        (5544921169452514593819983362602706 + 39429004269498847304153456500015104 * t) =
        2725875817223211936786170 + 19383245667680019896796723 * t := by
      rw [show 5544921169452514593819983362602706 + 39429004269498847304153456500015104 * t =
        5544921169452514593819983362602706 + 2 ^ 107 * (243 * t) by ring]
      exact reach (by decide) (by decide) t
    exact x.trans y.symm

theorem residues (t : ℕ) :
    b t % 2304 = 2098 ∧ d t % 576 = 82 ∧ e t % 576 = 82 ∧ d t % 9 = 1 ∧ e t % 9 = 1 ∧
      1073741824 * d t < 36893488147419103232 * b t ∧
      1073741824 * e t < 36893488147419103232 * b t := by
  unfold b d e
  omega

/-- The closed two-helper chain: `Below` at any weight `W` plus `W d < W b`, `W e < W b`
pays the caller. -/
theorem buy {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (dlt : W (d t) < W (b t)) (elt : W (e t) < W (b t))
    (below : TriplingAgreementBelowWith W P (b t)) : Q P (b t) := by
  obtain ⟨h1, h2, h3⟩ := contacts t
  obtain ⟨-, -, -, dmod, emod, -, -⟩ := residues t
  have dpos : 0 < d t := by unfold d; omega
  have epos : 0 < e t := by unfold e; omega
  have p1 : P (d t) ↔ P (b t) := label_of_meet inv (j := 0) (by rw [h1]; rfl)
  have p2 : P (9 * b t - 1) ↔ P (9 * e t - 1) := label_of_meet inv h2
  have p3 : P (9 * d t - 1) ↔ P (e t) := label_of_meet inv h3
  have qD : P (d t) ↔ P (9 * d t - 1) := below (d t) dpos dmod dlt
  have qE : P (e t) ↔ P (9 * e t - 1) := below (e t) epos emod elt
  exact p1.symm.trans (qD.trans (p3.trans (qE.trans p2.symm)))

end CollatzConjecture.Cell15Subclass153Buy
