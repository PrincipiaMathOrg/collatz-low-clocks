import Collatz.Ledger.MixedResiduesMore

/-! # Gate-free (2;1,4) comparisons on the coarsest merging cylinders

For the one-family parents `B = 10 + 144 k`, write `Q P B` for `P B ↔ P (9 B - 1)`. On the class
`k ≡ 1239 (mod 2^11)` the two numbers `B` and `9 B - 1` meet under the shortcut map: with `k = 1239 + 2048 j`,
both reach `19683 j + 11909` after exactly `15` steps, and every parity on the way is fixed by the class. So
`Q P B` holds for every shortcut-invariant `P` with no gate and no comparison at any other parent.

Exact census (outside Lean): no residue class of `k` modulo `2^H` with `H ≤ 10` has such an affine merger, and
`1239` is the only class modulo `2^11`. The further primitive classes up to `2^13` are `2775 mod 2^12` (16
steps each) and `1076, 3799, 7639 mod 2^13` (17 steps each); all five are proved here.

The proof is generic: `affStep` is one shortcut step on an affine form `a j + b` with `a` even, and `iter_aff`
turns a Boolean parity check `affOK` into an identity for the iterates at every `j`. -/

namespace CollatzConjecture.GateFree214Merge

/-- The comparison at a parent. -/
def Q (P : ℕ → Prop) (c : ℕ) : Prop := P c ↔ P (9*c-1)

/-- One shortcut step on the affine form `p.1 * j + p.2` (valid when `p.1` is even). -/
def affStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

/-- Every slope along the first `n` affine steps is even. -/
def affOK : ℕ → ℕ × ℕ → Bool
  | 0, _ => true
  | n+1, p => p.1 % 2 == 0 && affOK n (affStep p)

theorem step_aff (a b j : ℕ) (h : a % 2 = 0) :
    shortcutStep (a*j+b) = (affStep (a, b)).1*j + (affStep (a, b)).2 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 2*c := ⟨a/2, by omega⟩
  have e : 2*c*j = 2*(c*j) := by ring
  rw [e]
  unfold affStep shortcutStep
  by_cases hb : b % 2 = 0
  · have hE : Even (2*(c*j)+b) := Nat.even_iff.mpr (by omega)
    simp only [hE, hb, ↓reduceIte]
    rw [show 2*c/2 = c by omega]
    omega
  · have hE : ¬Even (2*(c*j)+b) := by rw [Nat.even_iff]; omega
    simp only [hE, hb, ↓reduceIte]
    rw [show 3*(2*c)/2 = 3*c by omega, show 3*c*j = 3*(c*j) by ring]
    omega

theorem iter_aff : ∀ (n : ℕ) (p : ℕ × ℕ) (j : ℕ), affOK n p = true →
    shortcutStep^[n] (p.1*j+p.2) = (affStep^[n] p).1*j + (affStep^[n] p).2
  | 0, _, _, _ => rfl
  | n+1, p, j, h => by
    simp only [affOK, Bool.and_eq_true, beq_iff_eq] at h
    rw [Function.iterate_succ_apply, step_aff p.1 p.2 j h.1, Function.iterate_succ_apply]
    exact iter_aff n (affStep p) j h.2

theorem iff_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x)
  | 0, _ => Iff.rfl
  | n+1, x => by rw [Function.iterate_succ_apply]; exact (hp x).trans (iff_iter hp n _)

/-- A merger certificate on the class `k ≡ r (mod 2^H)`: after `n` steps of `B` and `m` steps of `9 B - 1`, with
every parity fixed, the two affine forms coincide. -/
theorem q_of_cert {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (H r n m : ℕ)
    (h1 : affOK n (144*2^H, 10+144*r) = true) (h2 : affOK m (1296*2^H, 89+1296*r) = true)
    (heq : affStep^[n] (144*2^H, 10+144*r) = affStep^[m] (1296*2^H, 89+1296*r))
    (k : ℕ) (hk : k % 2^H = r) : Q P (10+144*k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = r + 2^H*j := ⟨k / 2^H, by rw [← hk]; exact (Nat.mod_add_div k _).symm⟩
  have eB : 10+144*(r+2^H*j) = (144*2^H, 10+144*r).1*j + (144*2^H, 10+144*r).2 := by
    simp only; ring
  have eC : 9*(10+144*(r+2^H*j))-1 = (1296*2^H, 89+1296*r).1*j + (1296*2^H, 89+1296*r).2 := by
    simp only
    rw [show 9*(10+144*(r+2^H*j)) = 1296*2^H*j+89+1296*r+1 by ring]
    omega
  unfold Q
  rw [eC, eB, iff_iter hp n, iff_iter hp m (_ + _), iter_aff n _ j h1, iter_aff m _ j h2, heq]

/-- The coarsest gate-free class: `k ≡ 1239 (mod 2^11)`, fifteen steps on each side. -/
theorem merge_1239 (j : ℕ) :
    shortcutStep^[15] (294912*j+178426) = 19683*j+11909 ∧
    shortcutStep^[15] (2654208*j+1605833) = 19683*j+11909 := by
  refine ⟨?_, ?_⟩
  · rw [iter_aff 15 (294912, 178426) j (by decide)]; rfl
  · rw [iter_aff 15 (2654208, 1605833) j (by decide)]; rfl

theorem q_1239 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) (hk : k % 2048 = 1239) :
    Q P (10+144*k) :=
  q_of_cert hp 11 1239 15 15 (by decide) (by decide) (by decide) k (by simpa using hk)

theorem q_2775 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) (hk : k % 4096 = 2775) :
    Q P (10+144*k) :=
  q_of_cert hp 12 2775 16 16 (by decide) (by decide) (by decide) k (by simpa using hk)

theorem q_1076 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) (hk : k % 8192 = 1076) :
    Q P (10+144*k) :=
  q_of_cert hp 13 1076 17 17 (by decide) (by decide) (by decide) k (by simpa using hk)

theorem q_3799 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) (hk : k % 8192 = 3799) :
    Q P (10+144*k) :=
  q_of_cert hp 13 3799 17 17 (by decide) (by decide) (by decide) k (by simpa using hk)

theorem q_7639 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) (hk : k % 8192 = 7639) :
    Q P (10+144*k) :=
  q_of_cert hp 13 7639 17 17 (by decide) (by decide) (by decide) k (by simpa using hk)

end CollatzConjecture.GateFree214Merge
