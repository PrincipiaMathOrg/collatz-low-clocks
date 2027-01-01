import Collatz.Ledger.MixedResiduesMore

/-!
# Cell 15: parallel returns for three companion-five Middle classes (note n-7f1cffdc5a)

Cell 15 is `B(q) = 27154738 + 37748736 q` (shortcut map `T`). For each of the ten helper
progressions `D(k) = D₀ + S_d k` found in n-7f1cffdc5a (classes `q ≡ 13506085517 mod 33059881728`,
`q ≡ 322609177229` and `q ≡ 223429532045 mod 892616806656`), and every `k`:

* `T^d D(k) = B(q₀ + M k)` and `T^d (9 D(k) − 1) = 9 B(q₀ + M k) − 1` (`row0` … `row9`);
* `D₀ ≡ 82 (mod 576)`, `S_d ≡ 0 (mod 576)` and `D < 2^35 B` coefficientwise (`rowN_bounds`).

So every shortcut-invariant label agrees on `D(k)` and `B`, and on `9D(k) − 1` and `9B − 1`
(`paid_of_row`). Shield membership of the helpers is NOT claimed; no payment is asserted here.
-/

namespace CollatzConjecture.Cell15ParallelContacts

set_option maxRecDepth 100000

/-- The cell-15 buyer. -/
def B (q : ℕ) : ℕ := 27154738 + 37748736 * q

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

/-- A parallel pair: both arms of `D₀ + 2^d q k` land on the two arms of `B₀ + S_b k`. -/
theorem pair {d D0 q B0 Sb : ℕ} (hD : 0 < D0) (hB : 0 < B0)
    (h1 : shortcutStep^[d] D0 = B0) (h2 : shortcutSlope d D0 * q = Sb)
    (h3 : shortcutStep^[d] (9 * D0 - 1) = 9 * B0 - 1)
    (h4 : shortcutSlope d (9 * D0 - 1) * (9 * q) = 9 * Sb) (k : ℕ) :
    shortcutStep^[d] (D0 + 2 ^ d * (q * k)) = B0 + Sb * k ∧
      shortcutStep^[d] (9 * (D0 + 2 ^ d * (q * k)) - 1) = 9 * (B0 + Sb * k) - 1 := by
  refine ⟨reach h1 h2 k, ?_⟩
  rw [show 9 * (D0 + 2 ^ d * (q * k)) - 1 = (9 * D0 - 1) + 2 ^ d * ((9 * q) * k) by
      rw [show 2 ^ d * ((9 * q) * k) = 9 * (2 ^ d * (q * k)) by ring]
      generalize 2 ^ d * (q * k) = X
      omega,
    reach h3 h4 k, mul_assoc]
  generalize Sb * k = Y
  omega

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- Label agreement from a contact pair. -/
theorem paid_of_row {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {d x b : ℕ}
    (h : shortcutStep^[d] x = b ∧ shortcutStep^[d] (9 * x - 1) = 9 * b - 1) :
    (P x ↔ P b) ∧ (P (9 * x - 1) ↔ P (9 * b - 1)) := by
  rw [inv_iter hp d x, inv_iter hp d (9 * x - 1), h.1, h.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Class `q ≡ 13506085517 (mod 33059881728)`, clock `42`, `17` odd steps. -/
theorem row0 (k : ℕ) :
    shortcutStep^[42] (17363225155965113655442 + 42501298345826806923264 * k) = B (13506085517 + 33059881728 * k) ∧
      shortcutStep^[42] (9 * (17363225155965113655442 + 42501298345826806923264 * k) - 1) = 9 * B (13506085517 + 33059881728 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (13506085517 + 33059881728 * k) = 509837656601811250 + 1247968747541495808 * k by ring,
    show 17363225155965113655442 + 42501298345826806923264 * k = 17363225155965113655442 + 2 ^ 42 * (9663676416 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row0_bounds : 17363225155965113655442 % 576 = 82 ∧ 42501298345826806923264 % 576 = 0 ∧
    17363225155965113655442 < 2 ^ 35 * 509837656601811250 ∧ 42501298345826806923264 < 2 ^ 35 * 1247968747541495808 := by
  norm_num

/-- Class `q ≡ 322609177229 (mod 892616806656)`, clock `45`, `19` odd steps. -/
theorem row1 (k : ℕ) :
    shortcutStep^[45] (368659217392292740548754 + 1020031160299843366158336 * k) = B (322609177229 + 892616806656 * k) ∧
      shortcutStep^[45] (9 * (368659217392292740548754 + 1020031160299843366158336 * k) - 1) = 9 * B (322609177229 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (322609177229 + 892616806656 * k) = 12178088662421887282 + 33695156183620386816 * k by ring,
    show 368659217392292740548754 + 1020031160299843366158336 * k = 368659217392292740548754 + 2 ^ 45 * (28991029248 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row1_bounds : 368659217392292740548754 % 576 = 82 ∧ 1020031160299843366158336 % 576 = 0 ∧
    368659217392292740548754 < 2 ^ 35 * 12178088662421887282 ∧ 1020031160299843366158336 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

/-- Class `q ≡ 322609177229 (mod 892616806656)`, clock `45`, `18` odd steps. -/
theorem row2 (k : ℕ) :
    shortcutStep^[45] (1105977652176878221658194 + 3060093480899530098475008 * k) = B (322609177229 + 892616806656 * k) ∧
      shortcutStep^[45] (9 * (1105977652176878221658194 + 3060093480899530098475008 * k) - 1) = 9 * B (322609177229 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (322609177229 + 892616806656 * k) = 12178088662421887282 + 33695156183620386816 * k by ring,
    show 1105977652176878221658194 + 3060093480899530098475008 * k = 1105977652176878221658194 + 2 ^ 45 * (86973087744 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row2_bounds : 1105977652176878221658194 % 576 = 82 ∧ 3060093480899530098475008 % 576 = 0 ∧
    1105977652176878221658194 < 2 ^ 35 * 12178088662421887282 ∧ 3060093480899530098475008 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

/-- Class `q ≡ 322609177229 (mod 892616806656)`, clock `50`, `18` odd steps. -/
theorem row3 (k : ℕ) :
    shortcutStep^[50] (35391284869660103093046994 + 97922991388784963151200256 * k) = B (322609177229 + 892616806656 * k) ∧
      shortcutStep^[50] (9 * (35391284869660103093046994 + 97922991388784963151200256 * k) - 1) = 9 * B (322609177229 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (322609177229 + 892616806656 * k) = 12178088662421887282 + 33695156183620386816 * k by ring,
    show 35391284869660103093046994 + 97922991388784963151200256 * k = 35391284869660103093046994 + 2 ^ 50 * (86973087744 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row3_bounds : 35391284869660103093046994 % 576 = 82 ∧ 97922991388784963151200256 % 576 = 0 ∧
    35391284869660103093046994 < 2 ^ 35 * 12178088662421887282 ∧ 97922991388784963151200256 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

/-- Class `q ≡ 322609177229 (mod 892616806656)`, clock `53`, `18` odd steps. -/
theorem row4 (k : ℕ) :
    shortcutStep^[53] (283130278957280824744523410 + 783383931110279705209602048 * k) = B (322609177229 + 892616806656 * k) ∧
      shortcutStep^[53] (9 * (283130278957280824744523410 + 783383931110279705209602048 * k) - 1) = 9 * B (322609177229 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (322609177229 + 892616806656 * k) = 12178088662421887282 + 33695156183620386816 * k by ring,
    show 283130278957280824744523410 + 783383931110279705209602048 * k = 283130278957280824744523410 + 2 ^ 53 * (86973087744 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row4_bounds : 283130278957280824744523410 % 576 = 82 ∧ 783383931110279705209602048 % 576 = 0 ∧
    283130278957280824744523410 < 2 ^ 35 * 12178088662421887282 ∧ 783383931110279705209602048 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

/-- Class `q ≡ 223429532045 (mod 892616806656)`, clock `45`, `18` odd steps. -/
theorem row5 (k : ℕ) :
    shortcutStep^[45] (765967265410263766272082 + 3060093480899530098475008 * k) = B (223429532045 + 892616806656 * k) ∧
      shortcutStep^[45] (9 * (765967265410263766272082 + 3060093480899530098475008 * k) - 1) = 9 * B (223429532045 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (223429532045 + 892616806656 * k) = 8434182419797399858 + 33695156183620386816 * k by ring,
    show 765967265410263766272082 + 3060093480899530098475008 * k = 765967265410263766272082 + 2 ^ 45 * (86973087744 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row5_bounds : 765967265410263766272082 % 576 = 82 ∧ 3060093480899530098475008 % 576 = 0 ∧
    765967265410263766272082 < 2 ^ 35 * 8434182419797399858 ∧ 3060093480899530098475008 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

/-- Class `q ≡ 223429532045 (mod 892616806656)`, clock `49`, `19` odd steps. -/
theorem row6 (k : ℕ) :
    shortcutStep^[49] (4085158748854740086782738 + 16320498564797493858533376 * k) = B (223429532045 + 892616806656 * k) ∧
      shortcutStep^[49] (9 * (4085158748854740086782738 + 16320498564797493858533376 * k) - 1) = 9 * B (223429532045 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (223429532045 + 892616806656 * k) = 8434182419797399858 + 33695156183620386816 * k by ring,
    show 4085158748854740086782738 + 16320498564797493858533376 * k = 4085158748854740086782738 + 2 ^ 49 * (28991029248 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row6_bounds : 4085158748854740086782738 % 576 = 82 ∧ 16320498564797493858533376 % 576 = 0 ∧
    4085158748854740086782738 < 2 ^ 35 * 8434182419797399858 ∧ 16320498564797493858533376 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

/-- Class `q ≡ 223429532045 (mod 892616806656)`, clock `50`, `18` odd steps. -/
theorem row7 (k : ℕ) :
    shortcutStep^[50] (24510952493128440520691410 + 97922991388784963151200256 * k) = B (223429532045 + 892616806656 * k) ∧
      shortcutStep^[50] (9 * (24510952493128440520691410 + 97922991388784963151200256 * k) - 1) = 9 * B (223429532045 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (223429532045 + 892616806656 * k) = 8434182419797399858 + 33695156183620386816 * k by ring,
    show 24510952493128440520691410 + 97922991388784963151200256 * k = 24510952493128440520691410 + 2 ^ 50 * (86973087744 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row7_bounds : 24510952493128440520691410 % 576 = 82 ∧ 97922991388784963151200256 % 576 = 0 ∧
    24510952493128440520691410 < 2 ^ 35 * 8434182419797399858 ∧ 97922991388784963151200256 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

/-- Class `q ≡ 223429532045 (mod 892616806656)`, clock `51`, `20` odd steps. -/
theorem row8 (k : ℕ) :
    shortcutStep^[51] (5446878331806320115710674 + 21760664753063325144711168 * k) = B (223429532045 + 892616806656 * k) ∧
      shortcutStep^[51] (9 * (5446878331806320115710674 + 21760664753063325144711168 * k) - 1) = 9 * B (223429532045 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (223429532045 + 892616806656 * k) = 8434182419797399858 + 33695156183620386816 * k by ring,
    show 5446878331806320115710674 + 21760664753063325144711168 * k = 5446878331806320115710674 + 2 ^ 51 * (9663676416 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row8_bounds : 5446878331806320115710674 % 576 = 82 ∧ 21760664753063325144711168 % 576 = 0 ∧
    5446878331806320115710674 < 2 ^ 35 * 8434182419797399858 ∧ 21760664753063325144711168 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

/-- Class `q ≡ 223429532045 (mod 892616806656)`, clock `53`, `18` odd steps. -/
theorem row9 (k : ℕ) :
    shortcutStep^[53] (196087619945027524165678738 + 783383931110279705209602048 * k) = B (223429532045 + 892616806656 * k) ∧
      shortcutStep^[53] (9 * (196087619945027524165678738 + 783383931110279705209602048 * k) - 1) = 9 * B (223429532045 + 892616806656 * k) - 1 := by
  unfold B
  rw [show 27154738 + 37748736 * (223429532045 + 892616806656 * k) = 8434182419797399858 + 33695156183620386816 * k by ring,
    show 196087619945027524165678738 + 783383931110279705209602048 * k = 196087619945027524165678738 + 2 ^ 53 * (86973087744 * k) by ring]
  exact pair (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) k

theorem row9_bounds : 196087619945027524165678738 % 576 = 82 ∧ 783383931110279705209602048 % 576 = 0 ∧
    196087619945027524165678738 < 2 ^ 35 * 8434182419797399858 ∧ 783383931110279705209602048 < 2 ^ 35 * 33695156183620386816 := by
  norm_num

end CollatzConjecture.Cell15ParallelContacts
