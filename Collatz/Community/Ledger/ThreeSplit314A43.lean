import Collatz.Community.Ledger.ThreeSplit314A43p1
import Collatz.Community.Ledger.ThreeSplit314A43p2

/-! # Row 314 at the original Three wallet, height 43, by a cofactor split

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `43` as
`X_43(n) ↔ X_47(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 55 dyadic classes `n = r mod 2^t` below, which partition them
exactly (the top theorem proves the partition in Lean from `n % 2 = 1`).
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^43 r`
(or `9c ≤ 1 + 2^47 r`) and the slope, both numerals here. One parent is one application of
`link`, which folds the purchase and both arms into a single lemma. Certificates and the exact
replay are wmid's class files; this file was re-verified in exact integers before Lean (every
arm normal form, the label join by direct `T` iteration, every price and rank, for 84 cofactors
per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit314A43
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **Row 314 at the original Three wallet, height 43, every physical cofactor.** -/
theorem q314_a43 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^43*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rw [src314 hp k 43 n h]
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by clear h below hp; omega) with h1 | h1
  · rcases (show n % 8 = 1 ∨ n % 8 = 5 by clear h below hp hn2; omega) with h2 | h2
    · rcases (show n % 16 = 1 ∨ n % 16 = 9 by clear h below hp hn2 h1; omega) with h3 | h3
      · rcases (show n % 32 = 1 ∨ n % 32 = 17 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 1 ∨ n % 64 = 33 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 1 ∨ n % 128 = 65 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 1 ∨ n % 256 = 129 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p1.cls22 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 129 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p1.cls23 hp k m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 65 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls13 hp k m h below
          · rcases (show n % 128 = 33 ∨ n % 128 = 97 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 33 ∨ n % 256 = 161 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 33 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p1.cls24 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 161 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p1.cls25 hp k m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 97 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls14 hp k m h below
        · rcases (show n % 64 = 17 ∨ n % 64 = 49 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 17 ∨ n % 128 = 81 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 17 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls15 hp k m h below
            · rcases (show n % 256 = 81 ∨ n % 256 = 209 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 81 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p1.cls26 hp k m h below
              · rcases (show n % 512 = 209 ∨ n % 512 = 465 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 209 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls34 hp k m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 465 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls35 hp k m h below
          · rcases (show n % 128 = 49 ∨ n % 128 = 113 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 49 ∨ n % 256 = 177 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 49 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p1.cls27 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 177 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p1.cls28 hp k m h below
            · rcases (show n % 256 = 113 ∨ n % 256 = 241 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · rcases (show n % 512 = 113 ∨ n % 512 = 369 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · rcases (show n % 1024 = 113 ∨ n % 1024 = 625 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · rcases (show n % 2048 = 113 ∨ n % 2048 = 1137 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega) with h10 | h10
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 113 + 2048*m := ⟨n/2048, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega⟩
                      exact CollatzConjecture.ThreeSplit314A43p2.cls46 hp k m h below
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 1137 + 2048*m := ⟨n/2048, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega⟩
                      exact CollatzConjecture.ThreeSplit314A43p2.cls47 hp k m h below
                  · rcases (show n % 2048 = 625 ∨ n % 2048 = 1649 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega) with h10 | h10
                    · rcases (show n % 4096 = 625 ∨ n % 4096 = 2673 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega) with h11 | h11
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 625 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit314A43p2.cls49 hp k m h below
                      · rcases (show n % 8192 = 2673 ∨ n % 8192 = 6769 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega) with h12 | h12
                        · obtain ⟨m, rfl⟩ : ∃ m, n = 2673 + 8192*m := ⟨n/8192, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; omega⟩
                          exact CollatzConjecture.ThreeSplit314A43p2.cls54 hp k m h below
                        · obtain ⟨m, rfl⟩ : ∃ m, n = 6769 + 8192*m := ⟨n/8192, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; omega⟩
                          exact CollatzConjecture.ThreeSplit314A43p2.cls55 hp k m h below
                    · rcases (show n % 4096 = 1649 ∨ n % 4096 = 3697 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega) with h11 | h11
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 1649 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit314A43p2.cls50 hp k m h below
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 3697 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit314A43p2.cls51 hp k m h below
                · rcases (show n % 1024 = 369 ∨ n % 1024 = 881 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 369 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit314A43p2.cls43 hp k m h below
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 881 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit314A43p2.cls44 hp k m h below
              · rcases (show n % 512 = 241 ∨ n % 512 = 497 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 241 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls36 hp k m h below
                · rcases (show n % 1024 = 497 ∨ n % 1024 = 1009 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 497 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit314A43p2.cls45 hp k m h below
                  · rcases (show n % 2048 = 1009 ∨ n % 2048 = 2033 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega) with h10 | h10
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 1009 + 2048*m := ⟨n/2048, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega⟩
                      exact CollatzConjecture.ThreeSplit314A43p2.cls48 hp k m h below
                    · rcases (show n % 4096 = 2033 ∨ n % 4096 = 4081 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega) with h11 | h11
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 2033 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit314A43p2.cls52 hp k m h below
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 4081 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit314A43p2.cls53 hp k m h below
      · rcases (show n % 32 = 9 ∨ n % 32 = 25 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 9 ∨ n % 64 = 41 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 9 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit314A43p1.cls6 hp k m h below
          · rcases (show n % 128 = 41 ∨ n % 128 = 105 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 41 ∨ n % 256 = 169 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 41 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p2.cls29 hp k m h below
              · rcases (show n % 512 = 169 ∨ n % 512 = 425 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 169 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls37 hp k m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 425 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls38 hp k m h below
            · rcases (show n % 256 = 105 ∨ n % 256 = 233 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 105 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p2.cls30 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 233 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p2.cls31 hp k m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 25 + 32*m := ⟨n/32, by clear h below hp hn2 h1 h2 h3; omega⟩
          exact CollatzConjecture.ThreeSplit314A43p1.cls2 hp k m h below
    · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 8*m := ⟨n/8, by clear h below hp hn2 h1; omega⟩
      exact CollatzConjecture.ThreeSplit314A43p1.cls1 hp k m h below
  · rcases (show n % 8 = 3 ∨ n % 8 = 7 by clear h below hp hn2; omega) with h2 | h2
    · rcases (show n % 16 = 3 ∨ n % 16 = 11 by clear h below hp hn2 h1; omega) with h3 | h3
      · rcases (show n % 32 = 3 ∨ n % 32 = 19 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 3 ∨ n % 64 = 35 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit314A43p1.cls7 hp k m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 35 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit314A43p1.cls8 hp k m h below
        · rcases (show n % 64 = 19 ∨ n % 64 = 51 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 19 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit314A43p1.cls9 hp k m h below
          · rcases (show n % 128 = 51 ∨ n % 128 = 115 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 51 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls16 hp k m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 115 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls17 hp k m h below
      · rcases (show n % 32 = 11 ∨ n % 32 = 27 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 11 ∨ n % 64 = 43 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit314A43p1.cls10 hp k m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 43 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit314A43p1.cls11 hp k m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 27 + 32*m := ⟨n/32, by clear h below hp hn2 h1 h2 h3; omega⟩
          exact CollatzConjecture.ThreeSplit314A43p1.cls3 hp k m h below
    · rcases (show n % 16 = 7 ∨ n % 16 = 15 by clear h below hp hn2 h1; omega) with h3 | h3
      · rcases (show n % 32 = 7 ∨ n % 32 = 23 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 7 ∨ n % 64 = 39 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 7 ∨ n % 128 = 71 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 7 ∨ n % 256 = 135 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · rcases (show n % 512 = 7 ∨ n % 512 = 263 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls39 hp k m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 263 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls40 hp k m h below
              · rcases (show n % 512 = 135 ∨ n % 512 = 391 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 135 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls41 hp k m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 391 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit314A43p2.cls42 hp k m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 71 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls18 hp k m h below
          · rcases (show n % 128 = 39 ∨ n % 128 = 103 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 39 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls19 hp k m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 103 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls20 hp k m h below
        · rcases (show n % 64 = 23 ∨ n % 64 = 55 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 23 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit314A43p1.cls12 hp k m h below
          · rcases (show n % 128 = 55 ∨ n % 128 = 119 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 55 ∨ n % 256 = 183 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 55 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p2.cls32 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 183 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit314A43p2.cls33 hp k m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 119 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit314A43p1.cls21 hp k m h below
      · rcases (show n % 32 = 15 ∨ n % 32 = 31 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · obtain ⟨m, rfl⟩ : ∃ m, n = 15 + 32*m := ⟨n/32, by clear h below hp hn2 h1 h2 h3; omega⟩
          exact CollatzConjecture.ThreeSplit314A43p1.cls4 hp k m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 31 + 32*m := ⟨n/32, by clear h below hp hn2 h1 h2 h3; omega⟩
          exact CollatzConjecture.ThreeSplit314A43p1.cls5 hp k m h below

end CollatzConjecture.ThreeSplit314A43
