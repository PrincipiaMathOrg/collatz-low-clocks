import Collatz.Community.Ledger.ThreeSplit303A44p1
import Collatz.Community.Ledger.ThreeSplit303A44p2
import Collatz.Community.Ledger.ThreeSplit303A44p3

/-! # Row 303 at the original Three wallet, height 44, by a cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `44` as
`X_43(n) ↔ X_45(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 93 dyadic classes `n = r mod 2^t` below, which partition them
exactly (the top theorem proves the partition in Lean from `n % 2 = 1`).
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^44 r`
(or `9c ≤ 1 + 2^48 r`) and the slope, both numerals here. One parent is one application of
`link`, which folds the purchase and both arms into a single lemma. Certificates and the exact
replay are wmid's class files; this file was re-verified in exact integers before Lean (every
arm normal form, the label join by direct `T` iteration, every price and rank, for 84 cofactors
per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A44
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **Row 303 at the original Three wallet, height 44, every physical cofactor.** -/
theorem q303_a44 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^44*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i 44 n (by norm_num) h, show 44-1 = 43 by norm_num,
    show 44+1 = 45 by norm_num]
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by clear h below hp; omega) with h1 | h1
  · rcases (show n % 8 = 1 ∨ n % 8 = 5 by clear h below hp hn2; omega) with h2 | h2
    · rcases (show n % 16 = 1 ∨ n % 16 = 9 by clear h below hp hn2 h1; omega) with h3 | h3
      · rcases (show n % 32 = 1 ∨ n % 32 = 17 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 1 ∨ n % 64 = 33 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls3 hp i m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 33 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls4 hp i m h below
        · rcases (show n % 64 = 17 ∨ n % 64 = 49 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 17 ∨ n % 128 = 81 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 17 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls13 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 81 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls14 hp i m h below
          · rcases (show n % 128 = 49 ∨ n % 128 = 113 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 49 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls15 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 113 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls16 hp i m h below
      · rcases (show n % 32 = 9 ∨ n % 32 = 25 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 9 ∨ n % 64 = 41 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 9 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls5 hp i m h below
          · rcases (show n % 128 = 41 ∨ n % 128 = 105 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 41 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls17 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 105 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls18 hp i m h below
        · rcases (show n % 64 = 25 ∨ n % 64 = 57 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 25 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls6 hp i m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 57 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls7 hp i m h below
    · rcases (show n % 16 = 5 ∨ n % 16 = 13 by clear h below hp hn2 h1; omega) with h3 | h3
      · rcases (show n % 32 = 5 ∨ n % 32 = 21 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 5 ∨ n % 64 = 37 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls8 hp i m h below
          · rcases (show n % 128 = 37 ∨ n % 128 = 101 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 37 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls19 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 101 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls20 hp i m h below
        · rcases (show n % 64 = 21 ∨ n % 64 = 53 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 21 ∨ n % 128 = 85 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 21 ∨ n % 256 = 149 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · rcases (show n % 512 = 21 ∨ n % 512 = 277 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 21 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls53 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 277 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls54 hp i m h below
              · rcases (show n % 512 = 149 ∨ n % 512 = 405 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 149 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls55 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 405 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls56 hp i m h below
            · rcases (show n % 256 = 85 ∨ n % 256 = 213 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 85 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls34 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 213 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls35 hp i m h below
          · rcases (show n % 128 = 53 ∨ n % 128 = 117 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 53 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls21 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 117 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls22 hp i m h below
      · rcases (show n % 32 = 13 ∨ n % 32 = 29 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 13 ∨ n % 64 = 45 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 13 ∨ n % 128 = 77 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 13 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls23 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 77 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls24 hp i m h below
          · rcases (show n % 128 = 45 ∨ n % 128 = 109 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 45 ∨ n % 256 = 173 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 45 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls36 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 173 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls37 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 109 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls25 hp i m h below
        · rcases (show n % 64 = 29 ∨ n % 64 = 61 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 29 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls9 hp i m h below
          · rcases (show n % 128 = 61 ∨ n % 128 = 125 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 61 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls26 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 125 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls27 hp i m h below
  · rcases (show n % 8 = 3 ∨ n % 8 = 7 by clear h below hp hn2; omega) with h2 | h2
    · rcases (show n % 16 = 3 ∨ n % 16 = 11 by clear h below hp hn2 h1; omega) with h3 | h3
      · rcases (show n % 32 = 3 ∨ n % 32 = 19 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 3 ∨ n % 64 = 35 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 3 ∨ n % 128 = 67 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 3 ∨ n % 256 = 131 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls38 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 131 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls39 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 67 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls28 hp i m h below
          · rcases (show n % 128 = 35 ∨ n % 128 = 99 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 35 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls29 hp i m h below
            · rcases (show n % 256 = 99 ∨ n % 256 = 227 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 99 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls40 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 227 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls41 hp i m h below
        · rcases (show n % 64 = 19 ∨ n % 64 = 51 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 19 ∨ n % 128 = 83 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 19 ∨ n % 256 = 147 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 19 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls42 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 147 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls43 hp i m h below
            · rcases (show n % 256 = 83 ∨ n % 256 = 211 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · rcases (show n % 512 = 83 ∨ n % 512 = 339 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · rcases (show n % 1024 = 83 ∨ n % 1024 = 595 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 83 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit303A44p3.cls69 hp i m h below
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 595 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit303A44p3.cls70 hp i m h below
                · rcases (show n % 1024 = 339 ∨ n % 1024 = 851 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 339 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit303A44p3.cls71 hp i m h below
                  · rcases (show n % 2048 = 851 ∨ n % 2048 = 1875 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega) with h10 | h10
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 851 + 2048*m := ⟨n/2048, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega⟩
                      exact CollatzConjecture.ThreeSplit303A44p3.cls77 hp i m h below
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 1875 + 2048*m := ⟨n/2048, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega⟩
                      exact CollatzConjecture.ThreeSplit303A44p3.cls78 hp i m h below
              · rcases (show n % 512 = 211 ∨ n % 512 = 467 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 211 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls57 hp i m h below
                · rcases (show n % 1024 = 467 ∨ n % 1024 = 979 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 467 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit303A44p3.cls72 hp i m h below
                  · rcases (show n % 2048 = 979 ∨ n % 2048 = 2003 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega) with h10 | h10
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 979 + 2048*m := ⟨n/2048, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega⟩
                      exact CollatzConjecture.ThreeSplit303A44p3.cls79 hp i m h below
                    · rcases (show n % 4096 = 2003 ∨ n % 4096 = 4051 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega) with h11 | h11
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 2003 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit303A44p3.cls81 hp i m h below
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 4051 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit303A44p3.cls82 hp i m h below
          · rcases (show n % 128 = 51 ∨ n % 128 = 115 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 51 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls30 hp i m h below
            · rcases (show n % 256 = 115 ∨ n % 256 = 243 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · rcases (show n % 512 = 115 ∨ n % 512 = 371 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 115 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls58 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 371 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls59 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 243 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls44 hp i m h below
      · rcases (show n % 32 = 11 ∨ n % 32 = 27 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 32*m := ⟨n/32, by clear h below hp hn2 h1 h2 h3; omega⟩
          exact CollatzConjecture.ThreeSplit303A44p1.cls1 hp i m h below
        · rcases (show n % 64 = 27 ∨ n % 64 = 59 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 27 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls10 hp i m h below
          · rcases (show n % 128 = 59 ∨ n % 128 = 123 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 59 ∨ n % 256 = 187 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 59 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls45 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 187 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls46 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 123 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p1.cls31 hp i m h below
    · rcases (show n % 16 = 7 ∨ n % 16 = 15 by clear h below hp hn2 h1; omega) with h3 | h3
      · rcases (show n % 32 = 7 ∨ n % 32 = 23 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 7 ∨ n % 64 = 39 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls11 hp i m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 39 + 64*m := ⟨n/64, by clear h below hp hn2 h1 h2 h3 h4; omega⟩
            exact CollatzConjecture.ThreeSplit303A44p1.cls12 hp i m h below
        · rcases (show n % 64 = 23 ∨ n % 64 = 55 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 23 ∨ n % 128 = 87 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 23 ∨ n % 256 = 151 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 23 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls47 hp i m h below
              · rcases (show n % 512 = 151 ∨ n % 512 = 407 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 151 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls60 hp i m h below
                · rcases (show n % 1024 = 407 ∨ n % 1024 = 919 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 407 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit303A44p3.cls73 hp i m h below
                  · rcases (show n % 2048 = 919 ∨ n % 2048 = 1943 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega) with h10 | h10
                    · rcases (show n % 4096 = 919 ∨ n % 4096 = 2967 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega) with h11 | h11
                      · rcases (show n % 8192 = 919 ∨ n % 8192 = 5015 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega) with h12 | h12
                        · obtain ⟨m, rfl⟩ : ∃ m, n = 919 + 8192*m := ⟨n/8192, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; omega⟩
                          exact CollatzConjecture.ThreeSplit303A44p3.cls86 hp i m h below
                        · obtain ⟨m, rfl⟩ : ∃ m, n = 5015 + 8192*m := ⟨n/8192, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; omega⟩
                          exact CollatzConjecture.ThreeSplit303A44p3.cls87 hp i m h below
                      · rcases (show n % 8192 = 2967 ∨ n % 8192 = 7063 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega) with h12 | h12
                        · obtain ⟨m, rfl⟩ : ∃ m, n = 2967 + 8192*m := ⟨n/8192, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; omega⟩
                          exact CollatzConjecture.ThreeSplit303A44p3.cls88 hp i m h below
                        · rcases (show n % 16384 = 7063 ∨ n % 16384 = 15255 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; omega) with h13 | h13
                          · rcases (show n % 32768 = 7063 ∨ n % 32768 = 23447 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; omega) with h14 | h14
                            · obtain ⟨m, rfl⟩ : ∃ m, n = 7063 + 32768*m := ⟨n/32768, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13; omega⟩
                              exact CollatzConjecture.ThreeSplit303A44p3.cls92 hp i m h below
                            · obtain ⟨m, rfl⟩ : ∃ m, n = 23447 + 32768*m := ⟨n/32768, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13; omega⟩
                              exact CollatzConjecture.ThreeSplit303A44p3.cls93 hp i m h below
                          · obtain ⟨m, rfl⟩ : ∃ m, n = 15255 + 16384*m := ⟨n/16384, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; omega⟩
                            exact CollatzConjecture.ThreeSplit303A44p3.cls91 hp i m h below
                    · rcases (show n % 4096 = 1943 ∨ n % 4096 = 3991 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega) with h11 | h11
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 1943 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit303A44p3.cls83 hp i m h below
                      · rcases (show n % 8192 = 3991 ∨ n % 8192 = 8087 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega) with h12 | h12
                        · obtain ⟨m, rfl⟩ : ∃ m, n = 3991 + 8192*m := ⟨n/8192, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; omega⟩
                          exact CollatzConjecture.ThreeSplit303A44p3.cls89 hp i m h below
                        · obtain ⟨m, rfl⟩ : ∃ m, n = 8087 + 8192*m := ⟨n/8192, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; omega⟩
                          exact CollatzConjecture.ThreeSplit303A44p3.cls90 hp i m h below
            · rcases (show n % 256 = 87 ∨ n % 256 = 215 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 87 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls48 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 215 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls49 hp i m h below
          · rcases (show n % 128 = 55 ∨ n % 128 = 119 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 55 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p2.cls32 hp i m h below
            · rcases (show n % 256 = 119 ∨ n % 256 = 247 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · rcases (show n % 512 = 119 ∨ n % 512 = 375 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · rcases (show n % 1024 = 119 ∨ n % 1024 = 631 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · rcases (show n % 2048 = 119 ∨ n % 2048 = 1143 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega) with h10 | h10
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 119 + 2048*m := ⟨n/2048, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega⟩
                      exact CollatzConjecture.ThreeSplit303A44p3.cls80 hp i m h below
                    · rcases (show n % 4096 = 1143 ∨ n % 4096 = 3191 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega) with h11 | h11
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 1143 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit303A44p3.cls84 hp i m h below
                      · obtain ⟨m, rfl⟩ : ∃ m, n = 3191 + 4096*m := ⟨n/4096, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega⟩
                        exact CollatzConjecture.ThreeSplit303A44p3.cls85 hp i m h below
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 631 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit303A44p3.cls74 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 375 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls61 hp i m h below
              · rcases (show n % 512 = 247 ∨ n % 512 = 503 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 247 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p2.cls62 hp i m h below
                · rcases (show n % 1024 = 503 ∨ n % 1024 = 1015 by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 503 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit303A44p3.cls75 hp i m h below
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 1015 + 1024*m := ⟨n/1024, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7 h8; omega⟩
                    exact CollatzConjecture.ThreeSplit303A44p3.cls76 hp i m h below
      · rcases (show n % 32 = 15 ∨ n % 32 = 31 by clear h below hp hn2 h1 h2; omega) with h4 | h4
        · rcases (show n % 64 = 15 ∨ n % 64 = 47 by clear h below hp hn2 h1 h2 h3; omega) with h5 | h5
          · rcases (show n % 128 = 15 ∨ n % 128 = 79 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · rcases (show n % 256 = 15 ∨ n % 256 = 143 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 15 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls50 hp i m h below
              · rcases (show n % 512 = 143 ∨ n % 512 = 399 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 143 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p3.cls63 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 399 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p3.cls64 hp i m h below
            · rcases (show n % 256 = 79 ∨ n % 256 = 207 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · rcases (show n % 512 = 79 ∨ n % 512 = 335 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 79 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p3.cls65 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 335 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p3.cls66 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 207 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls51 hp i m h below
          · rcases (show n % 128 = 47 ∨ n % 128 = 111 by clear h below hp hn2 h1 h2 h3 h4; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 47 + 128*m := ⟨n/128, by clear h below hp hn2 h1 h2 h3 h4 h5; omega⟩
              exact CollatzConjecture.ThreeSplit303A44p2.cls33 hp i m h below
            · rcases (show n % 256 = 111 ∨ n % 256 = 239 by clear h below hp hn2 h1 h2 h3 h4 h5; omega) with h7 | h7
              · rcases (show n % 512 = 111 ∨ n % 512 = 367 by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 111 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p3.cls67 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 367 + 512*m := ⟨n/512, by clear h below hp hn2 h1 h2 h3 h4 h5 h6 h7; omega⟩
                  exact CollatzConjecture.ThreeSplit303A44p3.cls68 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 239 + 256*m := ⟨n/256, by clear h below hp hn2 h1 h2 h3 h4 h5 h6; omega⟩
                exact CollatzConjecture.ThreeSplit303A44p2.cls52 hp i m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 31 + 32*m := ⟨n/32, by clear h below hp hn2 h1 h2 h3; omega⟩
          exact CollatzConjecture.ThreeSplit303A44p1.cls2 hp i m h below

end CollatzConjecture.ThreeSplit303A44
