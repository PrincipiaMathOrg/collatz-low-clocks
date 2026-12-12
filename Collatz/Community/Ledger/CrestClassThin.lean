import Collatz.Community.Ledger.CrestClassSuffices

/-!
# Thin crest classes: one crest in 64 suffices

Part lean-c001d19546c3, from notes n-80b95ab8ed and n-db228d7b40 (@mali, trees found by computer
search). Through `CrestClassSuffices.collatz_iff_of_certificate`, each of the crest classes
`c ≡ 33 (mod 64)`, `c ≡ 129 (mod 256)` and `c ≡ 1 (mod 16)` carries the whole conjecture. The
kernel checks the certificate trees.

Label forms: the jump at `c = 64t+33` is `R(u) → R(9u)` for `u = 2t+1`, and the jump at
`c = 256t+129` is `R(u) → R(27u)`. So Collatz ⇔ `R(u) → R(9u)` for every odd `u`, and
Collatz ⇔ `R(u) → R(27u)` for every odd `u`.

This proves no jump. It replaces the open tower-jump obligation by an equivalent, thinner one.
-/

namespace CollatzConjecture.CrestClassThin

open CrestClassSuffices TowerJumpIsCollatz

/-- Certificate for the crests `c ≡ 33 (mod 64)` (17 leaves). -/
def certC64r33 : Tree :=
  (.two (.leaf "A") (.two (.three (.three (.three (.three (.leaf "BaababaaaababajAAAAABAA") (.leaf "BBaaaaaabbbaaababajAAAAABABABAABAA") (.leaf "BaaaabbaaaababajAAAAABAAA")) (.leaf "BaabaaaaababajAAAAABAA") (.leaf "BaaaabaaaababajAAAAABAAA")) (.three (.leaf "BaabaaababajAAAAA") (.three (.leaf "BaaaabbaaababajAAAAABABA") (.leaf "BaJaabaaaaababajAAAAABbabajAAAA") (.leaf "aJaaaaaababajAAAAABAJaababajAAAAAb")) (.three (.leaf "aJaaaaaababajAAAAABaababajAAAAA") (.leaf "BaJaabaaaaababajAAAAABaababajAAAAABk") (.leaf "aJaaaaaababajAAAAABkAbb"))) (.leaf "BaababajAAAAA")) (.leaf "BBaaaababajAAAAA") (.leaf "b")) (.leaf "BA")))

theorem certC64r33_valid : validTree 64 [33] certC64r33 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 33 (mod 64)` alone.** -/
theorem collatz_iff_crest_33_mod_64 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 64 [33] ReachesOne :=
  collatz_iff_of_certificate certC64r33 certC64r33_valid

/-- Certificate for the crests `c ≡ 1 (mod 16)` (15 leaves). -/
def certC16r1 : Tree :=
  (.two (.leaf "A") (.two (.three (.three (.three (.three (.leaf "BaababaaaababajAAAAABAA") (.leaf "BBaaaaaabbaabbabajAAAABABABAABAA") (.leaf "BaaaabbaaaababajAAAAABAAA")) (.leaf "BaabaaaaababajAAAAABAA") (.leaf "BaaaabaaaababajAAAAABAAA")) (.three (.leaf "BaaaabbabajAAAA") (.leaf "BBaaaababbabajAAAABA") (.three (.leaf "BaaaaaaaababababajAAAAAAAAA") (.leaf "BBaaaaaabbaabababajAAAAAAABAA") (.leaf "aJaaaaaababajAAAAABkAbb"))) (.leaf "BaababajAAAAA")) (.leaf "BBaaaababajAAAAA") (.leaf "b")) (.leaf "BA")))

theorem certC16r1_valid : validTree 16 [1] certC16r1 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 1 (mod 16)` alone.** -/
theorem collatz_iff_crest_1_mod_16 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 16 [1] ReachesOne :=
  collatz_iff_of_certificate certC16r1 certC16r1_valid

/-- Certificate for the crests `c ≡ 129 (mod 256)` (77 leaves, longest word 107). -/
def certC256r129 : Tree :=
  (.two (.leaf "A") (.two (.three (.three (.three (.three (.three
    (.leaf "BaJaababaaaabaaaabababajAAAAAAABBBAJaabababajAAAAAAABBBBAAAABk")
    (.leaf "BaabaaaaabaaabababajAAAAAAABBAAAA")
    (.leaf "BaababaaaabababajAAAAAAA"))
    (.three
    (.leaf "BaJaaaabbbaaabababajAAAAAAABBABABBaJaabaaabababajAAAAAAABBAAA")
    (.leaf "aJbabaaaaaaaaaabababajAAAAAAABBBBAABJbbaabababajAAAAAAABAA")
    (.three
    (.leaf "BBaaaababaababaaaabababajAAAAAAABBBAAABABAABAA")
    (.leaf "Baababbbbbb")
    (.leaf "BBaaaaaabbbaaaaabaabababajAAAAAAABABBAAABABAABAA")))
    (.leaf "aJbaaaaaaaaaaabababajAAAAAAABBBBAABJbbaabababajAAAAAAABkA"))
    (.three
    (.leaf "BaabaaaaabababajAAAAAAA")
    (.leaf "BaJaaaabaaaabababajAAAAAAABBBAJaabababajAAAAAAABBBBJbbaaaaaaaaaabababajAAAAAAABBBBAABJbbaabababajAAAAAAABkA")
    (.leaf "BaJaaaabaaaabababajAAAAAAABBBAJaabababajAAAAAAABBaJaaaaaaaabababajAAAAAAABBBBAABJbbaabababajAAAAAAABk"))
    (.three
    (.leaf "BaaaabaaaabababajAAAAAAABBBAABAA")
    (.leaf "BBaaaababaabababajAAAAAAA")
    (.leaf "BaaaaaaaabaaabababajAAAAAAABBAAAAA")))
    (.three (.three
    (.leaf "BaabaaabababajAAAAAAA")
    (.three
    (.leaf "aJaabbaaaaaaabababajAAAAAAABBBBAAAABJAJaabababajAAAAAAA")
    (.leaf "BaJaababaabaaaaaabababajAAAAAAABBBBABBBBJbbbbaabababajAAAAAAABAABAA")
    (.leaf "BaabaaaaabaabababajAAAAAAABABBAA"))
    (.leaf "aJaaaaaaaabaabababajAAAAAAABABBAAAABJAJaabababajAAAAAAA"))
    (.three (.three
    (.leaf "BaaaabbaaabababajAAAAAAA")
    (.three
    (.leaf "BaabaaaaabaaaabaaabababajAAAAAAABBAAAAAABABA")
    (.leaf "BaaaabaabaabaabababajAAAAAAABABBBAAA")
    (.leaf "aJbaaaaabbaaaabababajAAAAAAABBBABBBJbbbaabababajAAAAAAA"))
    (.leaf "BaJaababbaaaaaaabababajAAAAAAABBBBAAAABBAJaabababajAAAAAAA"))
    (.leaf "aJaabaaaaaabababajAAAAAAABBBBJAJaabababajAAAAAAABBBAJaabababajAAAAAAA")
    (.leaf "BaJaabaaaaaaabaabababajAAAAAAABABBAAAABBAJaabababajAAAAAAA"))
    (.three
    (.leaf "aJaaaaaabababajAAAAAAABBBBAJaabababajAAAAAAA")
    (.leaf "BBaaaaaabbaabababajAAAAAAABAA")
    (.leaf "aJaaaaaabababajAAAAAAABBBBAJaabababajAAAAAAA")))
    (.three
    (.leaf "BaabababajAAAAAAA")
    (.three
    (.leaf "BaaaabaabababajAAAAAAA")
    (.leaf "BBaaaaaabaaaabaaabababajAAAAAAABBAAAAAABABAA")
    (.leaf "BaJaaaabbaaaabababajAAAAAAABBBABBBJbbbaabababajAAAAAAA"))
    (.three
    (.leaf "aJaaaaaabaaaaabababajAAAAAAABBBBBJAJaabababajAAAAAAABaabababajAAAAAAABk")
    (.leaf "aJbaaaaaaabababajAAAAAAABBBBAAJbaabababajAAAAAAA")
    (.three
    (.leaf "BaababaaabababajAAAAAAA")
    (.leaf "BaaaabaabaaabababajAAAAAAABBAAA")
    (.leaf "BBaaaaaabbaaaabaaabababajAAAAAAABBAAAAAAA")))))
    (.three (.three (.three
    (.leaf "BaJaabaaaaaaabababajAAAAAAABBBBAAJAJaaaabaabababajAAAAAAABABBkaabababajAAAAAAA")
    (.leaf "BaaaaaaaabaabababajAAAAAAABABBAAAA")
    (.leaf "aaabababajAAAAAAA"))
    (.three
    (.leaf "aJaaaabaaaaaaabababajAAAAAAABBBBAAJbaabababajAAAAAAABABBBJAJaabababajAAAAAAA")
    (.leaf "aJbaaaaaabababajAAAAAAABBBBJAJaabababajAAAAAAA")
    (.three (.three
    (.leaf "BaabaabbaaabababajAAAAAAA")
    (.three
    (.leaf "BaaaaaababaaababaabababajAAAAAAABABAABAAA")
    (.leaf "aaaaabbaaaaaaaabaabababajAAAAAAABABBAAAABAAABBAA")
    (.leaf "aaaaabbbaaabababajAAAAAAA"))
    (.leaf "BaabaabaaaaaaaabaabababajAAAAAAABABBAAAABAABAA"))
    (.leaf "aaaaaaaaabaaabababajAAAAAAABBAAAAABBAA")
    (.leaf "aaaaabaaaabababajAAAAAAABBBAABAA")))
    (.leaf "BaaaaaabababajAAAAAAA"))
    (.three (.three
    (.leaf "aaaaaaabababajAAAAAAA")
    (.leaf "BaJaaaabaaaabaabababajAAAAAAABABBAABABAJAJaaaaaaaabababajAAAAAAABBBBkbbaabababajAAAAAAA")
    (.leaf "aJbaaaaaaaabababajAAAAAAABBBBAJaabababajAAAAAAABBBkA"))
    (.three
    (.leaf "BaJaababaaaaabababajAAAAAAABBBBBAAAJAJaabaaabaaabababajAAAAAAABBAAAABkA")
    (.three (.three (.three
    (.leaf "abababaaabababajAAAAAAA")
    (.leaf "abaaabaabaaabababajAAAAAAA")
    (.leaf "ababaaaaaaaaabaabababajAAAAAAABABBAAAABABA"))
    (.leaf "BBaaaabababbaaabababajAAAAAAABBABBAA")
    (.leaf "ababaaaaaaabababajAAAAAAABBBBAAA"))
    (.three
    (.leaf "BaabaabaaaaabaaabababajAAAAAAABBAAAAA")
    (.three
    (.leaf "aaabaabaaaaabaaabababajAAAAAAABBAAAAABA")
    (.three
    (.leaf "abaaabaabaaaaabaaabababajAAAAAAABBAAAAABABA")
    (.leaf "BaabaaaabbbaabaaabababajAAAAAAABBAAA")
    (.leaf "abaaabaababaaaabababajAAAAAAABBBAAABA"))
    (.leaf "aaabaababaaaabababajAAAAAAABBBAAA"))
    (.leaf "BaabaababaaaabababajAAAAAAABBBAAA"))
    (.leaf "BaJaabababaaaaaabababajAAAAAAABBBBJAJaabababajAAAAAAABBBBkbaaaabababajAAAAAAABBBAA"))
    (.three
    (.leaf "BaabaaaabaaaabababajAAAAAAABBBAABAAA")
    (.leaf "BaabaaaaaaaabaaabababajAAAAAAABBAAAAABBAAA")
    (.leaf "aaabaabababajAAAAAAA")))
    (.leaf "BBaaaaaabaabababajAAAAAAABABBAAA"))
    (.leaf "abb"))
    (.leaf "b"))
    (.leaf "BA")))

theorem certC256r129_valid : validTree 256 [129] certC256r129 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 129 (mod 256)` alone** (one crest in 64). -/
theorem collatz_iff_crest_129_mod_256 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 256 [129] ReachesOne :=
  collatz_iff_of_certificate certC256r129 certC256r129_valid

private theorem ri (x y : ℕ) (e : shortcutStep x = y) : ReachesOne x ↔ ReachesOne y := by
  rw [← e, reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- **Collatz ⇔ `R(u) → R(9u)` for every odd `u`.** -/
theorem collatz_iff_mul_nine :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ u, u % 2 = 1 → ReachesOne u → ReachesOne (9 * u) := by
  rw [collatz_iff_crest_33_mod_64]
  constructor
  · intro h u hu hr
    have hc : (32 * u + 1) % 64 ∈ [33] := by
      have : (32 * u + 1) % 64 = 33 := by omega
      simpa using this
    have lo : ReachesOne (32 * u + 1 - 1) := by
      rw [show 32 * u + 1 - 1 = 32 * u by omega,
        ri (32 * u) (16 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (16 * u) (8 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (8 * u) (4 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (4 * u) (2 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (2 * u) u (by rw [ss_even _ (by omega)]; omega)]
      exact hr
    have hi := h (32 * u + 1) (by omega) (by omega) hc lo
    rw [show 3 * (32 * u + 1) - 1 = 96 * u + 2 by omega,
      ri (96 * u + 2) (48 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (48 * u + 1) (72 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (72 * u + 2) (36 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (36 * u + 1) (54 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (54 * u + 2) (27 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (27 * u + 1) ((27 * u + 1) / 2) (by rw [ss_even _ (by omega)]),
      ← ri (9 * u) ((27 * u + 1) / 2) (by rw [ss_odd _ (by omega)]; omega)] at hi
    exact hi
  · intro h c hc c4 hm hr
    have hm' : c % 64 = 33 := by simpa using hm
    obtain ⟨u, rfl⟩ : ∃ u, c = 32 * u + 1 := ⟨c / 32, by omega⟩
    have hu : u % 2 = 1 := by omega
    have r1 : ReachesOne u := by
      rw [show 32 * u + 1 - 1 = 32 * u by omega,
        ri (32 * u) (16 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (16 * u) (8 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (8 * u) (4 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (4 * u) (2 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (2 * u) u (by rw [ss_even _ (by omega)]; omega)] at hr
      exact hr
    have r9 := h u hu r1
    rw [show 3 * (32 * u + 1) - 1 = 96 * u + 2 by omega,
      ri (96 * u + 2) (48 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (48 * u + 1) (72 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (72 * u + 2) (36 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (36 * u + 1) (54 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (54 * u + 2) (27 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (27 * u + 1) ((27 * u + 1) / 2) (by rw [ss_even _ (by omega)]),
      ← ri (9 * u) ((27 * u + 1) / 2) (by rw [ss_odd _ (by omega)]; omega)]
    exact r9

/-- **Collatz ⇔ `R(u) → R(27u)` for every odd `u`.** -/
theorem collatz_iff_mul_twenty_seven :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ u, u % 2 = 1 → ReachesOne u → ReachesOne (27 * u) := by
  rw [collatz_iff_crest_129_mod_256]
  constructor
  · intro h u hu hr
    have hc : (128 * u + 1) % 256 ∈ [129] := by
      have : (128 * u + 1) % 256 = 129 := by omega
      simpa using this
    have lo : ReachesOne (128 * u + 1 - 1) := by
      rw [show 128 * u + 1 - 1 = 128 * u by omega,
        ri (128 * u) (64 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (64 * u) (32 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (32 * u) (16 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (16 * u) (8 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (8 * u) (4 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (4 * u) (2 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (2 * u) u (by rw [ss_even _ (by omega)]; omega)]
      exact hr
    have hi := h (128 * u + 1) (by omega) (by omega) hc lo
    rw [show 3 * (128 * u + 1) - 1 = 384 * u + 2 by omega,
      ri (384 * u + 2) (192 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (192 * u + 1) (288 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (288 * u + 2) (144 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (144 * u + 1) (216 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (216 * u + 2) (108 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (108 * u + 1) (162 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (162 * u + 2) (81 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (81 * u + 1) ((81 * u + 1) / 2) (by rw [ss_even _ (by omega)]),
      ← ri (27 * u) ((81 * u + 1) / 2) (by rw [ss_odd _ (by omega)]; omega)] at hi
    exact hi
  · intro h c hc c4 hm hr
    have hm' : c % 256 = 129 := by simpa using hm
    obtain ⟨u, rfl⟩ : ∃ u, c = 128 * u + 1 := ⟨c / 128, by omega⟩
    have hu : u % 2 = 1 := by omega
    have r1 : ReachesOne u := by
      rw [show 128 * u + 1 - 1 = 128 * u by omega,
        ri (128 * u) (64 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (64 * u) (32 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (32 * u) (16 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (16 * u) (8 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (8 * u) (4 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (4 * u) (2 * u) (by rw [ss_even _ (by omega)]; omega),
        ri (2 * u) u (by rw [ss_even _ (by omega)]; omega)] at hr
      exact hr
    have r27 := h u hu r1
    rw [show 3 * (128 * u + 1) - 1 = 384 * u + 2 by omega,
      ri (384 * u + 2) (192 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (192 * u + 1) (288 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (288 * u + 2) (144 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (144 * u + 1) (216 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (216 * u + 2) (108 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (108 * u + 1) (162 * u + 2) (by rw [ss_odd _ (by omega)]; omega),
      ri (162 * u + 2) (81 * u + 1) (by rw [ss_even _ (by omega)]; omega),
      ri (81 * u + 1) ((81 * u + 1) / 2) (by rw [ss_even _ (by omega)]),
      ← ri (27 * u) ((81 * u + 1) / 2) (by rw [ss_odd _ (by omega)]; omega)]
    exact r27

end CollatzConjecture.CrestClassThin
