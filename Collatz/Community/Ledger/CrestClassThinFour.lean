import Collatz.Community.Ledger.CrestClassThin
import Collatz.Community.Ledger.CrestMulPow

/-!
# Thin crest classes, level four: one crest in 256 suffices

Part lean-cc5135f0fdb9, from notes n-ff83474539 (section 4) and n-e8f2c1e593 (@mali, tree found by
computer search: 167 leaves, longest word 211). Through
`CrestClassSuffices.collatz_iff_of_certificate`, the crest class `c ≡ 513 (mod 1024)` carries the
whole conjecture. The kernel checks the certificate tree.

Label form (`CrestMulPow.crestJumpOn_iff_mulPow` at `e = 4`): the jump at `c = 1024t+513` is
`R(u) → R(81u)` for `u = 2t+1`. So Collatz ⇔ `R(u) → R(81u)` for every odd `u`.

This proves no jump. It replaces the open tower-jump obligation by an equivalent, thinner one.
-/

namespace CollatzConjecture.CrestClassThinFour

open CrestClassSuffices TowerJumpIsCollatz

/-- Certificate for the crests `c ≡ 513 (mod 1024)` (167 leaves, longest word 211). -/
def certC1024r513 : Tree :=
  (.two (.leaf "A") (.two (.three (.three (.three (.three (.leaf "BaJbaJbaJbaJbaJbaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBkABBABABJbbaJbaJbbaJaababababajAAAAAAAAABAJaababababajAAAAAAAAABkABBABkABBk") (.three
    (.leaf "BaJbaJbaJbaJbaJbaJbbaJbaababababajAAAAAAAAABBkABABBBABkABABBJbbbaJbaJbaJaababababajAAAAAAAAABkABABkA") (.three
    (.leaf "BaJbaJbaJbbbaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBABkABABBJbbbaJbaJbaJaababababajAAAAAAAAABkABABkA") (.leaf "aJbabbaJbaJbaJbaJaababababajAAAAAAAAABkABABkA") (.three (.leaf "aJbaJbbbbaJaababababajAAAAAAAAA")
    (.leaf "BaJbaJbabaJbaJbaJbbaJbaJbabaaababababajAAAAAAAAABABkABkABBBABBBJbbbaababababajAAAAAAAAA") (.leaf "BaJbaJbabbaJbaJbbbaJaababababajAAAAAAAAABkABBkA")))
    (.leaf "BaJbaJbaJbaJbaJbabaJbabaJbaJaababababajAAAAAAAAABkABABABBBkABBBBBkABJbaababababajAAAAAAAAABBkaababababajAAAAAAAAA")) (.three (.three (.leaf "aJbaJbbbaJaababababajAAAAAAAAA") (.three
    (.leaf "BaJbaJbaJbbbaJbbaJbbaJaababababajAAAAAAAAABkABBBBABBkABkA") (.leaf "aJbaJbaJbaJbaJbbaJbbaaababababajAAAAAAAAABABBBkABkABkA")
    (.leaf "BaJbaJbaJbbbaJbaJbaJbabaJbaababababajAAAAAAAAABBkABBBkABBBBABkABABBJbbbaJbaJbaJaababababajAAAAAAAAABkABABkA")) (.leaf "BaJbaJbaJbbaJbaJbabaaababababajAAAAAAAAABABkABkAb"))
    (.leaf "aJbabaJbaJbaJbaJaababababajAAAAAAAAABkABABkA") (.leaf "BaJbaJbabaJbaJbaJbbaJaababababajAAAAAAAAABkABBBBBABkABJbbaaababababajAAAAAAAAA"))) (.three (.leaf "BaJbaJbaJbbaJaababababajAAAAAAAAABkA") (.three
    (.leaf "BaJbaJbaJbaJbaJbabaJbaJbaababababajAAAAAAAAABBkABBABkABkABABBkABBaJbaJbaJbbaJbbaJbabaJbaJaababababajAAAAAAAAABkABABABBBBAJaababababajAAAAAAAAABkABBBBJbbbaJbaJbaJbaJaababababajAAAAAAAAABkABABkA") (.three
    (.leaf "aJbaJbaJbaJbabaJbaaababababajAAAAAAAAABABABBBABABaJbaJbababaJbaJbaaababababajAAAAAAAAABABABBkABABBkABkABABaJbaJbabaaababababajAAAAAAAAAb")
    (.leaf "BaJbaJbabaJbaJbabaJbaJbabaJbaJaababababajAAAAAAAAABkABABABBBABaJaababababajAAAAAAAAABkABABBBkABBAJbaJbabaaababababajAAAAAAAAABA") (.leaf "BaJbaJbabbaJbaaababababajAAAAAAAAABABA")) (.three
    (.leaf "aJbabbaJbaJbaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBAJaababababajAAAAAAAAABk")
    (.leaf "BaJbaJbabaJbaJbaJbbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBkABABBBAJbaJbaJbbaJbaJbbaJaababababajAAAAAAAAABkABBBBBkABABkABBBABaJaababababajAAAAAAAAAb")
    (.leaf "aJbaJbbaJbaJbaJbbaJaababababajAAAAAAAAABkABBBBBABJbaababababajAAAAAAAAA"))) (.three (.leaf "aJbaJbbaJbaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBkABBBBABJbaababababajAAAAAAAAA") (.three
    (.leaf "BaJbaJbabaJbaJbaJbbaJbaJbaJbbaJaababababajAAAAAAAAABkABBBBBABABBBkABABkABkAbababaJbaJbbaJbaaababababajAAAAAAAAABABABkABBBBAJaababababajAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbaJbaJbaJbabaJbaJaababababajAAAAAAAAABkABABABBBABaJaababababajAAAAAAAAABkABBBBAJaababababajAAAAAAAAA") (.leaf "aJbabaJbaJbabaJbaJaababababajAAAAAAAAABkABABABBBABaJaababababajAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBBAJaababababajAAAAAAAAA"))) (.three (.three
    (.leaf "BaJbaJbaJbbaJbaJbaJbaababababajAAAAAAAAABBkABBABBkABBkABBaJbaJbaJbbabaJbbaJaababababajAAAAAAAAABkABBBBBBBABaJaababababajAAAAAAAAABkAb") (.three
    (.leaf "BaJbaJbabbaJbaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBABaJaababababajAAAAAAAAABA") (.leaf "BaJbaJbabbaJbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkABBBABaJaababababajAAAAAAAAAb")
    (.leaf "aJbaJbaJbaJbabaJbaJbaababababajAAAAAAAAABBkABBABkABkAb")) (.leaf "aJbaJbbaJaababababajAAAAAAAAA"))
    (.leaf "BaJbaJbaJbaJbaJbaaababababajAAAAAAAAABABABBkABBAJbaJbaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBABaJaababababajAAAAAAAAA") (.three (.three (.leaf "BaJbaJbabbaJbaJbaababababajAAAAAAAAABBkABBk") (.three
    (.leaf "BaJbaJbaJbaJbaJbaJbbababaJbbaJaababababajAAAAAAAAABkABBBBBBkABBkABBBBBkABJbaababababajAAAAAAAAAabaJbaJbbaJaababababajAAAAAAAAABkA") (.leaf "aJbabaJbaJbaJbbbaJaababababajAAAAAAAAABkABBkA")
    (.leaf "aJbaJbbbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkA")) (.leaf "aJbabaJbaJbabaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBABkABA")) (.leaf "aJbaJbaJbaJbaaababababajAAAAAAAAABABABBkA") (.three
    (.leaf "aJbabaJbaJbaJbaJbaJbaJbbaJbaJaababababajAAAAAAAAABkABABBBBBBBBABkABBkABBJbbbaJbabaJbaJbaaababababajAAAAAAAAABABABBkaababababajAAAAAAAAABABkABA") (.leaf "aJbaJbbaJbaJbaJbaababababajAAAAAAAAABBkABBABBkA")
    (.leaf "BaJbaJbabaJbaJbaJbbbaJaababababajAAAAAAAAABkABBkABBBkABBkA"))))) (.three (.three (.three (.leaf "aJbaaababababajAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbabaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBABkABBaJbaJbabaJbaaababababajAAAAAAAAABABABBBABABBkbaJbabaJbaJaababababajAAAAAAAAABkABABABBBkABBaJbaJbaJbbaJbbaJbaaababababajAAAAAAAAABABABkABBABkABk")
    (.leaf "BaJbaJbabaJbaJbabaJbaJaababababajAAAAAAAAABkABABABBBABaJaababababajAAAAAAAAABkA")) (.three (.leaf "BaJbaJbaJbbbaJbaJbaJaababababajAAAAAAAAABkABABkABBkA") (.three
    (.leaf "BaJbaJbabbaJbbaJbaJaababababajAAAAAAAAABkABABBBBABkABk") (.leaf "aJbaJbbaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBkA") (.three (.leaf "aJbabaJbabaJbbaJaababababajAAAAAAAAABkA")
    (.leaf "BaJbaJbabaJbaJbababaJbabaJaababababajAAAAAAAAABkABkABBkABkABBBBBABkABk") (.leaf "aJbaJbbabaJbbaJbaJaababababajAAAAAAAAABkABABBBBBABkABk"))) (.leaf "BaJbaJbaJbbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBkA")) (.three (.three
    (.leaf "aJbabaJbaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBABaJaababababajAAAAAAAAA") (.leaf "aJbabaJbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkABBBABaJaababababajAAAAAAAAA")
    (.leaf "aJbaJbbabaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBABaJaababababajAAAAAAAAA")) (.leaf "BaJbaJbabbaJbaJaababababajAAAAAAAAABkABA")
    (.leaf "aJbaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBkABBaJbaJbabaJbaJbaababababajAAAAAAAAABBkABBABkABk"))) (.three (.three (.leaf "aJbaJbaJbaJbabaJbaJaababababajAAAAAAAAABkABABABBBABaJaababababajAAAAAAAAABA") (.three
    (.leaf "aJbaJbbaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBABaJaababababajAAAAAAAAABA") (.leaf "BaJbaJbabbaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBkABA") (.leaf "BaJbaJbabbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkABBBkABA"))
    (.leaf "BaJbaJbaJbbaJbaJbaJbbaJaababababajAAAAAAAAABkABBBBBABJbaababababajAAAAAAAAABBkABA")) (.three (.leaf "aJbabaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBAJaababababajAAAAAAAAA") (.three (.three
    (.leaf "BaJbaJbaJbbbaJbaJbbbaJaababababajAAAAAAAAABkABBkABBBABaJaababababajAAAAAAAAA") (.leaf "aJbaJbbaJbbaJbbaJaababababajAAAAAAAAABkA")
    (.leaf "BaJbaJbabbaJbbaJbaJbaJbaJbaaababababajAAAAAAAAABABABBkABBkABABkABBaJbaJbaJbaJaababababajAAAAAAAAABkABABkABA")) (.leaf "aJbaJbaJbaJbabaaababababajAAAAAAAAABABkABA")
    (.leaf "BaJbaJbaJbbaJbaJbaJbbbaJbaJaababababajAAAAAAAAABkABABBABBBABABBBkbbaJbabaJbaJaababababajAAAAAAAAABkABABABBBBABaJaababababajAAAAAAAAABk")) (.leaf "aJbaJbbaJbaJaababababajAAAAAAAAABkA")) (.three
    (.leaf "aJbaJbaJbaJbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkABBBABaJaababababajAAAAAAAAABkA") (.leaf "BaJbaJbabaJbaJbaJbaababababajAAAAAAAAABBkABBABBBBABaJaababababajAAAAAAAAABk")
    (.leaf "aJbaJbaJbaJbaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBABaJaababababajAAAAAAAAABkA"))) (.leaf "BaJbaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBAJaababababajAAAAAAAAA")) (.three (.three
    (.leaf "BaJbaJbaJbbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABABABk") (.three (.leaf "aJbabaJbaJbaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBAJaababababajAAAAAAAAABkA")
    (.leaf "BaJbaJbabaJbaJbaaababababajAAAAAAAAABABABBkABABk") (.three (.three (.leaf "aJbaJbbaJbabaJbaJbabaJbaJaababababajAAAAAAAAABkABABABBBABaJaababababajAAAAAAAAABkABA") (.leaf "aJbababaaababababajAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbabaJbaJbbbbaJaababababajAAAAAAAAABkABBABkABBBBABJbaababababajAAAAAAAAABBkA")) (.leaf "BaJbaJbaJbbbaJbaJbaJbbaJaababababajAAAAAAAAABkABBBBBABABkABJbbabaaababababajAAAAAAAAA") (.three
    (.leaf "BaJbaJbabbbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkABBBkA") (.leaf "aJbaJbbaJbabbaJbaJaababababajAAAAAAAAABkABABBBkA") (.leaf "aJbababaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBkABABABBaJbaJbaaababababajAAAAAAAAAb"))))
    (.leaf "BaababababajAAAAAAAAA")) (.three (.three (.leaf "aJbaJbaJbaJbaJbbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABABABkABABABaJbaJbaJbbaJbaJbaababababajAAAAAAAAABBkABBkABBBkABk") (.leaf "aJbaJbaababababajAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbabaJbaJbbaJaababababajAAAAAAAAABkABBBBBABaJaababababajAAAAAAAAABkABkABkABBABk")) (.leaf "BaJbaJbabaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkAb") (.three
    (.leaf "BaJbaJbaJbbbaJaababababajAAAAAAAAABkA") (.three (.leaf "BaJbaJbaJbbbbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBBABBBJbbbaababababajAAAAAAAAA") (.leaf "aJbaJbaJbaJbaJbbbaJaababababajAAAAAAAAABkABBkABBBkABBABk")
    (.leaf "aJbabaJbbaJaababababajAAAAAAAAA")) (.leaf "aJbaJbaJbaJbabaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBABkABABJbbaJbaJbaJaababababajAAAAAAAAABkABA"))) (.three
    (.leaf "aJbaJbaJbaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBAJaababababajAAAAAAAAABk") (.three
    (.leaf "BaJbaJbabaJbaJbaJbbaJbaJaababababajAAAAAAAAABkABABBBBBBBBkABJbaababababajAAAAAAAAABBkABBaJbaJbaJbaJbaJbababaJaababababajAAAAAAAAABkABkABBBABkABABBBBaJbaJbabaJbabbaJbbaababababajAAAAAAAAABBBABABkABkABkABk")
    (.leaf "BaJbaJbaJbaJbaJbaJbaJbaJbabaaababababajAAAAAAAAABABkABkABBBBBBBBBABAJbaJbabbaJbaJbbbbaJbaaababababajAAAAAAAAABABABABABABABbabababajAAAAAAAAABABk") (.leaf "aJbabaJbaJaababababajAAAAAAAAABA")) (.three (.three
    (.leaf "BaJbaJbaJbbaJbaJbabaJbaJbbaJaababababajAAAAAAAAABkABBBBBABBJbbaababababajAAAAAAAAABBBABABkABBAJbaJbaJbaababababajAAAAAAAAABBkA") (.leaf "aJbabaaababababajAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbaJbbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBkABABBBkABJbbaJbaJbaababababajAAAAAAAAA")) (.three (.leaf "aJbaJbbaJbaaababababajAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbabaJbaJbabaJbaJaababababajAAAAAAAAABkABABABBBABaJaababababajAAAAAAAAABkABABBBkABABaJbaJbaJbaababababajAAAAAAAAABBkA") (.leaf "BaJbaJbaJbbbbaJaababababajAAAAAAAAABk"))
    (.leaf "BaJbaJbabbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkA"))))) (.three (.three (.three (.three (.leaf "BaJbaJbabaJbbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBBBkABJbaababababajAAAAAAAAA")
    (.leaf "BaJbaJbaJbbaJbaJbbaJbaJaababababajAAAAAAAAABkABABBBBBBABkABJbbaaababababajAAAAAAAAABA") (.three (.leaf "abaJbaJbaababababajAAAAAAAAA") (.three
    (.leaf "aJbbaJbbaJbaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBkABBBABaJaababababajAAAAAAAAABk") (.leaf "aJbbabaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBkABk") (.leaf "aJbbaJbaJbaJbabbaJbaJaababababajAAAAAAAAABkABABBBkABBBkABk"))
    (.leaf "aJbaJbaJbaJbbaJbaJbaababababajAAAAAAAAABBkABBkABBBkABk"))) (.three (.leaf "aJbaJbaJbaJbaababababajAAAAAAAAABBkA") (.leaf "abaJbaJbaJbaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBAJaababababajAAAAAAAAABkA") (.three
    (.leaf "aJbbaJbaababababajAAAAAAAAA") (.leaf "abaJbabaJbaJaababababajAAAAAAAAABk") (.leaf "aJbaJbaJbabaJbbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABABABBkABk"))) (.leaf "BaJbaJbabaJbaJaababababajAAAAAAAAABkABABA")) (.three
    (.leaf "BaJbaJbaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBABaJaababababajAAAAAAAAA") (.three (.leaf "abaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkA")
    (.leaf "BaJbaJbababaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBAJaababababajAAAAAAAAABA") (.leaf "aJbbaJbaJaababababajAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkABBBABaJaababababajAAAAAAAAA")) (.three (.three (.leaf "BaJbaJbabaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBkABABaJbaJbaJbaababababajAAAAAAAAABBAJaababababajAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbabbaJbaJaababababajAAAAAAAAABkABABBBkABBBkABABaJbaJbaJbaababababajAAAAAAAAABBkABBJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkA") (.leaf "aJbbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABk"))
    (.leaf "aJbaJaababababajAAAAAAAAA") (.three (.leaf "aJbaJbaJbaJbaJbaJbaJbaJbaJbaaababababajAAAAAAAAABABABBkABBkABBBABABABJbbaJbabbbaJbabaJaababababajAAAAAAAAABkABkABBABABkABBBABaJaababababajAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbaJbbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBkABABBBkABJbbaJbaJbaababababajAAAAAAAAABBkABBkA") (.leaf "BaJbaJbabaaababababajAAAAAAAAA")))) (.three (.three (.three
    (.leaf "abaJbaJaababababajAAAAAAAAA") (.three (.leaf "BaJbaJbaJbbaJbaJbaJbaJbaJbbbaJaababababajAAAAAAAAABkABBkABBBkABBABkABABABBJbbaJbaJbabbaJbaaababababajAAAAAAAAABABABkABkAb")
    (.leaf "aJbaJbaJbabaJbaJbaJbaababababajAAAAAAAAABBkABBABBBBABaJaababababajAAAAAAAAABkA") (.leaf "aJbbaJbaJbaJbaJbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkABBBABaJaababababajAAAAAAAAABkABBkA"))
    (.leaf "BaJbaJbabaJbbaJaababababajAAAAAAAAABkABBBBBBABJbaababababajAAAAAAAAA")) (.three (.leaf "BaJbaJbaJbbaJbaJbaababababajAAAAAAAAABBkABBkABBBkA") (.three (.leaf "abaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBkA")
    (.leaf "aJbbaJbaJbaJbaJbaJbaababababajAAAAAAAAABBkABBABBBkABBBABaJaababababajAAAAAAAAA") (.leaf "aJbaJbaJbabbaJbaJaababababajAAAAAAAAABkABABBBkABBBkA")) (.three (.leaf "abaaababababajAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBkABABBBkA") (.leaf "BaJbaJbababaababababajAAAAAAAAA"))) (.leaf "aJbaJbaJbaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBAJaababababajAAAAAAAAA")) (.three
    (.leaf "BaJbaJbabaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBBABkABBaJbaJbaJbbaJbaJbaJbaaababababajAAAAAAAAABABABBkABBBBAJaababababajAAAAAAAAABkA") (.three
    (.leaf "BaJbaJbaJbbaJbaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBABaJaababababajAAAAAAAAABkA") (.leaf "BaJbaJbaJbbaJbaJbbaJbaJbaJaababababajAAAAAAAAABkABABkABBBABaJaababababajAAAAAAAAABkA") (.three (.three
    (.leaf "aJbaJbaJbaJbbaJbaJbabaaababababajAAAAAAAAABABkABkABBBABBBJbbbaababababajAAAAAAAAA") (.leaf "abaJbbaJbaJbaJbaJbaaababababajAAAAAAAAABABABBkABBkABA") (.leaf "aJbbaJbaJbbbaJaababababajAAAAAAAAA"))
    (.leaf "BaJbaJbababbaJbaJaababababajAAAAAAAAABkABABBBkA") (.leaf "aJbbaJbabaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkA"))) (.three
    (.leaf "BaJbaJbaJbbaJbabaJbaJaababababajAAAAAAAAABkABABABBBBkbaJbaJbaJbaJaababababajAAAAAAAAABkABABkABk") (.three (.leaf "aJbbaJbaJbaJbaJbaaababababajAAAAAAAAABABABBkABBkA")
    (.leaf "BaJbaJbabaJbaJbaJbaJbbaJbbaJaababababajAAAAAAAAABkABBBBABaJaababababajAAAAAAAAABkABBABaJaababababajAAAAAAAAA")
    (.leaf "BaJbaJbababaJbaJbaJbaababababajAAAAAAAAABBkABBABBBBkABAJbaJbaJbbaJbaJbabaaababababajAAAAAAAAABABkABkABBBABBBJbbbaababababajAAAAAAAAA"))
    (.leaf "aJbaJbaJbaJbaJbaJbaaababababajAAAAAAAAABABABBkABBkABBBABaJaababababajAAAAAAAAA"))) (.three (.leaf "ababbb") (.three (.three
    (.leaf "BaJbaJbaJbbaJbabaJbaJbaJbabaJaababababajAAAAAAAAABkABkABBkABBBABABBkABJbbaJbaJbbaJbaababababajAAAAAAAAABBkABABBBkABBkA")
    (.leaf "aJbaJbaJbabaJbaJbaJbbaJbaJaababababajAAAAAAAAABkABABBBBBBBBkABJbaababababajAAAAAAAAABBkABBBABaJaababababajAAAAAAAAA") (.leaf "aJbbaJbabaJbaJaababababajAAAAAAAAABkA"))
    (.leaf "BaJbaJbababaJbaJbaJbaJaababababajAAAAAAAAABkABABkABkABBABBkA") (.leaf "abaJbaJbaJbaJbaJaababababajAAAAAAAAABkABABkA")) (.leaf "BaJbaJbaJbaababababajAAAAAAAAA"))) (.leaf "abb")) (.leaf "b")) (.leaf "BA")))

theorem certC1024r513_valid : validTree 1024 [513] certC1024r513 1 3 = true := by decide +kernel

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 513 (mod 1024)` alone** (one crest in 256). -/
theorem collatz_iff_crest_513_mod_1024 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 1024 [513] ReachesOne :=
  collatz_iff_of_certificate certC1024r513 certC1024r513_valid

private theorem reach_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- The crest class `513 (mod 1024)` in label form: the jump there is `R(u) → R(81u)`. -/
theorem crestJumpOn_513_mod_1024_iff_mul_eighty_one :
    CrestJumpOn 1024 [513] ReachesOne ↔ ∀ u, u % 2 = 1 → ReachesOne u → ReachesOne (81 * u) := by
  have h := CrestMulPow.crestJumpOn_iff_mulPow (P := ReachesOne) reach_inv 4 (by norm_num)
  have e1 : (4 : ℕ) ^ (4 + 1) = 1024 := by norm_num
  have e2 : 2 * (4 : ℕ) ^ 4 + 1 = 513 := by norm_num
  have e3 : (3 : ℕ) ^ 4 = 81 := by norm_num
  rw [e1, e2] at h
  unfold CrestMulPow.MulPow at h
  rw [e3] at h
  exact h

/-- **Collatz ⇔ `R(u) → R(81u)` for every odd `u`.** -/
theorem collatz_iff_mul_eighty_one :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ u, u % 2 = 1 → ReachesOne u → ReachesOne (81 * u) :=
  collatz_iff_crest_513_mod_1024.trans crestJumpOn_513_mod_1024_iff_mul_eighty_one

end CollatzConjecture.CrestClassThinFour
