import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 22 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece053 : Tree :=
    (.three (.leaf "ababbb") (.three (.three (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBkABABBBkABBkA")
    (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABaJaabababababajAAAAAAAAAAABBBkABABaJbaJbaJbaJbaJbaJbbbaabababababajAAAAAAAAAAABkABkABBBABABBBkABBkA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABaJaabababababajAAAAAAAAAAABBBBkABABBkbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBkA"))
    (.three (.leaf "BaJbaJbabaJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBBkABBkA") (.leaf
    "BaJbaJbababaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBkABBkA") (.leaf
    "BaJbaJbabaJbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABBkABABBJbbaJbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABkA"))
    (.three (.leaf
    "BaJbaJbaJbbaJbabaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBABkABBABBBkABkABBaJbaJbaJbbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "abaJbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "abaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA"))) (.three (.leaf
    "ababbababbb") (.leaf
    "BaJbaJbabaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABBBkABBkA")
    (.leaf "aJbaJbaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABkA"))
    (.three (.leaf "aJbbaJbabaJbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbbaJbaJbbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBBBBBAJaabababababajAAAAAAAAAAABaJbaJbabbaJbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBJbbaabababababajAAAAAAAAAAABA")
    (.leaf "BaJbaJbababbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkA")) (.three (.leaf
    "abaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "abaJbaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkA") (.leaf
    "BaJbaJbabaJbbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkA")))) (.three (.three (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABkABBkbababaJbbabbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBABABABBkbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBkABkA")
    (.leaf "aJbaJbaJbaJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkABkA") (.leaf
    "aJbaJbaJbabbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBkbbbb")) (.three (.three (.leaf
    "ababbabaJbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbababbbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBABBBkABkABBaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBkbbbb")) (.leaf
    "ababbaJbaJaabababababajAAAAAAAAAAA") (.leaf "aJbbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBkbbbb"))
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBkABABBJbbbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABABBaJbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBJbbaabababababajAAAAAAAAAAABA"))
    (.leaf "BaJbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkA") (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBkA"))
    (.three (.leaf "abaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.three (.three (.leaf
    "abaJbaJbaJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABkA") (.leaf
    "aJbbaJbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbbb") (.leaf
    "BaJbaJbabaJbbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBABaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBABBkA") (.leaf "ababbabbabb")) (.leaf
    "ababbabbb"))) (.three (.leaf "BaJbaJbaJbaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABABaJbaJbaJbbaJbababbaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABBBkABkA")
    (.leaf "BaJbaJbababbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")) (.three (.three (.leaf
    "abaJbbbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk")
    (.three (.leaf "BaJbaJbaJbbaJbabaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBkABkABABBkA") (.leaf
    "aJbbaJbabaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABJbaabababababajAAAAAAAAAAABABABBBJbbbbaJbabaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBkABBBBBABaJaabababababajAAAAAAAAAAABaJbaJbaJbbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbabaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABJbaabababababajAAAAAAAAAAAaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbabaJbbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABBkA"))
    (.leaf "aJbbaJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbaJbaJbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABBkABBABJbbaJbabaJbbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkABkABA")
    (.leaf "aJbaJbaJbabaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBkABkA") (.leaf
    "aJbaJbaJbaJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBBkABkA"))) (.three (.leaf
    "BaJbaJbaJbaJbaJbabbbaJbaJaabababababajAAAAAAAAAAABBBkABBABABkABBABkABBaJbaJbabaJbaJbbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABkABBkA")
    (.leaf "abaJbaJbaJbaaabababababajAAAAAAAAAAA") (.three (.leaf "ababaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbababaJbaabababababajAAAAAAAAAAABABkA") (.three (.leaf
    "aJbaJbaJbabbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABkABABBkA") (.leaf
    "BaJbaJbabaJbbbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABkABABBkA") (.leaf
    "aJbbaJbababaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBABkABBBJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABA")))))
    (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABJbaabababababajAAAAAAAAAAABABABBJbbbaJbabaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBkbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABBkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABJbaabababababajAAAAAAAAAAAaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAABBkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBJbbbbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABkABkA"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABABBkABABBJbbbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBaJbaJbaJbbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABkABBBBABJbaJbaJbabbbabaJbaaabababababajAAAAAAAAAAABBABkABkABBABBkABBkA")
    (.leaf "aJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkA") (.leaf
    "BaJbaJbabaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkA")) (.three (.three (.leaf
    "BaJbaJbababbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBABkABBBBaJbaJbaJbbaJbbaJbbbbbaaabababababajAAAAAAAAAAABBkABBABABABBkABABaJbaJbababaabababababajAAAAAAAAAAAb")
    (.leaf "ababaJbaJbabaJaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABkABk")) (.leaf
    "aJbbaJbaJbaJbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABABJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "abaJbbbabbbb")))))

theorem piece053_valid : validTree 4096 [2049] piece053 108 92 = true := by decide +kernel

def piece054 : Tree :=
    (.leaf "abb")

theorem piece054_valid : validTree 4096 [2049] piece054 36 32 = true := by decide +kernel

def piece055 : Tree :=
    (.leaf "b")

theorem piece055_valid : validTree 4096 [2049] piece055 12 12 = true := by decide +kernel

def piece056 : Tree :=
    (.leaf "BA")

theorem piece056_valid : validTree 4096 [2049] piece056 4 6 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive
