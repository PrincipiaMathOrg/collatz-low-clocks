import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 9 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece019 : Tree :=
    (.three (.three (.three (.three (.leaf "BaJbaJbabbababaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBBkABABBABABJbaJbaJbaJbbbababaJaabababababajAAAAAAAAAAABBBABBABkABkABBJbbbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkA"))
    (.leaf "BaJbaJbabbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbaJbbaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBABABJbaJbaJbaJbbbababaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBABBBBkABBBkbaJbaJbaJbbaabababababajAAAAAAAAAAABk")
    (.three (.leaf
    "aJbaJbbaJbbaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkABBBBkbbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkA")
    (.three (.three (.leaf
    "BaJbaJbabbaJbaJbaJbaJbbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBABBBkABBkABAJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbaJbabaJbbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABBBkABBkABAJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbabaJbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABBkABBkABBJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbabbababaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbaJbaJbababaJbabbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBAJaabababababajAAAAAAAAAAAb") (.leaf
    "aJbaJbbabaJbaJbbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABBkABBkA") (.leaf
    "aJbaJbbaJbbaJbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAAb"))) (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBkABAJbaJbaJbbaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBBkbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.three (.three (.three (.leaf
    "aJbabaJbaJbaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkABABBAJbaJbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbaJbbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABBABBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbaJbbbaJbabbaJbabaaabababababajAAAAAAAAAAABBABBABkABBBBBBkbbbbb") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbbabaJbbaaabababababajAAAAAAAAAAABBkABABkABkA") (.leaf
    "aJbaJbbabaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBABBABBBBABaJaabababababajAAAAAAAAAAA"))) (.leaf
    "aJbabaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAAb") (.three (.leaf
    "aJbaJbbaJbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBJbbaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbabaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkA"))) (.three (.leaf
    "aJbaJbaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBJbbaabababababajAAAAAAAAAAABkA") (.leaf
    "aJbabaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABBkABkABBBJbbbaJaabababababajAAAAAAAAAAAb"))
    (.leaf "aJbabaJbaJbbaJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "aJbaJbaJbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "aJbaJbbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBABaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkbb"))) (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABkABBBkABBaJbaJbaJbaJbaJbababaJbaJbabaabababababajAAAAAAAAAAABABBBkABBkABkABBBkABABBBBaJbaJbaJbbaJbbabbabaJbaabababababajAAAAAAAAAAABABkABkABkA")
    (.leaf "BaJbaJbabbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabaJbaJbaJbaJbaJbaJbbbaabababababajAAAAAAAAAAABkABkABBBABABBBkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABAJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBABBBaJbaJbabaJbaJbbbaaabababababajAAAAAAAAAAABBkABBBBBAJaabababababajAAAAAAAAAAABBBABBJbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkbbbb")
    (.leaf
    "aJbaJbaJbaJbababaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBkABkABBBJbbbbabbaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "aJbaJbbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBBkbaJbaJbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBABaJaabababababajAAAAAAAAAAABBBBBJbbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBABBkABkABJbbaJbbbbbaJaabababababajAAAAAAAAAAABBBBkbbb")
    (.leaf
    "BaJbaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA")
    (.three (.three (.leaf
    "aJbabaJbaJbbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBABBBABBJbbbaJbabababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBABkA")
    (.leaf "BaJbaJbabbabaJbbbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbabaJbbaJbbaaabababababajAAAAAAAAAAABBkABABBkABBABBBABBJbbaJbaJbabaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABABkABk"))
    (.three (.three (.leaf "aJbaJbbaJbbaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABABkA") (.leaf
    "BaJbaJbaJbbbaJbaJbbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBkABkABBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbabaJbaJbbbbaJaabababababajAAAAAAAAAAABBBBkA")) (.leaf
    "aJbaJbbaJbbaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBABBBBkbbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA")
    (.leaf
    "aJbaJbaJbaJbababaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA"))
    (.leaf "aJbabaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBJbaJbaJbaJbbabbaabababababajAAAAAAAAAAABA")))
    (.three (.leaf "aJbaJbaJbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABkA") (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABABJbbaJbaJbbabbbaJbaabababababajAAAAAAAAAAABABABBBABkABBBABBBkbbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkA")
    (.leaf "BaJbaJbabbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbbaJbbaJbbabaJbaJaabababababajAAAAAAAAAAABBBkABABABABBBJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkA")
    (.leaf
    "BaJbaJbaJbbaJbaJbabbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBBABBBBBBJbbbbbbbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABBBABABBBkbaJbaJbaJbbbbbbabaJaabababababajAAAAAAAAAAABBBABkABBkABABBBJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkA")
    (.leaf
    "aJbaJbbaJbaJbaJbababaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBABkABJbbaaabababababajAAAAAAAAAAABBkABABkA")))
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBABkABBBABBBkbbaJbabaJbaaabababababajAAAAAAAAAAA"))))

theorem piece019_valid : validTree 4096 [2049] piece019 324 268 = true := by decide +kernel

def piece020 : Tree :=
    (.three (.leaf "aJbaJbaJaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "BaJbaJbabbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA") (.leaf
    "BaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbaJbaJbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBAJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkA") (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBAJbaJbabaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABABkABBBaJbaJbabaJbaJbbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBBABJbaJbaJbaJbbbbaJbaaabababababajAAAAAAAAAAABBABABABABABBBkbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "aJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA"))) (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBAJbaJbabaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABABABBABaJbaJbabaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABABBaJbaJbaaabababababajAAAAAAAAAAABBABk")
    (.three (.leaf "BaJbaJbabbaJbbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "BaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBAJbaJbabaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABABkABk"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBaJbaJbaJbaJbaJbabaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkABkABBABABkABk")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBaJbaJbaJbbabaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABBBABkABkabaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABkABk")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBABaJaabababababajAAAAAAAAAAA"))))

theorem piece020_valid : validTree 4096 [2049] piece020 324 88 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive
