import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 10 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece021 : Tree :=
    (.three (.leaf "BaJbaJbabaJaabababababajAAAAAAAAAAA") (.three (.three (.three (.three (.leaf
    "aJbaJbbaJbbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkABBk") (.leaf
    "BaJbaJbabbabbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk") (.leaf
    "aJbabaJbaJbbababaJbaJaabababababajAAAAAAAAAAABBBkABABBkABBk")) (.leaf
    "BaJbaJbabaJbaJbabababaJbaJaabababababajAAAAAAAAAAABBBkABABBABABBABBkABBJbbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbbbaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABABJbaJbaJbaJbbbababbaJbaabababababajAAAAAAAAAAABABABABBBkABkABkABBJbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.leaf "BaJbaJbabbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.three (.leaf
    "BaJbaJbaJbbbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBABBkABBJbbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbabaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAABBkA")
    (.leaf "aJbaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkA")) (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBABBkABBJbbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.leaf "aJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBk") (.three (.three (.leaf
    "aJbaJbaJbaJbabababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABBkABBBBkABBaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABk")
    (.leaf "aJbaJbbabbaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbabaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABA"))
    (.leaf
    "BaJbaJbabbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBAJaabababababajAAAAAAAAAAABBBABABBABBkABBJbbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk"))
    (.leaf "aJbabaJbaaabababababajAAAAAAAAAAA"))) (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBBBBABaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbaJbbabaJbaJaabababababajAAAAAAAAAAABBBkABABABk") (.leaf
    "aJbaJbaJbaJbabaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABABk") (.three (.leaf
    "aJbabaJbaJbbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABABk") (.leaf
    "aJbaJbaJbaJbaJbbaJbabbaJbaJbaabababababajAAAAAAAAAAABABkABBkABBkABABABk") (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABBABABkABAJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "aJbaJbbaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABkABBABBaJbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABkABk")
    (.three (.leaf
    "BaJbaJbabbaJbbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABkABBBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbbaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABkABAJbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBABABABBBaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbbaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABk"))) (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABABBkABk") (.leaf
    "BaJbaJbabbabaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "aJbaJbbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABkABBABBaJbaJbaJbbabaJbbabaJaabababababajAAAAAAAAAAABBBABABBkABABkABk"))
    (.three (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbbbaJbaabababababajAAAAAAAAAAABABABBABBBkABkABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbaJbbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBkABABBBBkABBaJbaJbabaJbababbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkABkABkA")
    (.leaf "aJbaJbaJbaJbabaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkABk"))
    (.three (.leaf "BaJbaJbabbabbaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.three (.leaf
    "aJbaJbbabbaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABkABkababaJbbaJbaJaabababababajAAAAAAAAAAABBBkA")
    (.leaf
    "aJbabaJbaJbaJbaJbababbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAABABABBBBABkABkABBJbbbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.leaf "aJbabaJbabaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkABk")) (.leaf
    "aJbaJbbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABk")) (.leaf
    "aJbabaJbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABBBBkABBaJbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABkABk"))
    (.three (.leaf
    "BaJbaJbaJbbbaJbababaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABABkABkABBBkbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABk")
    (.leaf "aJbaJbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "BaJbaJbaJbbbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBBBkbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf "BaJbaJbabbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABk") (.three (.leaf
    "aJbabaJbabaJbaJbaabababababajAAAAAAAAAAABA") (.leaf "BaJbaJbabbabbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbbaJbababaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABBABkABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbabaJbbaJbababaJaabababababajAAAAAAAAAAABBBABBkABkABBBABkABAJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk")
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbabbaabababababajAAAAAAAAAAABkABBBABBBBABABABBBaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBJbaJbaJbabaJbaJbbababaabababababajAAAAAAAAAAABABBBBBBAJaabababababajAAAAAAAAAAA")))
    (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABAJbaJbaJbaJaabababababajAAAAAAAAAAABBBkbbb"))))

theorem piece021_valid : validTree 4096 [2049] piece021 324 196 = true := by decide +kernel

def piece022 : Tree :=
    (.three (.leaf "BaJbaJbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkABBBkbbbb") (.three (.three
    (.three (.three (.leaf "aJbaJbbabbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbb") (.leaf
    "aJbabaJbabaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBJbaJbaJbaJbbabbaabababababajAAAAAAAAAAABkABBBBBBABABABkABk")
    (.three (.leaf
    "BaJbaJbabbaJbbaJbaJbabbaJbaaabababababajAAAAAAAAAAABBABABBABBkABBBBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbabaJbaJbaJbbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBkABBBBkbb")
    (.leaf
    "aJbabaJbaJbaJbaJbabaJbbaJbbaaabababababajAAAAAAAAAAABBkABABBkABBABBBABBABaJbaJbababaJbbabbaJaabababababajAAAAAAAAAAABBBBBABBBJbbbaabababababajAAAAAAAAAAA")))
    (.leaf
    "aJbabaJbaJbbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBBkABABkABkAbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.three (.leaf
    "aJbaJbbaJbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.leaf "aJbabaJbaJbbaJbbaaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbbaJbbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABA") (.leaf
    "aJbaJbbabbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkbb") (.leaf
    "aJbaJbbaJbbaJbaJbabbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkABBBABBJbbbaJbabaJbaabababababajAAAAAAAAAAABABA"))))
    (.three (.leaf
    "BaJbaJbabaJbaJbababaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBkABABBBBABABJbbaJbaJbbbabaJbabababaaabababababajAAAAAAAAAAABBABBkABABBBkABBJbbbaJbaJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "aJbaJbbabaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBABBBkbaJbaJbaJbbbaJbabbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBkABABkABkABBBBkbbbb")
    (.three (.leaf "aJbabaJbabaJbaJbbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABABkABBkABBBBBkbbbb") (.leaf
    "aJbaJbbabbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbabaJbabbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABkABBkABBBBBkbbbb")) (.leaf
    "BaJbaJbabbabaJbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkABkABBBBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbaJbaJbababaaabababababajAAAAAAAAAAABBABBkABA")) (.three (.leaf
    "BaJbaJbabbaJbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA") (.three
    (.leaf "BaJbaJbaJbbbaJbabaJbbabaJaabababababajAAAAAAAAAAABBBABABBkABBBBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABABABkABk") (.leaf
    "BaJbaJbabbaJbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA")))) (.three
    (.three (.leaf
    "aJbaJbbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBABBBkbbaJbabaJbaJbbaabababababajAAAAAAAAAAABA")
    (.three (.leaf
    "BaJbaJbabbabbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA") (.three
    (.leaf
    "aJbaJbbabaJbaJbaJbaJbaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBBkABABBABkABABBaJbaJbaJbbabaJbbbabaabababababajAAAAAAAAAAABABBABBBBkABBABBBkbbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbbbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbabbababaJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbabbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbbabaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBABaJaabababababajAAAAAAAAAAABBBBkbbbb"))
    (.leaf
    "BaJbaJbabaJbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBBJbbbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBBBBBAJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAABBBBBBkbbbb")
    (.three (.leaf "aJbaJbbabbaJbbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbaJbbabaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbbabbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA") (.leaf
    "BaJbaJbabbabbaJbbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "aJbaJbbabaJbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBAJaabababababajAAAAAAAAAAA"))) (.leaf
    "BaJbaJbabbabaJbaJbaJbaabababababajAAAAAAAAAAABABkA"))) (.three (.leaf
    "BaJbaJbabaJbaJbabaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABBABABkABkabbaJbabaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBBBBBBAJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbaJbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBABABBBBkbbbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbabbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkABABBABABBBBkABABaJbaJbababbbaJbbaJaabababababajAAAAAAAAAAABBBBBBABaJaabababababajAAAAAAAAAAABBBBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBBBBAJaabababababajAAAAAAAAAAA"))) (.three
    (.three (.three (.three (.leaf "BaJbaJbabbabbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabbaJbaJbaJbaJbbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBABkABkABkABBBBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbabaJbaJbababaaabababababajAAAAAAAAAAABBABBkABkA") (.leaf
    "aJbaJbaJbaJbaJbbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBkABABBBBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf "aJbaJbbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbaJbbabbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBkABBkABkABkABBBkbbbb") (.leaf
    "aJbaJbbaJbaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABkABBBBBkbbbb")) (.leaf
    "aJbaJbaJbaJbabaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABBABABJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABABaJbaJbababbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBkABBABBBAJbaJbabababbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkABBBBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbaJbaJbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBBkABABaJbaJbabaJbbbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBABkABBJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABkABBaJbaJbaJbbaJbbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBkABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbaJbbaJbaJbaJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkABkABkABBBkbbbb") (.leaf
    "BaJbaJbaJbbaJbaJbabbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbabaJbaJbaJbaabababababajAAAAAAAAAAABABk"))) (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABBkABkABkABBBkbbbb") (.leaf
    "BaJbaJbaJbbbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBABaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBBJbbaJbaJbaJbbaJbbababbaJaabababababajAAAAAAAAAAABBBBBkABBkABBkABkABkABkbbbb")
    (.three (.leaf
    "aJbaJbaJbaJbababaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBkABABBBBkABJbbaJbabababaJbaaabababababajAAAAAAAAAAABBABkABABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBABBkbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBABBkbaJbabaJbaJbbaabababababajAAAAAAAAAAABkA")))))

theorem piece022_valid : validTree 4096 [2049] piece022 324 304 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive
