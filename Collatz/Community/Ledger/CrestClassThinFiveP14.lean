import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 14 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece032 : Tree :=
    (.three (.three (.three (.leaf "aJbabaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA") (.three (.leaf
    "BaJbaJbaJbbbbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABABBkABk") (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBABBkABABkABABk")
    (.leaf "aJbaJbbaJbabaJbabaabababababajAAAAAAAAAAA")) (.leaf "aJbababaJbaaabababababajAAAAAAAAAAA")) (.three
    (.leaf "BaJbaJbaJbbbbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABABBkABk") (.three (.leaf
    "aJbababaJbaJbbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABABBaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABABBkABk")
    (.leaf
    "aJbabaJbaJbaJbabaJbbaJbabaaabababababajAAAAAAAAAAABBABBABkABABBkABBBBkABABaJbaJbaJbaJbaJbabbbaJbbaJaabababababajAAAAAAAAAAABBBBBBABBBJbbbaabababababajAAAAAAAAAAABkA")
    (.leaf "BaJbaJbaJbbbbbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")) (.leaf
    "BaJbaJbabbbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABABBBJbaJbaJbabaJbabbbbaabababababajAAAAAAAAAAABkABABBBABBBkABBBkA"))
    (.three (.leaf "BaJbaJbabbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbabaJbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABABkABkAbabababaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkA")
    (.leaf "aJbaJbbaJbaJbaJbaJbabaJbbaaabababababajAAAAAAAAAAABBkABABkABBkABBkA"))) (.three (.leaf
    "aJbaJbaJbaJbabbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAABBBBABABBkABk")
    (.three (.leaf
    "aJbaJbbaJbaJbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBBABABBkABk")
    (.leaf "aJbabaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABABBkABk") (.leaf
    "aJbaJbaJbaJbaJbbbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBAJaabababababajAAAAAAAAAAAbb")) (.leaf
    "aJbaJbaJbaJbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAABkAb"))) (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABk") (.three
    (.leaf
    "BaJbaJbabaJbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "BaJbaJbabbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "aJbaJbbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbaJbaJbaJbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkbaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBABABBkABk") (.leaf
    "aJbaJbbaJbaJbaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBJbbaabababababajAAAAAAAAAAABkABBkABBBBkbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBkABk"))
    (.leaf "BaJbaJbaJbbbbaJbaJbaaabababababajAAAAAAAAAAABBABkA"))))

theorem piece032_valid : validTree 4096 [2049] piece032 972 208 = true := by decide +kernel

def piece033 : Tree :=
    (.three (.three (.three (.three (.leaf
    "BaJbaJbabbbaJbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABABABBkABk")
    (.leaf
    "aJbaJbaJbaJbabbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABkABBBBkABABBaJbaJbaJbbaJbbaJbabbaJbaabababababajAAAAAAAAAAABABABABBkABABkA")
    (.leaf "BaJbaJbaJbbaJbaJbaJbbabaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABkABkABkA")) (.leaf
    "BaJbaJbabaJbaJbaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkABkA") (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABk"))
    (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBBABaJaabababababajAAAAAAAAAAABBBkbbbbabb")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABBABABBBkA")
    (.three (.leaf "aJbaJbaJbaJbabbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABkABBBBkbbbbabb") (.leaf
    "aJbababaJbabaJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABkABBBBBkbbbbabb") (.three (.leaf
    "aJbababaJbaJbbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABkABBBBBkbbbbabb") (.leaf
    "aJbababaJbabaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkA") (.leaf
    "aJbaJbbaJbaJbbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABkA")))) (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABaJaabababababajAAAAAAAAAAABBBkABABaJbaJbaJbaJbaJbaJbbbaabababababajAAAAAAAAAAABkABkA"))
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBABBABABABJbbaJbaJbbbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBBBBABJbaabababababajAAAAAAAAAAABaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBkbbbbb") (.three (.leaf
    "aJbabaJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBJbaJbaJbaJbbaJbbababbaJaabababababajAAAAAAAAAAABBBBBkABBkABBkABkABkAbbbb")
    (.leaf "BaJbaJbabbbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "aJbabaJbbabaJaabababababajAAAAAAAAAAA"))) (.three (.three (.leaf
    "BaJbaJbabbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk") (.leaf
    "BaJbaJbabbaJbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf "aJbababaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbbbaJbaJbaaabababababajAAAAAAAAAAABBABk") (.leaf
    "aJbaJbbaJbabaJbabbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBBABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABbababababajAAAAAAAAAA")))
    (.leaf "BaJbaJbabbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "aJbababaJbaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkABABkABABBkbaJbabbbaJbbaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.three (.three (.leaf
    "aJbabaJbbabaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABABkA") (.leaf
    "BaJbaJbabbbaJbaJbaJbbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABBABABABkABABk") (.leaf
    "aJbabaJbbabbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABABkA")) (.leaf
    "BaJbaJbabaJbaJbaJbbabaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABkABkAb") (.leaf
    "aJbabaJbaJbaJbabaJbbaJbaaabababababajAAAAAAAAAAABBABABBBBkABBABaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABkABBJbbbaJbbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkbbbbb"))
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABBABBJbbaJbaJbaJbbbbaJaabababababajAAAAAAAAAAABBBBkABkABBBBaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBBBBBkABJbaabababababajAAAAAAAAAAABaabababababajAAAAAAAAAAA"))))

theorem piece033_valid : validTree 4096 [2049] piece033 972 532 = true := by decide +kernel

def piece034 : Tree :=
    (.three (.three (.three (.three (.leaf "BaJbaJbabbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkA") (.leaf
    "BaJbaJbabbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABkABABk") (.leaf
    "aJbabaJbaJbaJbabaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABABkABAJbaJbaaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbbaJbabaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABBBBkABABaJbaJbababaJbaJbaaabababababajAAAAAAAAAAABBABkABBABkA")
    (.leaf
    "aJbaJbbaJbaJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABkABBBaJbaJbaJbbaaabababababajAAAAAAAAAAABBkA"))
    (.leaf "aJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkbb") (.three (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABk") (.leaf
    "BaJbaJbabbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "aJbababaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABA"))) (.three (.three (.leaf
    "aJbabaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "aJbabaJbbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "aJbaJbbaJbaJbbaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBABBBkbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBBkbbbaJbaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbabbabaaabababababajAAAAAAAAAAABBABBBBBkbbbb")) (.leaf
    "BaJbaJbaJbbbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAb")) (.leaf
    "aJbaJbbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABJbbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABBABaJbaJbaJbbaJbaJbbbaJbaabababababajAAAAAAAAAAABABABBBBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "BaJbaJbaJbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")) (.leaf
    "aJbabaJbaJaabababababajAAAAAAAAAAA"))

theorem piece034_valid : validTree 4096 [2049] piece034 972 856 = true := by decide +kernel

def piece035 : Tree :=
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkAb") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABBJbbaabababababajAAAAAAAAAAABkABBABBkA")
    (.leaf "aJbababaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBBBBkABJbaabababababajAAAAAAAAAAABABk")))
    (.three (.three (.three (.leaf
    "BaJbaJbabbbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABABAJbaJbaJbbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABBBkABkABABk")
    (.leaf "aJbaJbbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkA") (.leaf
    "BaJbaJbabbbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABBkA")) (.leaf
    "aJbaJbbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABkA") (.leaf
    "aJbaJbbaJbabaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABkABBABBBABJbbaJbabaJbaabababababajAAAAAAAAAAABABkA"))
    (.leaf "aJbabaaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBkA") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBkA") (.leaf
    "BaJbaJbaJbbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABkABBkbaJbaJbaJbaaabababababajAAAAAAAAAAA")))
    (.three (.three (.leaf
    "aJbabaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBkABJbbaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkA") (.leaf
    "BaJbaJbabbbbaJbabaJaabababababajAAAAAAAAAAA"))) (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABABJbbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABkA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABABABJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABABBaJbaJbaJbaJbaJbababbabaJaabababababajAAAAAAAAAAABBBABABkABBABkABABBaJbaJbaJbbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBJbbaabababababajAAAAAAAAAAABkA")))

theorem piece035_valid : validTree 4096 [2049] piece035 972 316 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive
