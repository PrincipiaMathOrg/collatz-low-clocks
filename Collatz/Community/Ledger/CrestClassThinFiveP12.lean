import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 12 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece027 : Tree :=
    (.three (.leaf "BaabababababajAAAAAAAAAAA") (.three (.three (.three (.leaf
    "BaJbaJbaJbbbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABBABABkABABBJbbbaJbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABA") (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABBBkABBABkABBBaJbaJbabaJbabbbbaJbabaaabababababajAAAAAAAAAAABBABBABABBBBBBBJbbbbbbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBBJbbbaabababababajAAAAAAAAAAABkAb"))
    (.three (.leaf "BaJbaJbabbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABA") (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABkABBkABABABBaJbaJbabaJbabaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBkABkABBkABk")
    (.three (.leaf "aJbababaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBABBABABkABABBJbbbaJbaaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbababaJbbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkA") (.leaf
    "BaJbaJbaJbbbbaJbabaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBABABkABABBJbbbaJbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbababaJbaJbaJbabbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABABJbaJbaJbaJbbbaaabababababajAAAAAAAAAAABBk"))))
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABBABABkABABBJbbbaJbaaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBkA") (.leaf
    "aJbabaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABABABBaJbaJbaJbbaJbaJbaJbaJbbbaaabababababajAAAAAAAAAAABBkABBBBBkABABkABABBBBaJbaJbabaJbabbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABk")
    (.leaf "BaJbaJbabbbaJbaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbaJbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBJbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAbbb")
    (.leaf "aJbaJbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABABk") (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBkABkABBAJbaJbaJbaJbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBBBkbaJbaJbaaabababababajAAAAAAAAAAABBABkA")))
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBABJbaabababababajAAAAAAAAAAABABk") (.three
    (.leaf
    "BaJbaJbabbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "BaJbaJbabaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABAJbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABkABBkABABk")
    (.three (.leaf "aJbaJbaJbaJbaJbbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBBkbb") (.leaf
    "aJbaJbbaJbaJbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBkbb") (.leaf
    "BaJbaJbabbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")) (.leaf
    "BaJbaJbaJbbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABkABBkABBaJbaJbaJbbabababaJbaJaabababababajAAAAAAAAAAABBBkABABBABkABBkABk"))
    (.three (.leaf
    "aJbaJbbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABkABABkABJbbabbaJbaabababababajAAAAAAAAAAABABABABk")
    (.three (.leaf
    "aJbabaJbaJbaJbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBkABBBABAJbaJbabaJbaJbaJbbbaJbaabababababajAAAAAAAAAAABABABBBBBBABJbaabababababajAAAAAAAAAAABABABABk")
    (.leaf "BaJbaJbabaJbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBJbbaabababababajAAAAAAAAAAABkAb")
    (.leaf "aJbaJbbaJbaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkA")) (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABABBABABABaJbaJbababbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABABkABkABBABJbbaJbabababaabababababajAAAAAAAAAAABABBBBkbbb"))))

theorem piece027_valid : validTree 4096 [2049] piece027 324 244 = true := by decide +kernel

def piece028 : Tree :=
    (.three (.three (.three (.leaf "BaJbaJbaJbbbbaJbaJaabababababajAAAAAAAAAAABBBkbb") (.three (.leaf
    "aJbaJbbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBBkbaJbaJbaaabababababajAAAAAAAAAAABBABkABBABk")
    (.leaf "BaJbaJbaJbbbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBk") (.leaf
    "aJbaJbaJbaJbabbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBkABABkABABJbaJbaJbaJbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkABk"))
    (.three (.leaf "aJbabaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBk") (.three (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbbaaabababababajAAAAAAAAAAABBkABBBBABkABABBBkABk") (.three (.leaf
    "aJbabaJbbbaJbaJbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBk") (.leaf
    "aJbaJbbaJbaJbbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkABABABBk") (.leaf
    "aJbaJbbaJbabababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABBk")) (.leaf
    "aJbaJbaJbaJbaJbbbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBBABkABBBBkbbbababaJbaJaabababababajAAAAAAAAAAABBBkbbb"))
    (.leaf "aJbababaJbaJbaaabababababajAAAAAAAAAAA"))) (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABABBkABBJbbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABk")
    (.three (.leaf "aJbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABk") (.leaf
    "BaJbaJbabbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkABBABk") (.three (.leaf
    "BaJbaJbabbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABkA") (.leaf
    "aJbababaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBABAJbaJbaJbbbaJbbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABBABABkABABABaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBk"))))
    (.three (.leaf "aJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABABaJbaJbababbbaJbbabaJbaJaabababababajAAAAAAAAAAABBBkABABABABABABBBkbaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbabbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABBBkABk") (.leaf
    "BaJbaJbaJbbbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABABBBkABk") (.leaf
    "BaJbaJbabbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABABBkbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABk"))
    (.three (.leaf "aJbabaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk") (.leaf
    "aJbabaJbaJbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBBBABJbaabababababajAAAAAAAAAAABABABBaJbaJbabaJbababaaabababababajAAAAAAAAAAABBABBkABk")
    (.leaf
    "aJbaJbaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABABBkABABBaJbaJbaJbbabababaabababababajAAAAAAAAAAABA")))
    (.three (.leaf
    "BaJbaJbaJbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABBkABBJbbaJbaJbabbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABk")
    (.leaf "BaJbaJbaJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBBkABk") (.leaf
    "BaJbaJbabaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBkABk"))) (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABBBkABk")
    (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "aJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA") (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABABBkbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBkABBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.leaf
    "aJbaJbbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBkABABaJbaJbababbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABaJaabababababajAAAAAAAAAAA")))
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBkABJbaabababababajAAAAAAAAAAABABk")))

theorem piece028_valid : validTree 4096 [2049] piece028 324 64 = true := by decide +kernel

def piece029 : Tree :=
    (.three (.leaf "BaJbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.three (.three (.leaf
    "BaJbaJbabbaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBABBkABkABJbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABaJaabababababajAAAAAAAAAAABBBBkbbb") (.leaf
    "aJbaJbbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABBkABkABJbaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkABkABJbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbabbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBAJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbababbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbababbabaJbaJbaJaabababababajAAAAAAAAAAABBBkA") (.three (.leaf
    "BaJbaJbabbbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbaJbaJbaJbabbbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbbbaJbaJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABkABBBBABaJaabababababajAAAAAAAAAAA")))))
    (.three (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "BaJbaJbabbbaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAABBk") (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBABBBJbbaJbaJbabaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABBBABABkABkABBBBABaJaabababababajAAAAAAAAAAAaJbabbaJbbaJaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBkABABaJbaJbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbabaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABABaJbaJbabaJbaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbababaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBABkABBaJbaJbabaJbaJbbababaJbaabababababajAAAAAAAAAAABABkABABkABBBABBkABABBaJbaJbaJbbaJbbaJbaJbbbaaabababababajAAAAAAAAAAABBkABBBBBABBJbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA")))
    (.leaf "BaJbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkbbb")) (.three (.leaf
    "BaJbaJbabaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAb") (.three (.three (.three (.leaf
    "aJbababbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "aJbabaJbbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABA") (.leaf
    "BaJbaJbaJbbbaJbaJbababbaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABkABkAb")
    (.three (.leaf
    "aJbaJbaJbaJbaJbbbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBABkABABkABABJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbabbbaJbababaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "aJbabaJbbaJbaJbabbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBkABABBABBkbaJbaJbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbaJbababaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABkABABkABJbbabbaJbaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbabaJbaJbaJbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABABBABBkABJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABJbaabababababajAAAAAAAAAAA")))
    (.leaf "aJbababaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbbaJbaJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABkABkA") (.leaf
    "BaJbaJbabaJbaJbaJbaJbaJbababaJbaabababababajAAAAAAAAAAABABkABABABABBkABkABkAb") (.leaf
    "BaJbaJbaJbbbbaJbaabababababajAAAAAAAAAAA"))) (.leaf
    "aJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")))

theorem piece029_valid : validTree 4096 [2049] piece029 324 172 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive
