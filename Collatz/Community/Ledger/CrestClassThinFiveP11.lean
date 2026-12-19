import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 11 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece023 : Tree :=
    (.three (.three (.three (.three (.leaf "aJbabaJbbaJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbbaJbabbaJbaJbaabababababajAAAAAAAAAAABABA") (.leaf "BaJbaJbabbbaJbbbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbabababaJbaJaabababababajAAAAAAAAAAABBBkABABBABABBABkABBkABBaJbaJbaaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkABBkABBkABABABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbababaJbaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "BaJbaJbabaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkABABABk")) (.three (.leaf
    "BaJbaJbaJbbbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBABkABBkABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbaJbbbbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBABkABBkABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbababaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbabbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBkABBkABBkABBkABABABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbbaJbabaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbaJbaJbbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABBBkABkABABABABBaJbaJbaaabababababajAAAAAAAAAAA")))
    (.leaf "BaJbaJbabbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA"))) (.leaf
    "BaJbaJbabbaJaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABkABABBkABBBJbbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABkABJbaJbaJbabaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkABkABBABABk")
    (.leaf "aJbaJbbaJbabaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbbbabaJbaJaabababababajAAAAAAAAAAABBBkABABkABBkABBABABk")) (.leaf
    "aJbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABk") (.leaf
    "aJbabaJbaJbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABABABABBaJbaJbaaabababababajAAAAAAAAAAA")))
    (.leaf "BaJbaJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABk") (.three (.three (.three (.three
    (.leaf "aJbababaJbaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABkABBBABABk") (.leaf
    "aJbaJbbaJbaJbaJbaJbaJbbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBkABkABkABABBkABABABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbababaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBkABABk")) (.leaf
    "aJbabaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABABk") (.leaf
    "aJbaJbaJbaJbabbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBkABBkABBBJbaJbaJbabaJbabbbaaabababababajAAAAAAAAAAABBkABBBABkABkABBABABk"))
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.three (.three (.leaf "aJbabababaJbaJbaJbaabababababajAAAAAAAAAAABABA") (.leaf
    "BaJbaJbaJbbbaJbaJbabbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBkABBABkABBkABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbbaJbaJbaJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkABkABkABABABk")) (.leaf
    "aJbaJbbaJbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBkABABJbbaJbaJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbababaJbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABkABBBABABk") (.leaf
    "aJbaJbbaJbaJbbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBkABBBBkABABk") (.leaf
    "BaJbaJbabbbabbaJbaJaabababababajAAAAAAAAAAA")))) (.three (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAABBBBkABABk") (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBABkABBkABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbaJbbbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBBABkABkababaJbbabbaJbbaabababababajAAAAAAAAAAABkABBABBABk")
    (.three (.leaf "aJbaJbbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkA") (.leaf
    "aJbaJbbaJbaJbbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABkABJbbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBAJaabababababajAAAAAAAAAAABBBBkbbbabb")
    (.leaf "aJbabababbaJbaJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABBABABBkbaJbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBBBABJbaabababababajAAAAAAAAAAABABk")))
    (.leaf "BaJbaJbaJbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAbbb")))

theorem piece023_valid : validTree 4096 [2049] piece023 324 28 = true := by decide +kernel

def piece024 : Tree :=
    (.three (.three (.three (.three (.three (.leaf "aJbababaJbbabaJbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbababbbaJaabababababajAAAAAAAAAAABBBBABkABkA") (.leaf
    "aJbabaJbbaJbabaJbaJbbaaabababababajAAAAAAAAAAABBkABABA")) (.leaf
    "aJbaJbbaJbaJbbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABABBBkbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABkABBJbbbaJbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBkABABk")
    (.leaf "BaJbaJbabbbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABkABABABk")) (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABABBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.three (.three (.leaf "BaJbaJbaJbbbbaJbaJbbbaJbaabababababajAAAAAAAAAAABABABBBBBBBBBkbbbbbbb") (.leaf
    "BaJbaJbabbbababbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "BaJbaJbaJbaJbaJbabaJbabbbbaaabababababajAAAAAAAAAAABBkABBkABkA")) (.leaf
    "BaJbaJbaJbbbaJbaJbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABBkABBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "BaJbaJbabbbabaJbbaJaabababababajAAAAAAAAAAA"))) (.three (.leaf
    "BaJbaJbabaJbaJbabaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBJbbbbaaabababababajAAAAAAAAAAABBkABBkABBABBkABABk")
    (.three (.three (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAABBBBABBBBJbbbbaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbaJbabbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABkA") (.leaf
    "BaJbaJbabaJbaJbabaJbabaJbbaJbabaaabababababajAAAAAAAAAAABBABBABkABABBkABBkABkABABABk")) (.leaf
    "aJbababaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "BaJbaJbabbbaJbbaJbaJbaabababababajAAAAAAAAAAABABA")) (.leaf "aJbababaJbbaJbaJaabababababajAAAAAAAAAAABBBkA"))
    (.leaf "BaJbaJbabbaJbaJbaJbaabababababajAAAAAAAAAAABABkA")) (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBkABBBABJbaJbaJbaJbbbaabababababajAAAAAAAAAAABkABkA")
    (.three (.leaf "BaJbaJbaJbbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABaJaabababababajAAAAAAAAAAABBBBkA")
    (.leaf "aJbaJbbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABBkABABk") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkABBkABABk"))
    (.leaf "BaJbaJbaJbbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABBkABABk"))
    (.three (.leaf
    "aJbabaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABkABBaJbaJbabaJbaJbbabababaJaabababababajAAAAAAAAAAABBBABBkABBBBABABBABBkbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABaJbaJbabaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBkbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.leaf "aJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.three (.leaf
    "aJbaJbbaJbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABABABBBBkA") (.leaf
    "aJbaJbbaJbaJbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkABBBkABABABaJbaJbababaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBBkABkABBaJbaJbaJbbabbaJbaJbaabababababajAAAAAAAAAAABABkABBkABBBBkA")
    (.three (.three (.leaf "aJbaJbbaJbaJbbbaJbaJbbaabababababajAAAAAAAAAAABkA") (.leaf
    "BaJbaJbabbbababbaJaabababababajAAAAAAAAAAA") (.leaf "aJbababaJbbabaJbaJbaabababababajAAAAAAAAAAABA")) (.leaf
    "BaJbaJbabbbabaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABBBBkA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbbbaJbbaJaabababababajAAAAAAAAAAABBBBBBABBkABkABBBBBBkABJbaabababababajAAAAAAAAAAABABk")))))

theorem piece024_valid : validTree 4096 [2049] piece024 972 136 = true := by decide +kernel

def piece025 : Tree :=
    (.three (.leaf "BaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.three (.leaf
    "aJbaJbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABkABBJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABk")
    (.leaf "aJbaJbbaJbabaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABBkABABk") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABABkABABBJbbbaJbabaJbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABJbaabababababajAAAAAAAAAAABABkA")
    (.three (.leaf "aJbababaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA") (.three (.leaf
    "BaJbaJbabaJbaJbabaJbaJbbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBABABBkABBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "BaJbaJbaJbbbbaJbabbaabababababajAAAAAAAAAAA") (.leaf "aJbabaJbbaJbabaJbabaabababababajAAAAAAAAAAABA"))
    (.leaf "aJbabababaJbaaabababababajAAAAAAAAAAA")))) (.leaf
    "aJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA"))

theorem piece025_valid : validTree 4096 [2049] piece025 972 460 = true := by decide +kernel

def piece026 : Tree :=
    (.three (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbbabaJbaJaabababababajAAAAAAAAAAABBBkABABABkABkABBkABkABABABk") (.three (.leaf
    "BaJbaJbabaJbaJbaJbbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABBBBJbbbbaabababababajAAAAAAAAAAABkABABBkA")
    (.leaf "aJbabababaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABkABABABk")) (.leaf
    "aJbaJbbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBBABJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABBkA"))
    (.three (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbbababaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBBkABBkABBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf
    "BaJbaJbaJbbbaJbaJbabbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkbbb")
    (.leaf "aJbaJbbaJbaJbbaJbaJbabbaaabababababajAAAAAAAAAAABBkABkA")) (.leaf
    "aJbaJbaJbaJbaJbbbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABkABBaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBBBkABABkABABBJbbbaJbaJbbababaJbbabaJaabababababajAAAAAAAAAAABBBABABBkABBkABBkABABk"))
    (.three (.leaf
    "aJbabaJbbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABkABA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbbbaaabababababajAAAAAAAAAAABBkABBBBABkABABBkABABk") (.leaf
    "BaJbaJbabaJbaJbabaJbabaJbbaJbaaabababababajAAAAAAAAAAABBABABBBBkABBkABBBBBABJbaabababababajAAAAAAAAAAABABk"))
    (.leaf "aJbababaaabababababajAAAAAAAAAAA")) (.three (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkABkABABABk") (.leaf
    "aJbabaJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABABkABkabbaJbabaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBkABABABBaJbaJbabaJbabababaJbaJaabababababajAAAAAAAAAAABBBkABABBABABBkABBaJbaJbaJbbabaJbbbaJaabababababajAAAAAAAAAAABBBBABBABkABkABkABk")
    (.three (.leaf
    "aJbababaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbaJbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA")
    (.leaf
    "aJbabaJbaJbaJbaJbaJbaJbaJbbaJbbaabababababajAAAAAAAAAAABkABBABBBABBBBBAJaabababababajAAAAAAAAAAABBBkABABJbbaJbabbaJbaJbaabababababajAAAAAAAAAAA"))))
    (.three (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABABkABJbbabaaabababababajAAAAAAAAAAA") (.three
    (.leaf
    "aJbaJbbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABBBaJbaJbaJbbabaJbabbbbaabababababajAAAAAAAAAAABkABABBBABBBBBkABkABBJbbbaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABABABk")
    (.leaf
    "aJbaJbbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBBABABaJbaJbababbbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBJbbaabababababajAAAAAAAAAAABk")
    (.leaf "BaJbaJbaJbbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkABABABk")) (.three (.three
    (.three (.leaf "BaJbaJbabbbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBkA") (.leaf
    "BaJbaJbabbbabaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABk")
    (.leaf
    "aJbabababaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABABABaJbaJbaJbaJbaJbabbbbaabababababajAAAAAAAAAAABkA"))
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABkABJbbbaJbaabababababajAAAAAAAAAAABABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkA")) (.three (.leaf
    "BaJbaJbabbbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABABkABABaJbaJbaJbbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBkABABk")
    (.leaf "aJbaJbaJbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkAb") (.leaf
    "aJbaJbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkA")) (.three (.three (.leaf
    "aJbabaJbbaJbaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAABBBBBBABBBJbbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbbabbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAABABkABkAb")
    (.leaf "aJbaJbbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABABABk")) (.three (.leaf
    "BaJbaJbaJbbbaJbaJbabbaJbaaabababababajAAAAAAAAAAABBABABBABBkABBkABABk") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABABBBBJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkABBkABABk")
    (.leaf
    "aJbabaJbbaJbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABBaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAAb"))
    (.leaf "aJbababaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkA"))))

theorem piece026_valid : validTree 4096 [2049] piece026 972 784 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive
