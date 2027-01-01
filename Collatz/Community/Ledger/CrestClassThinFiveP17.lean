import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 17 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece042 : Tree :=
    (.three (.three (.three (.leaf
    "aJbaJbaJbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "abaJbabaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABBBBAJbaJbabaJbbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbabbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkABBBkABABBABJbbaJbabaJbbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBABaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBAJaabababababajAAAAAAAAAAA"))) (.leaf
    "abaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABABBABJbbaJbabaJbbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBBBkbbbbbb")
    (.leaf "aJbbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "abaJbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkA"))) (.three (.three (.three (.leaf
    "abaJbabaJbaJbaJbaabababababajAAAAAAAAAAABA") (.leaf "aJbbaJbbaJbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbbaJbaJbaJbababaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABBABkABkAb") (.leaf
    "aJbaJbaJbababaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBkABJbaJbaJbabbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBkABBkABBABBBBkbbbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA"))) (.three (.leaf
    "aJbbabaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbbb") (.leaf
    "BaJbaJbababaJbabbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBBABBBJbbbaabababababajAAAAAAAAAAABA")
    (.leaf
    "BaJbaJbabaJbbaJbaJbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBBkABBBBBJbbbbbbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBABABkABkAbabaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABA"))
    (.leaf
    "BaJbaJbabaJbbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBABBBJbbbaabababababajAAAAAAAAAAABA"))
    (.leaf
    "BaJbaJbababaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBABABBJbbbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBAJaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBJbbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABaJbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBBkABABaJbaJbabaJbbbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBABkABBJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABBJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "abaJbabbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABBBABBkbaJbaJbbabbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBkABkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBkABBBJbbbaabababababajAAAAAAAAAAAb"))))
    (.three (.three (.leaf
    "BaJbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbabaJbaJbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkABkABABBBBBAJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbababaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABABBABBBBkbbaJbaJbabbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbbabaJbaJbbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBABBkABkABBBBBBJbbbbbbbaJbbbbbaJaabababababajAAAAAAAAAAABBBBkABBBABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbabaJbaJbbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBABkABBBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabaJbbaJbbabbbaJbaJaabababababajAAAAAAAAAAABBBkABBABkABBkA")) (.leaf
    "abaJbaJbbbaJbaaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbaJbaJbabaJbbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbbaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbaJbabaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBkABBBBBAJaabababababajAAAAAAAAAAA"))))
    (.leaf "aJbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA")))

theorem piece042_valid : validTree 4096 [2049] piece042 324 152 = true := by decide +kernel

def piece043 : Tree :=
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBaJbaJbabaJbabaJbaJbabaabababababajAAAAAAAAAAABABBBkABBkABABkABkA")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkA")
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABAJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbbabaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "aJbbaJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkA")) (.leaf
    "BaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBJbaJbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABBABBkABkABkabaJbabbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkA")
    (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBkABABAJbaJbaJbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABBkbaJbaJbbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBkABABBaJbaJbabaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBkABBBBBkABJbaJbaJbabbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABABABBkbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBJbbbbaaabababababajAAAAAAAAAAABBkABBk")))
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBABJbaJbaJbaJbbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABkABBBkABABBJbbbaJbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBkABAJbaJbaJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkABk")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkbaJbaJbaJbbaJbbaabababababajAAAAAAAAAAABkA")
    (.leaf "BaJbaJbabaJbbaaabababababajAAAAAAAAAAA")) (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbbabbaJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbabaJbaJbbaJaabababababajAAAAAAAAAAA") (.leaf "abaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABk")) (.leaf
    "BaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBaJbaJbabaJbaJbbaJbabaaabababababajAAAAAAAAAAABBABBABkABABABkABkA")
    (.leaf
    "BaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBaJbaJbaJbbaJbbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABkABBAJbaJbababaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBBBkbbbb")))
    (.three (.three (.three (.leaf
    "aJbaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBJbbaabababababajAAAAAAAAAAA") (.leaf
    "abaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbaJbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABBkABkABBBJbbbaJaabababababajAAAAAAAAAAA")) (.leaf
    "abaJbaJbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBkbbb") (.three (.three
    (.leaf "aJbbabaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkA") (.leaf
    "BaJbaJbabaJbbabaJbababbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBkABBABABBBBAJbaJbaJbbaJbaJbbbbbaJbaaabababababajAAAAAAAAAAABBABABABBABBBkABABBJbbbaJbabbaJbabaaabababababajAAAAAAAAAAABBABBABk")
    (.leaf
    "aJbbaJbbaJbbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "abaJbaJbaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkABABBk") (.leaf
    "aJbbaJbbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABA")) (.leaf
    "abaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA"))) (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABkABBBkABABBJbbbaJbaJbbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABABBBBkABBBaJbaJbaJbbabaJbaJbbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkABABBkABABkABkA")
    (.leaf "aJbbabaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbbb") (.three (.leaf
    "aJbbabaJbabaJaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbaJbaJbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABBBBBkABABAJbaJbaJbbbaJbaJbabaJbbabbaJaabababababajAAAAAAAAAAABBBBBABBBJbbbaabababababajAAAAAAAAAAABkABkA")
    (.three (.three (.leaf "abaJbaJbaJbaJbaJbbabaJbbaaabababababajAAAAAAAAAAABBkABABkABA") (.leaf
    "abaJbaJbbaJbaJbababaaabababababajAAAAAAAAAAABBABBkA") (.leaf
    "BaJbaJbababaJbabbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABABABBBBkbbbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBABBBBkbbb"))
    (.leaf
    "aJbbaJbaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABBBBAJbaJbabaJbbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBAJaabababababajAAAAAAAAAAA"))))
    (.three (.leaf "aJbbaJbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "aJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA"))))

theorem piece043_valid : validTree 4096 [2049] piece043 324 260 = true := by decide +kernel

def piece044 : Tree :=
    (.three (.three (.three (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkABABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBABABBBBkbbbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbabbaJbaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "abaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbabbaJbbabaJaabababababajAAAAAAAAAAABBBABABBBBABaJaabababababajAAAAAAAAAAABBBkbbbbb") (.leaf
    "abaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkbbbbb") (.leaf
    "aJbaJbaJbabaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABABABBABJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkbaJbaJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABkABk")))
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBABBaJbaJbaJbbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABBABBABJbaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.three (.three (.leaf
    "abaJbaJbaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBBkbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbabaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBABBBaJbaJbaJbbabaJbaJbbbaabababababajAAAAAAAAAAABkABkA"))
    (.leaf
    "abaJbaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkABABAJbaJbaJbbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABBBkbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABBaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAABBBkABBABBBaJbaJbaJbbabaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABABkABkA")))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkA")
    (.three (.leaf "BaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABA") (.leaf
    "BaJbaJbaJbaJbaJbabbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkABBBkABABaJbaJbabaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABBBkABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.leaf
    "BaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA"))
    (.three (.three (.leaf "aJbbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABA") (.leaf
    "abaJbaJbaJbaJbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABkABJbbaaabababababajAAAAAAAAAAABBkABABk")
    (.leaf "aJbbaJbaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABk")) (.leaf
    "BaJbaJbabaJbbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBkABABaJbaJbababbbaJaabababababajAAAAAAAAAAABBBBABkABkA")))
    (.three (.three (.leaf
    "BaJbaJbabaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABkABJbbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABk")) (.leaf
    "aJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk") (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "aJbbabbabbbb") (.leaf
    "aJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBaJbaJbabaJbaJbbbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABABAJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABkABkA"))))

theorem piece044_valid : validTree 4096 [2049] piece044 324 80 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive
