import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 16 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece039 : Tree :=
    (.three (.three (.leaf "aJbaJbaJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabaJbbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABk")) (.leaf
    "BaJbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA")) (.three (.three (.leaf
    "aJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABk") (.leaf
    "aJbaJbaJbaJbaJbaJbabbbaJbaJaabababababajAAAAAAAAAAABBBkABBABABkABBABkABBBJbaJbaJbaJbbaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkABkABBkA")
    (.leaf "abaJbabaaabababababajAAAAAAAAAAA")) (.three (.leaf "aJbbaJbbaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABABJbbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABkABA")
    (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABABABJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABABABaJbaJbababbaJbbaJbaJbabbaJbaaabababababajAAAAAAAAAAABBABABBABBkABBBBBBBABJbaabababababajAAAAAAAAAAABABABBaJbaJbaJbaJbaJbababbaJbaabababababajAAAAAAAAAAABABABABBaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBABkABJbbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABk"))) (.three
    (.three (.three (.leaf
    "aJbaJbaJbaJbbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBkABABBJbbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBkABk")
    (.leaf
    "aJbbaJbaJbaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABkABABk")
    (.leaf "BaJbaJbababaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkbb")) (.leaf
    "abaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.three (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABABAJbaJbabbaJbaJbaJbbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBkABBBBABABBkABBJbbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABJbaabababababajAAAAAAAAAAABABABBBBkA")
    (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABABAJbaJbaJbbbaJbaJbaJbbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAABBBBABJbaabababababajAAAAAAAAAAABABABBBBkA")
    (.leaf "aJbbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkA"))) (.three (.leaf
    "aJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "BaJbaJbaJbaJbaJbabbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABBBBABaJaabababababajAAAAAAAAAAABBBkABABBJbbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABkABBABABBJbbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.leaf "aJbbababaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBBkABkABBkABkABkabbbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBkABk")
    (.leaf
    "BaJbaJbabaJbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBABaJbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBABBkABk"))) (.three (.leaf
    "BaJbaJbaJbaJbaJbabbaJbaabababababajAAAAAAAAAAABABABABBABBBAJbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABkA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBkABk")
    (.leaf "aJbaJbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABk"))) (.three (.three (.leaf
    "BaJbaJbababaJbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABAJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABk")
    (.leaf "aJbbababbbbb")) (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAABkABBkABkA")
    (.three (.leaf "aJbbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkA") (.leaf
    "BaJbaJbabaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBBABJbaabababababajAAAAAAAAAAA"))
    (.leaf "abaJbabaJbaJaabababababajAAAAAAAAAAA")) (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbabababaJaabababababajAAAAAAAAAAABBBABBkABBkABBBBkABABBJbbaJbaJbabaabababababajAAAAAAAAAAAbb")
    (.leaf "aJbaJbaJbababbaJaabababababajAAAAAAAAAAABBBBBkbbb") (.leaf
    "abaJbaJbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABABkABkABBaJbaJbaJbbaJbbabaJbabbbabaJaabababababajAAAAAAAAAAABBBABkABABBkABBABBBABABJbbaJbaJbbbaJbbaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkABkABBkABkA")
    (.leaf "aJbaJbaJbabaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABBkABk"))))

theorem piece039_valid : validTree 4096 [2049] piece039 324 116 = true := by decide +kernel

def piece040 : Tree :=
    (.three (.leaf "BaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABA") (.three (.leaf "aaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABJbbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABBABJbbaJbaJbbaJbabaJbbaJbaabababababajAAAAAAAAAAABABABkABkABkABABA")
    (.three (.leaf "BaJbaJbabaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABABA") (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAABBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABaJaabababababajAAAAAAAAAAABBBBkABkABBBJbbbbaJbbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABkABBJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABA")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABBkABkABJbaJaabababababajAAAAAAAAAAABBBkbbb")
    (.leaf "aJbbaJbbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkbbb")) (.leaf
    "aJbbaJbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")) (.three (.leaf
    "aJbbabaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABABk") (.leaf
    "aJbbaJbaJbaJbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBk") (.leaf
    "aJbaJbaJbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABA")))) (.three (.three (.leaf
    "aJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbbaJbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABkABBBJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABA")
    (.three (.leaf
    "BaJbaJbababaJbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABABBkABA") (.leaf
    "aJbbaJbaJbaJbabbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBBBABkABBBJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABA")
    (.three (.leaf "BaJbaJbabaJbbabbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABABBkABA") (.leaf
    "aJbaJbaJbaJbbaJbabaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBAJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAABABA")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbbaJbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBABkABABkABJbbaJbbaabababababajAAAAAAAAAAA")))
    (.leaf "aJbbaJbbaJbabaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbbaJbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABk")) (.three (.leaf
    "BaJbaJbababaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABA") (.leaf
    "aJbbabaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABkABJbbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABk")
    (.leaf "aJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABA")) (.leaf
    "BaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABA")))

theorem piece040_valid : validTree 4096 [2049] piece040 324 224 = true := by decide +kernel

def piece041 : Tree :=
    (.three (.three (.three (.leaf "aJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "abaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA") (.leaf
    "BaJbaJbabaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbabaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBkABkABBBJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "abaJbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABk") (.leaf
    "abaJbaJbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBkABJbaabababababajAAAAAAAAAAA")) (.three
    (.leaf "BaJbaJbabaJbbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkA") (.three (.leaf
    "aJbbaJbbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbabaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABJbaabababababajAAAAAAAAAAA"))) (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBBBBABaJaabababababajAAAAAAAAAAABBBkABABBJbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBBJbbbbbbaabababababajAAAAAAAAAAABk"))
    (.three (.three (.leaf
    "BaJbaJbababaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbabbaJbaabababababajAAAAAAAAAAABABABABBABBBAJbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABkABk")
    (.leaf
    "aJbbabaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABABBAJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBBkABBJbbaabababababajAAAAAAAAAAABk"))
    (.leaf "BaJbaJbababaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBAJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabaJbaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABaJaabababababajAAAAAAAAAAABBBABBaJbaJbaJbbabaJbbaJbbaabababababajAAAAAAAAAAABkABBABBBkABBABBBBABkABJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBJbbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBBBBBJbbbbbbaabababababajAAAAAAAAAAABk")
    (.leaf
    "BaJbaJbaJbaJbaJbabbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABBABBBBABkABJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBJbbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABaJaabababababajAAAAAAAAAAABBBBAJbaJbaJbbaJbabbaabababababajAAAAAAAAAAABkA")
    (.leaf "abaJbaJbbbaJaabababababajAAAAAAAAAAA")))) (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBaJbaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABBkABkABBaJbaJbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBk") (.leaf
    "BaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBABkA")) (.three (.three
    (.three (.leaf
    "BaJbaJbababaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkbbb")
    (.leaf
    "aJbbaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBJbbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbbb")
    (.three (.leaf "aJbbaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "abaJbaJbbbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "abaJbabbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkbbb") (.leaf
    "aJbbaJbbabaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA") (.leaf
    "aJbbabaJbaJbbaJbabaabababababajAAAAAAAAAAA")))) (.three (.leaf
    "aJbbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbbaJbbaaabababababajAAAAAAAAAAABBk") (.leaf
    "abaJbabaJbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABABkABkabbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBkABJbaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBBaJbaJbaJbbaJbbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBkABBBABBJbbbaJbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABABBBBABaJaabababababajAAAAAAAAAAAbaJbaJbaaabababababajAAAAAAAAAAABBABkA"))
    (.three (.three (.three (.leaf "abaJbabbbbbabbb") (.leaf
    "aJbaJbaJbabaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABBBABkABkABk") (.leaf
    "abaJbaJbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")) (.leaf
    "BaJbaJbabaJbaJbaJbababaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBkABkABBBJbbbbabbaJaabababababajAAAAAAAAAAABBBBBABkABBBBkbaJbaJbaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbbabaJbaJbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABkABBABkABABaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBaJbaJbabaJbabaJbbaabababababajAAAAAAAAAAABkABBkABABABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBBBkbaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABk")
    (.leaf "BaJbaJbabaJbbabaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))) (.leaf
    "abaJbabbbbbb") (.three (.leaf
    "aJbaJbaJbabaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABABABBBABaJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkbb")
    (.leaf
    "BaJbaJbaJbaJbaJbabbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBABABBABkABBABJbbaJbababaJaabababababajAAAAAAAAAAABBBABBkABkABBaJbaJbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBJbbbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABk")
    (.leaf "abaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAA"))) (.three
    (.leaf
    "aJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBaJbaJbabaJbaJbaJbaJbaJbbababaabababababajAAAAAAAAAAABABBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkABkA")
    (.leaf
    "aJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABaJbaJbabaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABABkABBBaJbaJbabaJbaJbbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBBABABBBBABaJaabababababajAAAAAAAAAAAbaJbaJbaaabababababajAAAAAAAAAAABBABkA")
    (.leaf "BaJbaJbaJbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABk"))))

theorem piece041_valid : validTree 4096 [2049] piece041 324 44 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive
