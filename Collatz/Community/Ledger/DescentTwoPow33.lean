import Mathlib
import Collatz.Community.Ledger.DescentTwoPow33A
import Collatz.Community.Ledger.DescentTwoPow33B
import Collatz.Community.Ledger.DescentTwoPow33C
import Collatz.Community.Ledger.DescentTwoPow33D
import Collatz.Community.Ledger.DescentTwoPow33E
import Collatz.Community.Ledger.DescentTwoPow33F
import Collatz.Community.Ledger.DescentTwoPow33G
import Collatz.Community.Ledger.DescentTwoPow33H
import Collatz.Community.Ledger.DescentTwoPow33I
import Collatz.Community.Ledger.DescentTwoPow33J
import Collatz.Community.Ledger.DescentTwoPow33K
import Collatz.Community.Ledger.DescentTwoPow33L
import Collatz.Community.Ledger.DescentTwoPow33M
import Collatz.Community.Ledger.DescentTwoPow33N
import Collatz.Community.Ledger.DescentTwoPow33O
import Collatz.Community.Ledger.DescentTwoPow33P
import Collatz.Community.Ledger.DescentTwoPow33Q
import Collatz.Community.Ledger.DescentTwoPow33R
import Collatz.Community.Ledger.DescentTwoPow33S
import Collatz.Community.Ledger.DescentTwoPow33T
import Collatz.Community.Ledger.DescentTwoPow33U
import Collatz.Community.Ledger.DescentTwoPow33V
import Collatz.Community.Ledger.DescentTwoPow33W
import Collatz.Community.Ledger.DescentTwoPow33X
import Collatz.Community.Ledger.DescentTwoPow33Y
import Collatz.Community.Ledger.DescentTwoPow33Z
import Collatz.Community.Ledger.DescentTwoPow33AA
import Collatz.Community.Ledger.DescentTwoPow33AB
import Collatz.Community.Ledger.DescentTwoPow33AC
import Collatz.Community.Ledger.DescentTwoPow33AD
import Collatz.Community.Ledger.DescentTwoPow33AE
import Collatz.Community.Ledger.DescentTwoPow33AF
import Collatz.Community.Ledger.DescentTwoPow33AG
import Collatz.Community.Ledger.DescentTwoPow33AH
import Collatz.Community.Ledger.DescentTwoPow33AI
import Collatz.Community.Ledger.DescentTwoPow33AJ
import Collatz.Community.Ledger.DescentTwoPow33AK
import Collatz.Community.Ledger.DescentTwoPow33AL
import Collatz.Community.Ledger.DescentTwoPow33AM
import Collatz.Community.Ledger.DescentTwoPow33AN
import Collatz.Community.Ledger.DescentTwoPow33AO
import Collatz.Community.Ledger.DescentTwoPow33AP
import Collatz.Community.Ledger.DescentTwoPow33AQ
import Collatz.Community.Ledger.DescentTwoPow33AR
import Collatz.Community.Ledger.DescentTwoPow33AS
import Collatz.Community.Ledger.DescentTwoPow33AT
import Collatz.Community.Ledger.DescentTwoPow33AU
import Collatz.Community.Ledger.DescentTwoPow33AV
import Collatz.Community.Ledger.DescentTwoPow33AW
import Collatz.Community.Ledger.DescentTwoPow33AX
import Collatz.Community.Ledger.DescentTwoPow33AY
import Collatz.Community.Ledger.DescentTwoPow33AZ
import Collatz.Community.Ledger.ReachesOneSmall

/-! # Every `0 < n ≤ 2^33` reaches `1`

`descent`: every `2 ≤ x < 2^33` eventually falls below itself. The residue `x mod 2^16` lies in
one of the `257` gated runs `block0 … block256` of `DescentTree.tree`, and
`DescentTree.descent_of_tree` turns that run into the drop.

`reachesOne_le`: every `0 < n ≤ 2^33` reaches `1`. No hypothesis. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture

theorem descent (x : ℕ) (h2 : 2 ≤ x) (hx : x < 2 ^ 33) : ∃ j, shortcutStep^[j] x < x := by
  have hm : x % 2 ^ 16 < 65536 := lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rcases Nat.lt_or_ge (x % 2 ^ 16) 223 with c0 | c0
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block0 h2 hx (Nat.zero_le _) c0
  rcases Nat.lt_or_ge (x % 2 ^ 16) 639 with c1 | c1
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block1 h2 hx c0 c1
  rcases Nat.lt_or_ge (x % 2 ^ 16) 871 with c2 | c2
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block2 h2 hx c1 c2
  rcases Nat.lt_or_ge (x % 2 ^ 16) 1055 with c3 | c3
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block3 h2 hx c2 c3
  rcases Nat.lt_or_ge (x % 2 ^ 16) 1307 with c4 | c4
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block4 h2 hx c3 c4
  rcases Nat.lt_or_ge (x % 2 ^ 16) 1511 with c5 | c5
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block5 h2 hx c4 c5
  rcases Nat.lt_or_ge (x % 2 ^ 16) 1819 with c6 | c6
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block6 h2 hx c5 c6
  rcases Nat.lt_or_ge (x % 2 ^ 16) 2046 with c7 | c7
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block7 h2 hx c6 c7
  rcases Nat.lt_or_ge (x % 2 ^ 16) 2217 with c8 | c8
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block8 h2 hx c7 c8
  rcases Nat.lt_or_ge (x % 2 ^ 16) 2559 with c9 | c9
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block9 h2 hx c8 c9
  rcases Nat.lt_or_ge (x % 2 ^ 16) 2942 with c10 | c10
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block10 h2 hx c9 c10
  rcases Nat.lt_or_ge (x % 2 ^ 16) 3175 with c11 | c11
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block11 h2 hx c10 c11
  rcases Nat.lt_or_ge (x % 2 ^ 16) 3391 with c12 | c12
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block12 h2 hx c11 c12
  rcases Nat.lt_or_ge (x % 2 ^ 16) 3775 with c13 | c13
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block13 h2 hx c12 c13
  rcases Nat.lt_or_ge (x % 2 ^ 16) 4065 with c14 | c14
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block14 h2 hx c13 c14
  rcases Nat.lt_or_ge (x % 2 ^ 16) 4263 with c15 | c15
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block15 h2 hx c14 c15
  rcases Nat.lt_or_ge (x % 2 ^ 16) 4583 with c16 | c16
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block16 h2 hx c15 c16
  rcases Nat.lt_or_ge (x % 2 ^ 16) 4841 with c17 | c17
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block17 h2 hx c16 c17
  rcases Nat.lt_or_ge (x % 2 ^ 16) 5211 with c18 | c18
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block18 h2 hx c17 c18
  rcases Nat.lt_or_ge (x % 2 ^ 16) 5503 with c19 | c19
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block19 h2 hx c18 c19
  rcases Nat.lt_or_ge (x % 2 ^ 16) 5886 with c20 | c20
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block20 h2 hx c19 c20
  rcases Nat.lt_or_ge (x % 2 ^ 16) 6121 with c21 | c21
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block21 h2 hx c20 c21
  rcases Nat.lt_or_ge (x % 2 ^ 16) 6351 with c22 | c22
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block22 h2 hx c21 c22
  rcases Nat.lt_or_ge (x % 2 ^ 16) 6591 with c23 | c23
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block23 h2 hx c22 c23
  rcases Nat.lt_or_ge (x % 2 ^ 16) 6911 with c24 | c24
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block24 h2 hx c23 c24
  rcases Nat.lt_or_ge (x % 2 ^ 16) 7167 with c25 | c25
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block25 h2 hx c24 c25
  rcases Nat.lt_or_ge (x % 2 ^ 16) 7359 with c26 | c26
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block26 h2 hx c25 c26
  rcases Nat.lt_or_ge (x % 2 ^ 16) 7678 with c27 | c27
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block27 h2 hx c26 c27
  rcases Nat.lt_or_ge (x % 2 ^ 16) 7935 with c28 | c28
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block28 h2 hx c27 c28
  rcases Nat.lt_or_ge (x % 2 ^ 16) 8191 with c29 | c29
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block29 h2 hx c28 c29
  rcases Nat.lt_or_ge (x % 2 ^ 16) 8359 with c30 | c30
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block30 h2 hx c29 c30
  rcases Nat.lt_or_ge (x % 2 ^ 16) 8639 with c31 | c31
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block31 h2 hx c30 c31
  rcases Nat.lt_or_ge (x % 2 ^ 16) 8935 with c32 | c32
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block32 h2 hx c31 c32
  rcases Nat.lt_or_ge (x % 2 ^ 16) 9151 with c33 | c33
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block33 h2 hx c32 c33
  rcases Nat.lt_or_ge (x % 2 ^ 16) 9307 with c34 | c34
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block34 h2 hx c33 c34
  rcases Nat.lt_or_ge (x % 2 ^ 16) 9695 with c35 | c35
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block35 h2 hx c34 c35
  rcases Nat.lt_or_ge (x % 2 ^ 16) 9961 with c36 | c36
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block36 h2 hx c35 c36
  rcases Nat.lt_or_ge (x % 2 ^ 16) 10238 with c37 | c37
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block37 h2 hx c36 c37
  rcases Nat.lt_or_ge (x % 2 ^ 16) 10465 with c38 | c38
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block38 h2 hx c37 c38
  rcases Nat.lt_or_ge (x % 2 ^ 16) 10751 with c39 | c39
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block39 h2 hx c38 c39
  rcases Nat.lt_or_ge (x % 2 ^ 16) 10983 with c40 | c40
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block40 h2 hx c39 c40
  rcases Nat.lt_or_ge (x % 2 ^ 16) 11175 with c41 | c41
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block41 h2 hx c40 c41
  rcases Nat.lt_or_ge (x % 2 ^ 16) 11471 with c42 | c42
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block42 h2 hx c41 c42
  rcases Nat.lt_or_ge (x % 2 ^ 16) 11623 with c43 | c43
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block43 h2 hx c42 c43
  rcases Nat.lt_or_ge (x % 2 ^ 16) 11983 with c44 | c44
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block44 h2 hx c43 c44
  rcases Nat.lt_or_ge (x % 2 ^ 16) 12201 with c45 | c45
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block45 h2 hx c44 c45
  rcases Nat.lt_or_ge (x % 2 ^ 16) 12447 with c46 | c46
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block46 h2 hx c45 c46
  rcases Nat.lt_or_ge (x % 2 ^ 16) 12713 with c47 | c47
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block47 h2 hx c46 c47
  rcases Nat.lt_or_ge (x % 2 ^ 16) 12991 with c48 | c48
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block48 h2 hx c47 c48
  rcases Nat.lt_or_ge (x % 2 ^ 16) 13247 with c49 | c49
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block49 h2 hx c48 c49
  rcases Nat.lt_or_ge (x % 2 ^ 16) 13481 with c50 | c50
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block50 h2 hx c49 c50
  rcases Nat.lt_or_ge (x % 2 ^ 16) 13801 with c51 | c51
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block51 h2 hx c50 c51
  rcases Nat.lt_or_ge (x % 2 ^ 16) 14107 with c52 | c52
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block52 h2 hx c51 c52
  rcases Nat.lt_or_ge (x % 2 ^ 16) 14427 with c53 | c53
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block53 h2 hx c52 c53
  rcases Nat.lt_or_ge (x % 2 ^ 16) 14587 with c54 | c54
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block54 h2 hx c53 c54
  rcases Nat.lt_or_ge (x % 2 ^ 16) 14815 with c55 | c55
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block55 h2 hx c54 c55
  rcases Nat.lt_or_ge (x % 2 ^ 16) 15039 with c56 | c56
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block56 h2 hx c55 c56
  rcases Nat.lt_or_ge (x % 2 ^ 16) 15355 with c57 | c57
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block57 h2 hx c56 c57
  rcases Nat.lt_or_ge (x % 2 ^ 16) 15551 with c58 | c58
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block58 h2 hx c57 c58
  rcases Nat.lt_or_ge (x % 2 ^ 16) 15899 with c59 | c59
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block59 h2 hx c58 c59
  rcases Nat.lt_or_ge (x % 2 ^ 16) 16127 with c60 | c60
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block60 h2 hx c59 c60
  rcases Nat.lt_or_ge (x % 2 ^ 16) 16383 with c61 | c61
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block61 h2 hx c60 c61
  rcases Nat.lt_or_ge (x % 2 ^ 16) 16623 with c62 | c62
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block62 h2 hx c61 c62
  rcases Nat.lt_or_ge (x % 2 ^ 16) 17022 with c63 | c63
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block63 h2 hx c62 c63
  rcases Nat.lt_or_ge (x % 2 ^ 16) 17255 with c64 | c64
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block64 h2 hx c63 c64
  rcases Nat.lt_or_ge (x % 2 ^ 16) 17407 with c65 | c65
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block65 h2 hx c64 c65
  rcases Nat.lt_or_ge (x % 2 ^ 16) 17647 with c66 | c66
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block66 h2 hx c65 c66
  rcases Nat.lt_or_ge (x % 2 ^ 16) 17871 with c67 | c67
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block67 h2 hx c66 c67
  rcases Nat.lt_or_ge (x % 2 ^ 16) 18075 with c68 | c68
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block68 h2 hx c67 c68
  rcases Nat.lt_or_ge (x % 2 ^ 16) 18287 with c69 | c69
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block69 h2 hx c68 c69
  rcases Nat.lt_or_ge (x % 2 ^ 16) 18503 with c70 | c70
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block70 h2 hx c69 c70
  rcases Nat.lt_or_ge (x % 2 ^ 16) 18847 with c71 | c71
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block71 h2 hx c70 c71
  rcases Nat.lt_or_ge (x % 2 ^ 16) 19227 with c72 | c72
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block72 h2 hx c71 c72
  rcases Nat.lt_or_ge (x % 2 ^ 16) 19455 with c73 | c73
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block73 h2 hx c72 c73
  rcases Nat.lt_or_ge (x % 2 ^ 16) 19695 with c74 | c74
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block74 h2 hx c73 c74
  rcases Nat.lt_or_ge (x % 2 ^ 16) 19903 with c75 | c75
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block75 h2 hx c74 c75
  rcases Nat.lt_or_ge (x % 2 ^ 16) 20105 with c76 | c76
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block76 h2 hx c75 c76
  rcases Nat.lt_or_ge (x % 2 ^ 16) 20327 with c77 | c77
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block77 h2 hx c76 c77
  rcases Nat.lt_or_ge (x % 2 ^ 16) 20647 with c78 | c78
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block78 h2 hx c77 c78
  rcases Nat.lt_or_ge (x % 2 ^ 16) 20967 with c79 | c79
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block79 h2 hx c78 c79
  rcases Nat.lt_or_ge (x % 2 ^ 16) 21161 with c80 | c80
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block80 h2 hx c79 c80
  rcases Nat.lt_or_ge (x % 2 ^ 16) 21439 with c81 | c81
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block81 h2 hx c80 c81
  rcases Nat.lt_or_ge (x % 2 ^ 16) 21641 with c82 | c82
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block82 h2 hx c81 c82
  rcases Nat.lt_or_ge (x % 2 ^ 16) 21887 with c83 | c83
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block83 h2 hx c82 c83
  rcases Nat.lt_or_ge (x % 2 ^ 16) 22143 with c84 | c84
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block84 h2 hx c83 c84
  rcases Nat.lt_or_ge (x % 2 ^ 16) 22439 with c85 | c85
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block85 h2 hx c84 c85
  rcases Nat.lt_or_ge (x % 2 ^ 16) 22697 with c86 | c86
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block86 h2 hx c85 c86
  rcases Nat.lt_or_ge (x % 2 ^ 16) 22855 with c87 | c87
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block87 h2 hx c86 c87
  rcases Nat.lt_or_ge (x % 2 ^ 16) 23209 with c88 | c88
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block88 h2 hx c87 c88
  rcases Nat.lt_or_ge (x % 2 ^ 16) 23529 with c89 | c89
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block89 h2 hx c88 c89
  rcases Nat.lt_or_ge (x % 2 ^ 16) 23806 with c90 | c90
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block90 h2 hx c89 c90
  rcases Nat.lt_or_ge (x % 2 ^ 16) 24062 with c91 | c91
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block91 h2 hx c90 c91
  rcases Nat.lt_or_ge (x % 2 ^ 16) 24271 with c92 | c92
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block92 h2 hx c91 c92
  rcases Nat.lt_or_ge (x % 2 ^ 16) 24575 with c93 | c93
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block93 h2 hx c92 c93
  rcases Nat.lt_or_ge (x % 2 ^ 16) 24798 with c94 | c94
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block94 h2 hx c93 c94
  rcases Nat.lt_or_ge (x % 2 ^ 16) 25023 with c95 | c95
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block95 h2 hx c94 c95
  rcases Nat.lt_or_ge (x % 2 ^ 16) 25257 with c96 | c96
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block96 h2 hx c95 c96
  rcases Nat.lt_or_ge (x % 2 ^ 16) 25567 with c97 | c97
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block97 h2 hx c96 c97
  rcases Nat.lt_or_ge (x % 2 ^ 16) 25919 with c98 | c98
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block98 h2 hx c97 c98
  rcases Nat.lt_or_ge (x % 2 ^ 16) 26111 with c99 | c99
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block99 h2 hx c98 c99
  rcases Nat.lt_or_ge (x % 2 ^ 16) 26366 with c100 | c100
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block100 h2 hx c99 c100
  rcases Nat.lt_or_ge (x % 2 ^ 16) 26623 with c101 | c101
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block101 h2 hx c100 c101
  rcases Nat.lt_or_ge (x % 2 ^ 16) 26783 with c102 | c102
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block102 h2 hx c101 c102
  rcases Nat.lt_or_ge (x % 2 ^ 16) 27035 with c103 | c103
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block103 h2 hx c102 c103
  rcases Nat.lt_or_ge (x % 2 ^ 16) 27227 with c104 | c104
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block104 h2 hx c103 c104
  rcases Nat.lt_or_ge (x % 2 ^ 16) 27454 with c105 | c105
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block105 h2 hx c104 c105
  rcases Nat.lt_or_ge (x % 2 ^ 16) 27751 with c106 | c106
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block106 h2 hx c105 c106
  rcases Nat.lt_or_ge (x % 2 ^ 16) 27967 with c107 | c107
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block107 h2 hx c106 c107
  rcases Nat.lt_or_ge (x % 2 ^ 16) 28315 with c108 | c108
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block108 h2 hx c107 c108
  rcases Nat.lt_or_ge (x % 2 ^ 16) 28519 with c109 | c109
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block109 h2 hx c108 c109
  rcases Nat.lt_or_ge (x % 2 ^ 16) 28713 with c110 | c110
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block110 h2 hx c109 c110
  rcases Nat.lt_or_ge (x % 2 ^ 16) 28975 with c111 | c111
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block111 h2 hx c110 c111
  rcases Nat.lt_or_ge (x % 2 ^ 16) 29215 with c112 | c112
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block112 h2 hx c111 c112
  rcases Nat.lt_or_ge (x % 2 ^ 16) 29417 with c113 | c113
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block113 h2 hx c112 c113
  rcases Nat.lt_or_ge (x % 2 ^ 16) 29694 with c114 | c114
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block114 h2 hx c113 c114
  rcases Nat.lt_or_ge (x % 2 ^ 16) 29935 with c115 | c115
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block115 h2 hx c114 c115
  rcases Nat.lt_or_ge (x % 2 ^ 16) 30143 with c116 | c116
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block116 h2 hx c115 c116
  rcases Nat.lt_or_ge (x % 2 ^ 16) 30462 with c117 | c117
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block117 h2 hx c116 c117
  rcases Nat.lt_or_ge (x % 2 ^ 16) 30811 with c118 | c118
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block118 h2 hx c117 c118
  rcases Nat.lt_or_ge (x % 2 ^ 16) 31038 with c119 | c119
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block119 h2 hx c118 c119
  rcases Nat.lt_or_ge (x % 2 ^ 16) 31343 with c120 | c120
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block120 h2 hx c119 c120
  rcases Nat.lt_or_ge (x % 2 ^ 16) 31515 with c121 | c121
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block121 h2 hx c120 c121
  rcases Nat.lt_or_ge (x % 2 ^ 16) 31806 with c122 | c122
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block122 h2 hx c121 c122
  rcases Nat.lt_or_ge (x % 2 ^ 16) 31998 with c123 | c123
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block123 h2 hx c122 c123
  rcases Nat.lt_or_ge (x % 2 ^ 16) 32254 with c124 | c124
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block124 h2 hx c123 c124
  rcases Nat.lt_or_ge (x % 2 ^ 16) 32495 with c125 | c125
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block125 h2 hx c124 c125
  rcases Nat.lt_or_ge (x % 2 ^ 16) 32766 with c126 | c126
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block126 h2 hx c125 c126
  rcases Nat.lt_or_ge (x % 2 ^ 16) 32879 with c127 | c127
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block127 h2 hx c126 c127
  rcases Nat.lt_or_ge (x % 2 ^ 16) 33193 with c128 | c128
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block128 h2 hx c127 c128
  rcases Nat.lt_or_ge (x % 2 ^ 16) 33471 with c129 | c129
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block129 h2 hx c128 c129
  rcases Nat.lt_or_ge (x % 2 ^ 16) 33758 with c130 | c130
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block130 h2 hx c129 c130
  rcases Nat.lt_or_ge (x % 2 ^ 16) 34023 with c131 | c131
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block131 h2 hx c130 c131
  rcases Nat.lt_or_ge (x % 2 ^ 16) 34207 with c132 | c132
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block132 h2 hx c131 c132
  rcases Nat.lt_or_ge (x % 2 ^ 16) 34511 with c133 | c133
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block133 h2 hx c132 c133
  rcases Nat.lt_or_ge (x % 2 ^ 16) 34811 with c134 | c134
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block134 h2 hx c133 c134
  rcases Nat.lt_or_ge (x % 2 ^ 16) 34975 with c135 | c135
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block135 h2 hx c134 c135
  rcases Nat.lt_or_ge (x % 2 ^ 16) 35294 with c136 | c136
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block136 h2 hx c135 c136
  rcases Nat.lt_or_ge (x % 2 ^ 16) 35593 with c137 | c137
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block137 h2 hx c136 c137
  rcases Nat.lt_or_ge (x % 2 ^ 16) 35823 with c138 | c138
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block138 h2 hx c137 c138
  rcases Nat.lt_or_ge (x % 2 ^ 16) 36007 with c139 | c139
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block139 h2 hx c138 c139
  rcases Nat.lt_or_ge (x % 2 ^ 16) 36287 with c140 | c140
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block140 h2 hx c139 c140
  rcases Nat.lt_or_ge (x % 2 ^ 16) 36606 with c141 | c141
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block141 h2 hx c140 c141
  rcases Nat.lt_or_ge (x % 2 ^ 16) 36863 with c142 | c142
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block142 h2 hx c141 c142
  rcases Nat.lt_or_ge (x % 2 ^ 16) 37115 with c143 | c143
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block143 h2 hx c142 c143
  rcases Nat.lt_or_ge (x % 2 ^ 16) 37351 with c144 | c144
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block144 h2 hx c143 c144
  rcases Nat.lt_or_ge (x % 2 ^ 16) 37615 with c145 | c145
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block145 h2 hx c144 c145
  rcases Nat.lt_or_ge (x % 2 ^ 16) 37915 with c146 | c146
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block146 h2 hx c145 c146
  rcases Nat.lt_or_ge (x % 2 ^ 16) 38119 with c147 | c147
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block147 h2 hx c146 c147
  rcases Nat.lt_or_ge (x % 2 ^ 16) 38441 with c148 | c148
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block148 h2 hx c147 c148
  rcases Nat.lt_or_ge (x % 2 ^ 16) 38759 with c149 | c149
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block149 h2 hx c148 c149
  rcases Nat.lt_or_ge (x % 2 ^ 16) 39071 with c150 | c150
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block150 h2 hx c149 c150
  rcases Nat.lt_or_ge (x % 2 ^ 16) 39231 with c151 | c151
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block151 h2 hx c150 c151
  rcases Nat.lt_or_ge (x % 2 ^ 16) 39593 with c152 | c152
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block152 h2 hx c151 c152
  rcases Nat.lt_or_ge (x % 2 ^ 16) 39871 with c153 | c153
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block153 h2 hx c152 c153
  rcases Nat.lt_or_ge (x % 2 ^ 16) 40063 with c154 | c154
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block154 h2 hx c153 c154
  rcases Nat.lt_or_ge (x % 2 ^ 16) 40319 with c155 | c155
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block155 h2 hx c154 c155
  rcases Nat.lt_or_ge (x % 2 ^ 16) 40655 with c156 | c156
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block156 h2 hx c155 c156
  rcases Nat.lt_or_ge (x % 2 ^ 16) 40863 with c157 | c157
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block157 h2 hx c156 c157
  rcases Nat.lt_or_ge (x % 2 ^ 16) 41051 with c158 | c158
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block158 h2 hx c157 c158
  rcases Nat.lt_or_ge (x % 2 ^ 16) 41287 with c159 | c159
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block159 h2 hx c158 c159
  rcases Nat.lt_or_ge (x % 2 ^ 16) 41641 with c160 | c160
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block160 h2 hx c159 c160
  rcases Nat.lt_or_ge (x % 2 ^ 16) 41919 with c161 | c161
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block161 h2 hx c160 c161
  rcases Nat.lt_or_ge (x % 2 ^ 16) 42111 with c162 | c162
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block162 h2 hx c161 c162
  rcases Nat.lt_or_ge (x % 2 ^ 16) 42462 with c163 | c163
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block163 h2 hx c162 c163
  rcases Nat.lt_or_ge (x % 2 ^ 16) 42655 with c164 | c164
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block164 h2 hx c163 c164
  rcases Nat.lt_or_ge (x % 2 ^ 16) 42879 with c165 | c165
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block165 h2 hx c164 c165
  rcases Nat.lt_or_ge (x % 2 ^ 16) 43135 with c166 | c166
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block166 h2 hx c165 c166
  rcases Nat.lt_or_ge (x % 2 ^ 16) 43263 with c167 | c167
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block167 h2 hx c166 c167
  rcases Nat.lt_or_ge (x % 2 ^ 16) 43519 with c168 | c168
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block168 h2 hx c167 c168
  rcases Nat.lt_or_ge (x % 2 ^ 16) 43759 with c169 | c169
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block169 h2 hx c168 c169
  rcases Nat.lt_or_ge (x % 2 ^ 16) 44009 with c170 | c170
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block170 h2 hx c169 c170
  rcases Nat.lt_or_ge (x % 2 ^ 16) 44263 with c171 | c171
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block171 h2 hx c170 c171
  rcases Nat.lt_or_ge (x % 2 ^ 16) 44527 with c172 | c172
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block172 h2 hx c171 c172
  rcases Nat.lt_or_ge (x % 2 ^ 16) 44751 with c173 | c173
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block173 h2 hx c172 c173
  rcases Nat.lt_or_ge (x % 2 ^ 16) 45025 with c174 | c174
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block174 h2 hx c173 c174
  rcases Nat.lt_or_ge (x % 2 ^ 16) 45215 with c175 | c175
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block175 h2 hx c174 c175
  rcases Nat.lt_or_ge (x % 2 ^ 16) 45543 with c176 | c176
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block176 h2 hx c175 c176
  rcases Nat.lt_or_ge (x % 2 ^ 16) 45793 with c177 | c177
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block177 h2 hx c176 c177
  rcases Nat.lt_or_ge (x % 2 ^ 16) 46107 with c178 | c178
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block178 h2 hx c177 c178
  rcases Nat.lt_or_ge (x % 2 ^ 16) 46305 with c179 | c179
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block179 h2 hx c178 c179
  rcases Nat.lt_or_ge (x % 2 ^ 16) 46558 with c180 | c180
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block180 h2 hx c179 c180
  rcases Nat.lt_or_ge (x % 2 ^ 16) 46857 with c181 | c181
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block181 h2 hx c180 c181
  rcases Nat.lt_or_ge (x % 2 ^ 16) 47131 with c182 | c182
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block182 h2 hx c181 c182
  rcases Nat.lt_or_ge (x % 2 ^ 16) 47343 with c183 | c183
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block183 h2 hx c182 c183
  rcases Nat.lt_or_ge (x % 2 ^ 16) 47615 with c184 | c184
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block184 h2 hx c183 c184
  rcases Nat.lt_or_ge (x % 2 ^ 16) 47871 with c185 | c185
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block185 h2 hx c184 c185
  rcases Nat.lt_or_ge (x % 2 ^ 16) 48127 with c186 | c186
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block186 h2 hx c185 c186
  rcases Nat.lt_or_ge (x % 2 ^ 16) 48431 with c187 | c187
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block187 h2 hx c186 c187
  rcases Nat.lt_or_ge (x % 2 ^ 16) 48671 with c188 | c188
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block188 h2 hx c187 c188
  rcases Nat.lt_or_ge (x % 2 ^ 16) 48999 with c189 | c189
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block189 h2 hx c188 c189
  rcases Nat.lt_or_ge (x % 2 ^ 16) 49183 with c190 | c190
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block190 h2 hx c189 c190
  rcases Nat.lt_or_ge (x % 2 ^ 16) 49377 with c191 | c191
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block191 h2 hx c190 c191
  rcases Nat.lt_or_ge (x % 2 ^ 16) 49711 with c192 | c192
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block192 h2 hx c191 c192
  rcases Nat.lt_or_ge (x % 2 ^ 16) 49919 with c193 | c193
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block193 h2 hx c192 c193
  rcases Nat.lt_or_ge (x % 2 ^ 16) 50175 with c194 | c194
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block194 h2 hx c193 c194
  rcases Nat.lt_or_ge (x % 2 ^ 16) 50430 with c195 | c195
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block195 h2 hx c194 c195
  rcases Nat.lt_or_ge (x % 2 ^ 16) 50729 with c196 | c196
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block196 h2 hx c195 c196
  rcases Nat.lt_or_ge (x % 2 ^ 16) 51015 with c197 | c197
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block197 h2 hx c196 c197
  rcases Nat.lt_or_ge (x % 2 ^ 16) 51263 with c198 | c198
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block198 h2 hx c197 c198
  rcases Nat.lt_or_ge (x % 2 ^ 16) 51527 with c199 | c199
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block199 h2 hx c198 c199
  rcases Nat.lt_or_ge (x % 2 ^ 16) 51839 with c200 | c200
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block200 h2 hx c199 c200
  rcases Nat.lt_or_ge (x % 2 ^ 16) 52095 with c201 | c201
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block201 h2 hx c200 c201
  rcases Nat.lt_or_ge (x % 2 ^ 16) 52379 with c202 | c202
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block202 h2 hx c201 c202
  rcases Nat.lt_or_ge (x % 2 ^ 16) 52639 with c203 | c203
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block203 h2 hx c202 c203
  rcases Nat.lt_or_ge (x % 2 ^ 16) 52943 with c204 | c204
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block204 h2 hx c203 c204
  rcases Nat.lt_or_ge (x % 2 ^ 16) 53246 with c205 | c205
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block205 h2 hx c204 c205
  rcases Nat.lt_or_ge (x % 2 ^ 16) 53470 with c206 | c206
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block206 h2 hx c205 c206
  rcases Nat.lt_or_ge (x % 2 ^ 16) 53727 with c207 | c207
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block207 h2 hx c206 c207
  rcases Nat.lt_or_ge (x % 2 ^ 16) 53967 with c208 | c208
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block208 h2 hx c207 c208
  rcases Nat.lt_or_ge (x % 2 ^ 16) 54270 with c209 | c209
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block209 h2 hx c208 c209
  rcases Nat.lt_or_ge (x % 2 ^ 16) 54511 with c210 | c210
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block210 h2 hx c209 c210
  rcases Nat.lt_or_ge (x % 2 ^ 16) 54761 with c211 | c211
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block211 h2 hx c210 c211
  rcases Nat.lt_or_ge (x % 2 ^ 16) 55039 with c212 | c212
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block212 h2 hx c211 c212
  rcases Nat.lt_or_ge (x % 2 ^ 16) 55294 with c213 | c213
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block213 h2 hx c212 c213
  rcases Nat.lt_or_ge (x % 2 ^ 16) 55463 with c214 | c214
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block214 h2 hx c213 c214
  rcases Nat.lt_or_ge (x % 2 ^ 16) 55721 with c215 | c215
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block215 h2 hx c214 c215
  rcases Nat.lt_or_ge (x % 2 ^ 16) 56015 with c216 | c216
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block216 h2 hx c215 c216
  rcases Nat.lt_or_ge (x % 2 ^ 16) 56319 with c217 | c217
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block217 h2 hx c216 c217
  rcases Nat.lt_or_ge (x % 2 ^ 16) 56575 with c218 | c218
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block218 h2 hx c217 c218
  rcases Nat.lt_or_ge (x % 2 ^ 16) 56830 with c219 | c219
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block219 h2 hx c218 c219
  rcases Nat.lt_or_ge (x % 2 ^ 16) 56991 with c220 | c220
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block220 h2 hx c219 c220
  rcases Nat.lt_or_ge (x % 2 ^ 16) 57191 with c221 | c221
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block221 h2 hx c220 c221
  rcases Nat.lt_or_ge (x % 2 ^ 16) 57455 with c222 | c222
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block222 h2 hx c221 c222
  rcases Nat.lt_or_ge (x % 2 ^ 16) 57663 with c223 | c223
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block223 h2 hx c222 c223
  rcases Nat.lt_or_ge (x % 2 ^ 16) 57983 with c224 | c224
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block224 h2 hx c223 c224
  rcases Nat.lt_or_ge (x % 2 ^ 16) 58249 with c225 | c225
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block225 h2 hx c224 c225
  rcases Nat.lt_or_ge (x % 2 ^ 16) 58505 with c226 | c226
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block226 h2 hx c225 c226
  rcases Nat.lt_or_ge (x % 2 ^ 16) 58815 with c227 | c227
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block227 h2 hx c226 c227
  rcases Nat.lt_or_ge (x % 2 ^ 16) 58971 with c228 | c228
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block228 h2 hx c227 c228
  rcases Nat.lt_or_ge (x % 2 ^ 16) 59305 with c229 | c229
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block229 h2 hx c228 c229
  rcases Nat.lt_or_ge (x % 2 ^ 16) 59561 with c230 | c230
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block230 h2 hx c229 c230
  rcases Nat.lt_or_ge (x % 2 ^ 16) 59807 with c231 | c231
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block231 h2 hx c230 c231
  rcases Nat.lt_or_ge (x % 2 ^ 16) 59995 with c232 | c232
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block232 h2 hx c231 c232
  rcases Nat.lt_or_ge (x % 2 ^ 16) 60169 with c233 | c233
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block233 h2 hx c232 c233
  rcases Nat.lt_or_ge (x % 2 ^ 16) 60393 with c234 | c234
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block234 h2 hx c233 c234
  rcases Nat.lt_or_ge (x % 2 ^ 16) 60655 with c235 | c235
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block235 h2 hx c234 c235
  rcases Nat.lt_or_ge (x % 2 ^ 16) 60927 with c236 | c236
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block236 h2 hx c235 c236
  rcases Nat.lt_or_ge (x % 2 ^ 16) 61159 with c237 | c237
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block237 h2 hx c236 c237
  rcases Nat.lt_or_ge (x % 2 ^ 16) 61439 with c238 | c238
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block238 h2 hx c237 c238
  rcases Nat.lt_or_ge (x % 2 ^ 16) 61679 with c239 | c239
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block239 h2 hx c238 c239
  rcases Nat.lt_or_ge (x % 2 ^ 16) 61927 with c240 | c240
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block240 h2 hx c239 c240
  rcases Nat.lt_or_ge (x % 2 ^ 16) 62143 with c241 | c241
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block241 h2 hx c240 c241
  rcases Nat.lt_or_ge (x % 2 ^ 16) 62335 with c242 | c242
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block242 h2 hx c241 c242
  rcases Nat.lt_or_ge (x % 2 ^ 16) 62601 with c243 | c243
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block243 h2 hx c242 c243
  rcases Nat.lt_or_ge (x % 2 ^ 16) 62823 with c244 | c244
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block244 h2 hx c243 c244
  rcases Nat.lt_or_ge (x % 2 ^ 16) 63017 with c245 | c245
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block245 h2 hx c244 c245
  rcases Nat.lt_or_ge (x % 2 ^ 16) 63241 with c246 | c246
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block246 h2 hx c245 c246
  rcases Nat.lt_or_ge (x % 2 ^ 16) 63647 with c247 | c247
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block247 h2 hx c246 c247
  rcases Nat.lt_or_ge (x % 2 ^ 16) 63815 with c248 | c248
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block248 h2 hx c247 c248
  rcases Nat.lt_or_ge (x % 2 ^ 16) 64111 with c249 | c249
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block249 h2 hx c248 c249
  rcases Nat.lt_or_ge (x % 2 ^ 16) 64359 with c250 | c250
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block250 h2 hx c249 c250
  rcases Nat.lt_or_ge (x % 2 ^ 16) 64615 with c251 | c251
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block251 h2 hx c250 c251
  rcases Nat.lt_or_ge (x % 2 ^ 16) 64894 with c252 | c252
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block252 h2 hx c251 c252
  rcases Nat.lt_or_ge (x % 2 ^ 16) 65071 with c253 | c253
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block253 h2 hx c252 c253
  rcases Nat.lt_or_ge (x % 2 ^ 16) 65307 with c254 | c254
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block254 h2 hx c253 c254
  rcases Nat.lt_or_ge (x % 2 ^ 16) 65535 with c255 | c255
  · exact DescentTree.descent_of_tree (K := 16) (by norm_num) block255 h2 hx c254 c255
  exact DescentTree.descent_of_tree (K := 16) (by norm_num) block256 h2 hx c255 hm

/-- The same range with its endpoint: `2^33` halves. -/
theorem descent_le (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 8589934592) : ∃ j, shortcutStep^[j] x < x := by
  rcases Nat.lt_or_ge x 8589934592 with h | h
  · exact descent x h2 (lt_of_lt_of_eq h (by norm_num))
  · have hx' : x = 8589934592 := by omega
    subst hx'
    exact ⟨1, by decide⟩

/-- Every `0 < n ≤ 2^33` reaches `1`. -/
theorem reachesOne_le (n : ℕ) (hn : 0 < n) (hB : n ≤ 2 ^ 33) : ReachesOne n :=
  (reachesOne_iff_shortcut n).2 (ReachesOneSmall.reaches_of_descent descent_le n hn
    (le_of_le_of_eq hB (by norm_num)))

end CollatzConjecture.DescentTwoPow33
