import Collatz.Ledger.HLScopeDense

/-!
# A finite table on five ordinary centers with one inner offset

The names one, two and three refer to columns of that many odd
departures followed by a single even departure. A denotes the
shortcut word 1 and B the word 10.
-/

namespace CollatzConjecture.HLScopeDense

open HLCenter

variable {a b c d e f x y z t k g : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- Source exponent and nonnegative chart index, target exponent and
index, then length, odd count and affine numerator of the source. -/
inductive Gate : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | twoTwo : Gate 4 0 4 0 3 2 5  -- AB to 110
  | twoThree : Gate 4 0 4 4 3 2 5  -- AB to 101
  | twoOne : Gate 4 0 4 10 3 2 5  -- AB to 011
  | threeHead : Gate 4 4 4 0 1 1 1  -- A to 1
  | oneLeft : Gate 4 10 4 12 2 1 1  -- B to 10
  | oneRight : Gate 4 10 4 18 3 2 7  -- BA to 011
  | pairThree : Gate 4 10 4 4 6 4 103  -- BAAB to 111100
  | pairOne : Gate 4 10 4 10 6 4 103  -- BAAB to 111001
  | tripleTwo : Gate 4 10 4 0 9 6 1247  -- BAABAB to 111110010
  | tripleThree : Gate 4 10 4 4 9 6 1247  -- BAABAB to 111110001
  | rightPad : Gate 4 18 4 18 2 1 1  -- B to 10
  | rightLeft : Gate 4 18 4 12 5 3 37  -- BBA to 11100
  | rightThree : Gate 4 18 4 4 9 6 1607  -- BBAAAB to 111011100
  | rightOne : Gate 4 18 4 10 9 6 1607  -- BBAAAB to 111011001
  | leftPad : Gate 4 12 4 12 1 1 1  -- A to 1
  | leftRight : Gate 4 12 4 18 38 23 450873707323  -- AAABBBAABAABBABBBBBBBBB to 01101110101111111111010100011101001000
  | wideOne : Gate 4 10 4 10 17 12 1223687  -- BAABAAABBAAB to 11110110100111011
  | wideTwo : Gate 4 10 4 0 17 12 1223687  -- BAABAAABBAAB to 11110110100111110
  | wideThree : Gate 4 10 4 4 17 12 1223687  -- BAABAAABBAAB to 11110110100111101
  | threeOne : Gate 4 4 4 10 4 3 19  -- AAB to 1011
  | threeTwo : Gate 4 4 4 0 4 3 19  -- AAB to 1110
  | threeThree : Gate 4 4 4 4 4 3 19  -- AAB to 1101
  | toInner : Gate 4 12 6 66 3 3 19  -- AAA to 01101
  | innerPad : Gate 6 66 6 66 2 1 1  -- B to 10
  | innerShort : Gate 6 66 6 66 7 4 175  -- BBBA to 1110100
  | fromInner : Gate 6 66 4 18 35 20 48078100463  -- BBBAABAABBABBBBBBBBB to 110101111111111010100011101001000

theorem Gate.realize (edge : Gate a c b d t k g)
    (hxy : 2^t*y=3^k*x+g) : Arc a c b d x y := by
  cases edge with
  | twoTwo =>
    exact arc (t:=3) (r:=3) (k:=2) (g:=5) (h:=5)
      (check_code (w:=[true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | twoThree =>
    exact arc (t:=3) (r:=3) (k:=2) (g:=5) (h:=7)
      (check_code (w:=[true,true,false]) (by decide +kernel))
      (check_code (w:=[true,false,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | twoOne =>
    exact arc (t:=3) (r:=3) (k:=2) (g:=5) (h:=10)
      (check_code (w:=[true,true,false]) (by decide +kernel))
      (check_code (w:=[false,true,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | threeHead =>
    exact arc (t:=1) (r:=1) (k:=1) (g:=1) (h:=1)
      (check_code (w:=[true]) (by decide +kernel))
      (check_code (w:=[true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | oneLeft =>
    exact arc (t:=2) (r:=2) (k:=1) (g:=1) (h:=1)
      (check_code (w:=[true,false]) (by decide +kernel))
      (check_code (w:=[true,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | oneRight =>
    exact arc (t:=3) (r:=3) (k:=2) (g:=7) (h:=10)
      (check_code (w:=[true,false,true]) (by decide +kernel))
      (check_code (w:=[false,true,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | pairThree =>
    exact arc (t:=6) (r:=6) (k:=4) (g:=103) (h:=65)
      (check_code (w:=[true,false,true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,true,false,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | pairOne =>
    exact arc (t:=6) (r:=6) (k:=4) (g:=103) (h:=89)
      (check_code (w:=[true,false,true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,false,false,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | tripleTwo =>
    exact arc (t:=9) (r:=9) (k:=6) (g:=1247) (h:=761)
      (check_code (w:=[true,false,true,true,true,false,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,true,true,false,false,true,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | tripleThree =>
    exact arc (t:=9) (r:=9) (k:=6) (g:=1247) (h:=889)
      (check_code (w:=[true,false,true,true,true,false,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,true,true,false,false,false,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | rightPad =>
    exact arc (t:=2) (r:=2) (k:=1) (g:=1) (h:=1)
      (check_code (w:=[true,false]) (by decide +kernel))
      (check_code (w:=[true,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | rightLeft =>
    exact arc (t:=5) (r:=5) (k:=3) (g:=37) (h:=19)
      (check_code (w:=[true,false,true,false,true]) (by decide +kernel))
      (check_code (w:=[true,true,true,false,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | rightThree =>
    exact arc (t:=9) (r:=9) (k:=6) (g:=1607) (h:=817)
      (check_code (w:=[true,false,true,false,true,true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,false,true,true,true,false,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | rightOne =>
    exact arc (t:=9) (r:=9) (k:=6) (g:=1607) (h:=1009)
      (check_code (w:=[true,false,true,false,true,true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,false,true,true,false,false,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | leftPad =>
    exact arc (t:=1) (r:=1) (k:=1) (g:=1) (h:=1)
      (check_code (w:=[true]) (by decide +kernel))
      (check_code (w:=[true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | leftRight =>
    exact arc (t:=38) (r:=38) (k:=23) (g:=450873707323) (h:=435526340782)
      (check_code (w:=[true,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (by decide +kernel))
      (check_code (w:=[false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,false,false,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | wideOne =>
    exact arc (t:=17) (r:=17) (k:=12) (g:=1223687) (h:=1119361)
      (check_code (w:=[true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,true,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | wideTwo =>
    exact arc (t:=17) (r:=17) (k:=12) (g:=1223687) (h:=1037441)
      (check_code (w:=[true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | wideThree =>
    exact arc (t:=17) (r:=17) (k:=12) (g:=1223687) (h:=1070209)
      (check_code (w:=[true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | threeOne =>
    exact arc (t:=4) (r:=4) (k:=3) (g:=19) (h:=29)
      (check_code (w:=[true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,false,true,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | threeTwo =>
    exact arc (t:=4) (r:=4) (k:=3) (g:=19) (h:=19)
      (check_code (w:=[true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,true,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | threeThree =>
    exact arc (t:=4) (r:=4) (k:=3) (g:=19) (h:=23)
      (check_code (w:=[true,true,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,false,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | toInner =>
    exact arc (t:=3) (r:=5) (k:=3) (g:=19) (h:=46)
      (check_code (w:=[true,true,true]) (by decide +kernel))
      (check_code (w:=[false,true,true,false,true]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | innerPad =>
    exact arc (t:=2) (r:=2) (k:=1) (g:=1) (h:=1)
      (check_code (w:=[true,false]) (by decide +kernel))
      (check_code (w:=[true,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | innerShort =>
    exact arc (t:=7) (r:=7) (k:=4) (g:=175) (h:=73)
      (check_code (w:=[true,false,true,false,true,false,true]) (by decide +kernel))
      (check_code (w:=[true,true,true,false,true,false,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy
  | fromInner =>
    exact arc (t:=35) (r:=33) (k:=20) (g:=48078100463) (h:=8597945573)
      (check_code (w:=[true,false,true,false,true,false,true,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (by decide +kernel))
      (check_code (w:=[true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,false,false,false]) (by decide +kernel))
      (by decide) (by decide) (by decide) hxy

/-- Paths through the table can spend arbitrary time on the two
extra centers. An excursion via exponent six has two extra visitor
ticks on arrival and returns both clocks on departure. -/
inductive Path : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | step {a c b d t k g x y : ℕ} : Gate a c b d t k g → 2^t*y=3^k*x+g → Path a c b d x y
  | join {a c b d e f x y z : ℕ} : Path a c b d x y → Path b d e f y z → Path a c e f x z

theorem Path.realize (p : Path a c b d x y) : Arc a c b d x y := by
  induction p with
  | step g h => exact g.realize h
  | join _ _ r s => exact r.join s

theorem Path.bound (p : Path 4 c b d x y) : c ≤ 18 := by
  generalize ha : 4 = a at p
  induction p with
  | step g _ => cases g <;> omega
  | join _ _ r _ => exact r ha

theorem Path.descent {X C : Stream} (u : HasUnboundedOrbit (X 0))
    (p : ∀ i, Path 4 (C i) 4 (C (i+1)) (X i) (X (i+1))) : Paid (X 0) :=
  HLScopeDense.descent u (fun i => (p i).bound) (fun i => (p i).realize)

#print axioms Gate.realize
#print axioms Path.realize
#print axioms Path.bound
#print axioms Path.descent

end CollatzConjecture.HLScopeDense
