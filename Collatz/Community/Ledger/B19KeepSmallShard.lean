import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue small shard (stage 5 draft)

DirectSupport 13 gates + 2 images of the 11618-gate Keep
catalogue, as explicit Nat pairs extracted from
`Row314DirectSupport` (gate/ray Donors forms) and the
replay image forms. Unlike foot/low/joint shards these
are not imported ledger lists; the assembly stage must
tie them to the DirectSupport definitions. Every pair
fails the Nat gcd test against the ten non-survivor
founders, by decide.
-/

namespace CollatzConjecture.B19KeepSmallShard

def foundersNat : List (ℕ × ℕ) :=
  [(1862122546, 2293235712),
    (2156762674, 146767085568),
    (165573144370, 220150628352),
    (35359476274, 55037657088),
    (4889883991474, 21134460321792),
    (10314107873074, 10567230160896),
    (4254517810, 18345885696),
    (5235984946, 6115295232),
    (597281236786, 1174136684544),
    (100305042994, 165112971264)]

def shardPairs : List (ℕ × ℕ) :=
  [(31129325362, 19327352832),
    (102956847922, 57982058496),
    (64302142258, 57982058496),
    (132185465650, 77309411328),
    (810292663090, 463856467968),
    (14296163122, 9663676416),
    (655673840434, 463856467968),
    (83629495090, 57982058496),
    (501055017778, 463856467968),
    (678889313074, 463856467968),
    (833508135730, 463856467968),
    (524270490418, 463856467968),
    (136054711090, 77309411328),
    (36658, 82944),
    (290098, 497664)]

theorem shardPairs_length : shardPairs.length = 15 := rfl

theorem shard_all_fail :
    shardPairs.all (fun g => foundersNat.all (fun AM =>
      decide (g.1 % Nat.gcd AM.2 g.2
        ≠ AM.1 % Nat.gcd AM.2 g.2))) = true := by
  decide

end CollatzConjecture.B19KeepSmallShard
