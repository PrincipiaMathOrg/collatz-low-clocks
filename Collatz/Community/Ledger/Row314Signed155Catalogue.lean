import Collatz.Community.Ledger.Row314SignedOriginalPortfolio
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Signed155Catalogue
open Row314SignedOriginalPortfolio (PaidRay covered Buyer)
open Row314ExactRunAddresses (SignedRow d h)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

abbrev Original (B : Nat) := ∀ {P : Nat → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
  Row314CommonRank.Below Row314CriticalOriginal.old P B → ThreeLowPairRank.Q P B

/-- Each premise is the original conclusion on one specific buyer progression. -/
structure Buyers : Prop where
  ray0 : ∀ n : Nat, Original (Buyer (24711109066504779+36028797018963968*n))
  ray1 : ∀ n : Nat, Original (Buyer (5149247485+8589934592*n))
  ray2 : ∀ n : Nat, Original (Buyer (317409277+1073741824*n))
  ray3 : ∀ n : Nat, Original (Buyer (563124+1048576*n))
  ray4 : ∀ n : Nat, Original (Buyer (13670324+67108864*n))
  ray5 : ∀ n : Nat, Original (Buyer (229241+262144*n))
  ray6 : ∀ n : Nat, Original (Buyer (98169+524288*n))
  ray7 : ∀ n : Nat, Original (Buyer (18901+32768*n))
  ray8 : ∀ n : Nat, Original (Buyer (1162966570442381+2251799813685248*n))
  ray9 : ∀ n : Nat, Original (Buyer (2288866477285005+4503599627370496*n))
  ray10 : ∀ n : Nat, Original (Buyer (4540666290970253+9007199254740992*n))
  ray11 : ∀ n : Nat, Original (Buyer (37066663599757+18014398509481984*n))
  ray12 : ∀ n : Nat, Original (Buyer (27058664427822733+36028797018963968*n))
  ray13 : ∀ n : Nat, Original (Buyer (9044265918340749+72057594037927936*n))
  ray14 : ∀ n : Nat, Original (Buyer (117130656975232653+144115188075855872*n))
  ray15 : ∀ n : Nat, Original (Buyer (189188251013160589+288230376151711744*n))
  ray16 : ∀ n : Nat, Original (Buyer (333303439089016461+576460752303423488*n))
  ray17 : ∀ n : Nat, Original (Buyer (1928022013+2147483648*n))
  ray18 : ∀ n : Nat, Original (Buyer (3001763837+4294967296*n))
  ray19 : ∀ n : Nat, Original (Buyer (105181+262144*n))
  ray20 : ∀ n : Nat, Original (Buyer (236253+524288*n))
  ray21 : ∀ n : Nat, Original (Buyer (147613+262144*n))
  ray22 : ∀ n : Nat, Original (Buyer (348445+524288*n))
  ray23 : ∀ n : Nat, Original (Buyer (1134877+2097152*n))
  ray24 : ∀ n : Nat, Original (Buyer (503069+524288*n))
  ray25 : ∀ n : Nat, Original (Buyer (240925+1048576*n))
  ray26 : ∀ n : Nat, Original (Buyer (4959517+16777216*n))
  ray27 : ∀ n : Nat, Original (Buyer (30125341+33554432*n))
  ray28 : ∀ n : Nat, Original (Buyer (288029+524288*n))
  ray29 : ∀ n : Nat, Original (Buyer (1074461+2097152*n))
  ray30 : ∀ n : Nat, Original (Buyer (1692957+2097152*n))
  ray31 : ∀ n : Nat, Original (Buyer (2741533+4194304*n))
  ray32 : ∀ n : Nat, Original (Buyer (4838685+8388608*n))
  ray33 : ∀ n : Nat, Original (Buyer (9032989+16777216*n))
  ray34 : ∀ n : Nat, Original (Buyer (685341+1048576*n))
  ray35 : ∀ n : Nat, Original (Buyer (1209629+2097152*n))
  ray36 : ∀ n : Nat, Original (Buyer (849181+1048576*n))
  ray37 : ∀ n : Nat, Original (Buyer (2028829+2097152*n))
  ray38 : ∀ n : Nat, Original (Buyer (980253+4194304*n))
  ray39 : ∀ n : Nat, Original (Buyer (455965+4194304*n))
  ray40 : ∀ n : Nat, Original (Buyer (5698845+8388608*n))
  ray41 : ∀ n : Nat, Original (Buyer (28767517+134217728*n))

def payments (proofs : Buyers) : List (PaidRay Original) := [
  ⟨24711109066504779, 36028797018963968, proofs.ray0⟩,
  ⟨5149247485, 8589934592, proofs.ray1⟩,
  ⟨317409277, 1073741824, proofs.ray2⟩,
  ⟨563124, 1048576, proofs.ray3⟩,
  ⟨13670324, 67108864, proofs.ray4⟩,
  ⟨229241, 262144, proofs.ray5⟩,
  ⟨98169, 524288, proofs.ray6⟩,
  ⟨18901, 32768, proofs.ray7⟩,
  ⟨1162966570442381, 2251799813685248, proofs.ray8⟩,
  ⟨2288866477285005, 4503599627370496, proofs.ray9⟩,
  ⟨4540666290970253, 9007199254740992, proofs.ray10⟩,
  ⟨37066663599757, 18014398509481984, proofs.ray11⟩,
  ⟨27058664427822733, 36028797018963968, proofs.ray12⟩,
  ⟨9044265918340749, 72057594037927936, proofs.ray13⟩,
  ⟨117130656975232653, 144115188075855872, proofs.ray14⟩,
  ⟨189188251013160589, 288230376151711744, proofs.ray15⟩,
  ⟨333303439089016461, 576460752303423488, proofs.ray16⟩,
  ⟨1928022013, 2147483648, proofs.ray17⟩,
  ⟨3001763837, 4294967296, proofs.ray18⟩,
  ⟨105181, 262144, proofs.ray19⟩,
  ⟨236253, 524288, proofs.ray20⟩,
  ⟨147613, 262144, proofs.ray21⟩,
  ⟨348445, 524288, proofs.ray22⟩,
  ⟨1134877, 2097152, proofs.ray23⟩,
  ⟨503069, 524288, proofs.ray24⟩,
  ⟨240925, 1048576, proofs.ray25⟩,
  ⟨4959517, 16777216, proofs.ray26⟩,
  ⟨30125341, 33554432, proofs.ray27⟩,
  ⟨288029, 524288, proofs.ray28⟩,
  ⟨1074461, 2097152, proofs.ray29⟩,
  ⟨1692957, 2097152, proofs.ray30⟩,
  ⟨2741533, 4194304, proofs.ray31⟩,
  ⟨4838685, 8388608, proofs.ray32⟩,
  ⟨9032989, 16777216, proofs.ray33⟩,
  ⟨685341, 1048576, proofs.ray34⟩,
  ⟨1209629, 2097152, proofs.ray35⟩,
  ⟨849181, 1048576, proofs.ray36⟩,
  ⟨2028829, 2097152, proofs.ray37⟩,
  ⟨980253, 4194304, proofs.ray38⟩,
  ⟨455965, 4194304, proofs.ray39⟩,
  ⟨5698845, 8388608, proofs.ray40⟩,
  ⟨28767517, 134217728, proofs.ray41⟩]

private def coordinates : List (Nat × Nat) := [
  (24711109066504779, 36028797018963968),
  (5149247485, 8589934592),
  (317409277, 1073741824),
  (563124, 1048576),
  (13670324, 67108864),
  (229241, 262144),
  (98169, 524288),
  (18901, 32768),
  (1162966570442381, 2251799813685248),
  (2288866477285005, 4503599627370496),
  (4540666290970253, 9007199254740992),
  (37066663599757, 18014398509481984),
  (27058664427822733, 36028797018963968),
  (9044265918340749, 72057594037927936),
  (117130656975232653, 144115188075855872),
  (189188251013160589, 288230376151711744),
  (333303439089016461, 576460752303423488),
  (1928022013, 2147483648),
  (3001763837, 4294967296),
  (105181, 262144),
  (236253, 524288),
  (147613, 262144),
  (348445, 524288),
  (1134877, 2097152),
  (503069, 524288),
  (240925, 1048576),
  (4959517, 16777216),
  (30125341, 33554432),
  (288029, 524288),
  (1074461, 2097152),
  (1692957, 2097152),
  (2741533, 4194304),
  (4838685, 8388608),
  (9032989, 16777216),
  (685341, 1048576),
  (1209629, 2097152),
  (849181, 1048576),
  (2028829, 2097152),
  (980253, 4194304),
  (455965, 4194304),
  (5698845, 8388608),
  (28767517, 134217728)]

def listed (r : SignedRow) : Bool := coordinates.any fun p =>
  decide (r.start % p.2 = p.1 ∧ r.step % p.2 = 0)

def rows : List SignedRow := Row314ExactRunCatalogue.rows.filter listed

theorem count : rows.length = 155 := by decide +kernel

theorem original (proofs : Buyers) (r : SignedRow) (mem : r ∈ rows) (n : Nat) :
    Original (Buyer (r.start+r.step*n)) :=
  Row314SignedOriginalPortfolio.original (payments proofs) r mem n

theorem physical (proofs : Buyers) (r : SignedRow) (mem : r ∈ rows) {u a b : Nat}
    (first : 107+729*u=d r*a) (odd : a%2=1) (second : 1+a=h r*(2*b+1)) :
    Original (Buyer u) :=
  Row314SignedOriginalPortfolio.fromFactors (payments proofs) r mem first odd second

#print axioms count
#print axioms original
#print axioms physical
end CollatzConjecture.Row314Signed155Catalogue
