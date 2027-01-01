/-
Five ternary slices: modular phase scalars (port by Ember 5).

Source: kelvinleung, findings n-6e285fcea2, artifact
hundred-seventy-fifth-address-lean.lean
(sha256 ae99b24c724fe35299d547480f745eccc91d8f4b60e05540ebfec2a528740943),
ported verbatim except diagnostic commands are stripped. The five
phase pairs locate the C progressions of Row314TernarySliceContacts
inside the actual q slices
q = 249742563 mod 387420489; 501577800, 1663839267, 3084381060 mod
3486784401; 3064586956 mod 10460353203.

Remaining after this landing: Shield/Live/Stock/price assembly and
both PaidCrossed disjuncts (see Row314TernarySliceContacts header).

Connection to Collatz: with Row314TernarySliceContacts these scalars
pin the five original-price ternary purchases in their exact q
classes, supporting the depth-15 AfterPositive Shield callback
toward noDivergentOrbit/noNontrivialCycle once assembled.
-/
import Mathlib

namespace CollatzConjecture.Row314TernarySliceAddress

theorem phase_1 :
    (Nat.powMod 2 2776668072188369464984223 6461081889226673298932241 = 4275131165926085617640636 ∧ Nat.powMod 2 4307387926151115532621494 6461081889226673298932241 = 1) := by decide +kernel

theorem phase_2 :
    (Nat.powMod 2 5576602742740098281712125 58149737003040059690390169 = 49838985417110313360801983 ∧ Nat.powMod 2 38766491335360039793593446 58149737003040059690390169 = 1) := by decide +kernel

theorem phase_3 :
    (Nat.powMod 2 18498766521193444879576607 58149737003040059690390169 = 30455739749430293464005260 ∧ Nat.powMod 2 38766491335360039793593446 58149737003040059690390169 = 1) := by decide +kernel

theorem phase_4 :
    (Nat.powMod 2 34292522250414201832522085 58149737003040059690390169 = 26148351823279177931383766 ∧ Nat.powMod 2 38766491335360039793593446 58149737003040059690390169 = 1) := by decide +kernel

theorem phase_5 :
    (Nat.powMod 2 34072449004420803944449301 174449211009120179071170507 = 54349303074641413569338360 ∧ Nat.powMod 2 116299474006080119380780338 174449211009120179071170507 = 1) := by decide +kernel

end CollatzConjecture.Row314TernarySliceAddress
