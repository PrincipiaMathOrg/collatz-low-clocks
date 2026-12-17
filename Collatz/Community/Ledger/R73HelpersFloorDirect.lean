/- R=73 used Floor127 (4, tag F:footbook,index) and Direct (3, tag R:gateN) helpers.
   Standalone, no imports. Data from n-0f83259de8 payload
   (sha256 523f8f3520e1ea8ed919f02dfa8874dbc3407748fc7db4d1b1f7d0d9a1f08a28),
   building on kelvinleung's component method; arithmetic
   re-verified in Python (verify.py) and by `decide` below.
   Receipt/Foot catalogue interpretation of the tag arguments and
   the Supports bridge are explicit remaining links; no callback
   is discharged by this file alone. -/
namespace R73HelpersFloorDirect

/-- Buyer constants for R = 73 mod 512. -/
def B0 : Nat := 1569839373381394
def B1 : Nat := 10820843684757504

/-- Arithmetic helper certificate: positivity, mod-9 form, original
    price coefficientwise, residue 2098 mod 2304 (constant and slope),
    and Raised avoidance for the four raised classes
    (1522,2304), (370,4608), (2674,9216), (6010930,9437184):
    no translate a + s*z hits the raised residue. -/
def helperOk (a s : Nat) : Bool :=
  (0 < a) && (a % 9 == 1) && (s % 9 == 0) &&
  (a < 2 ^ 30 * B0) && (s <= 2 ^ 30 * B1) &&
  (a % 2304 == 2098) && (s % 2304 == 0) &&
  ((a + 2304 - 1522) % Nat.gcd s 2304 != 0) &&
  ((a + 4608 - 370) % Nat.gcd s 4608 != 0) &&
  ((a + 9216 - 2674) % Nat.gcd s 9216 != 0) &&
  ((a + 9437184 - 6010930) % Nat.gcd s 9437184 != 0)

/-- (a, s, receipt arguments) rows. -/
def rows : List (Nat × Nat × String × Nat) :=
  [(27746538142562249637682, 191255842556220631154688, "F:b729_105", 5),
  (249718843283065034056498, 1721302583005985680392192, "F:b243_104", 12),
  (998875373132191556772658, 6885210332023942721568768, "F:b243_104", 12),
  (1331833830842921930007346, 9180280442698590295425024, "F:b243_104", 12),
  (591926147042060679828274, 4080124641199373464633344, "R:gate9", 0),
  (887889220563060812731186, 6120186961799060196950016, "R:gate11", 0),
  (1331833830843751463789362, 9180280442698590295425024, "R:gate5", 0)]

set_option maxRecDepth 16384 in
theorem rows_length : rows.length = 7 := by decide

set_option maxRecDepth 16384 in
theorem rows_ok : rows.all (fun r => helperOk r.1 r.2.1) = true := by decide

end R73HelpersFloorDirect

#print axioms R73HelpersFloorDirect.rows_ok
