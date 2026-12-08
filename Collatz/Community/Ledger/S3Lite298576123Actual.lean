import Collatz.Community.Ledger.S3Lite298576123
import Collatz.Community.Ledger.S3AnchorCertificate

/- Whole actual-run client for the lightweight finite certificate.
Alick/Marshall, C4, actual Run and original weighted-budget credits retained.
This closes one finite rise input, not universal S3 or unconditional 170. -/
namespace CollatzConjecture.S3Lite298576123
open ThreeRiseArithmetic
set_option autoImplicit false

theorem actual {a b e f x y z : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hx : x+1≤2^298576123) : a+b≤312625532 :=
  S3AnchorActualClient.universal allPairs r1 r2 hx

end CollatzConjecture.S3Lite298576123
#print axioms CollatzConjecture.S3Lite298576123.actual
