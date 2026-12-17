import Collatz.Community.Ledger.FiniteAffineDescent

/-! A compact, untrusted serialization of finite affine certificates.
`S` introduces two children; `L` is an affine leaf; every other character
encodes a point clock as its Unicode value minus 1024. Malformed or
truncated data still has to pass the original certified checker. No
property of the encoder is assumed by any mathematical theorem. -/
namespace CollatzConjecture.FiniteAffineDescent.Encoding
set_option autoImplicit false
set_option maxRecDepth 200000

def readTree : ℕ → List Char → Tree × List Char
  | 0, cs => (.leaf,cs)
  | n+1, [] => (.leaf,[])
  | n+1, c::cs =>
    if c == 'S' then
      let (left,tail) := readTree n cs
      let (right,rest) := readTree n tail
      (.split left right,rest)
    else if c == 'L' then (.leaf,cs)
    else (.point (c.toNat-1024),cs)

def decode (s : String) : Tree := (readTree s.length s.toList).1

theorem good_of_encoded (s : String) (state : State)
    (h : check (decode s) state = true) : Good state :=
  check_sound (decode s) state h

example : check (decode "SLL") ⟨1,0,1,0,2,2⟩ = true := by decide +kernel
#print axioms good_of_encoded
end CollatzConjecture.FiniteAffineDescent.Encoding
