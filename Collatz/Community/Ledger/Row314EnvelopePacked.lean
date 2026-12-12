import Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

namespace CollatzConjecture.Row314EnvelopePacked

open ThreeHeightSixGateCertificates (Form Gate endpoint)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Header Node)

/-- The low bit specifies the last parity step. Reconstruct the preceding
affine form by applying the indicated inverse steps in reverse time. -/
def inverse : ℕ → ℕ → Form → Form
  | 0, _, f => f
  | k+1, bits, f =>
    let prev : Form := if bits%2 = 0 then ⟨2*f.constant,2*f.slope⟩
      else ⟨(2*f.constant-1)/3,(2*f.slope)/3⟩
    inverse k (bits/2) prev

def decode (base : ℕ) : Form → List ℕ → List Edge
  | _, [] => []
  | v, word::tail =>
    let bits := word/base
    let tag := word%base
    let j := Nat.log2 bits
    let src := inverse j bits v
    let back := decide (tag%2 = 1)
    let g : Gate := ⟨if back then ⟨(src.constant+1)/9,src.slope/9⟩ else src,j,back⟩
    let prior := if tag/2 = 0 then none else some (tag/2-1)
    ⟨g,prior⟩ :: decode base g.exit tail

structure Packet where
  clock : ℕ
  deps : List ℕ
  words : List ℕ

/-- Decoding produces ordinary candidate edges. The existing `check` then
tests every affine equality, payment, earlier index and guard in that data. -/
def materialize (header : Header) : ℕ → List Packet → List Node
  | _, [] => []
  | i, p::ps =>
    let n := (header i).getD (⟨⟨0,0⟩,0⟩ : Claim)
    let es := decode (2*(p.deps.length+1)) (endpoint n.form p.clock) p.words
    ⟨n,p.clock,p.deps,es⟩ :: materialize header (i+1) ps

@[simp] theorem length_materialize (header : Header) (i : ℕ) (ps : List Packet) :
    (materialize header i ps).length = ps.length := by
  induction ps generalizing i with
  | nil => rfl
  | cons h t ih => simp only [materialize,List.length_cons,ih]

end CollatzConjecture.Row314EnvelopePacked
