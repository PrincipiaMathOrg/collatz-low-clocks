import Collatz.Community.Ledger.Mersenne9013OriginalRequests
namespace CollatzConjecture.Mersenne9013Sources
open TriplingMersenneSupport TriplingOneFamilySparseRequests
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def digit (c : Char) : ℕ :=
  if 'A' ≤ c && c ≤ 'Z' then c.toNat - 'A'.toNat
  else if 'a' ≤ c && c ≤ 'z' then 26 + c.toNat - 'a'.toNat
  else if '0' ≤ c && c ≤ '9' then 52 + c.toNat - '0'.toNat
  else if c = '-' then 62 else 63

def unpack (s : String) : ℕ :=
  s.toList.foldr (fun c n => digit c + 64*n) 0

def exposed : { f : (ℕ × ℕ × String) → List RequestRay //
    paperRequests=initialRequests++chunks.flatMap f } :=
  ⟨_,by
    unfold paperRequests
    apply congrArg (initialRequests ++ ·)
    apply congrArg (fun f => chunks.flatMap f)
    rfl⟩

def reader : { f : ℕ → ℕ → ℕ → List RequestRay //
    ∀ n a s, exposed.val (n,a,s) = f n a (unpack s) } :=
  ⟨_,by intro n a s; rfl⟩

def filteredChunks (rows : List (ℕ × ℕ × String)) :=
  rows.flatMap (fun x => (exposed.val x).filter possible)

def block (start len : ℕ) := filteredChunks ((chunks.drop start).take len)


theorem verifyChunk (n a b : ℕ) (s : String) (cs : List Char) (expected : List RequestRay)
    (hs : s=String.ofList cs) (hb : cs.foldr (fun c z => digit c + 64*z) 0=b)
    (hr : (reader.val n a b).filter possible = expected) :
    (exposed.val (n,a,s)).filter possible = expected := by
  rw [reader.property]
  have hu : unpack s=b := by rw [hs, unpack, String.toList_ofList]; exact hb
  rw [hu]; exact hr
end CollatzConjecture.Mersenne9013Sources
