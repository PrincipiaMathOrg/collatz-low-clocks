import Collatz.Community.Ledger.TriplingPaperPackedTable

namespace CollatzConjecture.OneFamilyMatchedSiblingCensus
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

def issuer : RequestRay := ⟨1990639, 995328, 2717887546, 1358954496⟩

def rivals : List RequestRay := [
  ⟨615, 576, 154, 144⟩,
  ⟨21735, 13824, 55018, 34992⟩,
  ⟨83439, 82944, 316810, 314928⟩,
  ⟨138735, 82944, 526762, 314928⟩,
  ⟨111087, 82944, 421786, 314928⟩,
  ⟨101871, 82944, 386794, 314928⟩,
  ⟨157167, 82944, 596746, 314928⟩,
  ⟨92655, 82944, 351802, 314928⟩,
  ⟨147951, 82944, 561754, 314928⟩,
  ⟨120303, 82944, 456778, 314928⟩,
  ⟨732903, 497664, 1855162, 1259712⟩,
  ⟨806631, 497664, 2041786, 1259712⟩,
  ⟨586779, 497664, 40102714, 34012224⟩,
  ⟨732187, 497664, 50040442, 34012224⟩,
  ⟨546919, 497664, 3114874, 2834352⟩,
  ⟨546535, 497664, 1383418, 1259712⟩,
  ⟨708327, 497664, 1792954, 1259712⟩,
  ⟨854719, 497664, 131433130, 76527504⟩,
  ⟨841447, 497664, 2129914, 1259712⟩,
  ⟨579303, 497664, 1466362, 1259712⟩,
  ⟨575535, 497664, 177004378, 153055008⟩,
  ⟨907311, 497664, 279041050, 153055008⟩,
  ⟨830463, 497664, 383109850, 229582512⟩,
  ⟨3705855, 2985984, 1709586586, 1377495072⟩,
  ⟨5364735, 2985984, 2474861626, 1377495072⟩,
  ⟨5781439, 2985984, 5487850, 2834352⟩,
  ⟨7599195, 5971968, 21639898, 17006112⟩]

def allowed (r : RequestRay) : Bool :=
  let g := Nat.gcd 451590090270245118616098295021129320496103424 r.parentStride
  decide (281887914045916190550869642728079000950778938 % g ≠ r.parentBase % g ∨ r = issuer ∨ r ∈ rivals)

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all allowed
def passGroup (g : List PackedChunk) := g.all chunkPass

theorem prepend {p : PackedChunk} {ps : List PackedChunk}
    (ok : chunkPass p = true) (tail : passGroup ps = true) : passGroup (p::ps)=true :=
  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
theorem rows00 : passGroup numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows01 : passGroup numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows02 : passGroup numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows03 : passGroup numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows04 : passGroup numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows05 : passGroup numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows06 : passGroup numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows07 : passGroup numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows09 : passGroup numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilyMatchedSiblingCensus
