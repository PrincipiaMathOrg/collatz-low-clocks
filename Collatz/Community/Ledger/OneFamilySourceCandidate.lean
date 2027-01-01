import Collatz.Community.Ledger.OneFamilySparse14567Pure

namespace CollatzConjecture.OneFamilySourceCandidate
open OneFamilySparse14567Pure (Row chunks digit unpack readRows)

def allowed : List Row := [⟨615,576,154,144⟩,
    ⟨21735,13824,55018,34992⟩,
    ⟨83439,82944,316810,314928⟩,
    ⟨138735,82944,526762,314928⟩,
    ⟨111087,82944,421786,314928⟩,
    ⟨101871,82944,386794,314928⟩,
    ⟨157167,82944,596746,314928⟩,
    ⟨92655,82944,351802,314928⟩,
    ⟨147951,82944,561754,314928⟩,
    ⟨120303,82944,456778,314928⟩,
    ⟨857319,497664,2170090,1259712⟩,
    ⟨931047,497664,2356714,1259712⟩,
    ⟨553831,497664,378082666,339738624⟩,
    ⟨546919,497664,3114874,2834352⟩,
    ⟨670951,497664,1698346,1259712⟩,
    ⟨854719,497664,131433130,76527504⟩,
    ⟨703719,497664,1781290,1259712⟩,
    ⟨830463,497664,383109850,229582512⟩,
    ⟨954111,497664,65207530,34012224⟩,
    ⟨3747943,2985984,21345706,17006112⟩,
    ⟨5781439,2985984,5487850,2834352⟩,
    ⟨25687999,17915904,24383530,17006112⟩,
    ⟨70304859,35831808,200204074,102036672⟩]

def accepts (r : Row) : Bool :=
  let g:=Nat.gcd 339738624 r.parentStride
  decide (r.parentBase%g≠378082666%g) || decide (r∈allowed)

def verify (test : Row → Bool) (i : Nat) : Bool :=
  let block:=chunks[i]!
  (readRows block.1 block.2.1 (unpack block.2.2)).all test

theorem verify_of_decoded (test : Row → Bool) (i n start bits : Nat) (cs : List Char)
    (literal : chunks[i]! = (n,start,String.ofList cs))
    (code : cs.foldr (fun c k => digit c + 64*k) 0 = bits)
    (rows : (readRows n start bits).all test = true) : verify test i = true := by
  unfold verify
  rw [literal]
  change (readRows n start (unpack (String.ofList cs))).all test = true
  unfold unpack
  rw [String.toList_ofList,code]
  exact rows

#print axioms verify_of_decoded

end CollatzConjecture.OneFamilySourceCandidate
