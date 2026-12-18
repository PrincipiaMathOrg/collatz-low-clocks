import Collatz.Community.Ledger.SuffixSafeConePhysicalScreen

/-! A canonical row needs only the residue table whose modulus has the
largest gcd with its normalized parent stride. This minimizes the number
of residue classes tested before consulting its rejected quotients. -/
namespace CollatzConjecture.SuffixSafeWallet.ConeChosenRow
open TriplingOneFamilySparseRequests ConePriceScreen ConePhysicalCheck ConePhysicalScreen ConePhysicalBoards

def family (r : RequestRay) :=
  let d:=r.parentStride/144
  let a:=Nat.gcd 65536 d
  let b:=Nat.gcd 62208 d
  let c:=Nat.gcd 59049 d
  if b≤a ∧ c≤a then 0 else if c≤b then 1 else 2

def selected (r : RequestRay) := decide (r.parentStride%144=0) &&
  (if family r=0 then groupCheck 65536 binary denied65536 r
   else if family r=1 then groupCheck 62208 mixed denied62208 r
   else groupCheck 59049 ternary denied59049 r)

theorem sound {r : RequestRay} (ck : selected r=true) : row r=true := by
  have both:=Bool.and_eq_true_iff.mp ck
  apply Bool.and_eq_true_iff.mpr
  refine ⟨both.1,?_⟩
  by_cases a : family r=0
  · have one:=both.2
    rw [if_pos a] at one
    simp [one]
  · have one:=both.2
    rw [if_neg a] at one
    by_cases b : family r=1
    · rw [if_pos b] at one
      simp [one]
    · rw [if_neg b] at one
      simp [one]

theorem all_sound (rs : List RequestRay) (ck : rs.all selected=true) : rs.all row=true :=
  List.all_eq_true.mpr fun r hr => sound (List.all_eq_true.mp ck r hr)
end CollatzConjecture.SuffixSafeWallet.ConeChosenRow
