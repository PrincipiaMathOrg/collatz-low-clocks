import Collatz.Community.Ledger.Row314RunFiveWhole28Single

namespace CollatzConjecture.Row314RunFiveSignedFamilies

abbrev modulus : ℕ := 8589934592
abbrev first : ℕ := 5149247485

/-- The original buyer at every natural input in the hosted run-five progression. -/
theorem of_residue {u : ℕ} (address : u % modulus = first)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*u)) :
    ThreeLowPairRank.Q P (82+576*u) := by
  have eqn : first + modulus * (u/modulus) = u := by
    rw [← address]; exact Nat.mod_add_div u modulus
  have h := Row314RunFiveWhole28Single.pay inv (u/modulus)
  change (Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(first+modulus*(u/modulus))) →
      ThreeLowPairRank.Q P (82+576*(first+modulus*(u/modulus)))) at h
  rw [eqn] at h
  exact h prior

/-- Divisibility in the original run parameter implies the exact input address. -/
theorem address_of_valuation {u ell : ℕ} (deep : 28 ≤ ell)
    (multiple : (107+729*u)%32=0) (second : 2^ell ∣ 1+(107+729*u)/32) :
    u % modulus = first := by
  have at28 : 2^28 ∣ 1+(107+729*u)/32 := (pow_dvd_pow 2 deep).trans second
  obtain ⟨k,hk⟩ := at28
  change 1+(107+729*u)/32=268435456*k at hk
  have split := Nat.mod_add_div (107+729*u) 32
  rw [multiple, Nat.zero_add] at split
  have h : 139+729*u = 8589934592*k := by
    calc
      139+729*u = 32+(107+729*u) := by ring
      _ = 32+32*((107+729*u)/32) := congrArg (32+·) split.symm
      _ = 32*(1+(107+729*u)/32) := by ring
      _ = 8589934592*k := by rw [hk]; ring
  have hin : (139+729*u)%modulus=0 := Nat.dvd_iff_mod_eq_zero.mp ⟨k,h⟩
  have same : Nat.ModEq modulus (139+729*u) (139+729*first) :=
    hin.trans (by decide +kernel)
  exact (same.add_left_cancel' 139).cancel_left_div_gcd (by decide +kernel)

/-- Original-price settlement for every eligible length from 28 onward. -/
theorem of_valuation {u ell : ℕ} (deep : 28 ≤ ell) (multiple : (107+729*u)%32=0)
    (second : 2^ell ∣ 1+(107+729*u)/32)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*u)) :
    ThreeLowPairRank.Q P (82+576*u) :=
  of_residue (address_of_valuation deep multiple second) inv prior

structure SignedRun where
  ell : ℕ
  start : ℕ
  stride : ℕ
  deriving DecidableEq

def rows : List SignedRun :=
  [⟨28, 5149247485, 17179869184⟩,
   ⟨29, 13739182077, 34359738368⟩,
   ⟨30, 65278789629, 68719476736⟩,
   ⟨31, 99638527997, 137438953472⟩,
   ⟨32, 168358004733, 274877906944⟩,
   ⟨33, 305796958205, 549755813888⟩,
   ⟨34, 30919051261, 1099511627776⟩,
   ⟨35, 580674865149, 2199023255552⟩,
   ⟨36, 1680186492925, 4398046511104⟩,
   ⟨37, 3879209748477, 8796093022208⟩,
   ⟨38, 17073349281789, 17592186044416⟩,
   ⟨39, 8277256259581, 35184372088832⟩,
   ⟨40, 61053814392829, 70368744177664⟩,
   ⟨41, 96238186481661, 140737488355328⟩,
   ⟨42, 166606930659325, 281474976710656⟩,
   ⟨43, 25869442303997, 562949953421312⟩,
   ⟨44, 870294372435965, 1125899906842624⟩,
   ⟨45, 307344419014653, 2251799813685248⟩,
   ⟨46, 3685044139542525, 4503599627370496⟩,
   ⟨47, 5936843953227773, 9007199254740992⟩,
   ⟨48, 10440443580598269, 18014398509481984⟩,
   ⟨49, 19447642835339261, 36028797018963968⟩,
   ⟨50, 1433244325857277, 72057594037927936⟩,
   ⟨51, 37462041344821245, 144115188075855872⟩,
   ⟨52, 253634823458605053, 288230376151711744⟩,
   ⟨53, 109519635382749181, 576460752303423488⟩,
   ⟨54, 397750011534460925, 1152921504606846976⟩,
   ⟨55, 2127132268444731389, 2305843009213693952⟩]

theorem lengths : rows.map SignedRun.ell = List.range' 28 28 := by decide +kernel

private theorem all_valid : rows.all (fun r => r.start % modulus == first &&
    r.stride % modulus == 0) = true := by decide +kernel

/-- Every natural cofactor on each of the 28 declared signed run-five progressions. -/
theorem original (r : SignedRun) (mem : r ∈ rows) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(r.start+r.stride*n))) :
    ThreeLowPairRank.Q P (82+576*(r.start+r.stride*n)) := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_valid r mem)
  have firstEq : r.start % modulus = first := by simpa using h0
  have strideEq : r.stride % modulus = 0 := by simpa using h1
  apply of_residue _ inv prior
  rw [Nat.add_mod,Nat.mul_mod,firstEq,strideEq]
  simp [first,modulus]

#print axioms address_of_valuation
#print axioms of_valuation
#print axioms lengths
#print axioms original
end CollatzConjecture.Row314RunFiveSignedFamilies
