import Collatz.Community.Ledger.TowerClockPlacement
import Collatz.Community.Ledger.TriplingMersenneSupport

/-!
# Numerical wallet and residue tests on direct canonical tower meetings

At crest 5 modulo 8 the prior synchronized donor equation cannot hold at
any clock. The odd part of the upper exit has exactly two binary factors
removed. On the common physical price band it exceeds the actual parent
and the earlier binary-price threshold. At positive binary grade, twice
the binary price also misses the original sparse parent profile.
-/
namespace CollatzConjecture.TowerClockUnpaid

open TowerClockPlacement (Placed)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (sparse_iff)

private theorem mix (s w : ℕ) : 3^(s+4)*w=9*(3^(s+2)*w) := by ring

theorem near {s w : ℕ} (phase : (3^(s+2)*w)%8=5) : (3^s*w)%4=1 := by
  have eq : 3^(s+2)*w=9*(3^s*w) := by ring
  omega

theorem no_receipt {s w : ℕ} (phase : (3^(s+2)*w)%8=5) (q t : ℕ) :
    3^(s+4)*w ≠ 1+32*(4^q*t) := by
  rw [mix]
  omega

theorem misses_wall {s w : ℕ} (phase : (3^(s+2)*w)%8=5) :
    ¬2^(4*s+13) ∣ 3^(s+4)*w-1 := by
  intro hit
  have div : (2:ℕ)^3 ∣ 2^(4*s+13) := pow_dvd_pow 2 (by omega)
  obtain ⟨z,eq⟩ := div.trans hit
  rw [mix] at eq
  change 9*(3^(s+2)*w)-1=8*z at eq
  omega

theorem no_sparse_double {s w : ℕ} (positiveGrade : 1 ≤ s) : ¬S (2*(2^s*w)) := by
  intro sp
  obtain ⟨_,_,_,_,_,profile,_⟩ := sparse_iff.mp sp
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
  rw [pow_succ,show 2*(2^q*2*w)=4*(2^q*w) by ring] at profile
  omega

/-- All inequalities appearing in the old odd-exit bank hold on this
ray, while the raw odd representative stays above the physical cutoff. -/
theorem upper_exit {B s n r w : ℕ} (loc : Placed B s n r w)
    (phase : (3^(s+2)*w)%8=5) : ∃ y, Odd y ∧ 3^(s+4)*w=1+2^2*y ∧
      B < y ∧ 9*(2^s*w) ≤ 8*(y+1) ∧ 2^2*2^s < 81*3^s ∧ 3*2 < 2*s+20 := by
  let c:=3^(s+2)*w
  let y:=(9*c-1)/4
  have ph : c%8=5 := phase
  have form : 9*c=1+4*y := by dsimp only [y];omega
  have odd : Odd y := Nat.odd_iff.mpr (by dsimp only [y];omega)
  have band := loc.above
  have within := loc.below
  have crest : B ≤ c-1 := TowerClockPlacement.crest_above loc
  have rate := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) s
  have pos : 0 < (3:ℕ)^s := by positivity
  refine ⟨y,odd,?_,by omega,by omega,?_,by omega⟩
  · rw [mix];exact form
  · norm_num;omega

theorem physical_prices {B s n r w : ℕ} (loc : Placed B s n r w) : let u:=2^s*w
    2*u ≤ B ∧ B < 196609*(8*u-1) ∧ B ≤ 1024*(8*u-1) := by
  have l := loc.above
  have h := loc.below
  dsimp only
  omega

#print axioms no_receipt
#print axioms upper_exit
#print axioms no_sparse_double
end CollatzConjecture.TowerClockUnpaid
