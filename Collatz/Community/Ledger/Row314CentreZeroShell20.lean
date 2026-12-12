import Collatz.Community.Ledger.Row314CentreZeroBuyer
import Collatz.Ledger.TriplingLowerPositiveAffine

namespace CollatzConjecture.Row314CentreZeroShell20

open Row314CommonRank (Paid parent)
open ThreeRow224Price (Live)
open private donorLive from Collatz.Community.Ledger.Row314SmallerTransfers
open private interior_ticket from Collatz.Community.Ledger.Row314CentreZeroConcrete
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def h (v : ℕ) : ℕ := 2623319097475072 + 4503599627370496 * v

private def B : TriplingLowerAffineForm := ⟨755515900072820818,1297036692682702848⟩
private def C : TriplingLowerAffineForm := ⟨613350666845540146,1052973630738137088⟩

private theorem join_eq {a b : TriplingLowerAffineForm} {l r : ℕ}
    (ok : a.Joins b l r) (v : ℕ) :
    shortcutStep^[l] (a.value v) = shortcutStep^[r] (b.value v) := by
  obtain ⟨left,right,head,rate⟩ := ok
  rw [iterate_value a l v left,iterate_value b r v right,head,rate]

private theorem c_live (v : ℕ) : Live (C.value v) := by
  let k := 2129689815435903 + 3656158440062976 * v
  have addr : C.value v = 82 + 288 * k := by
    change 613350666845540146 + 1052973630738137088 * v =
      82 + 288 * (2129689815435903 + 3656158440062976 * v)
    omega
  rw [addr]
  apply donorLive k
  · dsimp [k]
    omega
  · dsimp [k]
    omega
  · intro bad
    have bad' : 256 ∣ 3 * (82 + 288 * k) - 278 :=
      dvd_trans (by decide : 256 ∣ (4 : ℕ)^11) bad
    dsimp [k] at bad'
    omega

theorem paid_compatible {W : ℕ → ℕ} (tariff : Row314CentreZeroConcrete.Compatible W)
    (v : ℕ) : Paid W (h v) := by
  have addr : B.value v = parent (h v) := by
    change 755515900072820818 + 1297036692682702848 * v =
      82 + 288 * (2623319097475072 + 4503599627370496 * v)
    omega
  have even : h v % 2 = 0 := by unfold h; omega
  have bp : 0 < B.seed := by decide
  have cp : 0 < C.seed := by decide
  have positive : 0 < C.value v := by
    change 0 < 613350666845540146 + 1052973630738137088 * v
    omega
  have mod9 : C.value v % 9 = 1 := by
    change (613350666845540146 + 1052973630738137088 * v) % 9 = 1
    omega
  have ticket : Row314JointInterior.Donors (C.value v) := by
    apply interior_ticket Row314JointInterior.PathData.b41472_37042Path 0 (by decide +kernel)
    change (613350666845540146 + 1052973630738137088 * v) % 301989888 =
      571723570 % 301989888
    omega
  have comp : C.value v % 2304 = 2098 := by
    change (613350666845540146 + 1052973630738137088 * v) % 2304 = 2098
    omega
  have good : ¬ Row314OwnThreeFourFive.Raised (C.value v) := by
    unfold Row314OwnThreeFourFive.Raised
    simp only [C, TriplingLowerAffineForm.value]
    omega
  have donor : W (C.value v) = C.value v := tariff.receiver _ ticket comp good (c_live v)
  have phys : C.value v < parent (h v) := by
    change 613350666845540146 + 1052973630738137088 * v <
      82 + 288 * (2623319097475072 + 4503599627370496 * v)
    omega
  have within : parent (h v) ≤ 2^30 * parent (h v) := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (parent (h v)) (by decide : 1 ≤ (2 : ℕ)^30)
  have strict : W (C.value v) < W (parent (h v)) := by
    rw [donor]
    exact phys.trans_le (within.trans (tariff.caller _ even))
  have lower := join_eq (show B.Joins C 32 0 by decide +kernel) v
  rw [addr] at lower
  have upper := join_eq (show B.upper.Joins C.upper 51 19 by decide +kernel) v
  rw [upper_value bp v, upper_value cp v, addr] at upper
  exact Or.inr (Or.inr (Or.inl ⟨C.value v, positive, mod9, strict,
    ⟨32, 0, lower⟩, ⟨51, 19, upper⟩⟩))

theorem paid (E : ℕ → Prop) (L v : ℕ) : Paid (Row314MiddleRaise.weight E L) (h v) :=
  paid_compatible (Row314CentreZeroBuyer.promoted_compatible E L) v

/-- A single ordinary residue class in the twentieth shell. -/
theorem paid_of_rho (E : ℕ → Prop) (L : ℕ) {a : ℕ}
    (phase : a % 4503599627370496 = 2623319097475072) :
    Paid (Row314MiddleRaise.weight E L) a := by
  have addr : a = h (a / 4503599627370496) := by unfold h; omega
  rw [addr]
  exact paid E L _

#print axioms paid_of_rho

end CollatzConjecture.Row314CentreZeroShell20
