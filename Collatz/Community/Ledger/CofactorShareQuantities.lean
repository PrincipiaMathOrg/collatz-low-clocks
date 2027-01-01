import Collatz.Community.Ledger.MixedCylinderCubic
namespace CollatzConjecture.CofactorShareQuantities
open Function Finset TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
open FullHorizonShare MixedCylinderWindow RegistryParentCover OriginalSourceShareTransfer Classical
open private layer from Collatz.Community.Ledger.MixedCylinderShare
open private cubic_layers cubic_cut from Collatz.Community.Ledger.MixedCylinderCubic
attribute [local irreducible] paperRequests

/-- A concrete lower share on every band and inclusive ordinary cutoff. -/
def Bounds (m a D : ℕ) : Prop :=
  (∀ L, D+4 ≤ L → (actual L).card ≤ (2112*2^D)*((actual L).filter (ParentCylinder [(m,a)])).card) ∧
  (∀ X, 2^(D+4) ≤ X → (sites X).card ≤ (4257*2^D)*((sites X).filter (ParentCylinder [(m,a)])).card)

private theorem quant (N v P R A d C e u m : ℕ) (odd : Odd v) (rp : 0 < R) (ap : 0 < A)
    (low : 2^d ≤ R*A) (high : P+R*(A+1) ≤ 2^(d+1)) (size : N+2^15*v*(A+1) ≤ 2^(15+C))
    (reserve : 2^(e+1+C) ≤ 3^(e+1)) (hpre : ∀ i ≤ 15, 2^i ≤ shortcutSlope i N)
    (p0 : 136522+73728*u=P) (pq : 73728*m=R)
    (n0 : 12799+6912*u=N) (nq : 6912*m=32768*v) : Bounds R P (d+e+1) := by
  let F := fun b => S b ∧ ParentCylinder [(R,P)] b
  have admit (t : ℕ) (alive : Live (N+2^15*(v*t))) : F (P+R*t) := by
    refine ⟨?_,by simp [ParentCylinder,Nat.ModEq]⟩
    let k := u+m*t
    have pt : parent mersenneRay k = P+R*t := by
      change 136522+73728*(u+m*t)=P+R*t
      rw [← p0,← pq];ring
    have nt : source mersenneRay k = N+2^15*(v*t) := by
      change 12799+6912*(u+m*t)=N+2^15*(v*t)
      calc
        _ = (12799+6912*u)+(6912*m)*t := by ring
        _ = _ := by rw [n0,nq];ring
    unfold S
    rw [← pt]
    apply sparse_of_request (List.mem_of_getElem? request_at_one) (by decide)
    · change (136522+73728*k)%144=10;omega
    · rw [nt]
      have sz : (N+2^15*(v*t)).size=(N+2^15*(v*t)).log2+1 :=
        Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le alive.1.ne'))
      rw [sz];exact (live_iff_drops alive.1).1 alive
  have window (k : ℕ) : tot gateG k ≤ (layer F ((d+e+1)+k)).card := by
    have h := shifted_window N 15 v P R A d C (k+e+1) odd rp ap (Nat.succ_pos _) low high size hpre F admit
    rw [show d+(k+e+1)=(d+e+1)+k by omega] at h
    exact (totG_le_totR C e k reserve).trans h
  refine ⟨fun L h => ?_,fun X h => cubic_cut [(R,P)] (d+e+1) window X h⟩
  have z := cubic_layers [(R,P)] (d+e+1) window 0 L h
  rw [Nat.add_zero, Nat.add_zero, pow_add (2:ℕ) (d+e+1) 2] at z
  have coeff : 528*(2^(d+e+1)*2^2)=2112*2^(d+e+1) := by ring
  rwa [coeff] at z

theorem paid_bounds : Bounds 1671768834048 99763705162 85 := by
  apply quant 9352847359 4782969 99763705162 1671768834048 3 42 25 42 1353130 22674816 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide
#print axioms paid_bounds

theorem failed_bounds : Bounds 61917364224 47019283786 74 := by
  apply quant 4408057855 177147 47019283786 61917364224 5 38 21 35 637738 839808 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide
#print axioms failed_bounds
end CollatzConjecture.CofactorShareQuantities
