import Collatz.Community.Ledger.OneFamilyOwnerAnchor

namespace CollatzConjecture.OneFamilyOwnerSeventeenDonor
open Function OneFamilyOwnerAnchor
open private run transport from Collatz.Community.Ledger.OneFamilyThirdOrdinarySources
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

abbrev donor (t : ℕ) := 1805520192101134922485753 + 12922163778453346597864482*t

/-- One ordinary unit serves both original starts throughout this progression. -/
theorem donor_data (t : ℕ) :
    shortcutStep^[61] (owner (17+128*t))=shortcutStep (donor t) ∧
    shortcutStep^[69] (rowStart (17+128*t))=shortcutStep (donor t) ∧
    0<donor t ∧ donor t%3=1 ∧
    donor t<(3*owner (17+128*t)+1)/2 ∧ donor t<(3*rowStart (17+128*t)+1)/2 := by
  let b := 2708280288151702383728630
  let s := 19383245667680019896796723
  have v : shortcutStep (donor t)=b+s*t :=
    run 1 1805520192101134922485753 12922163778453346597864482 b s t
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hn : owner (17+128*t)=1540970803265613129945759+11028775631935812547903488*t := by
    dsimp [owner];ring
  have hy : rowStart (17+128*t)=1623409570518506013440799+11618792435290403342647296*t := by
    dsimp [rowStart];ring
  rw [hn,hy]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (run 61 1540970803265613129945759 11028775631935812547903488 b s t
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans v.symm
  · exact (run 69 1623409570518506013440799 11618792435290403342647296 b s t
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans v.symm
  all_goals dsimp [donor]; omega

/-- The positive smaller-unit induction hypothesis at either original row-three buyer suffices. -/
theorem recover {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ)
    (hx : x=owner (17+128*t) ∨ x=rowStart (17+128*t))
    (ih : ∀ y, 0<y → y<(3*x+1)/2 → y%3≠0 → (P y ↔ P 1)) : P x ↔ P 1 := by
  obtain ⟨hn,hy,pos,unit,priceN,priceY⟩ := donor_data t
  have nz : donor t%3≠0 := by omega
  rcases hx with rfl|rfl
  · have law := transport hp 61 (owner (17+128*t))
    rw [hn] at law
    exact law.trans ((hp _).symm.trans (ih _ pos priceN nz))
  · have law := transport hp 69 (rowStart (17+128*t))
    rw [hy] at law
    exact law.trans ((hp _).symm.trans (ih _ pos priceY nz))

#print axioms donor_data
#print axioms recover
end CollatzConjecture.OneFamilyOwnerSeventeenDonor
