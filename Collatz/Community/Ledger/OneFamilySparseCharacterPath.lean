import Collatz.Community.Ledger.OneFamilySparseCharacterWords
namespace CollatzConjecture.OneFamilySparseCharacterTower

open Function
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)
open TriplingOneFamilySparseRequests (Q)

theorem raw {k t u s : ℕ} (phase : Phase k t u s) :
    shortcutStep^[50+k] (donor s)=degree t ∧
    shortcutStep^[50+k] (9*donor s-1)=9*degree t-1 := by
  obtain ⟨z,hz⟩ := connector_index phase
  obtain ⟨amount,unit⟩ := phase
  let q := 27*u
  let w := 3^k*q
  let c := 3352626+2^24*z
  have up : 0<u := by
    by_contra! bad
    simp [show u=0 by omega] at unit
    omega
  have qp : 0<q := by dsimp [q]; omega
  have quantity : 134217728*degree t=15548057+4782969*(3^k*u) := by
    change 2^27*degree t = _
    rw [amount,pow_add]
    ring
  have cash : 3*w+1=8*c := by
    dsimp [w,q,c]
    rw [show 3^k*(27*u)=27*(3^k*u) by ring]
    rw [hz] at quantity
    omega
  have wr : w=5+8*(w/8) := by omega
  have lower : shortcutStep^[23] (donor s)=2^k*q-1 := by
    unfold donor
    rw [fixed 23 7078034 149471 177147 (by decide +kernel)]
    dsimp [q]
    rw [show 2^k*(27*u)=27*(2^k*u) by ring,unit]
    omega
  have upper : shortcutStep^[23] (9*donor s-1)=2^k*(9*q)-1 := by
    have flat : 9*donor s-1=63702305+2^23*(9*(7+9*s)) := by unfold donor; omega
    rw [flat,fixed 23 63702305 1345247 177147 (by decide +kernel)]
    dsimp [q]
    rw [show 2^k*(9*(27*u))=243*(2^k*u) by ring,unit]
    omega
  have mid0 : shortcutStep^[3] (w-1)=c := by
    rw [show w-1=4+2^3*(w/8) by omega,fixed 3 4 2 3 (by decide +kernel)]
    omega
  have mid1 : shortcutStep^[3] (9*w-1)=9*c-1 := by
    rw [show 9*w-1=44+2^3*(9*(w/8)) by omega,fixed 3 44 17 3 (by decide +kernel)]
    omega
  have tail0 : shortcutStep^[24] c=degree t := by
    change shortcutStep^[24] (3352626+2^24*z)=_
    rw [fixed 24 3352626 11800 59049 (by decide +kernel),hz]
  have tail1 : shortcutStep^[24] (9*c-1)=9*degree t-1 := by
    rw [show 9*c-1=30173633+2^24*(9*z) by dsimp [c]; omega,
      fixed 24 30173633 106199 59049 (by decide +kernel),hz]
    omega
  rw [show 50+k=24+(3+(k+23)) by omega]
  simp only [iterate_add_apply]
  rw [lower,upper,AdjacentMergeRow18717.odd_run k q qp,
    AdjacentMergeRow18717.odd_run k (9*q) (by omega),
    show 3^k*(9*q)=9*w by dsimp [w];ring,mid0,mid1,tail0,tail1]
  exact ⟨rfl,rfl⟩


end CollatzConjecture.OneFamilySparseCharacterTower
