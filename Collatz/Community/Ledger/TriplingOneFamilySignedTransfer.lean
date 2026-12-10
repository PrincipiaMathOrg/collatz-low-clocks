import Collatz.Community.Ledger.TriplingSurvivingSourceTransfer

/-! A signed-centre transfer on the complete CRT progression.
The physical transfer is unconditional in the shortcut-invariant predicate.
Funding separately requires a genuine surviving source for the helper.
-/
namespace CollatzConjecture.TriplingOneFamilySignedTransfer
open TriplingAffineRoute TriplingOneFamilySourceExcision TriplingBinarySurvivalRays
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def targetIndex (r : ℕ) : ℕ := 2452258815+8707129344*r
def helperIndex (r : ℕ) : ℕ := 2419252315+8589934592*r

def parent : Form := (353125269370,1253826625536)
def helper : Form := (348372333370,1236950581248)
def parentUpper : Form := (3178127424329,11284439629824)
def helperUpper : Form := (3135351000329,11132555231232)
def lowMeeting : Form := (66210988007,235092492288)
def highMeeting : Form := (26514300068,94143178827)

def lowerLeft : List ℕ := [1, 2, 1, 1]
def lowerRight : List ℕ := [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2]
def upperLeft : List ℕ := [2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1]
def upperRight : List ℕ := [2, 1, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2]

theorem four_traces :
    follow (fun _ => false) parent lowerLeft = some lowMeeting ∧
    follow (fun _ => false) helper lowerRight = some lowMeeting ∧
    follow (fun _ => false) parentUpper upperLeft = some highMeeting ∧
    follow (fun _ => false) helperUpper upperRight = some highMeeting := by decide +kernel

theorem indices (r : ℕ) :
    value parent r=10+144*targetIndex r ∧ value helper r=10+144*helperIndex r ∧
    targetIndex r % 16384=16383 ∧
    3^12*helperIndex r+587093=2^19*(targetIndex r+1) := by
  norm_num [value,parent,helper,targetIndex,helperIndex,Nat.add_mod,Nat.mul_mod]
  omega

theorem strict_prices (r : ℕ) :
    0 < value helper r ∧ value helper r % 9=1 ∧ value helper r < value parent r ∧
    value parent r < 1769481*value helper r := by
  simp only [value,parent,helper]
  omega

private theorem ordinary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a z : Form} (w : List ℕ) (checked : follow (fun _ => false) a w=some z) (r : ℕ) :
    P (value a r) ↔ P (value z r) := by
  apply walk_label hp (afford:=fun _ => false) (k:=r) _ w a z checked
  intro c _ _ impossible
  cases impossible

/-- Four versus23 lower moves and18 versus37 upper moves transfer the comparison. -/
theorem physical {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (r : ℕ)
    (peer : Comparison P (value helper r)) : Comparison P (value parent r) := by
  obtain ⟨l1,l2,h1,h2⟩ := four_traces
  have lower := (ordinary hp lowerLeft l1 r).trans (ordinary hp lowerRight l2 r).symm
  have upper := (ordinary hp upperLeft h1 r).trans (ordinary hp upperRight h2 r).symm
  have pu : value parentUpper r=9*value parent r-1 := by
    simp only [value,parentUpper,parent];omega
  have hu : value helperUpper r=9*value helper r-1 := by
    simp only [value,helperUpper,helper];omega
  rw [pu,hu] at upper
  exact lower.trans (peer.trans upper.symm)

abbrev OriginalSupport (useAt : ℕ → ℕ → Prop) : ℕ → Prop :=
  Needed useAt (fun n => ¬Survives n)

/-- The helper is bought only after an actual surviving source proves its support membership. -/
theorem funded_from_source {P keep : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r : ℕ) {m : ℕ}
    (large : 1 < m) (live : Survives m) (used : useAt m (value helper r))
    (retained : OriginalSupport useAt (value helper r) → keep (value helper r))
    (below : TriplingAgreementBelowWith (supportRank keep) P (value parent r)) :
    Comparison P (value parent r) := by
  have inside : keep (value helper r) := retained ⟨m,large,used,fun bad => bad live⟩
  obtain ⟨pos,adm,smaller,_⟩ := strict_prices r
  apply physical hp r
  apply below _ pos adm
  classical
  by_cases active : keep (value parent r)
  · simpa only [supportRank,ite_eq_left inside,ite_eq_left active] using smaller
  · simp only [supportRank,ite_eq_left inside,ite_eq_right active]
    omega

/-- The literal first G of original row233, before any comparison purchase. -/
theorem row233_record :
    follow (fun _ => false) (69447,41472) [2, 2, 2, 1, 2, 1, 2, 0, 0, 3, 0] = some (703162,419904) := by
  decide +kernel

theorem row233_identity (s : ℕ) :
    128*(4883+2916*s)=9*(69447+41472*s)+1 ∧
    703162+419904*s=10+144*(4883+2916*s) := by omega

/-- The original-support instance uses the genuine row233 survivor, at the same target Below. -/
theorem row233_funded {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r s : ℕ)
    (identify : helperIndex r=4883+2916*s)
    (live : Survives (69447+41472*s))
    (used : useAt (69447+41472*s) (703162+419904*s))
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt)) P (value parent r)) :
    Comparison P (value parent r) := by
  have fee : value helper r=703162+419904*s := by
    have eq := (indices r).2.1
    rw [identify] at eq
    omega
  apply funded_from_source hp r (m:=69447+41472*s) (by omega) live
    (by simpa only [fee] using used) (fun h => h) below

/-- Nat-friendly algebra for the large-exponent application's independently proved source equation. -/
theorem exponent_helper_link (J m ell : ℕ)
    (source_equation : 3^14*m+75679345=2^(J+27))
    (row_link : 128*ell=9*m+1) :
    3^12*ell+587093=2^(J+20) := by
  rw [show J+27=(J+20)+7 by omega,pow_add] at source_equation
  norm_num at source_equation ⊢
  omega

#print axioms four_traces
#print axioms indices
#print axioms strict_prices
#print axioms physical
#print axioms funded_from_source
#print axioms row233_record
#print axioms row233_funded
#print axioms exponent_helper_link
end CollatzConjecture.TriplingOneFamilySignedTransfer
