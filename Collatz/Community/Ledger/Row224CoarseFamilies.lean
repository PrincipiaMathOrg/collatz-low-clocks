import Collatz.Community.Ledger.Row224NewWholeClass
import Collatz.Community.Ledger.Row224TransferredOffsets
import Collatz.Community.Ledger.Row224FiveMoreRootsIntegration

namespace CollatzConjecture.Row224CoarseFamilies

open TriplingNineStackedThree
open private Listed pay19 pay21 from Collatz.Community.Ledger.Row224PaidCofactorClasses

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private def test (depth modulus residue : ℕ) (exceptions : List (ℕ × ℕ))
    (covered : ℕ → Bool) : Bool :=
  exceptions.all (fun o => decide (o.1 = depth) &&
    if o.2 % modulus = residue then covered o.2 else true)

private theorem safe {depth modulus residue n : ℕ} {exceptions : List (ℕ × ℕ)}
    {covered : ℕ → Bool} (checked : test depth modulus residue exceptions covered = true)
    (divides : modulus ∣ 2^depth*9) (coarse : n % modulus = residue)
    (listed : Listed exceptions n) : covered (n % (2^depth*9)) = true := by
  obtain ⟨o, mem, hit⟩ := listed
  have selected := List.all_eq_true.mp checked o mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at selected
  have fine : n % (2^depth*9) = o.2 := by simpa only [selected.1] using hit
  have projects : o.2 % modulus = residue := by
    rw [← fine, Nat.mod_mod_of_dvd n divides, coarse]
  simpa only [ite_eq_left projects, fine] using selected.2

private def old19 (r : ℕ) : Bool :=
  Row224PaidCofactorClasses.classes19.any (fun w => r == w.residue && w.check 19 75497472)

private def covered19 (r : ℕ) : Bool :=
  decide (r ∈ Row224NewWholeClass.roots19) ||
    (decide (r ∈ Row224FiveMoreRootsIntegration.newRoots19) ||
      (decide (r ∈ Row224TransferredOffsets.complete19) || old19 r))

/-- A finite test on the original list of exceptional valuation-one cofactors. -/
def test19 (m r : ℕ) : Bool := test 23 m r ThreeRow224V1Refine19.rest covered19

theorem callback19 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n m r : ℕ) (height : 56+72*k = 2^19*n) (odd : n%2=1)
    (divides : m ∣ 75497472) (coarse : n%m=r) (checked : test19 m r = true)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  let paid := fun x => covered19 (x % 75497472)
  refine pay19 (paid19:=paid) hp k n height odd ?_ below ?_
  · rintro ⟨_, listed, unpaid⟩
    have h := safe checked divides coarse listed
    change paid n = true at h
    rw [h] at unpaid
    contradiction
  · intro hit
    change covered19 (n % 75497472) = true at hit
    simp only [covered19, Bool.or_eq_true, decide_eq_true_eq] at hit
    rcases hit with fresh | earlier | offset | old
    · exact Row224NewWholeClass.callback19 hp k n height fresh below
    · exact Row224FiveMoreRoots.callback19 hp k n height earlier below
    · exact Row224TransferredOffsets.complete19_callback hp k n height offset below
    · have prior : Row224PaidCofactorClasses.paid19 n = true := by
        unfold Row224PaidCofactorClasses.paid19
        change (old19 (n % 75497472) || _) = true
        rw [old]
        rfl
      exact Row224PaidCofactorClasses.pay19 hp k n height prior below

theorem callback19_1250101 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (odd : n%2=1) (coarse : n%4718592=1250101)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  callback19 hp k n 4718592 1250101 height odd (by decide) coarse (by decide +kernel) below

#print axioms callback19_1250101

theorem callback19_5462965 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (odd : n%2=1) (coarse : n%18874368=5462965)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  callback19 hp k n 18874368 5462965 height odd (by decide) coarse (by decide +kernel) below

#print axioms callback19_5462965

theorem callback19_17543989 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (odd : n%2=1) (coarse : n%37748736=17543989)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  callback19 hp k n 37748736 17543989 height odd (by decide) coarse (by decide +kernel) below

#print axioms callback19_17543989

private def old21 (r : ℕ) : Bool :=
  Row224PaidCofactorClasses.classes21.any (fun w => r == w.residue && w.check 21 9663676416)

private def covered21 (r : ℕ) : Bool :=
  decide (r ∈ Row224NewWholeClass.roots21) ||
    (decide (r ∈ Row224FiveMoreRootsIntegration.newRoots21) ||
      (decide (r ∈ Row224TransferredOffsets.complete21) || old21 r))

/-- A finite test on the original list of exceptional valuation-one cofactors. -/
def test21 (m r : ℕ) : Bool := test 30 m r ThreeRow224V1Shell.open21 covered21

theorem callback21 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n m r : ℕ) (height : 56+72*k = 2^21*n) (odd : n%2=1)
    (divides : m ∣ 9663676416) (coarse : n%m=r) (checked : test21 m r = true)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  let paid := fun x => covered21 (x % 9663676416)
  refine pay21 (paid21:=paid) hp k n height odd ?_ below ?_
  · rintro ⟨_, listed, unpaid⟩
    have h := safe checked divides coarse listed
    change paid n = true at h
    rw [h] at unpaid
    contradiction
  · intro hit
    change covered21 (n % 9663676416) = true at hit
    simp only [covered21, Bool.or_eq_true, decide_eq_true_eq] at hit
    rcases hit with fresh | earlier | offset | old
    · exact Row224NewWholeClass.callback21 hp k n height fresh below
    · exact Row224FiveMoreRoots.callback21 hp k n height earlier below
    · exact Row224TransferredOffsets.complete21_callback hp k n height offset below
    · have prior : Row224PaidCofactorClasses.paid21 n = true := by
        unfold Row224PaidCofactorClasses.paid21
        change (old21 (n % 9663676416) || _) = true
        rw [old]
        rfl
      exact Row224PaidCofactorClasses.pay21 hp k n height prior below

theorem callback21_994956775 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (odd : n%2=1) (coarse : n%9663676416=994956775)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  callback21 hp k n 9663676416 994956775 height odd (by decide) coarse (by decide +kernel) below

#print axioms callback21_994956775

theorem callback21_237138919 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (odd : n%2=1) (coarse : n%301989888=237138919)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  callback21 hp k n 301989888 237138919 height odd (by decide) coarse (by decide +kernel) below

#print axioms callback21_237138919

theorem callback21_4087509991 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (odd : n%2=1) (coarse : n%4831838208=4087509991)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  callback21 hp k n 4831838208 4087509991 height odd (by decide) coarse (by decide +kernel) below

#print axioms callback21_4087509991

theorem callback21_223572967 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (odd : n%2=1) (coarse : n%2415919104=223572967)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  callback21 hp k n 2415919104 223572967 height odd (by decide) coarse (by decide +kernel) below

#print axioms callback21_223572967

theorem callback21_692966887 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (odd : n%2=1) (coarse : n%2415919104=692966887)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  callback21 hp k n 2415919104 692966887 height odd (by decide) coarse (by decide +kernel) below

#print axioms callback21_692966887

open Row224OffsetWalks

/-! The five ordered recipes below each pay all selected prior-gap charts
of their source root. They use no callbacks on the lower arm. -/

private def uniformCells55292725 : List Cell :=
  let forms : Array GateForm := #[⟨-13,5,243,8192,-365308⟩]
  let recipe : Recipe := ⟨false, [], [0]⟩
  [2042,2810,4346,6650,9722,13562,15866,16634,18170,20474].map
    (fun q => decode (fun i => forms[i]!) (fun _ => recipe) 19 23 55292725 (8,4,q,0))

private def uniformCells994956775 : List Cell :=
  let forms : Array GateForm := #[⟨-47,28,22876792454961,140737488355328,1250258650533932⟩,
      ⟨-42,23,94143178827,4398046511104,-20030551631324⟩,
      ⟨-4,2,9,16,-5492⟩]
  let recipe : Recipe := ⟨false, [], [0,1,2]⟩
  [2119,3271,3655,4039,5575,6727,7879,9031,12487,13639,14023,14407,15943,17095,17479,18247,19399,22855,24007,24391,24775,26311,27463,27847,29767].map
    (fun q => decode (fun i => forms[i]!) (fun _ => recipe) 21 30 994956775 (7,5,q,0))

private def uniformCells2049078247 : List Cell :=
  let forms : Array GateForm := #[⟨-22,11,177147,4194304,651364⟩,
      ⟨-52,30,205891132094649,4503599627370496,6789311373414796⟩,
      ⟨-33,20,3486784401,8589934592,95964485804⟩]
  let recipe : Recipe := ⟨false, [], [0,1,2]⟩
  [541,1693,2845,3805,3997,4189,7261,8605,8989,9181,9373,10909,12061,12445,13213,13789,14365,14557].map
    (fun q => decode (fun i => forms[i]!) (fun _ => recipe) 21 30 2049078247 (6,5,q,0))

private def uniformCells4087509991 : List Cell :=
  let forms : Array GateForm := #[⟨-49,28,22876792454961,562949953421312,1168761646092332⟩,
      ⟨0,-1,1,3,29⟩]
  let recipe : Recipe := ⟨false, [], [0,1]⟩
  [1072,2224,3184,3376,3568,6640,7984,8368,8560,8752,10288,11440,11824,12592,13168,13744,13936,15472].map
    (fun q => decode (fun i => forms[i]!) (fun _ => recipe) 21 30 4087509991 (6,5,q,0))

private def uniformCells7940724199 : List Cell :=
  let forms : Array GateForm := #[⟨0,0,1,1,-9⟩,
      ⟨-55,32,1853020188851841,36028797018963968,238630739328048620⟩,
      ⟨1,-1,2,3,244⟩]
  let recipe : Recipe := ⟨false, [], [0,1,2]⟩
  [408,1560,1944,3864,7320,8856,9240,10776,11928,14232,17688,19224,19608,21144,22296,22680,24600,28056,29592,29976].map
    (fun q => decode (fun i => forms[i]!) (fun _ => recipe) 21 30 7940724199 (7,5,q,0))

def uniformRecipeCells : ℕ → ℕ → List Cell
  | 19, 55292725 => uniformCells55292725
  | 21, 994956775 => uniformCells994956775
  | 21, 2049078247 => uniformCells2049078247
  | 21, 4087509991 => uniformCells4087509991
  | 21, 7940724199 => uniformCells7940724199
  | _, _ => []

theorem uniform_recipe_sizes :
    (uniformRecipeCells 19 55292725).length = 10 ∧
    (uniformRecipeCells 21 994956775).length = 25 ∧
    (uniformRecipeCells 21 2049078247).length = 18 ∧
    (uniformRecipeCells 21 4087509991).length = 18 ∧
    (uniformRecipeCells 21 7940724199).length = 20 := by decide +kernel

theorem uniform_recipe_checks (j root : ℕ) :
    (uniformRecipeCells j root).all (Cell.check j) = true := by
  fun_cases uniformRecipeCells <;> first | decide +kernel | rfl

theorem uniform_recipe_callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (j root k n : ℕ) (height : 56+72*k = 2^j*n)
    (chart : ∃ c ∈ uniformRecipeCells j root, n % c.period = c.residue)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  obtain ⟨c, mem, residue⟩ := chart
  exact Cell.sound hp j c ((List.all_eq_true.mp (uniform_recipe_checks j root)) c mem)
    k n height residue below

#print axioms uniform_recipe_checks
#print axioms uniform_recipe_callback

end CollatzConjecture.Row224CoarseFamilies
