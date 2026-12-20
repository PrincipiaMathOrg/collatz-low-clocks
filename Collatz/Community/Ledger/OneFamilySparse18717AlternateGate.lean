import Collatz.Community.Ledger.OneFamilySparse18717SecondSource

namespace CollatzConjecture.OneFamilySparse18717AlternateGate
open Function TriplingMersenneSupport TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd OneFamilySparseDeadCylinder TriplingBinarySurvivalRays OneFamilySparse18717SecondSource
open private row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private no_drop from Collatz.Community.Ledger.OneFamilySparse18717SecondSource

abbrev Y (k : ℕ) := 141756030655+264479053824*k
abbrev X (k : ℕ) := 454131502507+847288609443*k
private def donor : RequestRay := ⟨919231,497664,156882250,84934656⟩
private def block := numericGroup13[14]'(by decide)
private theorem membership : donor ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block, List.mem_flatten.mpr ⟨numericGroup13, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 13) (show verifiedPackedGroups[13]?=some numericGroup13 from rfl)
  · exact List.getElem_mem (n := 14) (by decide : 14<numericGroup13.length)
  · exact List.mem_of_getElem? (i := 4) (by decide +kernel :
      (certifiedReader block.count block.start block.bits)[4]? = some donor)

theorem issued (k : ℕ) (liveOwner : Survives (Y k)) : S (C (68+128*k)) := by
  rw [show C (68+128*k) = parent donor (284841+531441*k) by dsimp [C,donor,parent];omega]
  apply sparse_of_request membership (by decide) (by dsimp [parent,donor];omega)
  rw [show source donor (284841+531441*k) = Y k by dsimp [Y,donor,source];omega]
  exact no_drop _ _ _ liveOwner

private theorem initial (k : ℕ) : ∀ i ≤ 11, Y k ≤ shortcutStep^[i] (Y k) := by
  intro i hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 141756030655+264479053824*k ≤ shortcutStep^[0] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 0 141756030655 264479053824 k (by decide) (by decide +kernel)]
  · change 141756030655+264479053824*k ≤ shortcutStep^[1] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 1 212634045983 396718580736 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[2] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 2 318951068975 595077871104 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[3] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 3 478426603463 892616806656 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[4] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 4 717639905195 1338925209984 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[5] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 5 1076459857793 2008387814976 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[6] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 6 1614689786690 3012581722464 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[7] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 7 807344893345 1506290861232 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[8] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 8 1211017340018 2259436291848 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[9] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 9 605508670009 1129718145924 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[10] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 10 908263005014 1694577218886 k (by decide) (by decide +kernel)]
    omega
  · change 141756030655+264479053824*k ≤ shortcutStep^[11] (141756030655+264479053824*k)
    rw [row 141756030655 264479053824 11 454131502507 847288609443 k (by decide) (by decide +kernel)]
    omega
/-- The genuine alternate issuer buys every compatible term within the displayed growth bound. -/
theorem original (k g u d : ℕ) (pos : 0<u) (factor : X k+1=2^g*u)
    (bits : u≤2^d) (buffer : 2^(g+d)≤3^g)
    {P : ℕ→Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (B (68+128*k))) : Q P (B (68+128*k)) := by
  apply original_of_issued _ inv below (issued _ _)
  have start : Y k ≤ X k := by dsimp [X,Y];omega
  apply survives_crest (m:=11) (h:=g) (d:=d) (q:=u) pos (initial k)
  · change shortcutStep^[11] (141756030655+264479053824*k)=_
    rw [row 141756030655 264479053824 11 454131502507 847288609443 k (by decide) (by decide +kernel)]
    change X k=_
    omega
  · have b := Nat.mul_le_mul_left (2^g) bits
    rw [pow_add]
    omega
  · have b : 2^d*(X k+1) ≤ 3^g*u := by
      calc
        _ = 2^(g+d)*u := by rw [factor,pow_add];ring
        _ ≤ _ := Nat.mul_le_mul_right u buffer
    have ss := Nat.mul_le_mul_left (2^d) start
    rw [Nat.mul_add,Nat.mul_one] at b
    have posD : 0<(2:ℕ)^d := by positivity
    omega

theorem primary_drops (z : ℕ) : ¬ Survives (A (68+128*(3484+4096*z))) := by
  intro retained
  have hy : A (68+128*(3484+4096*z)) = 14745388472855551+17332899271409664*z := by dsimp [A];omega
  rw [hy] at retained
  have age : 27 ≤ (14745388472855551+17332899271409664*z).size := (Nat.size_le_size (by omega : 14745388472855551≤14745388472855551+17332899271409664*z)).trans' (by decide)
  have h := retained 27 age
  rw [row 14745388472855551 17332899271409664 27 14187558523438030 16677181699666569 z (by decide) (by decide +kernel)] at h
  omega

#print axioms issued
#print axioms original
#print axioms primary_drops
end CollatzConjecture.OneFamilySparse18717AlternateGate
