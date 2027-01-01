import Collatz.Community.Ledger.OneFamilySparse15280Issuer
import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilySparseSourcePrice

namespace CollatzConjecture.OneFamilySparse15280
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseSourceTransport
open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


private theorem iter (k x : ℕ) : walk k x = shortcutStep^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (shortcutStep x)

private theorem keeps (a d p j : ℕ)
    (check : (List.range (p+1)).all (fun k => decide
      (2^k ∣ d ∧ a ≤ (coeff a d k).1 ∧ d ≤ (coeff a d k).2)) = true) :
    ∀ k ≤ p, a+d*j ≤ walk k (a+d*j) := by
  intro k le
  have proofAt :=  of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
  obtain ⟨stride, base, step⟩ := proofAt
  rw [iter, row a d k (coeff a d k).1 (coeff a d k).2 j stride (by cases coeff a d k <;> rfl)]
  exact Nat.add_le_add base (Nat.mul_le_mul_right j step)


private def block07 := numericGroup07[3]'(by decide)
private theorem read_member07 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block07.count block07.start block07.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block07, List.mem_flatten.mpr ⟨numericGroup07, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 7)
      (show verifiedPackedGroups[7]? = some numericGroup07 from rfl)
  · exact List.getElem_mem (n := 3) (by decide : 3 < numericGroup07.length)
  · exact List.mem_of_getElem? found
private def block13 := numericGroup13[9]'(by decide)
private theorem read_member13 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block13.count block13.start block13.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block13, List.mem_flatten.mpr ⟨numericGroup13, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 13)
      (show verifiedPackedGroups[13]? = some numericGroup13 from rfl)
  · exact List.getElem_mem (n := 9) (by decide : 9 < numericGroup13.length)
  · exact List.mem_of_getElem? found

private def shellDonor13916 : RequestRay := ⟨737791, 497664, 377749162, 254803968⟩

private theorem shell_759538 (table : paperRequests.all ownerCheck = true)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(759538+1594323*j)))) : Q P (buyer (176+256*(759538+1594323*j))) := by
  have small : (63642861103615+133590662774784*j) ≤ (183705600873543+385610460475392*j) := by omega
  have retained (live : S (buyer (176+256*(759538+1594323*j)))) :
      drops (63642861103615+133590662774784*j) (Nat.size (63642861103615+133590662774784*j)) (63642861103615+133590662774784*j) = false := by
    apply retained_of_contact (p := 39) (q := 12) small
    · have := Nat.size_le_size small
      omega
    · exact keeps 63642861103615 133590662774784 39 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 63642861103615 133590662774784 39 294260851399250 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 183705600873543 385610460475392 12 294260851399250 617673396283947 j (by decide +kernel) (by decide +kernel)).symm
    · have g := owner_retained_of_table table (759538+1594323*j) live
      rwa [show 167326791+241864704*(759538+1594323*j) = (183705600873543+385610460475392*j) by omega] at g
  have idY : source shellDonor13916 (127883191+268435456*j) = (63642861103615+133590662774784*j) := by dsimp [source,shellDonor13916]; omega
  have idD : parent shellDonor13916 (127883191+268435456*j) = (32585144885051050+68398419340689408*j) := by dsimp [parent,shellDonor13916]; omega
  have idB : buyer (176+256*(759538+1594323*j)) = (334425840523573258+701982420492091392*j) := by dsimp [buyer]; omega
  have paid : Q P (parent shellDonor13916 (127883191+268435456*j)) := by
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idD,idB]; omega) _ below
    intro live
    exact sparse_of_request (read_member13 shellDonor13916 26 (by decide +kernel))
      (by decide) (by dsimp [parent,shellDonor13916]; omega) (by rw [idY]; exact retained live)
  change P (parent shellDonor13916 (127883191+268435456*j)) ↔ P (9*parent shellDonor13916 (127883191+268435456*j)-1) at paid
  rw [idD, show 9*(32585144885051050+68398419340689408*j)-1 = (293266303965459449+615585774066204672*j) by omega] at paid
  change P (buyer (176+256*(759538+1594323*j))) ↔ P (9*(buyer (176+256*(759538+1594323*j)))-1)
  rw [idB, show 9*(334425840523573258+701982420492091392*j)-1 = (3009832564712159321+6317841784428822528*j) by omega]
  exact (move inv ((row 334425840523573258 701982420492091392 26 98086950466418 205891132094649 j (by decide +kernel) (by decide +kernel)).trans (row 293266303965459449 615585774066204672 48 98086950466418 205891132094649 j (by decide +kernel) (by decide +kernel)).symm)).trans
    (paid.symm.trans (move inv ((row 32585144885051050 68398419340689408 48 294260851399250 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 3009832564712159321 6317841784428822528 26 294260851399250 617673396283947 j (by decide +kernel) (by decide +kernel)).symm)))


private def shellDonor7365 : RequestRay := ⟨903679, 497664, 68545738, 37748736⟩

private theorem shell_1290979 (table : paperRequests.all ownerCheck = true)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(1290979+1594323*j)))) : Q P (buyer (176+256*(1290979+1594323*j))) := by
  have small : (108173082028543+133590662774784*j) ≤ (312242421032007+385610460475392*j) := by omega
  have retained (live : S (buyer (176+256*(1290979+1594323*j)))) :
      drops (108173082028543+133590662774784*j) (Nat.size (108173082028543+133590662774784*j)) (108173082028543+133590662774784*j) = false := by
    apply retained_of_contact (p := 39) (q := 12) small
    · have := Nat.size_le_size small
      omega
    · exact keeps 108173082028543 133590662774784 39 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 108173082028543 133590662774784 39 500151983493899 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 312242421032007 385610460475392 12 500151983493899 617673396283947 j (by decide +kernel) (by decide +kernel)).symm
    · have g := owner_retained_of_table table (1290979+1594323*j) live
      rwa [show 167326791+241864704*(1290979+1594323*j) = (312242421032007+385610460475392*j) by omega] at g
  have idY : source shellDonor7365 (217361676+268435456*j) = (108173082028543+133590662774784*j) := by dsimp [source,shellDonor7365]; omega
  have idD : parent shellDonor7365 (217361676+268435456*j) = (8205128592387274+10133099161583616*j) := by dsimp [parent,shellDonor7365]; omega
  have idB : buyer (176+256*(1290979+1594323*j)) = (568419980687603722+701982420492091392*j) := by dsimp [buyer]; omega
  have paid : Q P (parent shellDonor7365 (217361676+268435456*j)) := by
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idD,idB]; omega) _ below
    intro live
    exact sparse_of_request (read_member07 shellDonor7365 3 (by decide +kernel))
      (by decide) (by dsimp [parent,shellDonor7365]; omega) (by rw [idY]; exact retained live)
  change P (parent shellDonor7365 (217361676+268435456*j)) ↔ P (9*parent shellDonor7365 (217361676+268435456*j)-1) at paid
  rw [idD, show 9*(8205128592387274+10133099161583616*j)-1 = (73846157331485465+91197892454252544*j) by omega] at paid
  change P (buyer (176+256*(1290979+1594323*j))) ↔ P (9*(buyer (176+256*(1290979+1594323*j)))-1)
  rw [idB, show 9*(568419980687603722+701982420492091392*j)-1 = (5115779826188433497+6317841784428822528*j) by omega]
  exact (move inv ((row 568419980687603722 701982420492091392 26 166717327831301 205891132094649 j (by decide +kernel) (by decide +kernel)).trans (row 73846157331485465 91197892454252544 50 166717327831301 205891132094649 j (by decide +kernel) (by decide +kernel)).symm)).trans
    (paid.symm.trans (move inv ((row 8205128592387274 10133099161583616 50 500151983493899 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 5115779826188433497 6317841784428822528 26 500151983493899 617673396283947 j (by decide +kernel) (by decide +kernel)).symm)))


private def shellDonor13913 : RequestRay := ⟨571903, 497664, 694078570, 603979776⟩

private theorem shell_228097 (table : paperRequests.all ownerCheck = true)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(228097+1594323*j)))) : Q P (buyer (176+256*(228097+1594323*j))) := by
  have small : (19112640178687+133590662774784*j) ≤ (55168780715079+385610460475392*j) := by omega
  have retained (live : S (buyer (176+256*(228097+1594323*j)))) :
      drops (19112640178687+133590662774784*j) (Nat.size (19112640178687+133590662774784*j)) (19112640178687+133590662774784*j) = false := by
    apply retained_of_contact (p := 39) (q := 12) small
    · have := Nat.size_le_size small
      omega
    · exact keeps 19112640178687 133590662774784 39 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 19112640178687 133590662774784 39 88369719304601 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 55168780715079 385610460475392 12 88369719304601 617673396283947 j (by decide +kernel) (by decide +kernel)).symm
    · have g := owner_retained_of_table table (228097+1594323*j) live
      rwa [show 167326791+241864704*(228097+1594323*j) = (55168780715079+385610460475392*j) by omega] at g
  have idY : source shellDonor13913 (38404706+268435456*j) = (19112640178687+133590662774784*j) := by dsimp [source,shellDonor13913]; omega
  have idD : parent shellDonor13913 (38404706+268435456*j) = (23195666421304426+162129586585337856*j) := by dsimp [parent,shellDonor13913]; omega
  have idB : buyer (176+256*(228097+1594323*j)) = (100431700359542794+701982420492091392*j) := by dsimp [buyer]; omega
  have paid : Q P (parent shellDonor13913 (38404706+268435456*j)) := by
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idD,idB]; omega) _ below
    intro live
    exact sparse_of_request (read_member13 shellDonor13913 23 (by decide +kernel))
      (by decide) (by dsimp [parent,shellDonor13913]; omega) (by rw [idY]; exact retained live)
  change P (parent shellDonor13913 (38404706+268435456*j)) ↔ P (9*parent shellDonor13913 (38404706+268435456*j)-1) at paid
  rw [idD, show 9*(23195666421304426+162129586585337856*j)-1 = (208760997791739833+1459166279268040704*j) by omega] at paid
  change P (buyer (176+256*(228097+1594323*j))) ↔ P (9*(buyer (176+256*(228097+1594323*j)))-1)
  rw [idB, show 9*(100431700359542794+701982420492091392*j)-1 = (903885303235885145+6317841784428822528*j) by omega]
  exact (move inv ((row 100431700359542794 701982420492091392 26 29456573101535 205891132094649 j (by decide +kernel) (by decide +kernel)).trans (row 208760997791739833 1459166279268040704 54 29456573101535 205891132094649 j (by decide +kernel) (by decide +kernel)).symm)).trans
    (paid.symm.trans (move inv ((row 23195666421304426 162129586585337856 54 88369719304601 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 903885303235885145 6317841784428822528 26 88369719304601 617673396283947 j (by decide +kernel) (by decide +kernel)).symm)))


/-- All ternary and binary lifts of the three lower trit classes, at the original buyer. -/
theorem shell_original_of_table (table : paperRequests.all ownerCheck = true) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (465939+531441*j))) :
    Q P (buyer (465939+531441*j)) := by
  by_cases live : S (buyer (465939+531441*j))
  · have filed := phase_of_table table (465939+531441*j) live
    have periodic : (465939+531441*(j%256))%256 = 176 := by
      have eq : 465939+531441*j = (465939+531441*(j%256))+256*(531441*(j/256)) := by omega
      rw [eq] at filed
      simpa using filed
    have test : (List.range 256).all (fun i => decide ((465939+531441*i)%256=176 → i=109)) = true := by decide +kernel
    have residue := (of_decide_eq_true (List.all_eq_true.mp test (j%256)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide))))) periodic
    have rem := Nat.mod_lt (j/256) (by decide : 0 < 3)
    have div := Nat.mod_add_div (j/256) 3
    have dj := Nat.mod_add_div j 256
    have tri : (j/256)%3=0 ∨ (j/256)%3=1 ∨ (j/256)%3=2 := by omega
    rcases tri with g|g|g

    · have eq : 465939+531441*j = 176+256*(228097+1594323*((j/256)/3)) := by omega
      rw [eq] at below ⊢
      exact shell_228097 table inv _ below

    · have eq : 465939+531441*j = 176+256*(759538+1594323*((j/256)/3)) := by omega
      rw [eq] at below ⊢
      exact shell_759538 table inv _ below

    · have eq : 465939+531441*j = 176+256*(1290979+1594323*((j/256)/3)) := by omega
      rw [eq] at below ⊢
      exact shell_1290979 table inv _ below

  · change ¬ sparse Nat.size paperRequests (buyer (465939+531441*j)) = true at live
    have off := Bool.eq_false_iff.mpr live
    let b := buyer (465939+531441*j)
    have pos : 0 < b := by dsimp [b, buyer]; omega
    have price : V b = 9*196609*b := by simp [b, V, rank, off]
    have lo := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos
      (show 196609*b ≤ V b by rw [price]; omega)
    have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0 < 9*b-1 by omega)
      (show 196609*(9*b-1) ≤ V b by rw [price]; omega)
    exact lo.trans hi.symm

#print axioms shell_original_of_table
end CollatzConjecture.OneFamilySparse15280
