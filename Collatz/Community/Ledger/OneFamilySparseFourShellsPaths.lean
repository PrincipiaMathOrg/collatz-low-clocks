import Collatz.Community.Ledger.OneFamilySparseSourcePrice
import Collatz.Community.Ledger.OneFamilySparseDeadCylinder
namespace CollatzConjecture.OneFamilySparseFourShellsPaths
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseSourceTransport
open private step_affine from Collatz.Community.Ledger.OneFamilySparseDeadCylinder

private def replay : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, d => some (a,d)
  | h+1, a, d =>
    if d%2=0 then
      if a%2=0 then replay h (a/2) (d/2)
      else replay h ((3*a+1)/2) (3*(d/2))
    else none

private theorem result (h a d x y j : ℕ) (ok : replay h a d = some (x,y)) :
    shortcutStep^[h] (a+d*j)=x+y*j := by
  induction h generalizing a d with
  | zero =>
    simp [replay] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rfl
  | succ h ih =>
    simp only [replay] at ok
    split at ok
    · rename_i hd
      rw [Function.iterate_succ_apply,step_affine a d j hd]
      split at ok
      · rename_i hp
        simpa only [hp,if_true] using ih (a/2) (d/2) ok
      · rename_i hp
        simpa only [hp,if_false] using ih ((3*a+1)/2) (3*(d/2)) ok
    · contradiction

private theorem row (a d h x y j : ℕ) (_ : 2^h ∣ d) (hit : replay h a d=some (x,y)) :
    shortcutStep^[h] (a+d*j)=x+y*j := result h a d x y j hit

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by rw [Function.iterate_succ_apply]; exact (inv n).trans (label inv h _)

private theorem move {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h k x y : ℕ}
    (hit : shortcutStep^[h] x=shortcutStep^[k] y) : P x ↔ P y :=
  (label inv h x).trans ((Iff.of_eq (congrArg P hit)).trans (label inv k y).symm)

private theorem iter (k x : ℕ) : walk k x = shortcutStep^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (shortcutStep x)

private def keepsAt (a d k : ℕ) : Bool :=
  match replay k a d with
  | none => false
  | some (x,y) => decide (a≤x ∧ d≤y)

private theorem keeps (a d p j : ℕ)
    (ok : (List.range (p+1)).all (keepsAt a d) = true) :
    ∀ k ≤ p, a+d*j ≤ walk k (a+d*j) := by
  intro k le
  have good := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
  cases hit : replay k a d with
  | none => simp [keepsAt,hit] at good
  | some xy =>
    obtain ⟨x,y⟩ := xy
    have bounds : a≤x ∧ d≤y := by simpa [keepsAt,hit] using good
    rw [iter, result k a d x y j hit]
    exact Nat.add_le_add bounds.1 (Nat.mul_le_mul_right j bounds.2)

set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

private def block96 := numericGroup06[0]'(by decide)
private theorem member96 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block96.count block96.start block96.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block96, List.mem_flatten.mpr ⟨numericGroup06, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 6)
      (show verifiedPackedGroups[6]? = some numericGroup06 from rfl)
  · exact List.getElem_mem (n := 0) (by decide : 0 < numericGroup06.length)
  · exact List.mem_of_getElem? found

private def block115 := numericGroup07[3]'(by decide)
private theorem member115 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block115.count block115.start block115.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block115, List.mem_flatten.mpr ⟨numericGroup07, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 7)
      (show verifiedPackedGroups[7]? = some numericGroup07 from rfl)
  · exact List.getElem_mem (n := 3) (by decide : 3 < numericGroup07.length)
  · exact List.mem_of_getElem? found

private def block133 := numericGroup08[5]'(by decide)
private theorem member133 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block133.count block133.start block133.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block133, List.mem_flatten.mpr ⟨numericGroup08, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 8)
      (show verifiedPackedGroups[8]? = some numericGroup08 from rfl)
  · exact List.getElem_mem (n := 5) (by decide : 5 < numericGroup08.length)
  · exact List.mem_of_getElem? found

private def block137 := numericGroup08[9]'(by decide)
private theorem member137 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block137.count block137.start block137.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block137, List.mem_flatten.mpr ⟨numericGroup08, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 8)
      (show verifiedPackedGroups[8]? = some numericGroup08 from rfl)
  · exact List.getElem_mem (n := 9) (by decide : 9 < numericGroup08.length)
  · exact List.mem_of_getElem? found

private def block147 := numericGroup09[3]'(by decide)
private theorem member147 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block147.count block147.start block147.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block147, List.mem_flatten.mpr ⟨numericGroup09, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 9)
      (show verifiedPackedGroups[9]? = some numericGroup09 from rfl)
  · exact List.getElem_mem (n := 3) (by decide : 3 < numericGroup09.length)
  · exact List.mem_of_getElem? found

private def block217 := numericGroup13[9]'(by decide)
private theorem member217 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block217.count block217.start block217.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block217, List.mem_flatten.mpr ⟨numericGroup13, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 13)
      (show verifiedPackedGroups[13]? = some numericGroup13 from rfl)
  · exact List.getElem_mem (n := 9) (by decide : 9 < numericGroup13.length)
  · exact List.mem_of_getElem? found

private def loan6157 : RequestRay := ⟨977919,497664,83449162,42467328⟩
private theorem registered6157 : loan6157 ∈ paperRequests := member96 _ 11 (by decide +kernel)
private def loan6158 : RequestRay := ⟨977919,497664,445062250,226492416⟩
private theorem registered6158 : loan6158 ∈ paperRequests := member96 _ 12 (by decide +kernel)
private def loan7365 : RequestRay := ⟨903679,497664,68545738,37748736⟩
private theorem registered7365 : loan7365 ∈ paperRequests := member115 _ 3 (by decide +kernel)
private def loan8553 : RequestRay := ⟨883707,497664,452458378,254803968⟩
private theorem registered8553 : loan8553 ∈ paperRequests := member133 _ 39 (by decide +kernel)
private def loan8555 : RequestRay := ⟨883707,497664,33515434,18874368⟩
private theorem registered8555 : loan8555 ∈ paperRequests := member133 _ 41 (by decide +kernel)
private def loan8784 : RequestRay := ⟨883803,497664,603343018,339738624⟩
private theorem registered8784 : loan8784 ∈ paperRequests := member137 _ 14 (by decide +kernel)
private def loan8786 : RequestRay := ⟨883803,497664,1491418,839808⟩
private theorem registered8786 : loan8786 ∈ paperRequests := member137 _ 16 (by decide +kernel)
private def loan9465 : RequestRay := ⟨549979,497664,1001206666,905969664⟩
private theorem registered9465 : loan9465 ∈ paperRequests := member147 _ 55 (by decide +kernel)
private def loan9467 : RequestRay := ⟨549979,497664,928090,839808⟩
private theorem registered9467 : loan9467 ∈ paperRequests := member147 _ 57 (by decide +kernel)
private def loan9468 : RequestRay := ⟨715867,497664,1303196554,905969664⟩
private theorem registered9468 : loan9468 ∈ paperRequests := member147 _ 58 (by decide +kernel)
private def loan9470 : RequestRay := ⟨715867,497664,1208026,839808⟩
private theorem registered9470 : loan9470 ∈ paperRequests := member147 _ 60 (by decide +kernel)
private def loan13913 : RequestRay := ⟨571903,497664,694078570,603979776⟩
private theorem registered13913 : loan13913 ∈ paperRequests := member217 _ 23 (by decide +kernel)
private def loan13916 : RequestRay := ⟨737791,497664,377749162,254803968⟩
private theorem registered13916 : loan13916 ∈ paperRequests := member217 _ 26 (by decide +kernel)
private def loan13918 : RequestRay := ⟨737791,497664,2623258,1769472⟩
private theorem registered13918 : loan13918 ∈ paperRequests := member217 _ 28 (by decide +kernel)
def buyer8554 (t : ℕ) := 1357375114+764411904*t
def issuer8554 (t : ℕ) := 883707+497664*t
private theorem child8554_8440201 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer8554 (8440201+14348907*j)) → drops (issuer8554 (8440201+14348907*j)) (Nat.size (issuer8554 (8440201+14348907*j))) (issuer8554 (8440201+14348907*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer8554 (8440201+14348907*j))) : Q P (buyer8554 (8440201+14348907*j)) := by
  have idB : (buyer8554 (8440201+14348907*j)) = (6451791473927818+10968475320188928*j) := by unfold buyer8554; omega
  have idN : (issuer8554 (8440201+14348907*j)) = (4200385074171+7140934453248*j) := by unfold issuer8554; omega
  have r8553 : Q P (2150597157975946+3656158440062976*j) := by
    have addrY : source loan8553 (8440201+14348907*j) = (4200385074171+7140934453248*j) := by dsimp [source,loan8553]; omega
    have addrD : parent loan8553 (8440201+14348907*j) = (2150597157975946+3656158440062976*j) := by dsimp [parent,loan8553]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8553 (by decide) (by dsimp [parent,loan8553]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (2150597157975946+3656158440062976*j) ↔ P (9*(2150597157975946+3656158440062976*j)-1) at r8553
  rw [show 9*(2150597157975946+3656158440062976*j)-1 = (19355374421783513+32905425960566784*j) by omega] at r8553
  have r8555 : Q P (159303493183402+270826551115776*j) := by
    have addrY : source loan8555 (8440201+14348907*j) = (4200385074171+7140934453248*j) := by dsimp [source,loan8555]; omega
    have addrD : parent loan8555 (8440201+14348907*j) = (159303493183402+270826551115776*j) := by dsimp [parent,loan8555]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8555 (by decide) (by dsimp [parent,loan8555]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (159303493183402+270826551115776*j) ↔ P (9*(159303493183402+270826551115776*j)-1) at r8555
  rw [show 9*(159303493183402+270826551115776*j)-1 = (1433731438650617+2437438960041984*j) by omega] at r8555
  have r13916 : Q P (314318653750954+534362651099136*j) := by
    have addrY : source loan13916 (1233569+2097152*j) = (613903620607+1043677052928*j) := by dsimp [source,loan13916]; omega
    have addrD : parent loan13916 (1233569+2097152*j) = (314318653750954+534362651099136*j) := by dsimp [parent,loan13916]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered13916 (by decide) (by dsimp [parent,loan13916]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (613903620607+1043677052928*j) ≤ (4200385074171+7140934453248*j) := by omega
    apply retained_of_contact (p := 25) (q := 4) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 613903620607 1043677052928 25 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 613903620607 1043677052928 25 7088149812665 12050326889856 j (by decide +kernel) (by decide +kernel)).trans (row 4200385074171 7140934453248 4 7088149812665 12050326889856 j (by decide +kernel) (by decide +kernel)).symm
  change P (314318653750954+534362651099136*j) ↔ P (9*(314318653750954+534362651099136*j)-1) at r13916
  rw [show 9*(314318653750954+534362651099136*j)-1 = (2828867883758585+4809263859892224*j) by omega] at r13916
  change P (buyer8554 (8440201+14348907*j)) ↔ P (9*(buyer8554 (8440201+14348907*j))-1)
  rw [idB, show 9*(6451791473927818+10968475320188928*j)-1 = (58066123265350361+98716277881700352*j) by omega]
  exact ((move inv ((row 6451791473927818 10968475320188928 20 9809722459876148 16677181699666569 j (by decide +kernel) (by decide +kernel)).trans (row 19355374421783513 32905425960566784 20 9809722459876148 16677181699666569 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8553.symm.trans ((move inv ((row 2150597157975946 3656158440062976 20 4485469803328 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 314318653750954 534362651099136 41 4485469803328 7625597484987 j (by decide +kernel) (by decide +kernel)).symm)).trans (r13916.trans ((move inv ((row 2828867883758585 4809263859892224 41 13456409409994 22876792454961 j (by decide +kernel) (by decide +kernel)).trans (row 159303493183402 270826551115776 21 13456409409994 22876792454961 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8555.trans (move inv ((row 1433731438650617 2437438960041984 21 1089969162208460 1853020188851841 j (by decide +kernel) (by decide +kernel)).trans (row 58066123265350361 98716277881700352 20 1089969162208460 1853020188851841 j (by decide +kernel) (by decide +kernel)).symm))))))))
private theorem child8554_3657232 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer8554 (3657232+14348907*j)) → drops (issuer8554 (3657232+14348907*j)) (Nat.size (issuer8554 (3657232+14348907*j))) (issuer8554 (3657232+14348907*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer8554 (3657232+14348907*j))) : Q P (buyer8554 (3657232+14348907*j)) := by
  have idB : (buyer8554 (3657232+14348907*j)) = (2795633033864842+10968475320188928*j) := by unfold buyer8554; omega
  have idN : (issuer8554 (3657232+14348907*j)) = (1820073589755+7140934453248*j) := by unfold issuer8554; omega
  have r8553 : Q P (931877677954954+3656158440062976*j) := by
    have addrY : source loan8553 (3657232+14348907*j) = (1820073589755+7140934453248*j) := by dsimp [source,loan8553]; omega
    have addrD : parent loan8553 (3657232+14348907*j) = (931877677954954+3656158440062976*j) := by dsimp [parent,loan8553]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8553 (by decide) (by dsimp [parent,loan8553]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (931877677954954+3656158440062976*j) ↔ P (9*(931877677954954+3656158440062976*j)-1) at r8553
  rw [show 9*(931877677954954+3656158440062976*j)-1 = (8386899101594585+32905425960566784*j) by omega] at r8553
  have r8555 : Q P (69027976144810+270826551115776*j) := by
    have addrY : source loan8555 (3657232+14348907*j) = (1820073589755+7140934453248*j) := by dsimp [source,loan8555]; omega
    have addrD : parent loan8555 (3657232+14348907*j) = (69027976144810+270826551115776*j) := by dsimp [parent,loan8555]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8555 (by decide) (by dsimp [parent,loan8555]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (69027976144810+270826551115776*j) ↔ P (9*(69027976144810+270826551115776*j)-1) at r8555
  rw [show 9*(69027976144810+270826551115776*j)-1 = (621251785303289+2437438960041984*j) by omega] at r8555
  have r7365 : Q P (20177447414986+79164837199872*j) := by
    have addrY : source loan7365 (534518+2097152*j) = (266011269631+1043677052928*j) := by dsimp [source,loan7365]; omega
    have addrD : parent loan7365 (534518+2097152*j) = (20177447414986+79164837199872*j) := by dsimp [parent,loan7365]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered7365 (by decide) (by dsimp [parent,loan7365]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (266011269631+1043677052928*j) ≤ (1820073589755+7140934453248*j) := by omega
    apply retained_of_contact (p := 25) (q := 4) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 266011269631 1043677052928 25 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 266011269631 1043677052928 25 3071374182713 12050326889856 j (by decide +kernel) (by decide +kernel)).trans (row 1820073589755 7140934453248 4 3071374182713 12050326889856 j (by decide +kernel) (by decide +kernel)).symm
  change P (20177447414986+79164837199872*j) ↔ P (9*(20177447414986+79164837199872*j)-1) at r7365
  rw [show 9*(20177447414986+79164837199872*j)-1 = (181597026734873+712483534798848*j) by omega] at r7365
  change P (buyer8554 (3657232+14348907*j)) ↔ P (9*(buyer8554 (3657232+14348907*j))-1)
  rw [idB, show 9*(2795633033864842+10968475320188928*j)-1 = (25160697304783577+98716277881700352*j) by omega]
  exact ((move inv ((row 2795633033864842 10968475320188928 20 4250661893320625 16677181699666569 j (by decide +kernel) (by decide +kernel)).trans (row 8386899101594585 32905425960566784 20 4250661893320625 16677181699666569 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8553.symm.trans ((move inv ((row 931877677954954 3656158440062976 20 1943603974999 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 20177447414986 79164837199872 43 1943603974999 7625597484987 j (by decide +kernel) (by decide +kernel)).symm)).trans (r7365.trans ((move inv ((row 181597026734873 712483534798848 43 5830811925007 22876792454961 j (by decide +kernel) (by decide +kernel)).trans (row 69027976144810 270826551115776 21 5830811925007 22876792454961 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8555.trans (move inv ((row 621251785303289 2437438960041984 21 472295765924513 1853020188851841 j (by decide +kernel) (by decide +kernel)).trans (row 25160697304783577 98716277881700352 20 472295765924513 1853020188851841 j (by decide +kernel) (by decide +kernel)).symm))))))))
private theorem child8554_13223170 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer8554 (13223170+14348907*j)) → drops (issuer8554 (13223170+14348907*j)) (Nat.size (issuer8554 (13223170+14348907*j))) (issuer8554 (13223170+14348907*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer8554 (13223170+14348907*j))) : Q P (buyer8554 (13223170+14348907*j)) := by
  have idB : (buyer8554 (13223170+14348907*j)) = (10107949913990794+10968475320188928*j) := by unfold buyer8554; omega
  have idN : (issuer8554 (13223170+14348907*j)) = (6580696558587+7140934453248*j) := by unfold issuer8554; omega
  have r8553 : Q P (3369316637996938+3656158440062976*j) := by
    have addrY : source loan8553 (13223170+14348907*j) = (6580696558587+7140934453248*j) := by dsimp [source,loan8553]; omega
    have addrD : parent loan8553 (13223170+14348907*j) = (3369316637996938+3656158440062976*j) := by dsimp [parent,loan8553]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8553 (by decide) (by dsimp [parent,loan8553]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (3369316637996938+3656158440062976*j) ↔ P (9*(3369316637996938+3656158440062976*j)-1) at r8553
  rw [show 9*(3369316637996938+3656158440062976*j)-1 = (30323849741972441+32905425960566784*j) by omega] at r8553
  have r8555 : Q P (249579010221994+270826551115776*j) := by
    have addrY : source loan8555 (13223170+14348907*j) = (6580696558587+7140934453248*j) := by dsimp [source,loan8555]; omega
    have addrD : parent loan8555 (13223170+14348907*j) = (249579010221994+270826551115776*j) := by dsimp [parent,loan8555]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8555 (by decide) (by dsimp [parent,loan8555]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (249579010221994+270826551115776*j) ↔ P (9*(249579010221994+270826551115776*j)-1) at r8555
  rw [show 9*(249579010221994+270826551115776*j)-1 = (2246211091997945+2437438960041984*j) by omega] at r8555
  have r13913 : Q P (1167264088771690+1266637395197952*j) := by
    have addrY : source loan13913 (1932620+2097152*j) = (961795971583+1043677052928*j) := by dsimp [source,loan13913]; omega
    have addrD : parent loan13913 (1932620+2097152*j) = (1167264088771690+1266637395197952*j) := by dsimp [parent,loan13913]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered13913 (by decide) (by dsimp [parent,loan13913]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (961795971583+1043677052928*j) ≤ (6580696558587+7140934453248*j) := by omega
    apply retained_of_contact (p := 25) (q := 4) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 961795971583 1043677052928 25 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 961795971583 1043677052928 25 11104925442617 12050326889856 j (by decide +kernel) (by decide +kernel)).trans (row 6580696558587 7140934453248 4 11104925442617 12050326889856 j (by decide +kernel) (by decide +kernel)).symm
  change P (1167264088771690+1266637395197952*j) ↔ P (9*(1167264088771690+1266637395197952*j)-1) at r13913
  rw [show 9*(1167264088771690+1266637395197952*j)-1 = (10505376798945209+11399736556781568*j) by omega] at r13913
  change P (buyer8554 (13223170+14348907*j)) ↔ P (9*(buyer8554 (13223170+14348907*j))-1)
  rw [idB, show 9*(10107949913990794+10968475320188928*j)-1 = (90971549225917145+98716277881700352*j) by omega]
  exact ((move inv ((row 10107949913990794 10968475320188928 20 15368783026431671 16677181699666569 j (by decide +kernel) (by decide +kernel)).trans (row 30323849741972441 32905425960566784 20 15368783026431671 16677181699666569 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8553.symm.trans ((move inv ((row 3369316637996938 3656158440062976 20 7027335631657 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 1167264088771690 1266637395197952 47 7027335631657 7625597484987 j (by decide +kernel) (by decide +kernel)).symm)).trans (r13913.trans ((move inv ((row 10505376798945209 11399736556781568 47 21082006894981 22876792454961 j (by decide +kernel) (by decide +kernel)).trans (row 249579010221994 270826551115776 21 21082006894981 22876792454961 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8555.trans (move inv ((row 2246211091997945 2437438960041984 21 1707642558492407 1853020188851841 j (by decide +kernel) (by decide +kernel)).trans (row 90971549225917145 98716277881700352 20 1707642558492407 1853020188851841 j (by decide +kernel) (by decide +kernel)).symm))))))))
theorem paid8554_of_owner {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer8554 (3657232+4782969*j)) → drops (issuer8554 (3657232+4782969*j)) (Nat.size (issuer8554 (3657232+4782969*j))) (issuer8554 (3657232+4782969*j))=false)
    (below : TriplingAgreementBelowWith V P (buyer8554 (3657232+4782969*j))) : Q P (buyer8554 (3657232+4782969*j)) := by
  have div := Nat.mod_add_div j 3
  have tri : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases tri with h|h|h
  · have e : (3657232+4782969*j) = (3657232+14348907*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child8554_3657232 inv _ owner below
  · have e : (3657232+4782969*j) = (8440201+14348907*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child8554_8440201 inv _ owner below
  · have e : (3657232+4782969*j) = (13223170+14348907*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child8554_13223170 inv _ owner below
#print axioms paid8554_of_owner
def buyer8785 (t : ℕ) := 905014522+509607936*t
def issuer8785 (t : ℕ) := 883803+497664*t
private theorem child8785_40386660 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer8785 (40386660+43046721*j)) → drops (issuer8785 (40386660+43046721*j)) (Nat.size (issuer8785 (40386660+43046721*j))) (issuer8785 (40386660+43046721*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer8785 (40386660+43046721*j))) : Q P (buyer8785 (40386660+43046721*j)) := by
  have idB : (buyer8785 (40386660+43046721*j)) = (20581363349548282+21936950640377856*j) := by unfold buyer8785; omega
  have idN : (issuer8785 (40386660+43046721*j)) = (20098987646043+21422803359744*j) := by unfold issuer8785; omega
  have r8784 : Q P (13720908899698858+14624633760251904*j) := by
    have addrY : source loan8784 (40386660+43046721*j) = (20098987646043+21422803359744*j) := by dsimp [source,loan8784]; omega
    have addrD : parent loan8784 (40386660+43046721*j) = (13720908899698858+14624633760251904*j) := by dsimp [parent,loan8784]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8784 (by decide) (by dsimp [parent,loan8784]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (13720908899698858+14624633760251904*j) ↔ P (9*(13720908899698858+14624633760251904*j)-1) at r8784
  rw [show 9*(13720908899698858+14624633760251904*j)-1 = (123488180097289721+131621703842267136*j) by omega] at r8784
  have r8786 : Q P (33917041652698+36150980669568*j) := by
    have addrY : source loan8786 (40386660+43046721*j) = (20098987646043+21422803359744*j) := by dsimp [source,loan8786]; omega
    have addrD : parent loan8786 (40386660+43046721*j) = (33917041652698+36150980669568*j) := by dsimp [parent,loan8786]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8786 (by decide) (by dsimp [parent,loan8786]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (33917041652698+36150980669568*j) ↔ P (9*(33917041652698+36150980669568*j)-1) at r8786
  rw [show 9*(33917041652698+36150980669568*j)-1 = (305253374874281+325358826026112*j) by omega] at r8786
  have r13918 : Q P (13926163089178+14843406974976*j) := by
    have addrY : source loan13918 (7870235+8388608*j) = (3916733368831+4174708211712*j) := by dsimp [source,loan13918]; omega
    have addrD : parent loan13918 (7870235+8388608*j) = (13926163089178+14843406974976*j) := by dsimp [parent,loan13918]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered13918 (by decide) (by dsimp [parent,loan13918]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (3916733368831+4174708211712*j) ≤ (20098987646043+21422803359744*j) := by omega
    apply retained_of_contact (p := 27) (q := 4) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 3916733368831 4174708211712 27 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 3916733368831 4174708211712 27 33917041652699 36150980669568 j (by decide +kernel) (by decide +kernel)).trans (row 20098987646043 21422803359744 4 33917041652699 36150980669568 j (by decide +kernel) (by decide +kernel)).symm
  change P (13926163089178+14843406974976*j) ↔ P (9*(13926163089178+14843406974976*j)-1) at r13918
  rw [show 9*(13926163089178+14843406974976*j)-1 = (125335467802601+133590662774784*j) by omega] at r13918
  have r6158 : Q P (3565097750830186+3799912185593856*j) := by
    have addrY : source loan6158 (15740471+16777216*j) = (7833466737663+8349416423424*j) := by dsimp [source,loan6158]; omega
    have addrD : parent loan6158 (15740471+16777216*j) = (3565097750830186+3799912185593856*j) := by dsimp [parent,loan6158]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered6158 (by decide) (by dsimp [parent,loan6158]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (7833466737663+8349416423424*j) ≤ (20098987646043+21422803359744*j) := by omega
    apply retained_of_contact (p := 28) (q := 4) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 7833466737663 8349416423424 28 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 7833466737663 8349416423424 28 33917041652699 36150980669568 j (by decide +kernel) (by decide +kernel)).trans (row 20098987646043 21422803359744 4 33917041652699 36150980669568 j (by decide +kernel) (by decide +kernel)).symm
  change P (3565097750830186+3799912185593856*j) ↔ P (9*(3565097750830186+3799912185593856*j)-1) at r6158
  rw [show 9*(3565097750830186+3799912185593856*j)-1 = (32085879757471673+34199209670344704*j) by omega] at r6158
  have r6157 : Q P (668455828280650+712483534798848*j) := by
    have addrY : source loan6157 (15740471+16777216*j) = (7833466737663+8349416423424*j) := by dsimp [source,loan6157]; omega
    have addrD : parent loan6157 (15740471+16777216*j) = (668455828280650+712483534798848*j) := by dsimp [parent,loan6157]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered6157 (by decide) (by dsimp [parent,loan6157]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (7833466737663+8349416423424*j) ≤ (20098987646043+21422803359744*j) := by omega
    apply retained_of_contact (p := 28) (q := 4) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 7833466737663 8349416423424 28 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 7833466737663 8349416423424 28 33917041652699 36150980669568 j (by decide +kernel) (by decide +kernel)).trans (row 20098987646043 21422803359744 4 33917041652699 36150980669568 j (by decide +kernel) (by decide +kernel)).symm
  change P (668455828280650+712483534798848*j) ↔ P (9*(668455828280650+712483534798848*j)-1) at r6157
  rw [show 9*(668455828280650+712483534798848*j)-1 = (6016102454525849+6412351813189632*j) by omega] at r6157
  change P (buyer8785 (40386660+43046721*j)) ↔ P (9*(buyer8785 (40386660+43046721*j))-1)
  rw [idB, show 9*(20581363349548282+21936950640377856*j)-1 = (185232270145934537+197432555763400704*j) by omega]
  exact ((move inv ((row 20581363349548282 21936950640377856 21 579504453862895 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 123488180097289721 131621703842267136 22 579504453862895 617673396283947 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8784.symm.trans ((move inv ((row 13720908899698858 14624633760251904 22 64389383762548 68630377364883 j (by decide +kernel) (by decide +kernel)).trans (row 6016102454525849 6412351813189632 43 64389383762548 68630377364883 j (by decide +kernel) (by decide +kernel)).symm)).trans (r6157.symm.trans ((move inv ((row 668455828280650 712483534798848 43 193168151287634 205891132094649 j (by decide +kernel) (by decide +kernel)).trans (row 32085879757471673 34199209670344704 47 193168151287634 205891132094649 j (by decide +kernel) (by decide +kernel)).symm)).trans (r6158.symm.trans ((move inv ((row 3565097750830186 3799912185593856 47 40386662 43046721 j (by decide +kernel) (by decide +kernel)).trans (row 13926163089178 14843406974976 39 40386662 43046721 j (by decide +kernel) (by decide +kernel)).symm)).trans (r13918.trans ((move inv ((row 125335467802601 133590662774784 39 7154375973617 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 33917041652698 36150980669568 7 7154375973617 7625597484987 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8786.trans (move inv ((row 305253374874281 325358826026112 7 1738513361588687 1853020188851841 j (by decide +kernel) (by decide +kernel)).trans (row 185232270145934537 197432555763400704 21 1738513361588687 1853020188851841 j (by decide +kernel) (by decide +kernel)).symm))))))))))))
private theorem child8785_26037753 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer8785 (26037753+43046721*j)) → drops (issuer8785 (26037753+43046721*j)) (Nat.size (issuer8785 (26037753+43046721*j))) (issuer8785 (26037753+43046721*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer8785 (26037753+43046721*j))) : Q P (buyer8785 (26037753+43046721*j)) := by
  have idB : (buyer8785 (26037753+43046721*j)) = (13269046469422330+21936950640377856*j) := by unfold buyer8785; omega
  have idN : (issuer8785 (26037753+43046721*j)) = (12958053192795+21422803359744*j) := by unfold issuer8785; omega
  have r8784 : Q P (8846030979614890+14624633760251904*j) := by
    have addrY : source loan8784 (26037753+43046721*j) = (12958053192795+21422803359744*j) := by dsimp [source,loan8784]; omega
    have addrD : parent loan8784 (26037753+43046721*j) = (8846030979614890+14624633760251904*j) := by dsimp [parent,loan8784]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8784 (by decide) (by dsimp [parent,loan8784]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (8846030979614890+14624633760251904*j) ↔ P (9*(8846030979614890+14624633760251904*j)-1) at r8784
  rw [show 9*(8846030979614890+14624633760251904*j)-1 = (79614278816534009+131621703842267136*j) by omega] at r8784
  have r8786 : Q P (21866714762842+36150980669568*j) := by
    have addrY : source loan8786 (26037753+43046721*j) = (12958053192795+21422803359744*j) := by dsimp [source,loan8786]; omega
    have addrD : parent loan8786 (26037753+43046721*j) = (21866714762842+36150980669568*j) := by dsimp [parent,loan8786]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8786 (by decide) (by dsimp [parent,loan8786]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (21866714762842+36150980669568*j) ↔ P (9*(21866714762842+36150980669568*j)-1) at r8786
  rw [show 9*(21866714762842+36150980669568*j)-1 = (196800432865577+325358826026112*j) by omega] at r8786
  have r7365 : Q P (191538362969290+316659348799488*j) := by
    have addrY : source loan7365 (5074032+8388608*j) = (2525163964927+4174708211712*j) := by dsimp [source,loan7365]; omega
    have addrD : parent loan7365 (5074032+8388608*j) = (191538362969290+316659348799488*j) := by dsimp [parent,loan7365]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered7365 (by decide) (by dsimp [parent,loan7365]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (2525163964927+4174708211712*j) ≤ (12958053192795+21422803359744*j) := by omega
    apply retained_of_contact (p := 27) (q := 4) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 2525163964927 4174708211712 27 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 2525163964927 4174708211712 27 21866714762843 36150980669568 j (by decide +kernel) (by decide +kernel)).trans (row 12958053192795 21422803359744 4 21866714762843 36150980669568 j (by decide +kernel) (by decide +kernel)).symm
  change P (191538362969290+316659348799488*j) ↔ P (9*(191538362969290+316659348799488*j)-1) at r7365
  rw [show 9*(191538362969290+316659348799488*j)-1 = (1723845266723609+2849934139195392*j) by omega] at r7365
  change P (buyer8785 (26037753+43046721*j)) ↔ P (9*(buyer8785 (26037753+43046721*j))-1)
  rw [idB, show 9*(13269046469422330+21936950640377856*j)-1 = (119421418224800969+197432555763400704*j) by omega]
  exact ((move inv ((row 13269046469422330 21936950640377856 21 373613321768246 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 79614278816534009 131621703842267136 22 373613321768246 617673396283947 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8784.symm.trans ((move inv ((row 8846030979614890 14624633760251904 22 41512591307587 68630377364883 j (by decide +kernel) (by decide +kernel)).trans (row 191538362969290 316659348799488 45 41512591307587 68630377364883 j (by decide +kernel) (by decide +kernel)).symm)).trans (r7365.trans ((move inv ((row 1723845266723609 2849934139195392 45 4612510145288 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 21866714762842 36150980669568 7 4612510145288 7625597484987 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8786.trans (move inv ((row 196800432865577 325358826026112 7 1120839965304740 1853020188851841 j (by decide +kernel) (by decide +kernel)).trans (row 119421418224800969 197432555763400704 21 1120839965304740 1853020188851841 j (by decide +kernel) (by decide +kernel)).symm))))))))
private theorem child8785_11688846 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer8785 (11688846+43046721*j)) → drops (issuer8785 (11688846+43046721*j)) (Nat.size (issuer8785 (11688846+43046721*j))) (issuer8785 (11688846+43046721*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer8785 (11688846+43046721*j))) : Q P (buyer8785 (11688846+43046721*j)) := by
  have idB : (buyer8785 (11688846+43046721*j)) = (5956729589296378+21936950640377856*j) := by unfold buyer8785; omega
  have idN : (issuer8785 (11688846+43046721*j)) = (5817118739547+21422803359744*j) := by unfold issuer8785; omega
  have r8784 : Q P (3971153059530922+14624633760251904*j) := by
    have addrY : source loan8784 (11688846+43046721*j) = (5817118739547+21422803359744*j) := by dsimp [source,loan8784]; omega
    have addrD : parent loan8784 (11688846+43046721*j) = (3971153059530922+14624633760251904*j) := by dsimp [parent,loan8784]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8784 (by decide) (by dsimp [parent,loan8784]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (3971153059530922+14624633760251904*j) ↔ P (9*(3971153059530922+14624633760251904*j)-1) at r8784
  rw [show 9*(3971153059530922+14624633760251904*j)-1 = (35740377535778297+131621703842267136*j) by omega] at r8784
  have r8786 : Q P (9816387872986+36150980669568*j) := by
    have addrY : source loan8786 (11688846+43046721*j) = (5817118739547+21422803359744*j) := by dsimp [source,loan8786]; omega
    have addrD : parent loan8786 (11688846+43046721*j) = (9816387872986+36150980669568*j) := by dsimp [parent,loan8786]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered8786 (by decide) (by dsimp [parent,loan8786]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (9816387872986+36150980669568*j) ↔ P (9*(9816387872986+36150980669568*j)-1) at r8786
  rw [show 9*(9816387872986+36150980669568*j)-1 = (88347490856873+325358826026112*j) by omega] at r8786
  have r13913 : Q P (1375763947244650+5066549580791808*j) := by
    have addrY : source loan13913 (2277830+8388608*j) = (1133594561023+4174708211712*j) := by dsimp [source,loan13913]; omega
    have addrD : parent loan13913 (2277830+8388608*j) = (1375763947244650+5066549580791808*j) := by dsimp [parent,loan13913]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered13913 (by decide) (by dsimp [parent,loan13913]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (1133594561023+4174708211712*j) ≤ (5817118739547+21422803359744*j) := by omega
    apply retained_of_contact (p := 27) (q := 4) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 1133594561023 4174708211712 27 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 1133594561023 4174708211712 27 9816387872987 36150980669568 j (by decide +kernel) (by decide +kernel)).trans (row 5817118739547 21422803359744 4 9816387872987 36150980669568 j (by decide +kernel) (by decide +kernel)).symm
  change P (1375763947244650+5066549580791808*j) ↔ P (9*(1375763947244650+5066549580791808*j)-1) at r13913
  rw [show 9*(1375763947244650+5066549580791808*j)-1 = (12381875525201849+45598946227126272*j) by omega] at r13913
  change P (buyer8785 (11688846+43046721*j)) ↔ P (9*(buyer8785 (11688846+43046721*j))-1)
  rw [idB, show 9*(5956729589296378+21936950640377856*j)-1 = (53610566303667401+197432555763400704*j) by omega]
  exact ((move inv ((row 5956729589296378 21936950640377856 21 167722189673597 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 35740377535778297 131621703842267136 22 167722189673597 617673396283947 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8784.symm.trans ((move inv ((row 3971153059530922 14624633760251904 22 18635798852626 68630377364883 j (by decide +kernel) (by decide +kernel)).trans (row 1375763947244650 5066549580791808 49 18635798852626 68630377364883 j (by decide +kernel) (by decide +kernel)).symm)).trans (r13913.trans ((move inv ((row 12381875525201849 45598946227126272 49 2070644316959 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 9816387872986 36150980669568 7 2070644316959 7625597484987 j (by decide +kernel) (by decide +kernel)).symm)).trans (r8786.trans (move inv ((row 88347490856873 325358826026112 7 503166569020793 1853020188851841 j (by decide +kernel) (by decide +kernel)).trans (row 53610566303667401 197432555763400704 21 503166569020793 1853020188851841 j (by decide +kernel) (by decide +kernel)).symm))))))))
theorem paid8785_of_owner {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer8785 (11688846+14348907*j)) → drops (issuer8785 (11688846+14348907*j)) (Nat.size (issuer8785 (11688846+14348907*j))) (issuer8785 (11688846+14348907*j))=false)
    (below : TriplingAgreementBelowWith V P (buyer8785 (11688846+14348907*j))) : Q P (buyer8785 (11688846+14348907*j)) := by
  have div := Nat.mod_add_div j 3
  have tri : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases tri with h|h|h
  · have e : (11688846+14348907*j) = (11688846+43046721*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child8785_11688846 inv _ owner below
  · have e : (11688846+14348907*j) = (26037753+43046721*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child8785_26037753 inv _ owner below
  · have e : (11688846+14348907*j) = (40386660+43046721*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child8785_40386660 inv _ owner below
#print axioms paid8785_of_owner
def buyer9466 (t : ℕ) := 3003619978+2717908992*t
def issuer9466 (t : ℕ) := 549979+497664*t
private theorem child9466_12591 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer9466 (12591+177147*j)) → drops (issuer9466 (12591+177147*j)) (Nat.size (issuer9466 (12591+177147*j))) (issuer9466 (12591+177147*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer9466 (12591+177147*j))) : Q P (buyer9466 (12591+177147*j)) := by
  have idB : (buyer9466 (12591+177147*j)) = (34224195738250+481469424205824*j) := by unfold buyer9466; omega
  have idN : (issuer9466 (12591+177147*j)) = (6266637403+88159684608*j) := by unfold issuer9466; omega
  have r9465 : Q P (11408065246090+160489808068608*j) := by
    have addrY : source loan9465 (12591+177147*j) = (6266637403+88159684608*j) := by dsimp [source,loan9465]; omega
    have addrD : parent loan9465 (12591+177147*j) = (11408065246090+160489808068608*j) := by dsimp [parent,loan9465]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9465 (by decide) (by dsimp [parent,loan9465]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (11408065246090+160489808068608*j) ↔ P (9*(11408065246090+160489808068608*j)-1) at r9465
  rw [show 9*(11408065246090+160489808068608*j)-1 = (102672587214809+1444408272617472*j) by omega] at r9465
  have r9467 : Q P (10574950618+148769467776*j) := by
    have addrY : source loan9467 (12591+177147*j) = (6266637403+88159684608*j) := by dsimp [source,loan9467]; omega
    have addrD : parent loan9467 (12591+177147*j) = (10574950618+148769467776*j) := by dsimp [parent,loan9467]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9467 (by decide) (by dsimp [parent,loan9467]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (10574950618+148769467776*j) ↔ P (9*(10574950618+148769467776*j)-1) at r9467
  rw [show 9*(10574950618+148769467776*j)-1 = (95174555561+1338925209984*j) by omega] at r9467
  have r13916 : Q P (1186999828138+16698832846848*j) := by
    have addrY : source loan13916 (4657+65536*j) = (2318359039+32614907904*j) := by dsimp [source,loan13916]; omega
    have addrD : parent loan13916 (4657+65536*j) = (1186999828138+16698832846848*j) := by dsimp [parent,loan13916]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered13916 (by decide) (by dsimp [parent,loan13916]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (2318359039+32614907904*j) ≤ (6266637403+88159684608*j) := by omega
    apply retained_of_contact (p := 17) (q := 1) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 2318359039 32614907904 17 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 2318359039 32614907904 17 9399956105 132239526912 j (by decide +kernel) (by decide +kernel)).trans (row 6266637403 88159684608 1 9399956105 132239526912 j (by decide +kernel) (by decide +kernel)).symm
  change P (1186999828138+16698832846848*j) ↔ P (9*(1186999828138+16698832846848*j)-1) at r13916
  rw [show 9*(1186999828138+16698832846848*j)-1 = (10682998453241+150289495621632*j) by omega] at r13916
  change P (buyer9466 (12591+177147*j)) ↔ P (9*(buyer9466 (12591+177147*j))-1)
  rw [idB, show 9*(34224195738250+481469424205824*j)-1 = (308017761644249+4333224817852416*j) by omega]
  exact ((move inv ((row 34224195738250 481469424205824 25 180682945325 2541865828329 j (by decide +kernel) (by decide +kernel)).trans (row 102672587214809 1444408272617472 25 180682945325 2541865828329 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9465.symm.trans ((move inv ((row 11408065246090 160489808068608 25 20075882818 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 1186999828138 16698832846848 36 20075882818 282429536481 j (by decide +kernel) (by decide +kernel)).symm)).trans (r13916.trans ((move inv ((row 10682998453241 150289495621632 36 2230653647 31381059609 j (by decide +kernel) (by decide +kernel)).trans (row 10574950618 148769467776 7 2230653647 31381059609 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9467.trans (move inv ((row 95174555561 1338925209984 7 542048835977 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 308017761644249 4333224817852416 25 542048835977 7625597484987 j (by decide +kernel) (by decide +kernel)).symm))))))))
private theorem child9466_71640 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer9466 (71640+177147*j)) → drops (issuer9466 (71640+177147*j)) (Nat.size (issuer9466 (71640+177147*j))) (issuer9466 (71640+177147*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer9466 (71640+177147*j))) : Q P (buyer9466 (71640+177147*j)) := by
  have idB : (buyer9466 (71640+177147*j)) = (194714003806858+481469424205824*j) := by unfold buyer9466; omega
  have idN : (issuer9466 (71640+177147*j)) = (35653198939+88159684608*j) := by unfold issuer9466; omega
  have r9465 : Q P (64904667935626+160489808068608*j) := by
    have addrY : source loan9465 (71640+177147*j) = (35653198939+88159684608*j) := by dsimp [source,loan9465]; omega
    have addrD : parent loan9465 (71640+177147*j) = (64904667935626+160489808068608*j) := by dsimp [parent,loan9465]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9465 (by decide) (by dsimp [parent,loan9465]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (64904667935626+160489808068608*j) ↔ P (9*(64904667935626+160489808068608*j)-1) at r9465
  rw [show 9*(64904667935626+160489808068608*j)-1 = (584142011420633+1444408272617472*j) by omega] at r9465
  have r9467 : Q P (60164773210+148769467776*j) := by
    have addrY : source loan9467 (71640+177147*j) = (35653198939+88159684608*j) := by dsimp [source,loan9467]; omega
    have addrD : parent loan9467 (71640+177147*j) = (60164773210+148769467776*j) := by dsimp [parent,loan9467]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9467 (by decide) (by dsimp [parent,loan9467]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (60164773210+148769467776*j) ↔ P (9*(60164773210+148769467776*j)-1) at r9467
  rw [show 9*(60164773210+148769467776*j)-1 = (541482958889+1338925209984*j) by omega] at r9467
  have r7365 : Q P (1000485547210+2473901162496*j) := by
    have addrY : source loan7365 (26502+65536*j) = (13189995007+32614907904*j) := by dsimp [source,loan7365]; omega
    have addrD : parent loan7365 (26502+65536*j) = (1000485547210+2473901162496*j) := by dsimp [parent,loan7365]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered7365 (by decide) (by dsimp [parent,loan7365]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (13189995007+32614907904*j) ≤ (35653198939+88159684608*j) := by omega
    apply retained_of_contact (p := 17) (q := 1) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 13189995007 32614907904 17 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 13189995007 32614907904 17 53479798409 132239526912 j (by decide +kernel) (by decide +kernel)).trans (row 35653198939 88159684608 1 53479798409 132239526912 j (by decide +kernel) (by decide +kernel)).symm
  change P (1000485547210+2473901162496*j) ↔ P (9*(1000485547210+2473901162496*j)-1) at r7365
  rw [show 9*(1000485547210+2473901162496*j)-1 = (9004369924889+22265110462464*j) by omega] at r7365
  change P (buyer9466 (71640+177147*j)) ↔ P (9*(buyer9466 (71640+177147*j))-1)
  rw [idB, show 9*(194714003806858+481469424205824*j)-1 = (1752426034261721+4333224817852416*j) by omega]
  exact ((move inv ((row 194714003806858 481469424205824 25 1027971554768 2541865828329 j (by decide +kernel) (by decide +kernel)).trans (row 584142011420633 1444408272617472 25 1027971554768 2541865828329 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9465.symm.trans ((move inv ((row 64904667935626 160489808068608 25 114219061645 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 1000485547210 2473901162496 38 114219061645 282429536481 j (by decide +kernel) (by decide +kernel)).symm)).trans (r7365.trans ((move inv ((row 9004369924889 22265110462464 38 12691006850 31381059609 j (by decide +kernel) (by decide +kernel)).trans (row 60164773210 148769467776 7 12691006850 31381059609 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9467.trans (move inv ((row 541482958889 1338925209984 7 3083914664306 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 1752426034261721 4333224817852416 25 3083914664306 7625597484987 j (by decide +kernel) (by decide +kernel)).symm))))))))
private theorem child9466_130689 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer9466 (130689+177147*j)) → drops (issuer9466 (130689+177147*j)) (Nat.size (issuer9466 (130689+177147*j))) (issuer9466 (130689+177147*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer9466 (130689+177147*j))) : Q P (buyer9466 (130689+177147*j)) := by
  have idB : (buyer9466 (130689+177147*j)) = (355203811875466+481469424205824*j) := by unfold buyer9466; omega
  have idN : (issuer9466 (130689+177147*j)) = (65039760475+88159684608*j) := by unfold issuer9466; omega
  have r9465 : Q P (118401270625162+160489808068608*j) := by
    have addrY : source loan9465 (130689+177147*j) = (65039760475+88159684608*j) := by dsimp [source,loan9465]; omega
    have addrD : parent loan9465 (130689+177147*j) = (118401270625162+160489808068608*j) := by dsimp [parent,loan9465]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9465 (by decide) (by dsimp [parent,loan9465]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (118401270625162+160489808068608*j) ↔ P (9*(118401270625162+160489808068608*j)-1) at r9465
  rw [show 9*(118401270625162+160489808068608*j)-1 = (1065611435626457+1444408272617472*j) by omega] at r9465
  have r9467 : Q P (109754595802+148769467776*j) := by
    have addrY : source loan9467 (130689+177147*j) = (65039760475+88159684608*j) := by dsimp [source,loan9467]; omega
    have addrD : parent loan9467 (130689+177147*j) = (109754595802+148769467776*j) := by dsimp [parent,loan9467]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9467 (by decide) (by dsimp [parent,loan9467]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (109754595802+148769467776*j) ↔ P (9*(109754595802+148769467776*j)-1) at r9467
  rw [show 9*(109754595802+148769467776*j)-1 = (987791362217+1338925209984*j) by omega] at r9467
  have r13913 : Q P (29201908288618+39582418599936*j) := by
    have addrY : source loan13913 (48348+65536*j) = (24061630975+32614907904*j) := by dsimp [source,loan13913]; omega
    have addrD : parent loan13913 (48348+65536*j) = (29201908288618+39582418599936*j) := by dsimp [parent,loan13913]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered13913 (by decide) (by dsimp [parent,loan13913]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (24061630975+32614907904*j) ≤ (65039760475+88159684608*j) := by omega
    apply retained_of_contact (p := 17) (q := 1) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 24061630975 32614907904 17 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 24061630975 32614907904 17 97559640713 132239526912 j (by decide +kernel) (by decide +kernel)).trans (row 65039760475 88159684608 1 97559640713 132239526912 j (by decide +kernel) (by decide +kernel)).symm
  change P (29201908288618+39582418599936*j) ↔ P (9*(29201908288618+39582418599936*j)-1) at r13913
  rw [show 9*(29201908288618+39582418599936*j)-1 = (262817174597561+356241767399424*j) by omega] at r13913
  change P (buyer9466 (130689+177147*j)) ↔ P (9*(buyer9466 (130689+177147*j))-1)
  rw [idB, show 9*(355203811875466+481469424205824*j)-1 = (3196834306879193+4333224817852416*j) by omega]
  exact ((move inv ((row 355203811875466 481469424205824 25 1875260164211 2541865828329 j (by decide +kernel) (by decide +kernel)).trans (row 1065611435626457 1444408272617472 25 1875260164211 2541865828329 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9465.symm.trans ((move inv ((row 118401270625162 160489808068608 25 208362240472 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 29201908288618 39582418599936 42 208362240472 282429536481 j (by decide +kernel) (by decide +kernel)).symm)).trans (r13913.trans ((move inv ((row 262817174597561 356241767399424 42 23151360053 31381059609 j (by decide +kernel) (by decide +kernel)).trans (row 109754595802 148769467776 7 23151360053 31381059609 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9467.trans (move inv ((row 987791362217 1338925209984 7 5625780492635 7625597484987 j (by decide +kernel) (by decide +kernel)).trans (row 3196834306879193 4333224817852416 25 5625780492635 7625597484987 j (by decide +kernel) (by decide +kernel)).symm))))))))
theorem paid9466_of_owner {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer9466 (12591+59049*j)) → drops (issuer9466 (12591+59049*j)) (Nat.size (issuer9466 (12591+59049*j))) (issuer9466 (12591+59049*j))=false)
    (below : TriplingAgreementBelowWith V P (buyer9466 (12591+59049*j))) : Q P (buyer9466 (12591+59049*j)) := by
  have div := Nat.mod_add_div j 3
  have tri : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases tri with h|h|h
  · have e : (12591+59049*j) = (12591+177147*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child9466_12591 inv _ owner below
  · have e : (12591+59049*j) = (71640+177147*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child9466_71640 inv _ owner below
  · have e : (12591+59049*j) = (130689+177147*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child9466_130689 inv _ owner below
#print axioms paid9466_of_owner
def buyer9469 (t : ℕ) := 3909589642+2717908992*t
def issuer9469 (t : ℕ) := 715867+497664*t
private theorem child9469_529210 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer9469 (529210+1594323*j)) → drops (issuer9469 (529210+1594323*j)) (Nat.size (issuer9469 (529210+1594323*j))) (issuer9469 (529210+1594323*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer9469 (529210+1594323*j))) : Q P (buyer9469 (529210+1594323*j)) := by
  have idB : (buyer9469 (529210+1594323*j)) = (1438348527245962+4333224817852416*j) := by unfold buyer9469; omega
  have idN : (issuer9469 (529210+1594323*j)) = (263369481307+793437161472*j) := by unfold issuer9469; omega
  have r9468 : Q P (479449509081994+1444408272617472*j) := by
    have addrY : source loan9468 (529210+1594323*j) = (263369481307+793437161472*j) := by dsimp [source,loan9468]; omega
    have addrD : parent loan9468 (529210+1594323*j) = (479449509081994+1444408272617472*j) := by dsimp [parent,loan9468]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9468 (by decide) (by dsimp [parent,loan9468]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (479449509081994+1444408272617472*j) ↔ P (9*(479449509081994+1444408272617472*j)-1) at r9468
  rw [show 9*(479449509081994+1444408272617472*j)-1 = (4315045581737945+12999674453557248*j) by omega] at r9468
  have r9470 : Q P (444435999706+1338925209984*j) := by
    have addrY : source loan9470 (529210+1594323*j) = (263369481307+793437161472*j) := by dsimp [source,loan9470]; omega
    have addrD : parent loan9470 (529210+1594323*j) = (444435999706+1338925209984*j) := by dsimp [parent,loan9470]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9470 (by decide) (by dsimp [parent,loan9470]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (444435999706+1338925209984*j) ↔ P (9*(444435999706+1338925209984*j)-1) at r9470
  rw [show 9*(444435999706+1338925209984*j)-1 = (3999923997353+12050326889856*j) by omega] at r9470
  have r13916 : Q P (44343402692266+133590662774784*j) := by
    have addrY : source loan13916 (174028+524288*j) = (86608208383+260919263232*j) := by dsimp [source,loan13916]; omega
    have addrD : parent loan13916 (174028+524288*j) = (44343402692266+133590662774784*j) := by dsimp [parent,loan13916]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered13916 (by decide) (by dsimp [parent,loan13916]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (86608208383+260919263232*j) ≤ (263369481307+793437161472*j) := by omega
    apply retained_of_contact (p := 19) (q := 0) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 86608208383 260919263232 19 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 86608208383 260919263232 19 263369481307 793437161472 j (by decide +kernel) (by decide +kernel)).trans (row 263369481307 793437161472 0 263369481307 793437161472 j (by decide +kernel) (by decide +kernel)).symm
  change P (44343402692266+133590662774784*j) ↔ P (9*(44343402692266+133590662774784*j)-1) at r13916
  rw [show 9*(44343402692266+133590662774784*j)-1 = (399090624230393+1202315964973056*j) by omega] at r13916
  change P (buyer9469 (529210+1594323*j)) ↔ P (9*(buyer9469 (529210+1594323*j))-1)
  rw [idB, show 9*(1438348527245962+4333224817852416*j)-1 = (12945136745213657+38999023360671744*j) by omega]
  exact ((move inv ((row 1438348527245962 4333224817852416 25 7593605713727 22876792454961 j (by decide +kernel) (by decide +kernel)).trans (row 4315045581737945 12999674453557248 25 7593605713727 22876792454961 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9468.symm.trans ((move inv ((row 479449509081994 1444408272617472 25 843733968196 2541865828329 j (by decide +kernel) (by decide +kernel)).trans (row 44343402692266 133590662774784 39 843733968196 2541865828329 j (by decide +kernel) (by decide +kernel)).symm)).trans (r13916.trans ((move inv ((row 399090624230393 1202315964973056 39 93748218689 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 444435999706 1338925209984 7 93748218689 282429536481 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9470.trans (move inv ((row 3999923997353 12050326889856 7 22780817141183 68630377364883 j (by decide +kernel) (by decide +kernel)).trans (row 12945136745213657 38999023360671744 25 22780817141183 68630377364883 j (by decide +kernel) (by decide +kernel)).symm))))))))
private theorem child9469_1592092 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer9469 (1592092+1594323*j)) → drops (issuer9469 (1592092+1594323*j)) (Nat.size (issuer9469 (1592092+1594323*j))) (issuer9469 (1592092+1594323*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer9469 (1592092+1594323*j))) : Q P (buyer9469 (1592092+1594323*j)) := by
  have idB : (buyer9469 (1592092+1594323*j)) = (4327165072480906+4333224817852416*j) := by unfold buyer9469; omega
  have idN : (issuer9469 (1592092+1594323*j)) = (792327588955+793437161472*j) := by unfold issuer9469; omega
  have r9468 : Q P (1442388357493642+1444408272617472*j) := by
    have addrY : source loan9468 (1592092+1594323*j) = (792327588955+793437161472*j) := by dsimp [source,loan9468]; omega
    have addrD : parent loan9468 (1592092+1594323*j) = (1442388357493642+1444408272617472*j) := by dsimp [parent,loan9468]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9468 (by decide) (by dsimp [parent,loan9468]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (1442388357493642+1444408272617472*j) ↔ P (9*(1442388357493642+1444408272617472*j)-1) at r9468
  rw [show 9*(1442388357493642+1444408272617472*j)-1 = (12981495217442777+12999674453557248*j) by omega] at r9468
  have r9470 : Q P (1337052806362+1338925209984*j) := by
    have addrY : source loan9470 (1592092+1594323*j) = (792327588955+793437161472*j) := by dsimp [source,loan9470]; omega
    have addrD : parent loan9470 (1592092+1594323*j) = (1337052806362+1338925209984*j) := by dsimp [parent,loan9470]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9470 (by decide) (by dsimp [parent,loan9470]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (1337052806362+1338925209984*j) ↔ P (9*(1337052806362+1338925209984*j)-1) at r9470
  rw [show 9*(1337052806362+1338925209984*j)-1 = (12033475257257+12050326889856*j) by omega] at r9470
  have r7365 : Q P (19763532524746+19791209299968*j) := by
    have addrY : source loan7365 (523553+524288*j) = (260554383871+260919263232*j) := by dsimp [source,loan7365]; omega
    have addrD : parent loan7365 (523553+524288*j) = (19763532524746+19791209299968*j) := by dsimp [parent,loan7365]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered7365 (by decide) (by dsimp [parent,loan7365]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (260554383871+260919263232*j) ≤ (792327588955+793437161472*j) := by omega
    apply retained_of_contact (p := 19) (q := 0) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 260554383871 260919263232 19 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 260554383871 260919263232 19 792327588955 793437161472 j (by decide +kernel) (by decide +kernel)).trans (row 792327588955 793437161472 0 792327588955 793437161472 j (by decide +kernel) (by decide +kernel)).symm
  change P (19763532524746+19791209299968*j) ↔ P (9*(19763532524746+19791209299968*j)-1) at r7365
  rw [show 9*(19763532524746+19791209299968*j)-1 = (177871792722713+178120883699712*j) by omega] at r7365
  change P (buyer9469 (1592092+1594323*j)) ↔ P (9*(buyer9469 (1592092+1594323*j))-1)
  rw [idB, show 9*(4327165072480906+4333224817852416*j)-1 = (38944485652328153+38999023360671744*j) by omega]
  exact ((move inv ((row 4327165072480906 4333224817852416 25 22844800683701 22876792454961 j (by decide +kernel) (by decide +kernel)).trans (row 12981495217442777 12999674453557248 25 22844800683701 22876792454961 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9468.symm.trans ((move inv ((row 1442388357493642 1444408272617472 25 2538311187082 2541865828329 j (by decide +kernel) (by decide +kernel)).trans (row 19763532524746 19791209299968 41 2538311187082 2541865828329 j (by decide +kernel) (by decide +kernel)).symm)).trans (r7365.trans ((move inv ((row 177871792722713 178120883699712 41 282034576343 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 1337052806362 1338925209984 7 282034576343 282429536481 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9470.trans (move inv ((row 12033475257257 12050326889856 7 68534402051105 68630377364883 j (by decide +kernel) (by decide +kernel)).trans (row 38944485652328153 38999023360671744 25 68534402051105 68630377364883 j (by decide +kernel) (by decide +kernel)).symm))))))))
private theorem child9469_1060651 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer9469 (1060651+1594323*j)) → drops (issuer9469 (1060651+1594323*j)) (Nat.size (issuer9469 (1060651+1594323*j))) (issuer9469 (1060651+1594323*j)) = false)
    (below : TriplingAgreementBelowWith V P (buyer9469 (1060651+1594323*j))) : Q P (buyer9469 (1060651+1594323*j)) := by
  have idB : (buyer9469 (1060651+1594323*j)) = (2882756799863434+4333224817852416*j) := by unfold buyer9469; omega
  have idN : (issuer9469 (1060651+1594323*j)) = (527848535131+793437161472*j) := by unfold issuer9469; omega
  have r9468 : Q P (960918933287818+1444408272617472*j) := by
    have addrY : source loan9468 (1060651+1594323*j) = (527848535131+793437161472*j) := by dsimp [source,loan9468]; omega
    have addrD : parent loan9468 (1060651+1594323*j) = (960918933287818+1444408272617472*j) := by dsimp [parent,loan9468]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9468 (by decide) (by dsimp [parent,loan9468]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (960918933287818+1444408272617472*j) ↔ P (9*(960918933287818+1444408272617472*j)-1) at r9468
  rw [show 9*(960918933287818+1444408272617472*j)-1 = (8648270399590361+12999674453557248*j) by omega] at r9468
  have r9470 : Q P (890744403034+1338925209984*j) := by
    have addrY : source loan9470 (1060651+1594323*j) = (527848535131+793437161472*j) := by dsimp [source,loan9470]; omega
    have addrD : parent loan9470 (1060651+1594323*j) = (890744403034+1338925209984*j) := by dsimp [parent,loan9470]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered9470 (by decide) (by dsimp [parent,loan9470]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    exact guard
  change P (890744403034+1338925209984*j) ↔ P (9*(890744403034+1338925209984*j)-1) at r9470
  rw [show 9*(890744403034+1338925209984*j)-1 = (8016699627305+12050326889856*j) by omega] at r9470
  have r13913 : Q P (210663404129386+316659348799488*j) := by
    have addrY : source loan13913 (348791+524288*j) = (173581296127+260919263232*j) := by dsimp [source,loan13913]; omega
    have addrD : parent loan13913 (348791+524288*j) = (210663404129386+316659348799488*j) := by dsimp [parent,loan13913]; omega
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by rw [idB]; omega) _ below
    intro live
    rw [← addrD]
    apply sparse_of_request registered13913 (by decide) (by dsimp [parent,loan13913]; omega)
    rw [addrY]
    have guard := owner live
    rw [idN] at guard
    have small : (173581296127+260919263232*j) ≤ (527848535131+793437161472*j) := by omega
    apply retained_of_contact (p := 19) (q := 0) small _ _ _ guard
    · have := Nat.size_le_size small
      omega
    · exact keeps 173581296127 260919263232 19 j (by decide +kernel)
    · rw [iter, iter]
      exact (row 173581296127 260919263232 19 527848535131 793437161472 j (by decide +kernel) (by decide +kernel)).trans (row 527848535131 793437161472 0 527848535131 793437161472 j (by decide +kernel) (by decide +kernel)).symm
  change P (210663404129386+316659348799488*j) ↔ P (9*(210663404129386+316659348799488*j)-1) at r13913
  rw [show 9*(210663404129386+316659348799488*j)-1 = (1895970637164473+2849934139195392*j) by omega] at r13913
  change P (buyer9469 (1060651+1594323*j)) ↔ P (9*(buyer9469 (1060651+1594323*j))-1)
  rw [idB, show 9*(2882756799863434+4333224817852416*j)-1 = (25944811198770905+38999023360671744*j) by omega]
  exact ((move inv ((row 2882756799863434 4333224817852416 25 15219203198714 22876792454961 j (by decide +kernel) (by decide +kernel)).trans (row 8648270399590361 12999674453557248 25 15219203198714 22876792454961 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9468.symm.trans ((move inv ((row 960918933287818 1444408272617472 25 1691022577639 2541865828329 j (by decide +kernel) (by decide +kernel)).trans (row 210663404129386 316659348799488 45 1691022577639 2541865828329 j (by decide +kernel) (by decide +kernel)).symm)).trans (r13913.trans ((move inv ((row 1895970637164473 2849934139195392 45 187891397516 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 890744403034 1338925209984 7 187891397516 282429536481 j (by decide +kernel) (by decide +kernel)).symm)).trans (r9470.trans (move inv ((row 8016699627305 12050326889856 7 45657609596144 68630377364883 j (by decide +kernel) (by decide +kernel)).trans (row 25944811198770905 38999023360671744 25 45657609596144 68630377364883 j (by decide +kernel) (by decide +kernel)).symm))))))))
theorem paid9469_of_owner {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (owner : S (buyer9469 (529210+531441*j)) → drops (issuer9469 (529210+531441*j)) (Nat.size (issuer9469 (529210+531441*j))) (issuer9469 (529210+531441*j))=false)
    (below : TriplingAgreementBelowWith V P (buyer9469 (529210+531441*j))) : Q P (buyer9469 (529210+531441*j)) := by
  have div := Nat.mod_add_div j 3
  have tri : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases tri with h|h|h
  · have e : (529210+531441*j) = (529210+1594323*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child9469_529210 inv _ owner below
  · have e : (529210+531441*j) = (1060651+1594323*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child9469_1060651 inv _ owner below
  · have e : (529210+531441*j) = (1592092+1594323*(j/3)) := by omega
    rw [e] at owner below ⊢
    exact child9469_1592092 inv _ owner below
#print axioms paid9469_of_owner
end CollatzConjecture.OneFamilySparseFourShellsPaths
