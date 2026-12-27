import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

namespace CollatzConjecture.Row314GuardedBridgeShortMergers

open Function

abbrev U (t : ℕ) := 533+3^22*t
abbrev V (t : ℕ) := 566+3^22*t
abbrev W (t : ℕ) := 182+3^21*t

private theorem affine_shift (j a s t z : ℕ) :
    shortcutStep^[j] (a+s*(t+2^j*z)) =
      shortcutStep^[j] (a+s*t) + shortcutSlope j (a+s*t)*s*z := by
  rw [show a+s*(t+2^j*z)=a+s*t+2^j*(s*z) by ring,shortcutIterate_add_pow,Nat.mul_assoc]

private def Same (j a s b v t : ℕ) : Prop :=
  shortcutStep^[j] (a+s*t) = shortcutStep^[j] (b+v*t) ∧
    shortcutSlope j (a+s*t)*s = shortcutSlope j (b+v*t)*v

private instance (j a s b v t : ℕ) : Decidable (Same j a s b v t) := by
  unfold Same
  infer_instance

private theorem lift_same {j a s b v t : ℕ} (same : Same j a s b v t) (z : ℕ) :
    shortcutStep^[j] (a+s*(t+2^j*z)) = shortcutStep^[j] (b+v*(t+2^j*z)) := by
  rw [affine_shift,affine_shift,same.1,same.2]

private theorem iterate_invariant {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply]; exact (inv n).trans (ih _)

private theorem same_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j a b : ℕ} (merge : shortcutStep^[j] a = shortcutStep^[j] b) : P a ↔ P b := by
  rw [iterate_invariant inv j a,iterate_invariant inv j b,merge]

theorem d33_short_merge (z : ℕ) :
    shortcutStep^[9] (U (195+512*z)) = shortcutStep^[9] (V (195+512*z)) :=
  lift_same (by decide +kernel : Same 9 533 (3^22) 566 (3^22) 195) z

theorem dw_short_merge (z : ℕ) :
    shortcutStep^[8] (U (151+256*z)) = shortcutStep^[8] (W (151+256*z)) :=
  lift_same (by decide +kernel : Same 8 533 (3^22) 182 (3^21) 151) z

def Joint (j t : ℕ) : Prop :=
  Same j 533 (3^22) 566 (3^22) t ∧ Same j 533 (3^22) 182 (3^21) t

instance (j t : ℕ) : Decidable (Joint j t) := by unfold Joint; infer_instance

/-- Both contacts agree on the entire indicated binary class for every
    shortcut-invariant predicate. -/
theorem joint_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j t : ℕ} (both : Joint j t) (z : ℕ) :
    let u := t+2^j*z
    (P (U u) ↔ P (V u)) ∧ (P (U u) ↔ P (W u)) :=
  ⟨same_labels inv (lift_same both.1 z),same_labels inv (lift_same both.2 z)⟩

theorem joint_on_1824_mod_2048 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) : (P (U (1824+2048*z)) ↔ P (V (1824+2048*z))) ∧
      (P (U (1824+2048*z)) ↔ P (W (1824+2048*z))) :=
  joint_labels inv (by decide +kernel : Joint 11 1824) z

set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

abbrev B (t : ℕ) := 82+576*2^23*t

private theorem at_lower_contact (t : ℕ) : shortcutStep^[29] (B t) = V t := by
  have hit := affine_shift 29 82 9 0 t
  simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hit
  rw [show shortcutStep^[29] 82=566 by decide +kernel,
      show shortcutSlope 29 82*9=3^22 by decide +kernel] at hit
  have addr : 82+9*(2^29*t)=B t := by unfold B; ring
  rw [addr] at hit
  exact hit

private theorem at_upper_contact (t : ℕ) : shortcutStep^[29] (9*B t-1) = W t := by
  have hit := affine_shift 29 737 81 0 t
  simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hit
  rw [show shortcutStep^[29] 737=182 by decide +kernel,
      show shortcutSlope 29 737*81=3^21 by decide +kernel] at hit
  have addr : 737+81*(2^29*t)=9*B t-1 := by unfold B; omega
  rw [addr] at hit
  exact hit

/-- A joint contact merger gives the original bridge agreement directly. -/
theorem callback_of_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j t : ℕ} (both : Joint j t) (z : ℕ) :
    let u := t+2^j*z
    P (B u) ↔ P (9*B u-1) := by
  intro u
  have labels := joint_labels inv both z
  rw [iterate_invariant inv 29 (B u),iterate_invariant inv 29 (9*B u-1),
      at_lower_contact,at_upper_contact]
  exact labels.1.symm.trans labels.2

/-- Verified binary residue classes where both guarded contacts merge. A
    row gives the common clock and the parameter residue at that clock. -/
def jointRays : List (ℕ × ℕ) := [
  (11,1824),(12,573),(12,2237),(12,3267),(13,3543),(13,4291),(13,5693),(13,6093),
  (13,6415),(14,143),(14,853),(14,1563),(14,4045),(14,4439),(14,4445),(14,5113),
  (14,10435),(14,11837),(14,12336),(14,12559),(14,12995),(14,13783),(14,15392),(15,343),
  (15,349),(15,1239),(15,5031),(15,8141),(15,8827),(15,8835),(15,8899),(15,9783),
  (15,11695),(15,13141),(15,13291),(15,15965),(15,16655),(15,17401),(15,19271),(15,19488),
  (15,22475),(15,24624),(15,26071),(15,28815),(15,30235),(15,30397),(15,30915),(15,31119),
  (15,31191),(15,32317),(15,32539),(16,48),(16,55),(16,117),(16,1495),(16,2901),
  (16,4239),(16,4887),(16,5717),(16,6154),(16,8463),(16,10084),(16,10360),(16,10427),
  (16,11777),(16,15684),(16,15782),(16,17487),(16,18904),(16,19995),(16,21333),(16,22723),
  (16,22871),(16,22877),(16,22927),(16,22999),(16,24157),(16,25815),(16,27607),(16,28883),
  (16,31337),(16,31349),(16,31427),(16,34359),(16,37419),(16,37867),(16,38427),(16,39063),
  (16,39929),(16,39931),(16,41303),(16,41309),(16,44064),(16,44216),(16,45615),(16,45719),
  (16,45991),(16,48171),(16,49787),(16,49795),(16,49805),(16,49859),(16,49872),(16,51331),
  (16,51343),(16,51675),(16,52655),(16,52828),(16,54973),(16,55608),(16,56893),(16,57047),
  (16,57115),(16,58361),(16,60231),(16,60300),(16,62709),(16,65485),(17,1072),(17,1103),
  (17,2179),(17,2191),(17,2520),(17,3676),(17,4007),(17,5013),(17,5335),(17,5432),
  (17,7773),(17,7895),(17,7963),(17,9691),(17,11223),(17,12499),(17,12537),(17,16333),
  (17,16501),(17,19154),(17,21115),(17,21123),(17,22043),(17,22101),(17,22679),(17,23921),
  (17,23933),(17,24847),(17,24925),(17,24983),(17,26468),(17,28047),(17,29607),(17,32068),
  (17,32527),(17,33403),(17,33411),(17,33475),(17,33912),(17,35291),(17,35329),(17,36367),
  (17,36379),(17,38231),(17,39261),(17,39479),(17,40844),(17,40848),(17,41977),(17,42199),
  (17,42333),(17,43488),(17,44917),(17,46656),(17,47811),(17,50647),(17,50883),(17,53455),
  (17,54884),(17,55048),(17,55291),(17,55303),(17,55306),(17,56277),(17,56313),(17,59512),
  (17,60448),(17,60600),(17,60929),(17,61079),(17,62235),(17,62699),(17,63017),(17,66256),
  (17,67596),(17,67693),(17,67983),(17,68055),(17,70398),(17,70485),(17,70555),(17,70877),
  (17,71357),(17,71984),(17,71992),(17,73277),(17,75104),(17,76557),(17,79093),(17,79415),
  (17,79464),(17,81975),(17,82165),(17,83771),(17,83783),(17,84821),(17,85143),(17,86571),
  (17,89072),(17,90455),(17,90665),(17,93246),(17,96503),(17,96584),(17,97323),(17,97702),
  (17,98957),(17,101807),(17,102171),(17,104643),(17,104755),(17,104791),(17,104847),(17,104919),
  (17,106575),(17,107927),(17,107992),(17,109344),(17,109383),(17,109429),(17,109452),(17,111864),
  (17,113257),(17,113269),(17,114736),(17,116279),(17,117770),(17,117971),(17,118927),(17,119311),
  (17,119575),(17,119787),(17,121851),(17,123474),(17,125112),(17,126557),(17,127535),(17,127639),
  (17,128976),(17,130607),(17,130647),(18,1557),(18,2561),(18,3599),(18,3867),(18,4343),
  (18,4609),(18,6509),(18,8912),(18,8992),(18,9383),(18,9623),(18,10011),(18,10720),
  (18,11148),(18,11159),(18,11440),(18,12149),(18,13159),(18,14346),(18,16432),(18,17446),
  (18,19466),(18,20304),(18,20623),(18,21007),(18,21271),(18,21749),(18,22535),(18,23509),
  (18,24583),(18,24631),(18,32303),(18,32343),(18,33488),(18,34523),(18,34925),(18,35223),
  (18,35288),(18,38589),(18,39376),(18,39948),(18,40541),(18,42767),(18,43663),(18,43991),
  (18,45267),(18,46325),(18,46607),(18,47415),(18,47447),(18,47815),(18,48450),(18,49207),
  (18,49283),(18,51003),(18,51147),(18,51969),(18,53051),(18,54576),(18,55447),(18,55925),
  (18,56304),(18,58767),(18,59818),(18,62375),(18,63816),(18,64507),(18,64934),(18,65598),
  (18,65888),(18,66383),(18,66455),(18,66517),(18,67317),(18,68059),(18,68528),(18,68587),
  (18,68801),(18,70191),(18,70199),(18,70295),(18,70913),(18,72023),(18,72079),(18,72151),
  (18,73616),(18,75101),(18,75224),(18,75340),(18,75907),(18,76661),(18,77272),(18,78709),
  (18,78797),(18,79096),(18,80501),(18,81575),(18,81623),(18,83511),(18,83651),(18,85203),
  (18,86389),(18,88074),(18,89083),(18,90235),(18,92280),(18,92733),(18,92746),(18,94767),
  (18,94871),(18,95003),(18,95467),(18,96368),(18,99250),(18,100483),(18,100751),(18,100823),
  (18,101589),(18,102311),(18,103317),(18,105796),(18,106199),(18,106895),(18,106967),(18,107704),
  (18,107872),(18,107995),(18,109227),(18,109325),(18,109440),(18,110043),(18,110107),(18,110829),
  (18,111472),(18,112183),(18,112667),(18,112885),(18,112989),(18,114096),(18,114637),(18,114805),
  (18,115759),(18,117458),(18,118327),(18,119355),(18,119419),(18,119427),(18,119692),(18,120972),
  (18,121539),(18,122237),(18,123223),(18,123433),(18,123815),(18,124099),(18,124632),(18,129815),
  (18,130041),(18,130091),(18,130372),(18,131725),(18,131753),(18,132216),(18,132601),(18,133661),
  (18,134264),(18,134328),(18,134575),(18,134683),(18,136535),(18,137565),(18,138551),(18,138583),
  (18,138647),(18,140503),(18,141464),(18,142112),(18,142151),(18,142211),(18,143381),(18,143576),
  (18,145342),(18,145720),(18,145735),(18,146115),(18,150031),(18,150697),(18,151759),(18,152535),
  (18,153188),(18,153595),(18,154617),(18,154717),(18,156242),(18,158485),(18,158549),(18,158752),
  (18,158904),(18,159383),(18,161109),(18,161343),(18,161367),(18,163872),(18,164912),(18,164943),
  (18,165900),(18,166432),(18,168512),(18,168859),(18,169175),(18,169941),(18,170288),(18,170296),
  (18,171581),(18,172554),(18,175319),(18,177768),(18,182087),(18,182706),(18,183125),(18,184167),
  (18,185883),(18,186985),(18,187488),(18,188765),(18,191550),(18,191887),(18,192733),(18,196618),
  (18,196932),(18,197243),(18,197251),(18,197315),(18,199564),(18,200708),(18,202640),(18,202680),
  (18,202947),(18,202987),(18,203059),(18,203319),(18,203591),(18,204416),(18,204684),(18,204879),
  (18,205817),(18,206927),(18,206991),(18,208356),(18,208923),(18,209551),(18,209687),(18,210496),
  (18,211561),(18,213296),(18,214487),(18,216688),(18,218091),(18,218383),(18,218556),(18,218888),
  (18,221438),(18,221728),(18,221931),(18,222003),(18,223360),(18,223416),(18,224027),(18,224640),
  (18,224769),(18,224861),(18,226901),(18,227208),(18,227280),(18,228274),(18,228857),(18,231148),
  (18,231567),(18,232407),(18,233052),(18,234238),(18,234325),(18,234717),(18,234808),(18,235975),
  (18,237339),(18,241913),(18,243863),(18,245949),(18,246005),(18,246152),(18,247995),(18,248861),
  (18,248983),(18,250411),(18,250966),(18,251477),(18,252511),(18,253297),(18,253650),(18,254223),
  (18,254359),(18,255369),(18,255844),(18,255864),(18,257365),(18,260343),(18,261903)]

private theorem jointRays_checked :
    jointRays.all (fun row => decide (Joint row.1 row.2 ∧ row.2<2^row.1)) = true := by
  decide +kernel

theorem callback_on_joint_ray {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j a t : ℕ} (row : (j,a) ∈ jointRays) (res : t % 2^j = a) :
    P (B t) ↔ P (9*B t-1) := by
  have checked := of_decide_eq_true (List.all_eq_true.mp jointRays_checked (j,a) row)
  have decomposition : t=a+2^j*(t/2^j) := by
    rw [←res]
    exact (Nat.mod_add_div t (2^j)).symm
  nth_rw 1 2 [decomposition]
  exact callback_of_joint inv checked.1 (t/2^j)

theorem jointRays_count : jointRays.length=567 ∧
    (jointRays.map (fun row => 2^(18-row.1))).sum=1786 := by decide +kernel

/-- The lower and upper bridge contacts merge at the given common clock,
    including equality of the shifted affine slopes. -/
def Direct (j t : ℕ) : Prop := Same j 566 (3^22) 182 (3^21) t

instance (j t : ℕ) : Decidable (Direct j t) := by unfold Direct; infer_instance

/-- Comparing V directly with W bypasses the intermediary U. -/
theorem callback_of_direct {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j t : ℕ} (merged : Direct j t) (z : ℕ) :
    let u := t+2^j*z
    P (B u) ↔ P (9*B u-1) := by
  intro u
  rw [iterate_invariant inv 29 (B u),iterate_invariant inv 29 (9*B u-1),
      at_lower_contact,at_upper_contact]
  exact same_labels inv (lift_same merged z)

/-- A finite direct test at the binary residue suffices for every lift. -/
theorem callback_of_direct_mod {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j t : ℕ} (merged : Direct j (t % 2^j)) : P (B t) ↔ P (9*B t-1) := by
  simpa only [Nat.mod_add_div] using callback_of_direct inv merged (t/2^j)

theorem callback_on_42_mod_128 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) : P (B (42+128*z)) ↔ P (9*B (42+128*z)-1) :=
  callback_of_direct inv (by decide +kernel : Direct 7 42) z

#print axioms callback_of_direct
#print axioms callback_on_42_mod_128

#print axioms callback_of_joint
#print axioms callback_on_joint_ray
#print axioms jointRays_count

#print axioms d33_short_merge
#print axioms dw_short_merge
#print axioms joint_labels
#print axioms joint_on_1824_mod_2048
end CollatzConjecture.Row314GuardedBridgeShortMergers
