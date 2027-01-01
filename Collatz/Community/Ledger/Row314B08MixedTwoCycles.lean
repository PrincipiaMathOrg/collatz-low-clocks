import Collatz.Community.Ledger.Row314B08PositiveFeeOnePaths

namespace CollatzConjecture.Row314B08MixedTwoCycles
open Axis36OddGate (Agree B N)
open Axis36ReturnPrice (buyer)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314B08GateFourInterior (buyer_price helpers35 live35)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem shift (e k x : ℕ) :
    3^e*(3^(k+1)*x) = 3^(e+1)*(3^k*x) := by
  simp only [pow_succ]
  ring

theorem one_hub (v R k : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 36750495627461354054044457602630966837248*(3^k*R) ≤ 7100*2^30*N v) :
    P (1+3^71*(3^k*R)) ↔ P (1+3^71*R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have small : 36750495627461354054044457602630966837248*(3^k*R) ≤ 7100*2^30*N v := by
      apply le_trans _ budget
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by decide)
    rw [shift 71 k R]
    exact (Row314B08PositiveFeeOnePaths.decrement v (3^k*R) inv below small).trans (ih small)

theorem two_hub (v R k : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 36750495627461354054044457602630966837248*(3^k*R) ≤ 7100*2^30*N v) :
    P (2+3^71*(3^k*R)) ↔ P (1+3^71*R) := by
  have b := (Nat.mul_le_mul_right (3^k*R) (by decide : 12250165209153784684681485867543655612416 ≤ 36750495627461354054044457602630966837248)).trans budget
  exact (Row314B08PositiveFeeOnePaths.«convert» v (3^k*R) inv below b).trans
    (one_hub v R k inv below budget)

private theorem walk {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (x h : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem physical {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {h a b c d : ℕ} (w : replay h a b = some (c,d)) (n : ℕ) :
    P (a+b*n) ↔ P (c+d*n) := by
  have f := walk inv (a+b*n) h
  rwa [replay_sound _ _ _ _ _ w n] at f

private theorem cheaper (v c : ℕ) (hc : Row314BatchRetainedShield.stock c = c)
    (room : c < 2^30*buyer v) : old c < old (buyer v) := by
  classical
  have cap : old c ≤ K*c := by
    by_cases h : Discounted c
    · rw [show old c = c from Row314CostlyTerminalLift.at_discount h]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rw [show old c = K*Row314BatchRetainedShield.stock c from Row314CostlyTerminalLift.at_retained h, hc]
  rw [show old (buyer v) = L*buyer v from buyer_price _ (live35 _) (Row314B08GateFourGraph.unmarked _)]
  calc
    old c ≤ K*c := cap
    _ < K*(2^30*buyer v) := Nat.mul_lt_mul_of_pos_left room (Nat.succ_pos _)
    _ = L*buyer v := by change _ = (K*2^30)*buyer v; exact (Nat.mul_assoc _ _ _).symm

def row (n : ℕ) := 76823639046011012548489186732529113836832249461259748+191561942608236107294793378393788647952342390272950272*n
def cofactor (n : ℕ) := 9174465565348+22876792454961*n

theorem source_lower_word : replay 177 89289155417895239942762450805386224468206648891753715045286291 222645064437218304346815953433850897657036012604925713552769024 = some (1860174232807014078323358578912369086671252396613,4638397686588101979328150167890591454318967698009) := by decide +kernel
private theorem source_lower (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (N (row n)) ↔ P (1860174232807014078323358578912369086671252396613+4638397686588101979328150167890591454318967698009*n) := by
  rw [show N (row n) = 89289155417895239942762450805386224468206648891753715045286291+222645064437218304346815953433850897657036012604925713552769024*n by unfold N row; omega]
  exact physical inv source_lower_word n

theorem source_upper_word : replay 177 803602398761057159484862057248476020213859840025783435407576621 2003805579934964739121343580904658078913324113444331421974921216 = some (2474551582721403695322289983916783954441665045935370529585381175085657573072229921150307,6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681) := by decide +kernel
private theorem source_upper (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (9*N (row n)+2) ↔ P (2474551582721403695322289983916783954441665045935370529585381175085657573072229921150307+6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681*n) := by
  rw [show 9*N (row n)+2 = 803602398761057159484862057248476020213859840025783435407576621+2003805579934964739121343580904658078913324113444331421974921216*n by unfold N row; omega]
  exact physical inv source_upper_word n

def wallet2 (n : ℕ) := 11485200178+19327352832*(256657426262456164703263046902300354381352458642892+639982637768824896219887717344863965903385866010624*n)

theorem wallet2_price (n : ℕ) : old (wallet2 n) < old (buyer (row n)) := by
  exact cheaper _ _ (Row314Shared54Coupons.wallet2 _) (by unfold wallet2 buyer B row; omega)
private theorem wallet2_link (n : ℕ) {P : ℕ → Prop} (below : Below old P (buyer (row n))) :
    P (wallet2 n) ↔ P (9*wallet2 n-1) := by
  exact below _ (by unfold wallet2; omega) (by unfold wallet2; omega) (wallet2_price n)

theorem wallet2_lower_word : replay 176 4960508634327513330153469489188123581567036049541873058070322 12369170246512128019267552968547272092057556255829206308487168 = some (68895341955815336234198465885643299506342681357,171792506910670443678820376588540424234035840667) := by decide +kernel
private theorem wallet2_lower (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (wallet2 n) ↔ P (68895341955815336234198465885643299506342681357+171792506910670443678820376588540424234035840667*n) := by
  rw [show wallet2 n = 4960508634327513330153469489188123581567036049541873058070322+12369170246512128019267552968547272092057556255829206308487168*n by unfold wallet2; omega]
  exact physical inv wallet2_lower_word n

theorem wallet2_upper_word : replay 176 44644577708947619971381225402693112234103324445876857522632897 111322532218609152173407976716925448828518006302462856776384512 = some (236564820967203022592074703188852155095021894733946923071731498117144178145035,589881151426658740854227725580736348849310352832644300781946246613899173590427) := by decide +kernel
private theorem wallet2_upper (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (9*wallet2 n-1) ↔ P (236564820967203022592074703188852155095021894733946923071731498117144178145035+589881151426658740854227725580736348849310352832644300781946246613899173590427*n) := by
  rw [show 9*wallet2 n-1 = 44644577708947619971381225402693112234103324445876857522632897+111322532218609152173407976716925448828518006302462856776384512*n by unfold wallet2; omega]
  exact physical inv wallet2_upper_word n

def wallet35 (n : ℕ) := 975999538+1207959552*(439369611522608001948348329800604264051927867534097093309092593659+1095580700829441971114594602859621804645859959025688204964788174848*n)

theorem wallet35_price (n : ℕ) : old (wallet35 n) < old (buyer (row n)) := by
  exact cheaper _ _ (Row314Shared54Coupons.wallet35 _) (by unfold wallet35 buyer B row; omega)
private theorem wallet35_link (n : ℕ) {P : ℕ → Prop} (below : Below old P (buyer (row n))) :
    P (wallet35 n) ↔ P (9*wallet35 n-1) := by
  exact below _ (by unfold wallet35; omega) (by unfold wallet35; omega) (wallet35_price n)

theorem wallet35_lower_word : replay 202 530740719097263599905141975605886176133456491602803269558153686963819680306 1323417172553778751837582637131926674029444514759408680560949699464287748096 = some (2474551582721403695322289983916783954441665045935370529585381175085657573072229921150307,6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681) := by decide +kernel
private theorem wallet35_lower (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (wallet35 n) ↔ P (2474551582721403695322289983916783954441665045935370529585381175085657573072229921150307+6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681*n) := by
  rw [show wallet35 n = 530740719097263599905141975605886176133456491602803269558153686963819680306+1323417172553778751837582637131926674029444514759408680560949699464287748096*n by unfold wallet35; omega]
  exact physical inv wallet35_lower_word n

theorem wallet35_upper_word : replay 202 4776666471875372399146277780452975585201108424425229426023383182674377122753 11910754552984008766538243734187340066265000632834678125048547295178589732864 = some (236564820967203022592074703188852155095021894733946923071731498117144178145035,589881151426658740854227725580736348849310352832644300781946246613899173590427) := by decide +kernel
private theorem wallet35_upper (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (9*wallet35 n-1) ↔ P (236564820967203022592074703188852155095021894733946923071731498117144178145035+589881151426658740854227725580736348849310352832644300781946246613899173590427*n) := by
  rw [show 9*wallet35 n-1 = 4776666471875372399146277780452975585201108424425229426023383182674377122753+11910754552984008766538243734187340066265000632834678125048547295178589732864*n by unfold wallet35; omega]
  exact physical inv wallet35_upper_word n

theorem original (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below old P (buyer (row n))) : Agree P (buyer (row n)) := by
  apply (Axis36OddGate.gate35 inv (row n) (helpers35 Row314B08GateFourGraph.unmarked (row n) below)).mpr
  have budget : 36750495627461354054044457602630966837248*(3^3*cofactor n) ≤ 7100*2^30*N (row n) := by unfold cofactor N row; omega
  have chain := one_hub (row n) (cofactor n) 3 inv below budget
  rw [show 1+3^71*(3^3*cofactor n) = 1860174232807014078323358578912369086671252396613+4638397686588101979328150167890591454318967698009*n by unfold cofactor; omega,
      show 1+3^71*cofactor n = 68895341955815336234198465885643299506342681357+171792506910670443678820376588540424234035840667*n by unfold cofactor; omega] at chain
  exact (source_lower n inv).trans (chain.trans ((wallet2_lower n inv).symm.trans
    ((wallet2_link n below).trans ((wallet2_upper n inv).trans
    ((wallet35_upper n inv).symm.trans ((wallet35_link n below).symm.trans
    ((wallet35_lower n inv).trans (source_upper n inv).symm)))))))

#print axioms one_hub
#print axioms two_hub
#print axioms wallet2_price
#print axioms wallet35_price
#print axioms original
end CollatzConjecture.Row314B08MixedTwoCycles
