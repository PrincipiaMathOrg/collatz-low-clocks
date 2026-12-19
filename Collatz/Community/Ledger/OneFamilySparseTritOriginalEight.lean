import Collatz.Community.Ledger.OneFamilySparseVariableClockBuyers
namespace CollatzConjecture.OneFamilySparseTritOriginalEight
open OneFamilySparseVariableClockBuyers
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
private theorem at_address (c : Chart) (a s r m : ℕ)
    (checked : good c = true) (hb : a + s*r = c.base) (hd : s*m = period c)
    (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (a+s*(r+m*j))) :
    TriplingOneFamilySparseRequests.Q P (a+s*(r+m*j)) := by
  have address : a+s*(r+m*j) = c.base+period c*j := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, hb, hd]
  rw [address] at prior ⊢
  exact original c checked j inv prior

private def receipt18713_1538 : Chart := ⟨22851665294956426,39,10,⟨39,0,66271123741,94143178827,66271123741,94143178827⟩,⟨39,37,96748739583,137438953472,596440113646,847288609443⟩⟩

private theorem receipt18713_1538_checked : good receipt18713_1538 = true := by decide +kernel

private theorem receipt18713_1538_base : 22505367443338+14843406974976*1538 = receipt18713_1538.base := by decide +kernel

private theorem receipt18713_1538_stride : 14843406974976*2187 = period receipt18713_1538 := by decide +kernel

theorem original18713_1538 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (22505367443338+14843406974976*(1538+2187*j))) : TriplingOneFamilySparseRequests.Q P (22505367443338+14843406974976*(1538+2187*j)) := by
  exact at_address receipt18713_1538 22505367443338 14843406974976 1538 2187 receipt18713_1538_checked receipt18713_1538_base receipt18713_1538_stride j inv below
#print axioms original18713_1538

private def receipt18713_895 : Chart := ⟨13307354610046858,39,12,⟨39,0,38592082138,847288609443,38592082138,847288609443⟩,⟨39,40,50080270847,1099511627776,347328739219,7625597484987⟩⟩

private theorem receipt18713_895_checked : good receipt18713_895 = true := by decide +kernel

private theorem receipt18713_895_base : 22505367443338+14843406974976*895 = receipt18713_895.base := by decide +kernel

private theorem receipt18713_895_stride : 14843406974976*19683 = period receipt18713_895 := by decide +kernel

theorem original18713_895 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (22505367443338+14843406974976*(895+19683*j))) : TriplingOneFamilySparseRequests.Q P (22505367443338+14843406974976*(895+19683*j)) := by
  exact at_address receipt18713_895 22505367443338 14843406974976 895 19683 receipt18713_895_checked receipt18713_895_base receipt18713_895_stride j inv below
#print axioms original18713_895

private def receipt18714_714 : Chart := ⟨10625645749901194,39,12,⟨39,0,30814974544,847288609443,30814974544,847288609443⟩,⟨39,40,39988054175,1099511627776,277334770873,7625597484987⟩⟩

private theorem receipt18714_714_checked : good receipt18714_714 = true := by decide +kernel

private theorem receipt18714_714_base : 27453169768330+14843406974976*714 = receipt18714_714.base := by decide +kernel

private theorem receipt18714_714_stride : 14843406974976*19683 = period receipt18714_714 := by decide +kernel

theorem original18714_714 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (27453169768330+14843406974976*(714+19683*j))) : TriplingOneFamilySparseRequests.Q P (27453169768330+14843406974976*(714+19683*j)) := by
  exact at_address receipt18714_714 27453169768330 14843406974976 714 19683 receipt18714_714_checked receipt18714_714_base receipt18714_714_stride j inv below
#print axioms original18714_714

private def receipt18714_1451 : Chart := ⟨21565236690458506,39,12,⟨39,0,62540407921,847288609443,62540407921,847288609443⟩,⟨39,40,81157594879,1099511627776,562863671266,7625597484987⟩⟩

private theorem receipt18714_1451_checked : good receipt18714_1451 = true := by decide +kernel

private theorem receipt18714_1451_base : 27453169768330+14843406974976*1451 = receipt18714_1451.base := by decide +kernel

private theorem receipt18714_1451_stride : 14843406974976*19683 = period receipt18714_1451 := by decide +kernel

theorem original18714_1451 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (27453169768330+14843406974976*(1451+19683*j))) : TriplingOneFamilySparseRequests.Q P (27453169768330+14843406974976*(1451+19683*j)) := by
  exact at_address receipt18714_1451 27453169768330 14843406974976 1451 19683 receipt18714_1451_checked receipt18714_1451_base receipt18714_1451_stride j inv below
#print axioms original18714_1451

private def receipt18715_393 : Chart := ⟨7812473120652682,41,8,⟨41,36,37210758271,68719476736,1376389335188,2541865828329⟩,⟨41,0,16992460928,31381059609,16992460928,31381059609⟩⟩

private theorem receipt18715_393_checked : good receipt18715_393 = true := by decide +kernel

private theorem receipt18715_393_base : 34527865765258+19791209299968*393 = receipt18715_393.base := by decide +kernel

private theorem receipt18715_393_stride : 19791209299968*729 = period receipt18715_393 := by decide +kernel

theorem original18715_393 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (34527865765258+19791209299968*(393+729*j))) : TriplingOneFamilySparseRequests.Q P (34527865765258+19791209299968*(393+729*j)) := by
  exact at_address receipt18715_393 34527865765258 19791209299968 393 729 receipt18715_393_checked receipt18715_393_base receipt18715_393_stride j inv below
#print axioms original18715_393

private def receipt18715_210 : Chart := ⟨4190681818758538,41,10,⟨41,39,17742391143,549755813888,738307789805,22876792454961⟩,⟨41,0,9114910985,282429536481,9114910985,282429536481⟩⟩

private theorem receipt18715_210_checked : good receipt18715_210 = true := by decide +kernel

private theorem receipt18715_210_base : 34527865765258+19791209299968*210 = receipt18715_210.base := by decide +kernel

private theorem receipt18715_210_stride : 19791209299968*6561 = period receipt18715_210 := by decide +kernel

theorem original18715_210 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (34527865765258+19791209299968*(210+6561*j))) : TriplingOneFamilySparseRequests.Q P (34527865765258+19791209299968*(210+6561*j)) := by
  exact at_address receipt18715_210 34527865765258 19791209299968 210 6561 receipt18715_210_checked receipt18715_210_base receipt18715_210_stride j inv below
#print axioms original18715_210

private def receipt18806_2166 : Chart := ⟨343234794850286986,44,10,⟨44,42,1453177847423,4398046511104,7558821383939,22876792454961⟩,⟨44,0,93318782518,282429536481,93318782518,282429536481⟩⟩

private theorem receipt18806_2166_checked : good receipt18806_2166 = true := by decide +kernel

private theorem receipt18806_2166_base : 292720100441482+158329674399744*2166 = receipt18806_2166.base := by decide +kernel

private theorem receipt18806_2166_stride : 158329674399744*6561 = period receipt18806_2166 := by decide +kernel

theorem original18806_2166 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (292720100441482+158329674399744*(2166+6561*j))) : TriplingOneFamilySparseRequests.Q P (292720100441482+158329674399744*(2166+6561*j)) := by
  exact at_address receipt18806_2166 292720100441482 158329674399744 2166 6561 receipt18806_2166_checked receipt18806_2166_base receipt18806_2166_stride j inv below
#print axioms original18806_2166

private def receipt18806_2727 : Chart := ⟨432057742188543370,44,10,⟨44,42,1829233950567,4398046511104,9514907432900,22876792454961⟩,⟨44,0,117467992999,282429536481,117467992999,282429536481⟩⟩

private theorem receipt18806_2727_checked : good receipt18806_2727 = true := by decide +kernel

private theorem receipt18806_2727_base : 292720100441482+158329674399744*2727 = receipt18806_2727.base := by decide +kernel

private theorem receipt18806_2727_stride : 158329674399744*6561 = period receipt18806_2727 := by decide +kernel

theorem original18806_2727 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (292720100441482+158329674399744*(2727+6561*j))) : TriplingOneFamilySparseRequests.Q P (292720100441482+158329674399744*(2727+6561*j)) := by
  exact at_address receipt18806_2727 292720100441482 158329674399744 2727 6561 receipt18806_2727_checked receipt18806_2727_base receipt18806_2727_stride j inv below
#print axioms original18806_2727

end CollatzConjecture.OneFamilySparseTritOriginalEight
