import Collatz.Community.Ledger.OneFamilySparseVariableClockBuyers
namespace CollatzConjecture.OneFamilySparseThreeAffineComparisons
open Function TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private replay result move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 4096

theorem word39 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (515134887818+549755813888*j)) :
    Q P (515134887818+549755813888*j) ↔ (P (9*(1493923+1594323*j)-23) ↔ P 1) := by
  have low := move (k := 0) inv (result 39 515134887818 549755813888 1493923 1594323 j (by decide +kernel))
  have high := move (k := 0) inv (result 39 4636213990361 4947802324992 13445284 14348907 j (by decide +kernel))
  change P (515134887818+549755813888*j) ↔ P (1493923+1594323*j) at low
  change P (4636213990361+4947802324992*j) ↔ P (13445284+14348907*j) at high
  have paid : P (1493923+1594323*j) ↔ P 1 := OneFamilySparseVariableClockBuyers.label 515134887818 549755813888 1493923 1594323
    ⟨0,0,1493923,1594323,1493923,1594323⟩ (by decide +kernel) j inv below
  change (P (515134887818+549755813888*j) ↔ P (9*(515134887818+549755813888*j)-1)) ↔ _
  rw [show 9*(515134887818+549755813888*j)-1=4636213990361+4947802324992*j by omega, show (9*(1493923+1594323*j)-23)=13445284+14348907*j by omega]
  exact ⟨fun q => high.symm.trans (q.symm.trans (low.trans paid)),
    fun q => (low.trans paid).trans (high.trans q).symm⟩
#print axioms word39

theorem selected39 (b : ℕ) (hit : HeightOneSparseJacobiOriginal.Accepts b 515134887818 549755813888)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P b) :
    ∃ j, b = 515134887818+549755813888*j ∧ (Q P b ↔ (P (9*(1493923+1594323*j)-23) ↔ P 1)) := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership b 515134887818 39 0).mp hit
  exact ⟨j,rfl,word39 j inv below⟩
#print axioms selected39

theorem original18713 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (22505367443338+14843406974976*t)) :
    Q P (22505367443338+14843406974976*t) ↔ (P (9*(65266843+43046721*t)-23) ↔ P 1) := by
  rw [show (22505367443338+14843406974976*t) = 515134887818+549755813888*(40+27*t) by omega] at below ⊢
  rw [show (65266843+43046721*t) = 1493923+1594323*(40+27*t) by omega]
  exact word39 _ inv below
#print axioms original18713

theorem original18714 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (27453169768330+14843406974976*t)) :
    Q P (27453169768330+14843406974976*t) ↔ (P (9*(79615750+43046721*t)-23) ↔ P 1) := by
  rw [show (27453169768330+14843406974976*t) = 515134887818+549755813888*(49+27*t) by omega] at below ⊢
  rw [show (79615750+43046721*t) = 1493923+1594323*(49+27*t) by omega]
  exact word39 _ inv below
#print axioms original18714

theorem word41 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (1542516931978+2199023255552*j)) :
    Q P (1542516931978+2199023255552*j) ↔ (P (81*(3355040+4782969*j)+20) ↔ P 1) := by
  have low := move (k := 0) inv (result 41 1542516931978 2199023255552 271758260 387420489 j (by decide +kernel))
  have high := move (k := 0) inv (result 41 13882652387801 19791209299968 3355040 4782969 j (by decide +kernel))
  change P (1542516931978+2199023255552*j) ↔ P (271758260+387420489*j) at low
  change P (13882652387801+19791209299968*j) ↔ P (3355040+4782969*j) at high
  have paid : P (3355040+4782969*j) ↔ P 1 := OneFamilySparseVariableClockBuyers.label 1542516931978 2199023255552 3355040 4782969
    ⟨0,0,3355040,4782969,3355040,4782969⟩ (by decide +kernel) j inv below
  change (P (1542516931978+2199023255552*j) ↔ P (9*(1542516931978+2199023255552*j)-1)) ↔ _
  rw [show 9*(1542516931978+2199023255552*j)-1=13882652387801+19791209299968*j by omega, show (81*(3355040+4782969*j)+20)=271758260+387420489*j by omega]
  exact ⟨fun q => low.symm.trans (q.trans (high.trans paid)),
    fun q => (low.trans q).trans (high.trans paid).symm⟩
#print axioms word41

theorem selected41 (b : ℕ) (hit : HeightOneSparseJacobiOriginal.Accepts b 1542516931978 2199023255552)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P b) :
    ∃ j, b = 1542516931978+2199023255552*j ∧ (Q P b ↔ (P (81*(3355040+4782969*j)+20) ↔ P 1)) := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership b 1542516931978 41 0).mp hit
  exact ⟨j,rfl,word41 j inv below⟩
#print axioms selected41

theorem original18715 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (34527865765258+19791209299968*t)) :
    Q P (34527865765258+19791209299968*t) ↔ (P (81*(75099575+43046721*t)+20) ↔ P 1) := by
  rw [show (34527865765258+19791209299968*t) = 1542516931978+2199023255552*(15+9*t) by omega] at below ⊢
  rw [show (75099575+43046721*t) = 3355040+4782969*(15+9*t) by omega]
  exact word41 _ inv below
#print axioms original18715

theorem word44 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (11245123730826+17592186044416*j)) :
    Q P (11245123730826+17592186044416*j) ↔ (P (81*(3057328+4782969*j)-19) ↔ P 1) := by
  have low := move (k := 0) inv (result 44 11245123730826 17592186044416 247643549 387420489 j (by decide +kernel))
  have high := move (k := 0) inv (result 44 101206113577433 158329674399744 3057328 4782969 j (by decide +kernel))
  change P (11245123730826+17592186044416*j) ↔ P (247643549+387420489*j) at low
  change P (101206113577433+158329674399744*j) ↔ P (3057328+4782969*j) at high
  have paid : P (3057328+4782969*j) ↔ P 1 := OneFamilySparseVariableClockBuyers.label 11245123730826 17592186044416 3057328 4782969
    ⟨0,0,3057328,4782969,3057328,4782969⟩ (by decide +kernel) j inv below
  change (P (11245123730826+17592186044416*j) ↔ P (9*(11245123730826+17592186044416*j)-1)) ↔ _
  rw [show 9*(11245123730826+17592186044416*j)-1=101206113577433+158329674399744*j by omega, show (81*(3057328+4782969*j)-19)=247643549+387420489*j by omega]
  exact ⟨fun q => low.symm.trans (q.trans (high.trans paid)),
    fun q => (low.trans q).trans (high.trans paid).symm⟩
#print axioms word44

theorem selected44 (b : ℕ) (hit : HeightOneSparseJacobiOriginal.Accepts b 11245123730826 17592186044416)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P b) :
    ∃ j, b = 11245123730826+17592186044416*j ∧ (Q P b ↔ (P (81*(3057328+4782969*j)-19) ↔ P 1)) := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership b 11245123730826 44 0).mp hit
  exact ⟨j,rfl,word44 j inv below⟩
#print axioms selected44

theorem original18806 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (292720100441482+158329674399744*t)) :
    Q P (292720100441482+158329674399744*t) ↔ (P (81*(79584832+43046721*t)-19) ↔ P 1) := by
  rw [show (292720100441482+158329674399744*t) = 11245123730826+17592186044416*(16+9*t) by omega] at below ⊢
  rw [show (79584832+43046721*t) = 3057328+4782969*(16+9*t) by omega]
  exact word44 _ inv below
#print axioms original18806

end CollatzConjecture.OneFamilySparseThreeAffineComparisons
