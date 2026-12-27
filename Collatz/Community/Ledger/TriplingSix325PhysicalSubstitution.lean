import Collatz.Community.Ledger.TriplingJoint224225Seven325Ordinary

/-! Physical 325 comparisons inside Six interval leaves. Every purchase retains
the original caller and its original wallet. -/
namespace CollatzConjecture.TriplingSix325PhysicalSubstitution
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def marks := TriplingJoint224225Seven.marks ++ [(576,460)]
def Gate (P : ℕ → Prop) (c : ℕ) := P c ↔ P (9*c-1)

structure Packet where
  base : ℕ
  step : ℕ
  factor : ℕ
  word : String
deriving DecidableEq

private def accepts (p : Packet) : Bool :=
  decide (0<p.base) && decide (
    follow (pay marks (p.factor*p.base) (p.factor*p.step)) (p.base,p.step) (digits p.word)=
      some (9*p.base-1,9*p.step))

private def high : Packet := ⟨1973423116,2754990144,1,
  "DIDIDIIIIIIIIIIIIDDDGOOOHHOOHHHOOOOHHIDIIDGOHHHOHHHHIDDIDDDDIIDDIIIRHHHOOOODDDGOOOHHIDIIIIDDDIIDDIIIRHHHOOOOOOOOOOOOOOHOHHO"⟩
private def twelveA : Packet := ⟨442873036,918330048,1,
  "HHOOHHIDDDDDIIIDDIDIIDIIDIIDIDDIRHOOOOOOOOOOOOOOHHHHO"⟩
private def twelveB : Packet := ⟨748983052,918330048,1,
  "HHOOHHIDDDIDIIIDDDIIDIIDIIDIDDIRHOOOOOOOOOOOOOHOHHO"⟩
private def thirteenA : Packet := ⟨136763020,2754990144,1,
  "DIDIDIIIIIIIIIDDDGOOOHHIDIIIIDIDROOHODDIRHOOOOOOOOOOOOOOHOHHO"⟩
private def thirteenB : Packet := ⟨6565073356,8264970432,1,
  "DIDDDIIIIIIIIIIIIIDGOHHIDIIGHOHOOOOHODDIIIRHHHOODDDGOOOHHIDIIIIDDDIIIDIRHOHHOOOOOOOOOOOOOOHOHHO"⟩
private def thirteenC : Packet := ⟨17585033932,24794911296,1,
  "DIDIDIIIIIIIIIIDDDGOOOHHIDIIIIDIDIRHOHOOOOOOOOOOOOOOOHOHHO"⟩
private def thirteenD : Packet := ⟨20340024076,24794911296,2,
  "DIDIDIIIIIIIIIIIIDDIDGOHOOOHHHOOOOHODDIIIRHHHOOOOHHHGHOHODDDDDDDDIIIIDDDIIDDIIIRHHHOOOOOOOOOOOOHOHHO"⟩

def packets : List Packet := [high,twelveA,twelveB,thirteenA,thirteenB,thirteenC,thirteenD]

/-- The first six physical witnesses use the original gate as a raw budget.
The final witness replaces its own newly charged 460 helper and fits twice
the original gate. All inner gates pass the actual Six permit test. -/
theorem packets_checked : packets.all accepts=true := by decide +kernel

private theorem use_packet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {V : ℕ → ℕ}
    (pricesV : Prices marks V) {B : ℕ} (below : TriplingAgreementBelowWith V P B)
    (p : Packet) (mem : p∈packets) (i : ℕ)
    (funds : p.factor*(p.base+p.step*i) ≤ V B) : Gate P (p.base+p.step*i) := by
  have chk := List.all_eq_true.mp packets_checked p mem
  obtain ⟨pos,word⟩ := Bool.and_eq_true_iff.mp chk
  have pos' : 0<p.base := of_decide_eq_true pos
  have check := of_decide_eq_true word
  have wallet : p.factor*p.base+(p.factor*p.step)*i ≤ V B := by
    rwa [Nat.mul_add,←Nat.mul_assoc] at funds
  have lab := g_label hp pricesV wallet below check
  change P (p.base+p.step*i) ↔ P (9*p.base-1+9*p.step*i) at lab
  unfold Gate
  rwa [Nat.mul_add,←Nat.mul_assoc,show 9*p.base+(9*p.step)*i-1=9*p.base-1+(9*p.step)*i by omega]

private theorem twelfth_index {k Q : ℕ} (eq : 1635+2048*k=531441*Q) :
    ∃ j, k=237435+531441*j ∧ Q=915+2048*j := by
  have idq : k+531441*(751*k+600)=237435+531441*(194879*Q) := calc
    k+531441*(751*k+600)=194879*(1635+2048*k)+237435 := by ring
    _=194879*(531441*Q)+237435 := by rw [eq]
    _=237435+531441*(194879*Q) := by ring
  have le : 751*k+600≤194879*Q := by clear * - idq; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  have hk : k=237435+531441*j := by clear * - hj idq; omega
  exact ⟨j,hk,by clear * - hk eq; omega⟩

private def tableRow (r : ℕ) : Bool := decide (
    (915+2048*r)%81=12 ∨ (915+2048*r)%81=30 ∨ (915+2048*r)%81=57 ∨ (915+2048*r)%81=66 ∨
    r%9=6 ∨ r%3=1 ∨ r%3=2 ∨ r%9=0 ∨ r%27=21 ∨ r=57 ∨ r=66)

private theorem rowTable : (List.range 81).all tableRow=true := by decide +kernel

private theorem residue_test (r : Fin 81)
    (h12 : (915+2048*r.val)%81≠12) (h30 : (915+2048*r.val)%81≠30)
    (h57 : (915+2048*r.val)%81≠57) (h66 : (915+2048*r.val)%81≠66) :
    r.val%9=6 ∨ r.val%3=1 ∨ r.val%3=2 ∨ r.val%9=0 ∨ r.val%27=21 ∨
    r.val=57 ∨ r.val=66 := by
  have ok := List.all_eq_true.mp rowTable r.val (List.mem_range.mpr r.isLt)
  unfold tableRow at ok
  exact ((((of_decide_eq_true ok).resolve_left h12).resolve_left h30).resolve_left h57).resolve_left h66

/-- The original leaf can substitute Q(c) on the positive 325 ternary
families. Its wallet covers c. Only Q mod 81 = 3 uses the second allowance.
The caller's Below, its parent B, and its price function V are fixed. -/
theorem ternary_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {V : ℕ → ℕ}
    (pricesV : Prices marks V) {B k Q : ℕ} (below : TriplingAgreementBelowWith V P B)
    (eq : 1635+2048*k=3^12*Q)
    (h12 : Q%81≠12) (h30 : Q%81≠30) (h57 : Q%81≠57) (h66 : Q%81≠66)
    (funds : 460+576*k ≤ V B) (extra : Q%81=3 → 2*(460+576*k) ≤ V B) :
    Gate P (460+576*k) := by
  obtain ⟨j,hk,hq⟩ := twelfth_index eq
  have ej := (Nat.mod_add_div j 81).symm
  have eq' : Q=(915+2048*(j%81))+81*(2048*(j/81)) := by
    calc Q=915+2048*((j%81)+81*(j/81)) := by rw [←ej,hq]
         _=_ := by ring
  have cut : Q%81=(915+2048*(j%81))%81 := by rw [eq']; simp
  have cases := residue_test ⟨j%81,Nat.mod_lt _ (by decide)⟩
    (cut ▸ h12) (cut ▸ h30) (cut ▸ h57) (cut ▸ h66)
  change (j%81)%9=6 ∨ (j%81)%3=1 ∨ (j%81)%3=2 ∨ (j%81)%9=0 ∨
    (j%81)%27=21 ∨ j%81=57 ∨ j%81=66 at cases
  simp only [Nat.mod_mod_of_dvd j (by decide : 3∣81),Nat.mod_mod_of_dvd j (by decide : 9∣81),
    Nat.mod_mod_of_dvd j (by decide : 27∣81)] at cases
  have applyAt (p : Packet) (mem : p∈packets) (i : ℕ) (same : 460+576*k=p.base+p.step*i)
      (allow : p.factor*(460+576*k) ≤ V B) : Gate P (460+576*k) := by
    rw [same] at allow ⊢
    exact use_packet hp pricesV below p mem i allow
  rcases cases with h|h|h|h|h|h|h
  · have lift : j=6+9*(j/9) := by clear * - h; omega
    apply applyAt high (by decide +kernel) (j/9)
    · change 460+576*k=1973423116+2754990144*(j/9)
      clear * - lift hk
      omega
    · simpa [high] using funds
  · have lift : j=1+3*(j/3) := by clear * - h; omega
    apply applyAt twelveA (by decide +kernel) (j/3)
    · change 460+576*k=442873036+918330048*(j/3)
      clear * - lift hk
      omega
    · simpa [twelveA] using funds
  · have lift : j=2+3*(j/3) := by clear * - h; omega
    apply applyAt twelveB (by decide +kernel) (j/3)
    · change 460+576*k=748983052+918330048*(j/3)
      clear * - lift hk
      omega
    · simpa [twelveB] using funds
  · have lift : j=0+9*(j/9) := by clear * - h; omega
    apply applyAt thirteenA (by decide +kernel) (j/9)
    · change 460+576*k=136763020+2754990144*(j/9)
      clear * - lift hk
      omega
    · simpa [thirteenA] using funds
  · have lift : j=21+27*(j/27) := by clear * - h; omega
    apply applyAt thirteenB (by decide +kernel) (j/27)
    · change 460+576*k=6565073356+8264970432*(j/27)
      clear * - lift hk
      omega
    · simpa [thirteenB] using funds
  · have lift : j=57+81*(j/81) := by clear * - h; omega
    apply applyAt thirteenC (by decide +kernel) (j/81)
    · change 460+576*k=17585033932+24794911296*(j/81)
      clear * - lift hk
      omega
    · simpa [thirteenC] using funds
  · have lift : j=66+81*(j/81) := by clear * - h; omega
    apply applyAt thirteenD (by decide +kernel) (j/81)
    · change 460+576*k=20340024076+24794911296*(j/81)
      clear * - lift hk
      omega
    · apply extra
      rw [cut,h]

/-- Physical specialization with every nested purchase financed by the
literal original leaf wallet 38*n, before the caller uses its Below. -/
theorem ternary_at_leaf {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n k Q : ℕ}
    (below : TriplingAgreementBelowWith (rank marks) P B)
    (eq : 1635+2048*k=3^12*Q)
    (h12 : Q%81≠12) (h30 : Q%81≠30) (h57 : Q%81≠57) (h66 : Q%81≠66)
    (raw : 460+576*k ≤ 38*n) (extra : Q%81=3 → 2*(460+576*k) ≤ 38*n)
    (wallet : 38*n ≤ rank marks B) : Gate P (460+576*k) :=
  ternary_gate hp (prices marks) below eq h12 h30 h57 h66 (raw.trans wallet) (fun h => (extra h).trans wallet)

private theorem native {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (i : ℕ) (x y : Form) (w : String) (proof : follow (fun _ => false) x (digits w)=some y) :
    P (value x i) ↔ P (value y i) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) (digits w) x y proof

/-- A rank-independent one-price equivalence. On this physical 460
progression the sole other gate is (16c-34)/9, which is 46 modulo 576. -/
theorem one_gate_equivalence {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ) :
    Gate P (8806348+10616832*i) ↔ Gate P (15655726+18874368*i) := by
  have l := native hp i (8806348,10616832) (15655726,18874368) "HHOOHHIDDDDDIIID" (by decide +kernel)
  have r := native hp i (140901533,169869312) (79257131,95551488) "OHHOOHOOHHOOHHOHHHHHODDIDDIIDDDDIDIDII" (by decide +kernel)
  change P (8806348+10616832*i) ↔ P (15655726+18874368*i) at l
  change P (140901533+169869312*i) ↔ P (79257131+95551488*i) at r
  unfold Gate
  rw [show 9*(8806348+10616832*i)-1=79257131+95551488*i by omega,
      show 9*(15655726+18874368*i)-1=140901533+169869312*i by omega]
  exact ⟨fun h => l.symm.trans (h.trans r.symm),fun h => l.trans (h.trans r)⟩

def group34 : NCover := .word (digits "DDDDDIIIDGOHHOOHOOHHOOHHOHHHHHOH")

/-- A complete previously failing Seven leaf. All gates pass the original
38n wallet and the literal Six mask. -/
theorem group34_checked : gSafe marks 38 38 group34 825595 1990656=true := by decide +kernel

theorem group34_descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith (rank marks) P B) (i : ℕ)
    (wallet : 38*(825595+1990656*i) ≤ rank marks B) :
    ∃ y, 0<y ∧ y<825595+1990656*i ∧ (P (825595+1990656*i) ↔ P y) := by
  obtain ⟨y,pos,lt,lab⟩ := gSafe_sound hp (prices marks) below group34 825595 1990656 i group34_checked wallet
  exact ⟨y,pos,by omega,lab⟩

#print axioms packets_checked
#print axioms ternary_gate
#print axioms ternary_at_leaf
#print axioms one_gate_equivalence
#print axioms group34_checked
#print axioms group34_descent
/-- On the final internal phase, the exact largest Six helper is the one in 568 modulo 576. The premise is its strict price at the original caller. -/
theorem exceptional_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {V : ℕ → ℕ}
    (pricesV : Prices marks V) {B : ℕ} (below : TriplingAgreementBelowWith V P B) (i : ℕ)
    (fee : 40132509688+48922361856*i < V B) : Gate P (20340024076+24794911296*i) := by
  have check : follow (pay marks 40132509689 48922361856) (20340024076,24794911296) (digits
      "DIDIDIIIIIIIIIIIIDDIDGOHOOOHHHOOOOHODDIIIRHHHOOOOHHHGHOHODDDDDDDDIIIIDDDIIDDIIIRHHHOOOOOOOOOOOOHOHHO")=some (183060216683,223154201664) := by decide +kernel
  have bound : 40132509689+48922361856*i ≤ V B := by omega
  have lab := g_label hp pricesV bound below check
  change P (20340024076+24794911296*i) ↔ P (183060216683+223154201664*i) at lab
  unfold Gate
  rwa [show 9*(20340024076+24794911296*i)-1=183060216683+223154201664*i by omega]

/-- This physical 325 ray has four Six-free helpers. The largest is (9c+220)/4. The premise is its strict price at the original caller. -/
theorem group46_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {V : ℕ → ℕ}
    (pricesV : Prices marks V) {B : ℕ} (below : TriplingAgreementBelowWith V P B) (i : ℕ)
    (fee : 8623378+21233664*i < V B) : Gate P (3832588+9437184*i) := by
  have check : follow (pay marks 8623379 21233664) (3832588,9437184) (digits
      "HHOOHHHOOOHOOHOOOHOODDDDIDIDIDIDIIDIDIRHOHOOOHOOOHHHOHHHHIDDDDDDDDIIDDIDIIIDIDROOHODDIRHOOOOHHHOHHHHIDDIDGOHOOOHHHHOHODDIIDDIIDDDDDIIDIDII")=some (34493291,84934656) := by decide +kernel
  have bound : 8623379+21233664*i ≤ V B := by omega
  have lab := g_label hp pricesV bound below check
  change P (3832588+9437184*i) ↔ P (34493291+84934656*i) at lab
  unfold Gate
  rwa [show 9*(3832588+9437184*i)-1=34493291+84934656*i by omega]

def group46 : NCover := .word (digits "OOOHOOHOOOHOODDDDIDIDIDIDIIDIDIRHOHOOOHOOOHHHOHHHHIDDDDDDDDIIDDIDIIIDIDROOHODDIRHOOOOHHHOHHHHIDDI")

/-- A single word for all three group 46 residuals modulo 1990656. -/
theorem group46_checked : gSafe marks 38 38 group46 269479 663552=true := by decide +kernel

theorem group46_descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith (rank marks) P B) (i : ℕ)
    (wallet : 38*(269479+663552*i) ≤ rank marks B) :
    ∃ y, 0<y ∧ y<269479+663552*i ∧ (P (269479+663552*i) ↔ P y) := by
  obtain ⟨y,pos,lt,lab⟩ := gSafe_sound hp (prices marks) below group46 269479 663552 i group46_checked wallet
  exact ⟨y,pos,by omega,lab⟩

#print axioms exceptional_gate
#print axioms group46_gate
#print axioms group46_checked
#print axioms group46_descent
end CollatzConjecture.TriplingSix325PhysicalSubstitution
