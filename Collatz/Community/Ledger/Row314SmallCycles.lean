import Collatz.Community.Ledger.Row314JointUnit
import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314OrbitRank
import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314SmallCycles
open Row314PositiveFloor (Pool Ticket cheap)
open Row314CriticalOriginal (old L original_buyer)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314OrbitRank (Origin)
open Row314UnitCore (Smaller First)
open Row314FourIntervalCore (clock_label)
open Row314Ray40Price (buyer)
open ThreeHeightSixGateCertificates (Form endpoint value)
open AffineHelperChain (Hop chainOK chain_sound)
open ThreeLowPairRank (Q)
set_option maxRecDepth 95000
set_option maxHeartbeats 54000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {M n b x k g : ℕ}

def Valid (x y : Form) (i j : ℕ) (hs : List Hop) : Prop :=
  2^i ∣ x.slope ∧ 2^j ∣ y.slope ∧
  (hs.all fun h => decide h.Valid) = true ∧
  chainOK (endpoint x i) hs (endpoint y j) = true

instance {x y : Form} {i j : ℕ} {hs : List Hop} : Decidable (Valid x y i j hs) := by
  unfold Valid
  infer_instance

def Dip (P : ℕ → Prop) (k x : ℕ) :=
  ∃ z, 0 < z ∧ k*z < x ∧ z%3≠0 ∧ (P x ↔ P z)

theorem walk (inv : Inv P) {x y : Form} {i j : ℕ} {hs : List Hop} (t : ℕ)
    (valid : Valid x y i j hs)
    (small : 0 < value y t ∧ k*value y t < value x t ∧ value y t%3≠0)
    (paid : ∀ h ∈ hs, Q P (value h.form t)) : Dip P k (value x t) := by
  obtain ⟨a,b,c,d⟩ := valid
  refine ⟨value y t,small.1,small.2.1,small.2.2,?_⟩
  exact (clock_label inv x i t a).trans
    ((chain_sound inv t hs _ _ c d paid).trans (clock_label inv y j t b).symm)

theorem receiptA (t : ℕ) : Ticket (534790096971284278755073329202+534790096971284278756421664768*t) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_22194,.b41472_22194Path,
    Row314JointInterior.b41472_22194[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (534790096971284278755073329202+534790096971284278756421664768*t)%301989888=463603762%301989888
  omega

theorem pathA (t : ℕ) (inv : Inv P) (pool : Pool P M)
    (fit : L*(4*(147573952589676412923+147573952589676412928*t)) ≤ M) : Dip P 349525 (147573952589676412923+147573952589676412928*t) := by
  have valid : Valid ⟨147573952589676412923,147573952589676412928⟩ ⟨422212465065983,422212465065984⟩ 67 34
      [⟨⟨534790096971284278755073329202,534790096971284278756421664768⟩,true,94,81⟩] := by decide +kernel
  refine walk (k:=349525) inv t valid (by norm_num [value] <;> omega) ?_
  intro gate mem
  simp only [List.mem_singleton] at mem
  subst gate
  exact cheap (c:=(534790096971284278755073329202+534790096971284278756421664768*t)) (x:=4*(147573952589676412923+147573952589676412928*t)) pool (receiptA t) (by norm_num <;> omega) fit

theorem dipA (inv : Inv P) (pool : Pool P M) (fit : L*(4*x) ≤ M)
    (near : 2^67 ∣ x+5) : Dip P 349525 x := by
  obtain ⟨w,m⟩ := near
  have eq : x=147573952589676412923+147573952589676412928*(w-1) := by norm_num at m;omega
  rw [eq] at fit ⊢
  exact pathA _ inv pool fit


theorem receiptB (t : ℕ) : Ticket (22282920707136844946140336690+22282920707136844948184236032*t) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,
    Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (22282920707136844946140336690+22282920707136844948184236032*t)%1207959552=1579979314%1207959552
  omega

theorem pathB (t : ℕ) (inv : Inv P) (pool : Pool P M)
    (fit : L*(1*(147573952589676412911+147573952589676412928*t)) ≤ M) : Dip P 28 (147573952589676412911+147573952589676412928*t) := by
  have valid : Valid ⟨147573952589676412911,147573952589676412928⟩ ⟨5188146770730811387,5188146770730811392⟩ 35 59
      [⟨⟨22282920707136844946140336690,22282920707136844948184236032⟩,false,59,91⟩] := by decide +kernel
  refine walk (k:=28) inv t valid (by norm_num [value] <;> omega) ?_
  intro gate mem
  simp only [List.mem_singleton] at mem
  subst gate
  exact cheap (c:=(22282920707136844946140336690+22282920707136844948184236032*t)) (x:=1*(147573952589676412911+147573952589676412928*t)) pool (receiptB t) (by norm_num <;> omega) fit

theorem dipB (inv : Inv P) (pool : Pool P M) (fit : L*(1*x) ≤ M)
    (near : 2^67 ∣ x+17) : Dip P 28 x := by
  obtain ⟨w,m⟩ := near
  have eq : x=147573952589676412911+147573952589676412928*(w-1) := by norm_num at m;omega
  rw [eq] at fit ⊢
  exact pathB _ inv pool fit


theorem receiptC (t : ℕ) : Ticket (78858008538997694608306911602428210+78858008538997694608306913000030208*t) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_103090,.b124416_103090Path,
    Row314JointInterior.b124416_103090[20]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (78858008538997694608306911602428210+78858008538997694608306913000030208*t)%8153726976=23063578930%8153726976
  omega

theorem pathC (t : ℕ) (inv : Inv P) (pool : Pool P M)
    (fit : L*(1*(77371252455336267181195259+77371252455336267181195264*t)) ≤ M) : Dip P 2863311530 (77371252455336267181195259+77371252455336267181195264*t) := by
  have valid : Valid ⟨77371252455336267181195259,77371252455336267181195264⟩ ⟨27021597764222975,27021597764222976⟩ 32 53
      [⟨⟨78858008538997694608306911602428210,78858008538997694608306913000030208⟩,false,54,108⟩] := by decide +kernel
  refine walk (k:=2863311530) inv t valid (by norm_num [value] <;> omega) ?_
  intro gate mem
  simp only [List.mem_singleton] at mem
  subst gate
  exact cheap (c:=(78858008538997694608306911602428210+78858008538997694608306913000030208*t)) (x:=1*(77371252455336267181195259+77371252455336267181195264*t)) pool (receiptC t) (by norm_num <;> omega) fit

theorem dipC (inv : Inv P) (pool : Pool P M) (fit : L*(1*x) ≤ M)
    (near : 2^86 ∣ x+5) : Dip P 2863311530 x := by
  obtain ⟨w,m⟩ := near
  have eq : x=77371252455336267181195259+77371252455336267181195264*(w-1) := by norm_num at m;omega
  rw [eq] at fit ⊢
  exact pathC _ inv pool fit


theorem receiptD (t : ℕ) : Ticket (178263365657094759578759983666+178263365657094759585473888256*t) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_75954,.b124416_75954Path,
    Row314JointInterior.b124416_75954[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (178263365657094759578759983666+178263365657094759585473888256*t)%4831838208=7781610034%4831838208
  omega

theorem pathD (t : ℕ) (inv : Inv P) (pool : Pool P M)
    (fit : L*(1*(295147905179352825839+295147905179352825856*t)) ≤ M) : Dip P 1398101 (295147905179352825839+295147905179352825856*t) := by
  have valid : Valid ⟨295147905179352825839,295147905179352825856⟩ ⟨211106232532991,211106232532992⟩ 68 29
      [⟨⟨178263365657094759578759983666,178263365657094759585473888256⟩,true,94,77⟩] := by decide +kernel
  refine walk (k:=1398101) inv t valid (by norm_num [value] <;> omega) ?_
  intro gate mem
  simp only [List.mem_singleton] at mem
  subst gate
  exact cheap (c:=(178263365657094759578759983666+178263365657094759585473888256*t)) (x:=1*(295147905179352825839+295147905179352825856*t)) pool (receiptD t) (by norm_num <;> omega) fit

theorem dipD (inv : Inv P) (pool : Pool P M) (fit : L*(1*x) ≤ M)
    (near : 2^68 ∣ x+17) : Dip P 1398101 x := by
  obtain ⟨w,m⟩ := near
  have eq : x=295147905179352825839+295147905179352825856*(w-1) := by norm_num at m;omega
  rw [eq] at fit ⊢
  exact pathD _ inv pool fit

def Joined (b n x : ℕ) :=
  ∀ P, Row314CriticalTransfer.Inv P → Below old P b → (P n ↔ P x)

def Window (b n : ℕ) :=
  ∀ x, Joined b n x →
    (L*(4*x) ≤ old b → x ≤ 349525*n → ¬2^67 ∣ x+5) ∧
    (L*x ≤ old b → x ≤ 28*n → ¬2^67 ∣ x+17) ∧
    (L*x ≤ old b → x ≤ 2863311530*n → ¬2^86 ∣ x+5) ∧
    (L*x ≤ old b → x ≤ 1398101*n → ¬2^68 ∣ x+17)

theorem no_dip (f : First P n) (eq : P n ↔ P x) (le : x ≤ k*n) (hit : Dip P k x) : False := by
  obtain ⟨z,zp,small,u,link⟩ := hit
  have lt : z < n := lt_of_not_ge (fun h => (not_le_of_gt small) (le.trans (Nat.mul_le_mul_left _ h)))
  exact f.differs (eq.trans (link.trans (f.prior z zp u lt)))

theorem window (q : Origin old b n) : Window b n := by
  obtain ⟨P,inv,lo,_,f⟩ := q.obstruction
  intro x h
  have e := h _ inv lo
  refine ⟨fun fit le a => no_dip f e le (dipA inv lo fit a),?_,?_,?_⟩
  · intro fit le a
    exact no_dip f e le (dipB inv lo (by rw [one_mul];exact fit) a)
  · intro fit le a
    exact no_dip f e le (dipC inv lo (by rw [one_mul];exact fit) a)
  · intro fit le a
    exact no_dip f e le (dipD inv lo (by rw [one_mul];exact fit) a)

def Avoid (n : ℕ) :=
  ∀ x, Row314OrbitSource.Orbit n x →
    (x ≤ 28*n → ¬2^67 ∣ x+5 ∧ ¬2^67 ∣ x+17) ∧
    (x ≤ 34*n → ¬2^67 ∣ x+5) ∧
    (x ≤ 136*n → ¬2^86 ∣ x+5 ∧ ¬2^68 ∣ x+17)

theorem avoid (q : Origin old b n) (fit : L*(136*n) ≤ old b) : Avoid n := by
  intro x hit
  have a := window q x (fun _ inv _ => hit.labels inv)
  have cash (y : ℕ) (l : y ≤ 136*n) : L*y ≤ old b := (Nat.mul_le_mul_left _ l).trans fit
  exact ⟨fun h => ⟨a.1 (cash _ (by omega)) (by omega),
    a.2.1 (cash _ (by omega)) h⟩,fun h => a.1 (cash _ (by omega)) (by omega),
    fun h => ⟨a.2.2.1 (cash _ h) (by omega),a.2.2.2 (cash _ h) (by omega)⟩⟩

theorem on29 {t : ℕ} (q : Origin old (Row314Ray29Transfer.B t) n) : Avoid n := by
  have h := Row314JointUnit.near_bound q (Row314UnitContacts.near29 t)
  apply avoid q
  rw [Row314UnitContacts.price29]
  exact Nat.mul_le_mul_left _ h.le

theorem on40 {t : ℕ} (q : Origin old (buyer t) n) : Avoid n := by
  have h := Row314JointUnit.near_bound q (Row314UnitContacts.near40 t)
  apply avoid q
  rw [original_buyer]
  exact Nat.mul_le_mul_left _ (by omega)

theorem starting (h : Avoid n) : ¬2^67 ∣ n+5 ∧ ¬2^67 ∣ n+17 :=
  (h n (Row314OrbitSource.self n)).1 (by omega)

#print axioms dipA
#print axioms dipB
#print axioms dipC
#print axioms dipD
#print axioms window
#print axioms avoid
#print axioms on29
#print axioms on40
#print axioms starting
end CollatzConjecture.Row314SmallCycles
