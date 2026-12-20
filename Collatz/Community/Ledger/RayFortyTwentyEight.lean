import Collatz.Community.Ledger.Row314BinarySeed
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.RayFortyWholeTail

/-! Return through a second affordable comparison after the third upper
endpoint on t = 1841 + 16384 z. The normalized labels differ by only 28. -/
namespace CollatzConjecture.RayFortyGap28
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield)
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 2048

abbrev t (z : ℕ) := 1841+16384*z
abbrev B (z : ℕ) := 38935565222309650+346266997912240128*z
abbrev X (z : ℕ) := 57812656417424+514147280633856*z
abbrev C (z : ℕ) := 2923464699823762+25999348907114496*z
abbrev Z (z : ℕ) := 625081704490694+5559060566555523*z
abbrev D (z : ℕ) := 18145288550463199741234+161372117156811157536768*z
abbrev N (z : ℕ) := 208360568163565+1853020188851841*z
abbrev L (z : ℕ) := 4682825169811094+41645929731342336*z

theorem sources (z : ℕ) : Shield (C z) ∧ C z%576=82 ∧ C z<B z :=
  ⟨Row314BinarySeed.seed .b81_73 .of81_73 .breplace243_158 0 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    4405780856 39182082048 11473386 102036672
    2923464699823762 25999348907114496 (by decide +kernel) z,
    by unfold C;omega,by unfold C B;omega⟩

theorem lower_price (z : ℕ) : Row314StratifiedPrice.Floor LowDonors (D z) ∧
    D z%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (D z) ∧ D z<2^30*B z := by
  refine ⟨Or.inl (Or.inl ?_), by unfold D;omega,
    by unfold Row314OwnThreeFourFive.Raised D;omega, by unfold B D;omega⟩
  let u := 76+128*(30042874399925+267181325549568*z)
  refine ⟨_,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),u,?_,?_⟩
  · refine ⟨_,.of81_64,Row314FootRank.b81_64[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*u)%663552=1189522%663552
    unfold u;omega
  · change D z=5211442+4718592*u
    unfold u D;ring

private theorem follow {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (f g : Form) (j z : ℕ) (pos : 0<f.constant) (prec : 2^j∣f.slope)
    (same : endpoint f j=g) : P (value f z) ↔ P (value g z) := by
  rw [←same]
  exact (endpoints_labels inv pos prec).1

private theorem cross {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (f g h : Form) (j z : ℕ) (pos : 0<f.constant) (prec : 2^j∣f.slope)
    (lo : endpoint f j=g) (hi : endpoint (upper f) j=h)
    (pay : Q P (value f z)) : P (value g z) ↔ P (value h z) := by
  rw [←lo,←hi]
  obtain ⟨a,b⟩:=endpoints_labels inv (k:=z) pos prec
  exact a.symm.trans (pay.trans b)

theorem toZ {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (qc : Q P (C z)) : P (9*X z-1) ↔ P (Z z) := by
  rw [show 9*X z-1=520313907756815+4627325525704704*z by unfold X;omega]
  exact (follow inv ⟨520313907756815,4627325525704704⟩ ⟨23151174240401,205891132094649⟩
    14 z (by decide) (by decide) (by decide +kernel)).trans
    (cross inv ⟨2923464699823762,25999348907114496⟩ ⟨23151174240401,205891132094649⟩
      ⟨625081704490694,5559060566555523⟩ 26 z (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) qc)

theorem returnZ {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (qd : Q P (D z)) : P (Z z) ↔ P (N z) :=
  (cross inv ⟨18145288550463199741234,161372117156811157536768⟩
    ⟨208360568163565,1853020188851841⟩ ⟨625081704490694,5559060566555523⟩ 66 z
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) qd).symm

theorem lower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    P (L z) ↔ P (N z+28) := by
  rw [show N z+28=208360568163593+1853020188851841*z by unfold N;ring]
  exact follow inv ⟨4682825169811094,41645929731342336⟩ ⟨208360568163593,1853020188851841⟩
    14 z (by decide) (by decide) (by decide +kernel)

/-- Every successful finite pair of aligned clocks is enough. -/
def hit (j r : ℕ) : Prop :=
  endpoint ⟨N r,1853020188851841*2^j⟩ j=endpoint ⟨N r+28,1853020188851841*2^j⟩ j
instance (j r : ℕ) : Decidable (hit j r) := by unfold hit;infer_instance

theorem meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j r : ℕ} (ok : hit j r) (k : ℕ) :
    P (N (r+2^j*k)+28) ↔ P (N (r+2^j*k)) := by
  let g : Form := ⟨N r,1853020188851841*2^j⟩
  let f : Form := ⟨N r+28,1853020188851841*2^j⟩
  have e : N (r+2^j*k)=value g k := by unfold g value N;ring
  have h : N (r+2^j*k)+28=value f k := by unfold f value N;ring
  rw [h,e]
  exact (follow inv f (endpoint g j) j k (by change 0<N r+28;omega)
    (dvd_mul_left _ _) ok.symm).trans
    (follow inv g (endpoint g j) j k (by change 0<N r;unfold N;omega) (dvd_mul_left _ _) rfl).symm

theorem three : hit 9 61 ∧ hit 9 315 ∧ hit 9 360 := by decide +kernel

theorem gap_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (l : P (B z) ↔ P (L z)) (u : P (9*B z-1) ↔ P (9*X z-1))
    (qc : Q P (C z)) (qd : Q P (D z)) :
    Q P (B z) ↔ (P (N z+28) ↔ P (N z)) :=
  iff_congr (l.trans (lower inv z)) (u.trans ((toZ inv z qc).trans (returnZ inv z qd)))

#print axioms three
#print axioms meet
#print axioms gap_iff

#print axioms sources
#print axioms lower_price
#print axioms toZ
#print axioms returnZ
#print axioms lower
end CollatzConjecture.RayFortyGap28

namespace CollatzConjecture.RayFortyGap28
open RayFortyPaidDoors (b x Mark)
open FifthBatchPhysical (cost stock)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open private link32_0 link32_1 link32_2 affordable from Collatz.Community.Ledger.RayFortyWholeTail
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

theorem original (z : ℕ) : b (t z)=B z := by unfold b t B;ring

theorem fundedC (extra : ℕ → Prop) (z : ℕ) : cost extra (C z)<cost extra (b (t z)) := by
  classical
  obtain ⟨sh,one,lt⟩:=sources z
  have k : 0<Row314CostedPointed.K:=Nat.succ_pos _
  rw [RayFortyPaidDoors.buyer,original]
  by_cases hit : Mark extra (C z)
  · rw [show cost extra (C z)=C z from Row314CostlyTerminalLift.at_discount hit]
    exact lt.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0<2^30)).trans (Nat.le_mul_of_pos_left _ k))
  rw [show cost extra (C z)=Row314CostedPointed.K*stock (C z) from Row314CostlyTerminalLift.at_retained hit,
      show stock (C z)=2^30*C z from shield_stock one sh]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left lt (by decide)) k

theorem reduce {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (z : ℕ) (below : Below (cost extra) P (b (t z))) :
    Q P (b (t z)) ↔ (P (N z+28) ↔ P (N z)) := by
  have qc : Q P (C z) := below _ (by unfold C;omega) (by unfold C;omega) (fundedC extra z)
  obtain ⟨fl,five,nr,sm⟩:=lower_price z
  have qd : Q P (D z) := affordable extra (t z) (D z) (by unfold D;omega) five nr fl
    (by rw [original];exact sm) below
  obtain ⟨l,_,_,u⟩:=RayFortyPaidDoors.labels inv extra (t z) below
  have lo:=l.trans ((link32_0 inv extra (t z) below).trans
    ((link32_1 inv extra (t z) below).trans (link32_2 inv extra (t z) below)))
  rw [show 3250179857405+2541865828329*t z=L z by unfold t L;ring, original] at lo
  rw [show x (t z)=X z by unfold x t X;ring,original] at u
  rw [original]
  exact gap_iff inv z lo u qc qd

theorem paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    {j r : ℕ} (ok : hit j r) (k : ℕ) (below : Below (cost extra) P (b (t (r+2^j*k)))) :
    Q P (b (t (r+2^j*k))) :=
  (reduce inv extra _ below).mpr (meet inv ok k)

theorem three_paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (r k : ℕ) (hr : r=61 ∨ r=315 ∨ r=360)
    (below : Below (cost extra) P (b (t (r+512*k)))) :
    Q P (b (t (r+512*k))) := by
  have ok : hit 9 r := by
    rcases hr with rfl|rfl|rfl
    · exact three.1
    · exact three.2.1
    · exact three.2.2
  exact paid inv extra ok k below

#print axioms fundedC
#print axioms reduce
#print axioms paid
#print axioms three_paid
end CollatzConjecture.RayFortyGap28
