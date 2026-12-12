import Collatz.Community.Ledger.RayFortyExactThirty
import Collatz.Community.Ledger.RayFortyPaidDoors
import Collatz.Community.Ledger.DirectInteriorWalletPrice
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
namespace CollatzConjecture.RayFortyHighSevenEighths
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open RayFortyPaidDoors (b x)
open FifthBatchPhysical (cost stock)
open Row314LocalizedFootprints (LowDonors)
open private endpoints_labels endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
open private door affordable endvalue follow_label from Collatz.Community.Ledger.RayFortyWholeTail
private abbrev node33_0 (t : ℕ) := 22389314795355653938+17509995351216488448*t
private theorem floor33_0 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node33_0 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,Row314JointInterior.b41472_40420[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (22389314795355653938+17509995351216488448*t)%38654705664=76329142066%38654705664
  omega
private theorem link33_0 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (40125677255+31381059609*t) ↔ P (2369381116224622+1853020188851841*t) := by
  apply door inv ⟨22389314795355653938,17509995351216488448⟩ ⟨40125677255,31381059609⟩ ⟨2369381116224622,1853020188851841⟩ 56 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node33_0 t) (by unfold node33_0;omega) (by unfold node33_0;omega)
    (by unfold Row314OwnThreeFourFive.Raised node33_0;omega) (floor33_0 t) (by unfold node33_0 b;omega) below
private abbrev node33_1 (t : ℕ) := 28336476537871999282+22161087866383368192*t
private theorem floor33_1 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node33_1 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,Row314JointInterior.b41472_40420[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (28336476537871999282+22161087866383368192*t)%48922361856=96604070194%48922361856
  omega
private theorem link33_1 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (2369381116224622+1853020188851841*t) ↔ P (87754856156468+68630377364883*t) := by
  apply door inv ⟨28336476537871999282,22161087866383368192⟩ ⟨2369381116224622,1853020188851841⟩ ⟨87754856156468,68630377364883⟩ 50 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node33_1 t) (by unfold node33_1;omega) (by unfold node33_1;omega)
    (by unfold Row314OwnThreeFourFive.Raised node33_1;omega) (floor33_1 t) (by unfold node33_1 b;omega) below
private abbrev node33_2 (t : ℕ) := 51827117579979058+40532396646334464*t
private theorem floor33_2 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node33_2 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_10468,.b41472_10468Path,Row314JointInterior.b41472_10468[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (51827117579979058+40532396646334464*t)%603979776=1360415026%603979776
  omega
private theorem link33_2 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (120377031761+94143178827*t) ↔ P (263264568459943+205891132094649*t) := by
  apply door inv ⟨51827117579979058,40532396646334464⟩ ⟨120377031761,94143178827⟩ ⟨263264568459943,205891132094649⟩ 52 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node33_2 t) (by unfold node33_2;omega) (by unfold node33_2;omega)
    (by unfold Row314OwnThreeFourFive.Raised node33_2;omega) (floor33_2 t) (by unfold node33_2 b;omega) below
theorem pay33 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop) (u : ℕ)
    (below : Below (cost extra) P (b (694531617+2^33*u))) : Q P (b (694531617+2^33*u)) := by
  let t := 694531617+2^33*u
  obtain ⟨bl,bu,_,_⟩:=RayFortyPaidDoors.arms inv t
  change P (9*b t-1) ↔ P (3*x t-4) at bu
  rw [show 3*x t-4=(120377031761+94143178827*t) by unfold x;omega] at bu
  have left := bl.trans ((link33_0 inv extra t below).trans ((link33_1 inv extra t below)))
  have right := bu.trans ((link33_2 inv extra t below))
  have e0 : shortcutStep^[33] (87754856156468+68630377364883*t)=(2149815236315783401613+26588814358957503287787*u) := by
    rw [show (87754856156468+68630377364883*t)=(47665967054307245162279+589530452588622287732736*u) by unfold t;ring]
    exact endvalue ⟨47665967054307245162279,589530452588622287732736⟩ ⟨2149815236315783401613,26588814358957503287787⟩ 33 u (by decide) (by decide +kernel)
  have e1 : shortcutStep^[33] (263264568459943+205891132094649*t)=(2149815236315783401613+26588814358957503287787*u) := by
    rw [show (263264568459943+205891132094649*t)=(142997901162921735477376+1768591357765866863198208*u) by unfold t;ring]
    exact endvalue ⟨142997901162921735477376,1768591357765866863198208⟩ ⟨2149815236315783401613,26588814358957503287787⟩ 33 u (by decide) (by decide +kernel)
  have al:=(follow_label inv 33 (87754856156468+68630377364883*t))
  have ar:=(follow_label inv 33 (263264568459943+205891132094649*t))
  rw [e0] at al
  rw [e1] at ar
  exact left.trans (al.trans (ar.symm.trans right.symm))
#print axioms pay33

private theorem recover_address (c d z m r t w : ℕ) (cop : Nat.Coprime m d)
    (sample : Nat.ModEq m (c + d * r) z) (small : r < m) (h : c + d * t = z + m * w) :
    t=r+m*(t/m) := by
  have phase : Nat.ModEq m (c+d*t) z := by
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have mul := Nat.ModEq.add_left_cancel' c (phase.trans sample.symm)
  have same := Nat.ModEq.cancel_left_of_coprime cop mul
  change t%m=r%m at same
  rw [Nat.mod_eq_of_lt small] at same
  calc t = t%m+m*(t/m) := (Nat.mod_add_div t m).symm
       _ = r+m*(t/m) := by rw [same]


theorem phase {t w : ℕ} (eq : x t=6442450944+2^33*w) :
    t=694531617+2^33*(t/2^33) := by
  exact recover_address 40125677255 31381059609 6442450944 (2^33) 694531617 t w
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

theorem seven {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    {t v : ℕ} (eq : x t=2^30*v) (allowed : v%8≠2)
    (below : Below (cost extra) P (b t)) : Q P (b t) := by
  by_cases odd : v%2=1
  · exact RayFortyExactThirty.whole inv extra (w:=v/2) (by rw [eq];omega) below
  by_cases four : v%4=0
  · have a:=RayFortyBeyondFirstMenu.address32 (t:=t) (w:=v/4) (by rw [eq];omega)
    have p:=RayFortyWholeTail.pay32 inv extra (t/2^32)
    rw [←a] at p
    exact p below
  have a:=phase (t:=t) (w:=v/8) (by rw [eq];omega)
  have p:=pay33 inv extra (t/2^33)
  rw [←a] at p
  exact p below
#print axioms phase
#print axioms seven
end CollatzConjecture.RayFortyHighSevenEighths
