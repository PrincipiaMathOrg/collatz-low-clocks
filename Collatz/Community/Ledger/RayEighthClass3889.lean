import Collatz.Community.Ledger.Row314BinaryJoin
import Collatz.Community.Ledger.Row314BinarySeed
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.RayQuarterClass5937

/-! Affine comparison graph for the variable-clock cover of n-e432adb264.
Each edge is paid at the same buyer. No intermediate buyer supplies Below. -/
namespace CollatzConjecture.RayEighthLabelGraph
open Row314BinaryJoin (Port Good matchLabels)
open Original54HeightOneBook (pair)
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

abbrev B (z : ℕ) := 82218939961339666+86566749478060032*z
abbrev U (x : ℕ) := 9*x-1
def arm (u : Bool) (x : ℕ) := if u then U x else x
def times (u : Bool) (s : ℕ) := if u then 9*s else s
def X (P : ℕ → Prop) (side : Bool) (z : ℕ) := P (arm side (B z))
def Need (P H : ℕ → Prop) (a s : ℕ) : Prop :=
  ∀ z, H z → (P (a+s*z) ↔ P (U (a+s*z)))
def Reach (P H : ℕ → Prop) (side : Bool) (e : Port) : Prop :=
  ∀ z, H z → (X P side z ↔ P (e.a+e.s*z))

theorem port {P H : ℕ → Prop} {side : Bool} {a s : ℕ}
    (h:Reach P H side ⟨0,1,a,s⟩) : Good P H (X P side) ⟨0,1,a,s⟩ := by
  intro m
  simpa only [Nat.one_mul,Nat.zero_add] using h m

private theorem expand (u : Bool) {a : ℕ} (pos : 0<a) (s z : ℕ) :
    arm u (a+s*z)=arm u a+times u s*z := by
  cases u
  · rfl
  simp only [arm,times,U,ite_true]
  rw [Nat.mul_add,←Nat.mul_assoc];omega

theorem root {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (side : Bool) (e : Port)
    (ok : pair 42 0 (arm side 82218939961339666) e.a (times side 86566749478060032) e.s) :
    Reach P H side e := by
  intro z _
  have h:=matchLabels inv ok z
  rw [←expand side (by decide)] at h
  exact h

def joins (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) : Prop :=
  0<a ∧ pair j 0 (arm u a) e.a (times u s) e.s ∧
        pair j 0 (arm (!u) a) f.a (times (!u) s) f.s
instance (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) : Decidable (joins a s u j e f) := by
  unfold joins;infer_instance

theorem hop {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {side : Bool} {e : Port} {a s : ℕ} (u : Bool) (j : ℕ) (f : Port)
    (prior:Reach P H side e) (paid : Need P H a s) (ok : joins a s u j e f) :
    Reach P H side f := by
  intro z hz
  obtain ⟨pos,le,ri⟩:=ok
  have l:=matchLabels inv le z
  have r:=matchLabels inv ri z
  rw [←expand u pos] at l
  rw [←expand (!u) pos] at r
  have bridge : P (arm u (a+s*z)) ↔ P (arm (!u) (a+s*z)) := by
    cases u
    · exact paid z hz
    · exact (paid z hz).symm
  exact (prior z hz).trans (l.symm.trans (bridge.trans r))

#print axioms port
#print axioms root
#print axioms hop
end CollatzConjecture.RayEighthLabelGraph

namespace CollatzConjecture.RayEighthGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RayEighthLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
def e0:Port:=⟨0,1,21727807000996,22876792454961⟩
def e1:Port:=⟨0,1,47518713911167762,50031545098999707⟩
def e2:Port:=⟨0,1,3849015826804588250,4052555153018976267⟩
def e3:Port:=⟨0,1,195550263008921,205891132094649⟩
def e4:Port:=⟨0,1,1759952367080276,1853020188851841⟩
def e5:Port:=⟨0,1,15839571303722989,16677181699666569⟩
def e6:Port:=⟨0,1,1759952367080332,1853020188851841⟩
def e7:Port:=⟨0,1,5279857101240863,5559060566555523⟩
def e8:Port:=⟨0,1,5279857101241147,5559060566555523⟩
def e9:Port:=⟨0,1,47518713911177680,50031545098999707⟩
def e10:Port:=⟨0,1,5279857101241973,5559060566555523⟩
def e11:Port:=⟨0,1,47518713911167418,50031545098999707⟩
def e12:Port:=⟨0,1,47518713911167435,50031545098999707⟩
def e13:Port:=⟨0,1,47518713911167436,50031545098999707⟩
def e14:Port:=⟨0,1,47518713911167445,50031545098999707⟩
def e15:Port:=⟨0,1,47518713911167727,50031545098999707⟩
def e16:Port:=⟨0,1,142556141733502280,150094635296999121⟩
def e17:Port:=⟨0,1,142556141733503276,150094635296999121⟩
def e18:Port:=⟨0,1,3849015826804683094,4052555153018976267⟩
def e19:Port:=⟨0,1,427668425200520351,450283905890997363⟩
def e20:Port:=⟨0,1,427668425200520632,450283905890997363⟩
def e21:Port:=⟨0,1,427668425200520696,450283905890997363⟩
def e22:Port:=⟨0,1,427668425200532744,450283905890997363⟩
def e23:Port:=⟨0,1,427668425200534186,450283905890997363⟩
def e24:Port:=⟨0,1,1283005275601561922,1350851717672992089⟩
def e25:Port:=⟨0,1,1283005275601561982,1350851717672992089⟩
def e26:Port:=⟨0,1,3849015826804686289,4052555153018976267⟩
def e27:Port:=⟨0,1,11547047480414057270,12157665459056928801⟩
def e28:Port:=⟨0,1,11547047480414057296,12157665459056928801⟩
def e29:Port:=⟨0,1,11547047480414058748,12157665459056928801⟩
def e30:Port:=⟨0,1,11547047480414058782,12157665459056928801⟩
def e31:Port:=⟨0,1,34641142441242171373,36472996377170786403⟩
def e32:Port:=⟨0,1,34641142441242172120,36472996377170786403⟩
def e33:Port:=⟨0,1,34641142441242172586,36472996377170786403⟩
def e34:Port:=⟨0,1,34641142441242174329,36472996377170786403⟩
def e35:Port:=⟨0,1,34641142441247897720,36472996377170786403⟩
def e36:Port:=⟨0,1,103923427323726514588,109418989131512359209⟩
def e37:Port:=⟨0,1,311770281971179587653,328256967394537077627⟩

def Need0 (P H : ℕ → Prop) :=
  (((((Need P H 236523476512759030066 249031044995078946816 ∧
  Need P H 76633606390133925734194 80686058578405578768384) ∧
  (Need P H 1347075112326572913202 1418309623448535564288 ∧
  Need P H 544950089885393316004402 573767527668661893464064)) ∧
  ((Need P H 399133366615290974770 420239888429195722752 ∧
  Need P H 11625601917555427347567154 12240373923598120393900032) ∧
  (Need P H 7750401278370089571504946 8160249282398746929266688 ∧
  (Need P H 354785214769157541682 373546567492618420224 ∧
  Need P H 484400079898231645704754 510015580149921683079168)))) ∧
  (((Need P H 161466693299410549547314 170005193383307227693056 ∧
  Need P H 5166934185580021708738354 5440166188265831286177792) ∧
  (Need P H 2583467092790011796523058 2720083094132915643088896 ∧
  Need P H 544950089885393128732978 573767527668661893464064)) ∧
  ((Need P H 8719201438166291605710130 9180280442698590295425024 ∧
  Need P H 4359600719083171729246258 4590140221349295147712512) ∧
  (Need P H 3875200639185017069408818 4080124641199373464633344 ∧
  (Need P H 322933386598753676071474 340010386766614455386112 ∧
  Need P H 68118761235676279228210 71720940958582736683008))))) ∧
  ((((Need P H 86212807188902790897970 90771815900706276114432 ∧
  Need P H 69753611505332556799874866 73442243541588722363400192) ∧
  (Need P H 31001605113481140877002802 32640997129594987717066752 ∧
  Need P H 46502407670223021628232242 48961495694392481575600128)) ∧
  ((Need P H 9809101617937701665720626 10327815498035914082353152 ∧
  Need P H 44140957280718259537912114 46475169741161613370589184) ∧
  (Need P H 8719201438166570199404338 9180280442698590295425024 ∧
  (Need P H 20667736742320760840750386 21760664753063325144711168 ∧
  Need P H 19158401597533966789426 20171514644601394692096)))) ∧
  (((Need P H 14713652426906086528683826 15491723247053871123529728 ∧
  Need P H 66211435921077397692025138 69712754611742420055883776) ∧
  (Need P H 31001605113481141033423666 32640997129594987717066752 ∧
  (Need P H 57475204792601899645234 60514543933804184076288 ∧
  Need P H 7356826213453043313559858 7745861623526935561764864))) ∧
  ((Need P H 1291733546395047402898738 1360041547066457821544448 ∧
  Need P H 39236406471749566840250674 41311261992143656329412608) ∧
  (Need P H 34876805752672043961288754 36721121770794361181700096 ∧
  (Need P H 7750401278370284181675826 8160249282398746929266688 ∧
  Need P H 62003210226962282182923058 65281994259189975434133504))))))
def Got0 (P H : ℕ → Prop) :=
  (((((Good P H (X P false) e0 ∧
  Good P H (X P false) e3) ∧
  (Good P H (X P false) e4 ∧
  Good P H (X P false) e5)) ∧
  ((Good P H (X P false) e6 ∧
  Good P H (X P false) e7) ∧
  (Good P H (X P false) e8 ∧
  Good P H (X P false) e10))) ∧
  (((Good P H (X P false) e11 ∧
  Good P H (X P false) e12) ∧
  (Good P H (X P false) e13 ∧
  Good P H (X P false) e14)) ∧
  ((Good P H (X P false) e15 ∧
  Good P H (X P false) e16) ∧
  (Good P H (X P false) e17 ∧
  (Good P H (X P false) e19 ∧
  Good P H (X P false) e20))))) ∧
  ((((Good P H (X P false) e21 ∧
  Good P H (X P false) e22) ∧
  (Good P H (X P false) e23 ∧
  Good P H (X P false) e24)) ∧
  ((Good P H (X P false) e25 ∧
  Good P H (X P false) e26) ∧
  (Good P H (X P false) e27 ∧
  Good P H (X P false) e28))) ∧
  (((Good P H (X P false) e29 ∧
  Good P H (X P false) e30) ∧
  (Good P H (X P false) e31 ∧
  Good P H (X P false) e32)) ∧
  ((Good P H (X P false) e33 ∧
  Good P H (X P false) e34) ∧
  (Good P H (X P false) e35 ∧
  (Good P H (X P false) e36 ∧
  Good P H (X P false) e37))))))
theorem build0 {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Need0 P H) : Got0 P H := by
  have v0:Reach P H false e0:=RayEighthLabelGraph.root inv false e0 (by decide +kernel)
  have v1:=hop inv false 63 e1 v0 h.1.1.1.1.1 (by decide +kernel)
  have v2:=hop inv false 65 e2 v1 h.1.1.1.1.2 (by decide +kernel)
  have v3:=hop inv false 56 e3 v2 h.1.1.1.2.1 (by decide +kernel)
  have v4:=hop inv true 71 e4 v3 h.1.1.1.2.2 (by decide +kernel)
  have v5:=hop inv false 59 e5 v0 h.1.1.2.1.1 (by decide +kernel)
  have v6:=hop inv true 77 e6 v5 h.1.1.2.1.2 (by decide +kernel)
  have v7:=hop inv true 78 e7 v3 h.1.1.2.2.1 (by decide +kernel)
  have v8:=hop inv false 62 e8 v0 h.1.1.2.2.2.1 (by decide +kernel)
  have v9:=hop inv false 74 e9 v0 h.1.1.2.2.2.2 (by decide +kernel)
  have v10:=hop inv true 74 e10 v9 h.1.2.1.1.1 (by decide +kernel)
  have v11:=hop inv true 79 e11 v3 h.1.2.1.1.2 (by decide +kernel)
  have v12:=hop inv true 78 e12 v4 h.1.2.1.2.1 (by decide +kernel)
  have v13:=hop inv false 71 e13 v3 h.1.2.1.2.2 (by decide +kernel)
  have v14:=hop inv false 75 e14 v3 h.1.2.2.1.1 (by decide +kernel)
  have v15:=hop inv false 74 e15 v3 h.1.2.2.1.2 (by decide +kernel)
  have v16:=hop inv false 77 e16 v3 h.1.2.2.2.1 (by decide +kernel)
  have v17:=hop inv false 75 e17 v1 h.1.2.2.2.2.1 (by decide +kernel)
  have v18:=hop inv false 68 e18 v0 h.1.2.2.2.2.2 (by decide +kernel)
  have v19:=hop inv false 62 e19 v18 h.2.1.1.1.1 (by decide +kernel)
  have v20:=hop inv false 78 e20 v6 h.2.1.1.1.2 (by decide +kernel)
  have v21:=hop inv false 80 e21 v5 h.2.1.1.2.1 (by decide +kernel)
  have v22:=hop inv false 79 e22 v8 h.2.1.1.2.2 (by decide +kernel)
  have v23:=hop inv false 72 e23 v0 h.2.1.2.1.1 (by decide +kernel)
  have v24:=hop inv true 71 e24 v6 h.2.1.2.1.2 (by decide +kernel)
  have v25:=hop inv true 75 e25 v6 h.2.1.2.2.1 (by decide +kernel)
  have v26:=hop inv true 81 e26 v5 h.2.1.2.2.2.1 (by decide +kernel)
  have v27:=hop inv true 63 e27 v5 h.2.1.2.2.2.2 (by decide +kernel)
  have v28:=hop inv false 71 e28 v6 h.2.2.1.1.1 (by decide +kernel)
  have v29:=hop inv false 70 e29 v5 h.2.2.1.1.2 (by decide +kernel)
  have v30:=hop inv true 80 e30 v5 h.2.2.1.2.1 (by decide +kernel)
  have v31:=hop inv false 63 e31 v6 h.2.2.1.2.2.1 (by decide +kernel)
  have v32:=hop inv false 70 e32 v5 h.2.2.1.2.2.2 (by decide +kernel)
  have v33:=hop inv true 77 e33 v6 h.2.2.2.1.1 (by decide +kernel)
  have v34:=hop inv true 74 e34 v6 h.2.2.2.1.2 (by decide +kernel)
  have v35:=hop inv true 77 e35 v0 h.2.2.2.2.1 (by decide +kernel)
  have v36:=hop inv false 78 e36 v5 h.2.2.2.2.2.1 (by decide +kernel)
  have v37:=hop inv false 81 e37 v5 h.2.2.2.2.2.2 (by decide +kernel)
  exact ⟨⟨⟨⟨⟨port v0,port v3⟩,⟨port v4,port v5⟩⟩,⟨⟨port v6,port v7⟩,⟨port v8,port v10⟩⟩⟩,⟨⟨⟨port v11,port v12⟩,⟨port v13,port v14⟩⟩,⟨⟨port v15,port v16⟩,⟨port v17,⟨port v19,port v20⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v21,port v22⟩,⟨port v23,port v24⟩⟩,⟨⟨port v25,port v26⟩,⟨port v27,port v28⟩⟩⟩,⟨⟨⟨port v29,port v30⟩,⟨port v31,port v32⟩⟩,⟨⟨port v33,port v34⟩,⟨port v35,⟨port v36,port v37⟩⟩⟩⟩⟩⟩
#print axioms build0
end CollatzConjecture.RayEighthGraphBook

namespace CollatzConjecture.RayEighthGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RayEighthLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
def e38:Port:=⟨0,1,586650789026783,617673396283947⟩
def e39:Port:=⟨0,1,47518713911168369,50031545098999707⟩
def e40:Port:=⟨0,1,142556141733505103,150094635296999121⟩
def e41:Port:=⟨0,1,65183421002975,68630377364883⟩
def e42:Port:=⟨0,1,195550263008927,205891132094649⟩
def e43:Port:=⟨0,1,268244530877,282429536481⟩
def e44:Port:=⟨0,1,195550263009002,205891132094649⟩
def e45:Port:=⟨0,1,586650789026726,617673396283947⟩
def e46:Port:=⟨0,1,5279857101240793,5559060566555523⟩
def e47:Port:=⟨0,1,5279857101240946,5559060566555523⟩
def e48:Port:=⟨0,1,1283005275601560872,1350851717672992089⟩
def e49:Port:=⟨0,1,427668425200520291,450283905890997363⟩
def e50:Port:=⟨0,1,15839571303722981,16677181699666569⟩
def e51:Port:=⟨0,1,5279857101240997,5559060566555523⟩
def e52:Port:=⟨0,1,47518713911169023,50031545098999707⟩
def e53:Port:=⟨0,1,5279857101241003,5559060566555523⟩
def e54:Port:=⟨0,1,427668425200522160,450283905890997363⟩
def e55:Port:=⟨0,1,5279857101241015,5559060566555523⟩
def e56:Port:=⟨0,1,5279857101241028,5559060566555523⟩
def e57:Port:=⟨0,1,427668425200515593,450283905890997363⟩
def e58:Port:=⟨0,1,427668425200515572,450283905890997363⟩
def e59:Port:=⟨0,1,15839571303722800,16677181699666569⟩
def e60:Port:=⟨0,1,15839571303722846,16677181699666569⟩
def e61:Port:=⟨0,1,15839571303722918,16677181699666569⟩
def e62:Port:=⟨0,1,15839571303723041,16677181699666569⟩
def e63:Port:=⟨0,1,15839571303723139,16677181699666569⟩
def e64:Port:=⟨0,1,1283005275601541915,1350851717672992089⟩
def e65:Port:=⟨0,1,681841606670959035903218,717897987691852588770249⟩
def e66:Port:=⟨0,1,3849015826804625741,4052555153018976267⟩
def e67:Port:=⟨0,1,47518713911168221,50031545098999707⟩
def e68:Port:=⟨0,1,47518713911168410,50031545098999707⟩
def e69:Port:=⟨0,1,47518713911168882,50031545098999707⟩
def e70:Port:=⟨0,1,47518713911169082,50031545098999707⟩
def e71:Port:=⟨0,1,47518713911169136,50031545098999707⟩
def e72:Port:=⟨0,1,47518713911169247,50031545098999707⟩
def e73:Port:=⟨0,1,47518713911176786,50031545098999707⟩
def e74:Port:=⟨0,1,142556141733506701,150094635296999121⟩
def e75:Port:=⟨0,1,142556141733506831,150094635296999121⟩
def e76:Port:=⟨0,1,142556141733506912,150094635296999121⟩
def e77:Port:=⟨0,1,142556141733507056,150094635296999121⟩
def e78:Port:=⟨0,1,142556141733507064,150094635296999121⟩
def e79:Port:=⟨0,1,142556141733507965,150094635296999121⟩
def e80:Port:=⟨0,1,427668425200520405,450283905890997363⟩
def e81:Port:=⟨0,1,427668425200520635,450283905890997363⟩
def e82:Port:=⟨0,1,427668425200520648,450283905890997363⟩
def e83:Port:=⟨0,1,427668425200520726,450283905890997363⟩
def e84:Port:=⟨0,1,427668425200520756,450283905890997363⟩
def e85:Port:=⟨0,1,427668425200521191,450283905890997363⟩
def e86:Port:=⟨0,1,427668425200523108,450283905890997363⟩
def e87:Port:=⟨0,1,142556141733505199,150094635296999121⟩
def e88:Port:=⟨0,1,1283005275601546786,1350851717672992089⟩
def e89:Port:=⟨0,1,1283005275601561544,1350851717672992089⟩
def e90:Port:=⟨0,1,1283005275601562084,1350851717672992089⟩
def e91:Port:=⟨0,1,1283005275601562180,1350851717672992089⟩
def e92:Port:=⟨0,1,1283005275601565771,1350851717672992089⟩
def e93:Port:=⟨0,1,3849015826804684324,4052555153018976267⟩
def e94:Port:=⟨0,1,3849015826804685344,4052555153018976267⟩
def e95:Port:=⟨0,1,11547047480414057081,12157665459056928801⟩
def e96:Port:=⟨0,1,11547047480414057981,12157665459056928801⟩
def e97:Port:=⟨0,1,11547047480414058161,12157665459056928801⟩
def e98:Port:=⟨0,1,11547047480414073560,12157665459056928801⟩
def e99:Port:=⟨0,1,34641142441242179626,36472996377170786403⟩
def e100:Port:=⟨0,1,935310845913538626584,984770902183611232881⟩
def e101:Port:=⟨0,1,935310845913538769699,984770902183611232881⟩

def Need1 (P H : ℕ → Prop) :=
  (((((Need P H 157682317675174709554 166020696663385964544 ∧
  (Need P H 6539401078624845753520690 6885210332023942721568768 ∧
  Need P H 12772267731689151909682 13447676429734263128064)) ∧
  ((Need P H 18270875546964370 19237055439568896 ∧
  Need P H 5413592754656146 5699868278390784) ∧
  (Need P H 8120389131987346 8549802417586176 ∧
  Need P H 6173383313213074 6499837226778624))) ∧
  (((Need P H 121100019974531044097842 127503895037480420769792 ∧
  Need P H 242200039949069104938034 255007790074960841539584) ∧
  (Need P H 2583467092790092638229042 2720083094132915643088896 ∧
  Need P H 6539401078624921991417650 6885210332023942721568768)) ∧
  ((Need P H 10776600898612847481394 11346476987588284514304 ∧
  Need P H 322933386598761727512370 340010386766614455386112) ∧
  (Need P H 2452275404484351002544178 2581953874508978520588288 ∧
  Need P H 645866773197524543420722 680020773533228910772224)))) ∧
  ((((Need P H 7750401278370311759327794 8160249282398746929266688 ∧
  Need P H 218226168196911115061554 229766158998662761414656) ∧
  (Need P H 31001605113481327444722994 32640997129594987717066752 ∧
  Need P H 306534425560539847248178 322744234313622315073536)) ∧
  ((Need P H 2906400479388822086920498 3060093480899530098475008 ∧
  Need P H 68118761235675517588018 71720940958582736683008) ∧
  (Need P H 306534425560540713980722 322744234313622315073536 ∧
  Need P H 12772267731689254195762 13447676429734263128064))) ∧
  (((Need P H 2583467092790103501669682 2720083094132915643088896 ∧
  Need P H 2906400479388884530151986 3060093480899530098475008) ∧
  (Need P H 80733346649689202021170 85002596691653613846528 ∧
  Need P H 6207322117600908450715186 6535570744850851880239104)) ∧
  ((Need P H 1089900179770804227286066 1147535055337323786928128 ∧
  Need P H 2179800359541608454572338 2295070110674647573856256) ∧
  (Need P H 2583467092790064846964018 2720083094132915643088896 ∧
  Need P H 80733346649690324165938 85002596691653613846528))))) ∧
  (((((Need P H 17029690308919125231922 17930235239645684170752 ∧
  Need P H 726600119847216822915634 765023370224882524618752) ∧
  (Need P H 229900819170408988900402 242058175735216736305152 ∧
  Need P H 5676563436307295390002 5976745079881894723584)) ∧
  ((Need P H 459801638340814625870386 484116351470433472610304 ∧
  Need P H 11625601917555422072879410 12240373923598120393900032) ∧
  (Need P H 23251203835110857950463026 24480747847196240787800064 ∧
  Need P H 46502407670221762849972018 48961495694392481575600128))) ∧
  (((Need P H 5166934185580196160489778 5440166188265831286177792 ∧
  Need P H 8719201438166636135486002 9180280442698590295425024) ∧
  (Need P H 20667736742320746556636978 21760664753063325144711168 ∧
  Need P H 3269700539312463620999218 3442605166011971360784384)) ∧
  ((Need P H 62003210226962275159020082 65281994259189975434133504 ∧
  Need P H 3875200639185142903700530 4080124641199373464633344) ∧
  (Need P H 86212807188902873627698 90771815900706276114432 ∧
  Need P H 23251203835110882710164018 24480747847196240787800064)))) ∧
  ((((Need P H 46502407670221973864198962 48961495694392481575600128 ∧
  Need P H 4359600719083233450097714 4590140221349295147712512) ∧
  (Need P H 24829288470403728103063090 26142282979403407520956416 ∧
  Need P H 121100019974535655807282 127503895037480420769792)) ∧
  ((Need P H 5517619660089783139283506 5809396217645201671323648 ∧
  Need P H 5812800958777714353439282 6120186961799060196950016) ∧
  (Need P H 1937600319592576876425778 2040062320599686732316672 ∧
  Need P H 13078802157249849792537394 13770420664047885443137536))) ∧
  (((Need P H 82670946969283023078844210 87042659012253300578844672 ∧
  Need P H 7750401278370284116415026 8160249282398746929266688) ∧
  (Need P H 11625601917555427081001266 12240373923598120393900032 ∧
  Need P H 11625601917555427261512754 12240373923598120393900032)) ∧
  ((Need P H 15500802556740590323946290 16320498564797493858533376 ∧
  Need P H 46502407670221715958715186 48961495694392481575600128) ∧
  (Need P H 46502407670221704856828978 48961495694392481575600128 ∧
  Need P H 46502407670221711972465714 48961495694392481575600128))))))
def Got1 (P H : ℕ → Prop) :=
  (((((Good P H (X P true) e41 ∧
  (Good P H (X P true) e42 ∧
  Good P H (X P true) e44)) ∧
  (Good P H (X P true) e45 ∧
  (Good P H (X P true) e46 ∧
  Good P H (X P true) e47))) ∧
  ((Good P H (X P true) e48 ∧
  (Good P H (X P true) e50 ∧
  Good P H (X P true) e51)) ∧
  ((Good P H (X P true) e52 ∧
  Good P H (X P true) e53) ∧
  (Good P H (X P true) e55 ∧
  Good P H (X P true) e56)))) ∧
  (((Good P H (X P true) e59 ∧
  (Good P H (X P true) e60 ∧
  Good P H (X P true) e61)) ∧
  (Good P H (X P true) e62 ∧
  (Good P H (X P true) e63 ∧
  Good P H (X P true) e67))) ∧
  ((Good P H (X P true) e68 ∧
  (Good P H (X P true) e69 ∧
  Good P H (X P true) e70)) ∧
  ((Good P H (X P true) e71 ∧
  Good P H (X P true) e72) ∧
  (Good P H (X P true) e73 ∧
  Good P H (X P true) e74))))) ∧
  ((((Good P H (X P true) e75 ∧
  (Good P H (X P true) e76 ∧
  Good P H (X P true) e77)) ∧
  (Good P H (X P true) e78 ∧
  (Good P H (X P true) e79 ∧
  Good P H (X P true) e80))) ∧
  ((Good P H (X P true) e81 ∧
  (Good P H (X P true) e82 ∧
  Good P H (X P true) e83)) ∧
  ((Good P H (X P true) e84 ∧
  Good P H (X P true) e85) ∧
  (Good P H (X P true) e86 ∧
  Good P H (X P true) e88)))) ∧
  (((Good P H (X P true) e89 ∧
  (Good P H (X P true) e90 ∧
  Good P H (X P true) e91)) ∧
  (Good P H (X P true) e92 ∧
  (Good P H (X P true) e93 ∧
  Good P H (X P true) e94))) ∧
  ((Good P H (X P true) e95 ∧
  (Good P H (X P true) e96 ∧
  Good P H (X P true) e97)) ∧
  ((Good P H (X P true) e98 ∧
  Good P H (X P true) e99) ∧
  (Good P H (X P true) e100 ∧
  Good P H (X P true) e101))))))
theorem build1 {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Need1 P H) : Got1 P H := by
  have v38:Reach P H true e38:=RayEighthLabelGraph.root inv true e38 (by decide +kernel)
  have v39:=hop inv false 64 e39 v38 h.1.1.1.1.1 (by decide +kernel)
  have v40:=hop inv false 73 e40 v39 h.1.1.1.1.2.1 (by decide +kernel)
  have v41:=hop inv false 64 e41 v40 h.1.1.1.1.2.2 (by decide +kernel)
  have v42:=hop inv true 43 e42 v38 h.1.1.1.2.1.1 (by decide +kernel)
  have v43:=hop inv true 46 e43 v42 h.1.1.1.2.1.2 (by decide +kernel)
  have v44:=hop inv false 45 e44 v43 h.1.1.1.2.2.1 (by decide +kernel)
  have v45:=hop inv false 24 e45 v41 h.1.1.1.2.2.2 (by decide +kernel)
  have v46:=hop inv false 72 e46 v41 h.1.1.2.1.1.1 (by decide +kernel)
  have v47:=hop inv false 73 e47 v42 h.1.1.2.1.1.2 (by decide +kernel)
  have v48:=hop inv false 78 e48 v42 h.1.1.2.1.2.1 (by decide +kernel)
  have v49:=hop inv false 73 e49 v48 h.1.1.2.1.2.2 (by decide +kernel)
  have v50:=hop inv true 59 e50 v49 h.1.1.2.2.1.1 (by decide +kernel)
  have v51:=hop inv false 75 e51 v50 h.1.1.2.2.1.2 (by decide +kernel)
  have v52:=hop inv true 70 e52 v38 h.1.1.2.2.2.1 (by decide +kernel)
  have v53:=hop inv true 76 e53 v52 h.1.1.2.2.2.2 (by decide +kernel)
  have v54:=hop inv true 78 e54 v42 h.1.2.1.1.1.1 (by decide +kernel)
  have v55:=hop inv false 57 e55 v54 h.1.2.1.1.1.2 (by decide +kernel)
  have v56:=hop inv true 80 e56 v42 h.1.2.1.1.2.1 (by decide +kernel)
  have v57:=hop inv true 67 e57 v41 h.1.2.1.1.2.2 (by decide +kernel)
  have v58:=hop inv false 75 e58 v57 h.1.2.1.2.1.1 (by decide +kernel)
  have v59:=hop inv true 68 e59 v58 h.1.2.1.2.1.2 (by decide +kernel)
  have v60:=hop inv false 67 e60 v42 h.1.2.1.2.2.1 (by decide +kernel)
  have v61:=hop inv true 64 e61 v41 h.1.2.1.2.2.2 (by decide +kernel)
  have v62:=hop inv true 78 e62 v55 h.1.2.2.1.1.1 (by decide +kernel)
  have v63:=hop inv true 75 e63 v38 h.1.2.2.1.1.2 (by decide +kernel)
  have v64:=hop inv false 73 e64 v38 h.1.2.2.1.2.1 (by decide +kernel)
  have v65:=hop inv false 65 e65 v64 h.1.2.2.1.2.2 (by decide +kernel)
  have v66:=hop inv true 72 e66 v65 h.1.2.2.2.1.1 (by decide +kernel)
  have v67:=hop inv true 73 e67 v66 h.1.2.2.2.1.2 (by decide +kernel)
  have v68:=hop inv false 78 e68 v41 h.1.2.2.2.2.1 (by decide +kernel)
  have v69:=hop inv false 73 e69 v42 h.1.2.2.2.2.2 (by decide +kernel)
  have v70:=hop inv false 66 e70 v38 h.2.1.1.1.1.1 (by decide +kernel)
  have v71:=hop inv true 73 e71 v55 h.2.1.1.1.1.2 (by decide +kernel)
  have v72:=hop inv true 65 e72 v56 h.2.1.1.1.2.1 (by decide +kernel)
  have v73:=hop inv false 66 e73 v43 h.2.1.1.1.2.2 (by decide +kernel)
  have v74:=hop inv false 66 e74 v42 h.2.1.1.2.1.1 (by decide +kernel)
  have v75:=hop inv true 77 e75 v50 h.2.1.1.2.1.2 (by decide +kernel)
  have v76:=hop inv false 78 e76 v51 h.2.1.1.2.2.1 (by decide +kernel)
  have v77:=hop inv true 79 e77 v53 h.2.1.1.2.2.2 (by decide +kernel)
  have v78:=hop inv false 79 e78 v53 h.2.1.2.1.1.1 (by decide +kernel)
  have v79:=hop inv false 75 e79 v38 h.2.1.2.1.1.2 (by decide +kernel)
  have v80:=hop inv false 81 e80 v50 h.2.1.2.1.2.1 (by decide +kernel)
  have v81:=hop inv true 72 e81 v51 h.2.1.2.1.2.2 (by decide +kernel)
  have v82:=hop inv false 81 e82 v51 h.2.1.2.2.1.1 (by decide +kernel)
  have v83:=hop inv false 77 e83 v51 h.2.1.2.2.1.2 (by decide +kernel)
  have v84:=hop inv false 62 e84 v51 h.2.1.2.2.2.1 (by decide +kernel)
  have v85:=hop inv false 78 e85 v53 h.2.1.2.2.2.2 (by decide +kernel)
  have v86:=hop inv false 79 e86 v56 h.2.2.1.1.1.1 (by decide +kernel)
  have v87:=hop inv true 74 e87 v59 h.2.2.1.1.1.2 (by decide +kernel)
  have v88:=hop inv true 67 e88 v87 h.2.2.1.1.2.1 (by decide +kernel)
  have v89:=hop inv true 72 e89 v42 h.2.2.1.1.2.2 (by decide +kernel)
  have v90:=hop inv true 68 e90 v51 h.2.2.1.2.1.1 (by decide +kernel)
  have v91:=hop inv true 76 e91 v51 h.2.2.1.2.1.2 (by decide +kernel)
  have v92:=hop inv false 76 e92 v55 h.2.2.1.2.2.1 (by decide +kernel)
  have v93:=hop inv false 74 e93 v50 h.2.2.1.2.2.2 (by decide +kernel)
  have v94:=hop inv false 83 e94 v51 h.2.2.2.1.1.1 (by decide +kernel)
  have v95:=hop inv false 78 e95 v51 h.2.2.2.1.1.2 (by decide +kernel)
  have v96:=hop inv true 77 e96 v51 h.2.2.2.1.2.1 (by decide +kernel)
  have v97:=hop inv true 77 e97 v51 h.2.2.2.1.2.2 (by decide +kernel)
  have v98:=hop inv true 79 e98 v53 h.2.2.2.2.1.1 (by decide +kernel)
  have v99:=hop inv true 79 e99 v51 h.2.2.2.2.1.2 (by decide +kernel)
  have v100:=hop inv false 79 e100 v51 h.2.2.2.2.2.1 (by decide +kernel)
  have v101:=hop inv false 79 e101 v51 h.2.2.2.2.2.2 (by decide +kernel)
  exact ⟨⟨⟨⟨⟨port v41,⟨port v42,port v44⟩⟩,⟨port v45,⟨port v46,port v47⟩⟩⟩,⟨⟨port v48,⟨port v50,port v51⟩⟩,⟨⟨port v52,port v53⟩,⟨port v55,port v56⟩⟩⟩⟩,⟨⟨⟨port v59,⟨port v60,port v61⟩⟩,⟨port v62,⟨port v63,port v67⟩⟩⟩,⟨⟨port v68,⟨port v69,port v70⟩⟩,⟨⟨port v71,port v72⟩,⟨port v73,port v74⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v75,⟨port v76,port v77⟩⟩,⟨port v78,⟨port v79,port v80⟩⟩⟩,⟨⟨port v81,⟨port v82,port v83⟩⟩,⟨⟨port v84,port v85⟩,⟨port v86,port v88⟩⟩⟩⟩,⟨⟨⟨port v89,⟨port v90,port v91⟩⟩,⟨port v92,⟨port v93,port v94⟩⟩⟩,⟨⟨port v95,⟨port v96,port v97⟩⟩,⟨⟨port v98,port v99⟩,⟨port v100,port v101⟩⟩⟩⟩⟩⟩
#print axioms build1
end CollatzConjecture.RayEighthGraphBook

namespace CollatzConjecture.RayEighthGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RayEighthLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
def t0of8 : Tree := (.fork (.leaf 4 e5 e76)
(.fork (.fork (.fork (.fork (.fork (.leaf 9 e20 e50)
(.leaf 9 e20 e82))
(.leaf 8 e5 e51))
(.fork (.fork (.leaf 9 e5 e51)
(.fork (.fork (.leaf 11 e21 e76)
(.fork (.leaf 12 e3 e53)
(.leaf 12 e30 e82)))
(.leaf 10 e6 e41)))
(.fork (.leaf 9 e6 e41)
(.fork (.fork (.fork (.leaf 12 e5 e76)
(.leaf 12 e5 e51))
(.fork (.fork (.leaf 13 e5 e76)
(.leaf 13 e5 e51))
(.fork (.leaf 13 e25 e50)
(.fork (.leaf 14 e5 e51)
(.leaf 14 e16 e46)))))
(.leaf 10 e21 e82)))))
(.fork (.fork (.fork (.fork (.leaf 10 e3 e47)
(.leaf 10 e5 e71))
(.leaf 9 e5 e53))
(.fork (.leaf 9 e3 e47)
(.fork (.leaf 10 e5 e53)
(.fork (.fork (.fork (.leaf 13 e5 e72)
(.fork (.fork (.leaf 15 e22 e42)
(.fork (.leaf 16 e31 e100)
(.leaf 16 e21 e99)))
(.leaf 14 e5 e47)))
(.fork (.fork (.leaf 14 e26 e101)
(.fork (.fork (.leaf 16 e17 e88)
(.leaf 16 e20 e84))
(.leaf 15 e3 e47)))
(.leaf 13 e5 e47)))
(.leaf 11 e6 e42)))))
(.leaf 7 e5 e51)))
(.fork (.fork (.fork (.fork (.leaf 9 e5 e51)
(.fork (.fork (.fork (.fork (.leaf 13 e8 e41)
(.leaf 13 e24 e81))
(.fork (.fork (.leaf 14 e29 e90)
(.fork (.fork (.fork (.leaf 17 e37 e90)
(.fork (.leaf 18 e20 e76)
(.leaf 18 e14 e46)))
(.leaf 16 e24 e81))
(.leaf 15 e8 e41)))
(.fork (.leaf 14 e8 e41)
(.fork (.fork (.fork (.leaf 17 e13 e47)
(.leaf 17 e6 e86))
(.fork (.leaf 17 e13 e59)
(.leaf 17 e4 e46)))
(.leaf 15 e5 e51)))))
(.fork (.leaf 12 e24 e81)
(.leaf 12 e8 e41)))
(.fork (.leaf 11 e24 e81)
(.leaf 11 e29 e90))))
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 15 e5 e78)
(.leaf 15 e5 e50))
(.fork (.leaf 15 e31 e95)
(.leaf 15 e6 e53)))
(.leaf 13 e24 e81))
(.leaf 12 e5 e51))
(.fork (.fork (.fork (.fork (.fork (.leaf 16 e28 e94)
(.leaf 16 e5 e51))
(.fork (.leaf 16 e34 e96)
(.leaf 16 e6 e79)))
(.fork (.leaf 15 e5 e51)
(.leaf 15 e34 e96)))
(.fork (.leaf 14 e5 e51)
(.fork (.leaf 15 e6 e47)
(.leaf 15 e32 e89))))
(.leaf 12 e24 e81)))
(.fork (.leaf 11 e5 e51)
(.fork (.fork (.fork (.leaf 14 e24 e50)
(.leaf 14 e21 e48))
(.fork (.fork (.leaf 15 e24 e50)
(.fork (.leaf 16 e21 e82)
(.leaf 16 e35 e73)))
(.fork (.leaf 15 e35 e73)
(.leaf 15 e21 e82))))
(.leaf 12 e5 e77))))
(.fork (.leaf 10 e5 e51)
(.fork (.leaf 11 e5 e78)
(.fork (.leaf 12 e5 e53)
(.leaf 12 e8 e41))))))
(.leaf 7 e20 e82))
(.fork (.fork (.fork (.fork (.leaf 10 e20 e81)
(.leaf 10 e20 e82))
(.fork (.leaf 10 e3 e41)
(.leaf 10 e8 e41)))
(.leaf 8 e0 e44))
(.fork (.fork (.fork (.fork (.leaf 11 e6 e56)
(.leaf 11 e32 e81))
(.leaf 10 e0 e44))
(.fork (.fork (.leaf 11 e20 e76)
(.leaf 11 e3 e69))
(.leaf 10 e6 e56)))
(.leaf 8 e20 e82))))))
theorem ok0of8 : Row314BinaryJoin.check 0 8 t0of8=true := by decide +kernel
theorem go0of8 {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (a : Got0 P H) (b : Got1 P H) : Result H (X P false) (X P true) 0 8 :=
  Row314BinaryJoin.sound inv 0 8 t0of8 ok0of8 ⟨⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩,
⟨⟨⟨⟨⟨⟨a.1.2.2.2.2.2,b.1.1.2.1.2.1⟩,
⟨a.1.2.2.2.2.2,b.2.1.2.1.2.1⟩⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩⟩,
⟨⟨⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩,
⟨⟨⟨a.2.1.1.1.1,b.2.1.1.1.2.1⟩,
⟨⟨a.1.1.1.1.2,b.1.1.2.2.1.2⟩,
⟨a.2.2.1.1.2,b.2.1.2.1.2.1⟩⟩⟩,
⟨a.1.1.2.1.1,b.1.1.1.1.1⟩⟩⟩,
⟨⟨a.1.1.2.1.1,b.1.1.1.1.1⟩,
⟨⟨⟨⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩⟩,
⟨⟨⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩⟩,
⟨⟨a.2.1.2.1.1,b.1.1.2.1.2.1⟩,
⟨⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩,
⟨a.1.2.2.1.2,b.1.1.1.2.2.1⟩⟩⟩⟩⟩,
⟨a.2.1.1.1.1,b.2.1.2.1.2.1⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨a.1.1.1.1.2,b.1.1.1.2.2.2⟩,
⟨a.1.1.1.2.2,b.1.2.2.2.1.1⟩⟩,
⟨a.1.1.1.2.2,b.1.1.2.2.1.2⟩⟩,
⟨⟨a.1.1.1.1.2,b.1.1.1.2.2.2⟩,
⟨⟨a.1.1.1.2.2,b.1.1.2.2.1.2⟩,
⟨⟨⟨⟨a.1.1.1.2.2,b.1.2.2.2.1.2⟩,
⟨⟨⟨a.2.1.1.1.2,b.1.1.1.1.2.1⟩,
⟨⟨a.2.2.1.2.1,b.2.2.2.2.2.1⟩,
⟨a.2.1.1.1.1,b.2.2.2.2.1.2⟩⟩⟩,
⟨a.1.1.1.2.2,b.1.1.1.2.2.2⟩⟩⟩,
⟨⟨⟨a.2.1.2.1.2,b.2.2.2.2.2.2⟩,
⟨⟨⟨a.1.2.2.2.1,b.2.1.2.2.2.2⟩,
⟨a.1.2.2.2.2.2,b.2.1.2.2.1.1⟩⟩,
⟨a.1.1.1.1.2,b.1.1.1.2.2.2⟩⟩⟩,
⟨a.1.1.1.2.2,b.1.1.1.2.2.2⟩⟩⟩,
⟨a.1.1.2.1.1,b.1.1.1.1.2.1⟩⟩⟩⟩⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩⟩⟩,
⟨⟨⟨⟨⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩,
⟨⟨⟨⟨⟨a.1.1.2.2.1,b.1.1.1.1.1⟩,
⟨a.2.1.1.2.2,b.2.1.2.1.1⟩⟩,
⟨⟨⟨a.2.2.1.1.1,b.2.2.1.1.2.1⟩,
⟨⟨⟨⟨a.2.2.2.2.2.2,b.2.2.1.1.2.1⟩,
⟨⟨a.1.2.2.2.2.2,b.2.1.1.1.2.1⟩,
⟨a.1.2.1.2.2,b.1.1.1.2.2.1⟩⟩⟩,
⟨a.2.1.1.2.2,b.2.1.2.1.1⟩⟩,
⟨a.1.1.2.2.1,b.1.1.1.1.1⟩⟩⟩,
⟨⟨a.1.1.2.2.1,b.1.1.1.1.1⟩,
⟨⟨⟨⟨a.1.2.1.2.1,b.1.1.1.2.2.2⟩,
⟨a.1.1.2.1.1,b.2.1.2.2.2.1⟩⟩,
⟨⟨a.1.2.1.2.1,b.1.2.1.1.1⟩,
⟨a.1.1.1.2.1,b.1.1.1.2.2.1⟩⟩⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩⟩⟩⟩⟩,
⟨⟨a.2.1.1.2.2,b.2.1.2.1.1⟩,
⟨a.1.1.2.2.1,b.1.1.1.1.1⟩⟩⟩,
⟨⟨a.2.1.1.2.2,b.2.1.2.1.1⟩,
⟨a.2.2.1.1.1,b.2.2.1.1.2.1⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨⟨⟨a.1.1.1.2.2,b.2.1.1.2.1⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.1⟩⟩,
⟨⟨a.2.2.1.2.1,b.2.2.2.1.1⟩,
⟨a.1.1.2.1.1,b.1.1.2.2.1.2⟩⟩⟩,
⟨a.2.1.1.2.2,b.2.1.2.1.1⟩⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩⟩,
⟨⟨⟨⟨⟨⟨a.2.1.2.2.2,b.2.2.1.2.2.2⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩⟩,
⟨⟨a.2.2.2.1.2,b.2.2.2.1.2.1⟩,
⟨a.1.1.2.1.1,b.2.1.1.2.2.1⟩⟩⟩,
⟨⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩,
⟨a.2.2.2.1.2,b.2.2.2.1.2.1⟩⟩⟩,
⟨⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩,
⟨⟨a.1.1.2.1.1,b.1.1.1.2.2.2⟩,
⟨a.2.2.1.2.2,b.2.2.1.1.1⟩⟩⟩⟩,
⟨a.2.1.1.2.2,b.2.1.2.1.1⟩⟩⟩,
⟨⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩,
⟨⟨⟨⟨a.2.1.1.2.2,b.1.1.2.1.2.1⟩,
⟨a.2.1.1.1.1,b.1.1.2.1.1⟩⟩,
⟨⟨⟨a.2.1.1.2.2,b.1.1.2.1.2.1⟩,
⟨⟨a.2.1.1.1.1,b.2.1.2.1.2.1⟩,
⟨a.2.2.2.2.1,b.1.2.2.2.2.1⟩⟩⟩,
⟨⟨a.2.2.2.2.1,b.1.2.2.2.2.1⟩,
⟨a.2.1.1.1.1,b.2.1.2.1.2.1⟩⟩⟩⟩,
⟨a.1.1.1.2.2,b.2.1.1.1.2.2⟩⟩⟩⟩,
⟨⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩,
⟨⟨a.1.1.1.2.2,b.2.1.1.2.1⟩,
⟨⟨a.1.1.1.2.2,b.1.1.2.2.1.2⟩,
⟨a.1.1.2.2.1,b.1.1.1.1.1⟩⟩⟩⟩⟩⟩,
⟨a.1.2.2.2.2.2,b.2.1.2.1.2.1⟩⟩,
⟨⟨⟨⟨⟨a.1.2.2.2.2.2,b.2.1.2.1.1⟩,
⟨a.1.2.2.2.2.2,b.2.1.2.1.2.1⟩⟩,
⟨⟨a.1.1.1.1.2,b.1.1.1.1.1⟩,
⟨a.1.1.2.2.1,b.1.1.1.1.1⟩⟩⟩,
⟨a.1.1.1.1.1,b.1.1.1.1.2.2⟩⟩,
⟨⟨⟨⟨⟨a.1.1.2.1.1,b.1.1.2.2.2.2⟩,
⟨a.2.2.1.2.2,b.2.1.2.1.1⟩⟩,
⟨a.1.1.1.1.1,b.1.1.1.1.2.2⟩⟩,
⟨⟨⟨a.1.2.2.2.2.2,b.2.1.1.1.2.1⟩,
⟨a.1.1.1.1.2,b.1.2.2.1.2.1⟩⟩,
⟨a.1.1.2.1.1,b.1.1.2.2.2.2⟩⟩⟩,
⟨a.1.2.2.2.2.2,b.2.1.2.1.2.1⟩⟩⟩⟩⟩⟩
#print axioms go0of8
def t4of8 : Tree := (.fork (.fork (.fork (.leaf 6 e5 e84)
(.fork (.fork (.leaf 8 e6 e56)
(.fork (.fork (.leaf 10 e25 e82)
(.leaf 10 e21 e90))
(.fork (.fork (.fork (.leaf 12 e25 e82)
(.fork (.leaf 13 e11 e46)
(.leaf 13 e3 e41)))
(.fork (.leaf 12 e21 e90)
(.fork (.fork (.fork (.leaf 15 e12 e46)
(.leaf 15 e20 e74))
(.leaf 14 e20 e97))
(.leaf 13 e25 e82))))
(.leaf 10 e36 e81))))
(.fork (.leaf 8 e36 e81)
(.leaf 8 e21 e90))))
(.leaf 5 e5 e76))
(.fork (.fork (.fork (.leaf 7 e21 e90)
(.fork (.leaf 8 e3 e56)
(.fork (.leaf 9 e3 e42)
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 16 e4 e56)
(.leaf 16 e4 e45))
(.fork (.fork (.leaf 17 e16 e46)
(.fork (.leaf 18 e13 e46)
(.fork (.leaf 19 e10 e41)
(.fork (.leaf 20 e5 e46)
(.leaf 20 e5 e51)))))
(.fork (.leaf 17 e4 e45)
(.leaf 17 e4 e56))))
(.fork (.leaf 15 e4 e45)
(.leaf 15 e4 e56)))
(.fork (.leaf 14 e4 e45)
(.leaf 14 e4 e56)))
(.leaf 12 e3 e41))
(.fork (.fork (.leaf 13 e3 e41)
(.fork (.fork (.leaf 15 e13 e45)
(.leaf 15 e4 e42))
(.fork (.leaf 15 e7 e59)
(.leaf 15 e21 e90))))
(.leaf 12 e4 e50)))
(.leaf 10 e4 e60)))))
(.leaf 6 e5 e76))
(.fork (.leaf 6 e21 e90)
(.fork (.leaf 7 e5 e76)
(.fork (.fork (.fork (.fork (.leaf 11 e5 e90)
(.leaf 11 e5 e84))
(.leaf 10 e4 e59))
(.fork (.leaf 10 e5 e90)
(.leaf 10 e5 e84)))
(.leaf 8 e3 e41))))))
theorem ok4of8 : Row314BinaryJoin.check 4 8 t4of8=true := by decide +kernel
theorem go4of8 {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (a : Got0 P H) (b : Got1 P H) : Result H (X P false) (X P true) 4 8 :=
  Row314BinaryJoin.sound inv 4 8 t4of8 ok4of8 ⟨⟨⟨⟨a.1.1.1.2.2,b.2.1.2.2.1.1⟩,
⟨⟨⟨a.1.1.2.1.1,b.1.1.2.2.2.2⟩,
⟨⟨⟨a.2.1.2.1.1,b.2.1.2.1.2.1⟩,
⟨a.2.1.1.1.1,b.2.2.1.1.2.1⟩⟩,
⟨⟨⟨⟨a.2.1.2.1.1,b.2.1.2.1.2.1⟩,
⟨⟨a.1.2.1.1.1,b.1.1.1.2.2.1⟩,
⟨a.1.1.1.1.2,b.1.1.1.1.1⟩⟩⟩,
⟨⟨a.2.1.1.1.1,b.2.2.1.1.2.1⟩,
⟨⟨⟨⟨a.1.2.1.1.2,b.1.1.1.2.2.1⟩,
⟨a.1.2.2.2.2.2,b.1.2.2.2.2.2⟩⟩,
⟨a.1.2.2.2.2.2,b.2.2.2.1.2.2⟩⟩,
⟨a.2.1.2.1.1,b.2.1.2.1.2.1⟩⟩⟩⟩,
⟨a.2.2.2.2.2.1,b.2.1.2.1.1⟩⟩⟩⟩,
⟨⟨a.2.2.2.2.2.1,b.2.1.2.1.1⟩,
⟨a.2.1.1.1.1,b.2.2.1.1.2.1⟩⟩⟩⟩,
⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩⟩,
⟨⟨⟨⟨a.2.1.1.1.1,b.2.2.1.1.2.1⟩,
⟨⟨a.1.1.1.1.2,b.1.1.2.2.2.2⟩,
⟨⟨a.1.1.1.1.2,b.1.1.1.1.2.1⟩,
⟨⟨⟨⟨⟨⟨⟨⟨a.1.1.1.2.1,b.1.1.2.2.2.2⟩,
⟨a.1.1.1.2.1,b.1.1.1.2.1⟩⟩,
⟨⟨⟨a.1.2.2.1.2,b.1.1.1.2.2.1⟩,
⟨⟨a.1.2.1.2.1,b.1.1.1.2.2.1⟩,
⟨⟨a.1.1.2.2.2,b.1.1.1.1.1⟩,
⟨⟨a.1.1.1.2.2,b.1.1.1.2.2.1⟩,
⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩⟩⟩⟩⟩,
⟨⟨a.1.1.1.2.1,b.1.1.1.2.1⟩,
⟨a.1.1.1.2.1,b.1.1.2.2.2.2⟩⟩⟩⟩,
⟨⟨a.1.1.1.2.1,b.1.1.1.2.1⟩,
⟨a.1.1.1.2.1,b.1.1.2.2.2.2⟩⟩⟩,
⟨⟨a.1.1.1.2.1,b.1.1.1.2.1⟩,
⟨a.1.1.1.2.1,b.1.1.2.2.2.2⟩⟩⟩,
⟨a.1.1.1.1.2,b.1.1.1.1.1⟩⟩,
⟨⟨⟨a.1.1.1.1.2,b.1.1.1.1.1⟩,
⟨⟨⟨a.1.2.1.2.1,b.1.1.1.2.1⟩,
⟨a.1.1.1.2.1,b.1.1.1.1.2.1⟩⟩,
⟨⟨a.1.1.2.1.2,b.1.2.1.1.1⟩,
⟨a.2.1.1.1.1,b.2.2.1.1.2.1⟩⟩⟩⟩,
⟨a.1.1.1.2.1,b.1.1.2.1.2.1⟩⟩⟩,
⟨a.1.1.1.2.1,b.1.2.1.1.2.1⟩⟩⟩⟩⟩,
⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩⟩,
⟨⟨a.2.1.1.1.1,b.2.2.1.1.2.1⟩,
⟨⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩,
⟨⟨⟨⟨⟨a.1.1.1.2.2,b.2.2.1.1.2.1⟩,
⟨a.1.1.1.2.2,b.2.1.2.2.1.1⟩⟩,
⟨a.1.1.1.2.1,b.1.2.1.1.1⟩⟩,
⟨⟨a.1.1.1.2.2,b.2.2.1.1.2.1⟩,
⟨a.1.1.1.2.2,b.2.1.2.2.1.1⟩⟩⟩,
⟨a.1.1.1.1.2,b.1.1.1.1.1⟩⟩⟩⟩⟩⟩
#print axioms go4of8
def t2of4 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 8 e6 e52)
(.fork (.fork (.leaf 10 e6 e53)
(.fork (.fork (.leaf 12 e30 e90)
(.fork (.leaf 13 e3 e63)
(.leaf 13 e19 e80)))
(.leaf 11 e6 e62)))
(.leaf 9 e3 e68)))
(.fork (.fork (.fork (.fork (.leaf 11 e6 e52)
(.leaf 11 e8 e42))
(.fork (.fork (.leaf 12 e6 e85)
(.leaf 12 e6 e52))
(.fork (.fork (.leaf 13 e6 e85)
(.leaf 13 e6 e52))
(.fork (.fork (.fork (.leaf 15 e4 e47)
(.leaf 15 e24 e75))
(.leaf 14 e4 e59))
(.leaf 13 e0 e41)))))
(.fork (.leaf 10 e6 e52)
(.leaf 10 e3 e56)))
(.leaf 8 e5 e83)))
(.fork (.leaf 7 e5 e83)
(.leaf 7 e6 e52)))
(.fork (.fork (.fork (.leaf 8 e6 e78)
(.fork (.fork (.fork (.fork (.fork (.leaf 13 e27 e81)
(.leaf 13 e19 e93))
(.leaf 12 e30 e90))
(.fork (.fork (.fork (.fork (.fork (.leaf 16 e5 e51)
(.fork (.fork (.leaf 18 e3 e67)
(.leaf 18 e5 e98))
(.leaf 17 e6 e55)))
(.leaf 15 e19 e50))
(.fork (.leaf 15 e3 e67)
(.fork (.fork (.leaf 17 e15 e45)
(.leaf 17 e15 e47))
(.fork (.fork (.leaf 18 e15 e47)
(.leaf 18 e15 e45))
(.leaf 17 e3 e45)))))
(.fork (.fork (.fork (.leaf 16 e6 e53)
(.leaf 16 e5 e76))
(.leaf 15 e6 e92))
(.leaf 14 e30 e90)))
(.fork (.fork (.fork (.leaf 15 e7 e61)
(.leaf 15 e23 e42))
(.fork (.fork (.leaf 16 e7 e61)
(.fork (.leaf 17 e25 e76)
(.leaf 17 e20 e81)))
(.leaf 15 e19 e93)))
(.leaf 13 e30 e90))))
(.fork (.leaf 11 e30 e90)
(.fork (.fork (.leaf 13 e25 e50)
(.leaf 13 e25 e91))
(.leaf 12 e0 e41))))
(.fork (.leaf 10 e30 e90)
(.fork (.fork (.fork (.leaf 13 e6 e47)
(.leaf 13 e6 e70))
(.leaf 12 e33 e82))
(.fork (.leaf 12 e6 e47)
(.leaf 12 e6 e70))))))
(.fork (.leaf 8 e6 e77)
(.leaf 8 e30 e90)))
(.leaf 6 e5 e83)))
(.fork (.leaf 5 e5 e83)
(.fork (.fork (.leaf 7 e5 e76)
(.leaf 7 e3 e47))
(.fork (.fork (.leaf 8 e5 e76)
(.leaf 8 e3 e47))
(.fork (.leaf 8 e3 e60)
(.fork (.leaf 9 e3 e47)
(.leaf 9 e5 e76)))))))
(.fork (.fork (.fork (.leaf 6 e0 e44)
(.leaf 6 e20 e81))
(.fork (.fork (.leaf 7 e0 e44)
(.leaf 7 e20 e81))
(.leaf 6 e6 e53)))
(.leaf 4 e5 e83)))
theorem ok2of4 : Row314BinaryJoin.check 2 4 t2of4=true := by decide +kernel
theorem go2of4 {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (a : Got0 P H) (b : Got1 P H) : Result H (X P false) (X P true) 2 4 :=
  Row314BinaryJoin.sound inv 2 4 t2of4 ok2of4 ⟨⟨⟨⟨⟨⟨⟨a.1.1.2.1.1,b.1.1.2.2.1.1⟩,
⟨⟨⟨a.1.1.2.1.1,b.1.1.2.2.1.2⟩,
⟨⟨⟨a.2.2.1.1.2,b.2.2.1.1.2.1⟩,
⟨⟨a.1.1.1.1.2,b.1.2.1.2.2.1⟩,
⟨a.1.2.2.2.2.1,b.2.1.1.2.2.2⟩⟩⟩,
⟨a.1.1.2.1.1,b.1.2.1.2.1⟩⟩⟩,
⟨a.1.1.1.1.2,b.1.2.2.1.1⟩⟩⟩,
⟨⟨⟨⟨⟨a.1.1.2.1.1,b.1.1.2.2.1.1⟩,
⟨a.1.1.2.2.1,b.1.1.1.1.2.1⟩⟩,
⟨⟨⟨a.1.1.2.1.1,b.2.1.2.2.1.2⟩,
⟨a.1.1.2.1.1,b.1.1.2.2.1.1⟩⟩,
⟨⟨⟨a.1.1.2.1.1,b.2.1.2.2.1.2⟩,
⟨a.1.1.2.1.1,b.1.1.2.2.1.1⟩⟩,
⟨⟨⟨⟨a.1.1.1.2.1,b.1.1.1.2.2.2⟩,
⟨a.2.1.1.2.2,b.2.1.1.1.1⟩⟩,
⟨a.1.1.1.2.1,b.1.2.1.1.1⟩⟩,
⟨a.1.1.1.1.1,b.1.1.1.1.1⟩⟩⟩⟩⟩,
⟨⟨a.1.1.2.1.1,b.1.1.2.2.1.1⟩,
⟨a.1.1.1.1.2,b.1.1.2.2.2.2⟩⟩⟩,
⟨a.1.1.1.2.2,b.2.1.2.1.2.2⟩⟩⟩,
⟨⟨a.1.1.1.2.2,b.2.1.2.1.2.2⟩,
⟨a.1.1.2.1.1,b.1.1.2.2.1.1⟩⟩⟩,
⟨⟨⟨⟨a.1.1.2.1.1,b.2.1.1.2.1⟩,
⟨⟨⟨⟨⟨⟨a.2.1.2.2.1,b.2.1.2.1.1⟩,
⟨a.1.2.2.2.2.1,b.2.2.1.2.2.1⟩⟩,
⟨a.2.2.1.1.2,b.2.2.1.1.2.1⟩⟩,
⟨⟨⟨⟨⟨⟨a.1.1.1.2.2,b.1.1.2.1.2.2⟩,
⟨⟨⟨a.1.1.1.1.2,b.1.2.1.2.2.2⟩,
⟨a.1.1.1.2.2,b.2.2.2.2.1.1⟩⟩,
⟨a.1.1.2.1.1,b.1.1.2.2.2.1⟩⟩⟩,
⟨a.1.2.2.2.2.1,b.1.1.2.1.2.1⟩⟩,
⟨⟨a.1.1.1.1.2,b.1.2.1.2.2.2⟩,
⟨⟨⟨a.1.2.2.1.1,b.1.1.1.2.1⟩,
⟨a.1.2.2.1.1,b.1.1.1.2.2.2⟩⟩,
⟨⟨⟨a.1.2.2.1.1,b.1.1.1.2.2.2⟩,
⟨a.1.2.2.1.1,b.1.1.1.2.1⟩⟩,
⟨a.1.1.1.1.2,b.1.1.1.2.1⟩⟩⟩⟩⟩,
⟨⟨⟨⟨a.1.1.2.1.1,b.1.1.2.2.1.2⟩,
⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩⟩,
⟨a.1.1.2.1.1,b.2.2.1.2.1⟩⟩,
⟨a.2.2.1.1.2,b.2.2.1.1.2.1⟩⟩⟩,
⟨⟨⟨⟨a.1.1.2.1.2,b.1.2.1.1.2.2⟩,
⟨a.2.1.1.2.1,b.1.1.1.1.2.1⟩⟩,
⟨⟨⟨a.1.1.2.1.2,b.1.2.1.1.2.2⟩,
⟨⟨a.2.1.2.1.1,b.2.1.1.1.2.1⟩,
⟨a.1.2.2.2.2.2,b.2.1.2.1.1⟩⟩⟩,
⟨a.1.2.2.2.2.1,b.2.2.1.2.2.1⟩⟩⟩,
⟨a.2.2.1.1.2,b.2.2.1.1.2.1⟩⟩⟩⟩,
⟨⟨a.2.2.1.1.2,b.2.2.1.1.2.1⟩,
⟨⟨⟨a.2.1.2.1.1,b.1.1.2.1.2.1⟩,
⟨a.2.1.2.1.1,b.2.2.1.1.2.2⟩⟩,
⟨a.1.1.1.1.1,b.1.1.1.1.1⟩⟩⟩⟩,
⟨⟨a.2.2.1.1.2,b.2.2.1.1.2.1⟩,
⟨⟨⟨⟨a.1.1.2.1.1,b.1.1.1.2.2.2⟩,
⟨a.1.1.2.1.1,b.1.2.2.1.2.2⟩⟩,
⟨a.2.2.2.1.1,b.2.1.2.1.2.1⟩⟩,
⟨⟨a.1.1.2.1.1,b.1.1.1.2.2.2⟩,
⟨a.1.1.2.1.1,b.1.2.2.1.2.2⟩⟩⟩⟩⟩⟩,
⟨⟨a.1.1.2.1.1,b.2.1.1.1.2.2⟩,
⟨a.2.2.1.1.2,b.2.2.1.1.2.1⟩⟩⟩,
⟨a.1.1.1.2.2,b.2.1.2.1.2.2⟩⟩⟩,
⟨⟨a.1.1.1.2.2,b.2.1.2.1.2.2⟩,
⟨⟨⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩,
⟨a.1.1.1.1.2,b.1.1.1.2.2.2⟩⟩,
⟨⟨⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩,
⟨a.1.1.1.1.2,b.1.1.1.2.2.2⟩⟩,
⟨⟨a.1.1.1.1.2,b.1.2.1.1.2.1⟩,
⟨⟨a.1.1.1.1.2,b.1.1.1.2.2.2⟩,
⟨a.1.1.1.2.2,b.2.1.1.1.2.1⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨a.1.1.1.1.1,b.1.1.1.1.2.2⟩,
⟨a.1.2.2.2.2.2,b.2.1.2.1.1⟩⟩,
⟨⟨⟨a.1.1.1.1.1,b.1.1.1.1.2.2⟩,
⟨a.1.2.2.2.2.2,b.2.1.2.1.1⟩⟩,
⟨a.1.1.2.1.1,b.1.1.2.2.1.2⟩⟩⟩,
⟨a.1.1.1.2.2,b.2.1.2.1.2.2⟩⟩⟩
#print axioms go2of4
def t1of2 : Tree := (.leaf 1 e6 e51)
theorem ok1of2 : Row314BinaryJoin.check 1 2 t1of2=true := by decide +kernel
theorem go1of2 {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (a : Got0 P H) (b : Got1 P H) : Result H (X P false) (X P true) 1 2 :=
  Row314BinaryJoin.sound inv 1 2 t1of2 ok1of2 ⟨a.1.1.2.1.1,b.1.1.2.1.2.2⟩
#print axioms go1of2
end CollatzConjecture.RayEighthGraphBook

namespace CollatzConjecture.RayEighthGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RayEighthLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
theorem close {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (x : Need0 P H) (y : Need1 P H) : Result H (X P false) (X P true) 0 1 := by
  have a := build0 inv x
  have b := build1 inv y
  exact (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (go0of8 inv a b) (go4of8 inv a b)) (go2of4 inv a b)) (go1of2 inv a b))
#print axioms close
end CollatzConjecture.RayEighthGraphBook

/-! Arithmetic tests and support constructors for the physical helpers of
the ray-40 graph. The buyer and both price limbs stay fixed for every edge. -/
namespace CollatzConjecture.RayEighthTicket
open ThreeHeightSixGateCertificates (Gate Form value)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314FootRank (Foot CompanionBook)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314StratifiedPrice (Floor)
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

def buyer (z : ℕ) := 82218939961339666+86566749478060032*z
def Ready (a s : ℕ) : Prop :=
  ∀ z, let c := a+s*z
       (Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*buyer z) ∨
       (Shield c ∧ c%576=82 ∧ c<buyer z)

def ordinary (a s : ℕ) : Prop :=
  a%2304=2098 ∧ s%9437184=0 ∧ a%9437184≠6010930 ∧
  a<2^30*82218939961339666 ∧ s≤2^30*86566749478060032
instance (a s : ℕ) : Decidable (ordinary a s) := by unfold ordinary;infer_instance

theorem admitFloor {a s : ℕ} (ok : ordinary a s)
    (f : ∀ z, Floor LowDonors (a+s*z)) : Ready a s := by
  obtain ⟨five,step,nr,l,r⟩:=ok
  intro z
  have mul : (s*z)%9437184=0 := by rw [Nat.mul_mod,step];simp
  have lt : a+s*z<2^30*buyer z := by
    unfold buyer
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ r)
  exact .inl ⟨f z,by omega,by unfold Row314OwnThreeFourFive.Raised;omega,lt⟩

theorem interior {rs : List Receipt} (book : PathData rs) (i : ℕ) (hi : i<rs.length)
    (a s : ℕ) (ok : ordinary a s)
    (eq : a%rs[i].gate.form.slope=rs[i].gate.form.constant%rs[i].gate.form.slope ∧
        s%rs[i].gate.form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inr (.inl ⟨rs,book,rs[i],List.getElem_mem _,?_⟩))
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

theorem companion {gs : List Gate} (book : CompanionBook gs)
    (i : ℕ) (hi : i<gs.length) (a s : ℕ)
    (eq : a%gs[i].form.slope=gs[i].form.constant%gs[i].form.slope ∧ s%gs[i].form.slope=0)
    (z : ℕ) : Foot (a+s*z) := by
  refine ⟨gs,book,gs[i],List.getElem_mem _,?_⟩
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

theorem called {f : Form} {gs ts : List Gate} (pair : Row314FootCallerCheap.Paired f gs)
    (book : CompanionBook ts) (i j : ℕ) (hi : i<gs.length) (hj : j<ts.length)
    (u p a s : ℕ) (ok : ordinary a s)
    (eq : a=gs[i].form.constant+gs[i].form.slope*u ∧ s=gs[i].form.slope*p ∧
      (f.constant+f.slope*u)%ts[j].form.slope=ts[j].form.constant%ts[j].form.slope ∧
      (f.slope*p)%ts[j].form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inl ⟨f,gs,pair,gs[i],List.getElem_mem _,u+p*z,?_,?_⟩)
  · unfold value
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
    exact companion book j hj _ _ eq.2.2 z
  · rw [eq.1,eq.2.1];unfold value;ring

theorem from127 {ts : List Gate} (book : CompanionBook ts)
    (i : ℕ) (hi : i<ts.length) (u p a s : ℕ) (ok : ordinary a s)
    (eq : a=36658+82944*u ∧ s=82944*p ∧
      (65170+147456*u)%ts[i].form.slope=ts[i].form.constant%ts[i].form.slope ∧
      (147456*p)%ts[i].form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inr (.inl ⟨u+p*z,?_,?_⟩)
  · change a+s*z=82+288*(127+288*(u+p*z))
    rw [eq.1,eq.2.1];ring
  · change Foot (82+288*(226+512*(u+p*z)))
    rw [show 82+288*(226+512*(u+p*z))=65170+147456*u+147456*p*z by ring]
    exact companion book i hi _ _ eq.2.2 z

theorem shielded {a s : ℕ}
    (arith : a%576=82 ∧ s%576=0 ∧ a<82218939961339666 ∧ s≤86566749478060032)
    (hit : ∀ z, Shield (a+s*z)) : Ready a s := by
  obtain ⟨one,step,l,r⟩:=arith
  intro z
  exact .inr ⟨hit z,by rw [Nat.add_mod,Nat.mul_mod,one,step];simp,
    Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ r)⟩

#print axioms admitFloor
#print axioms interior
#print axioms called
#print axioms from127
#print axioms shielded
end CollatzConjecture.RayEighthTicket

namespace CollatzConjecture.RayEighthTicket
set_option maxRecDepth 70000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
theorem p1 : Ready 236523476512759030066 249031044995078946816 :=
  interior .b124416_106674Path 4 (by decide +kernel) 236523476512759030066 249031044995078946816 (by decide +kernel) (by decide +kernel)
theorem p2 : Ready 76633606390133925734194 80686058578405578768384 :=
  interior .b124416_106674Path 3 (by decide +kernel) 76633606390133925734194 80686058578405578768384 (by decide +kernel) (by decide +kernel)
theorem p3 : Ready 1347075112326572913202 1418309623448535564288 :=
  interior .b124416_106674Path 1 (by decide +kernel) 1347075112326572913202 1418309623448535564288 (by decide +kernel) (by decide +kernel)
theorem p4 : Ready 544950089885393316004402 573767527668661893464064 :=
  interior .b124416_44722Path 7 (by decide +kernel) 544950089885393316004402 573767527668661893464064 (by decide +kernel) (by decide +kernel)
theorem p5 : Ready 399133366615290974770 420239888429195722752 :=
  interior .b41472_12772Path 0 (by decide +kernel) 399133366615290974770 420239888429195722752 (by decide +kernel) (by decide +kernel)
theorem p6 : Ready 11625601917555427347567154 12240373923598120393900032 :=
  interior .b41472_12772Path 0 (by decide +kernel) 11625601917555427347567154 12240373923598120393900032 (by decide +kernel) (by decide +kernel)
theorem p7 : Ready 7750401278370089571504946 8160249282398746929266688 :=
  called .of729_656 .of729_435 0 0 (by decide +kernel) (by decide +kernel) 273754023741619306 288230376151711744 7750401278370089571504946 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
theorem p8 : Ready 354785214769157541682 373546567492618420224 :=
  called .of729_114 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 3132866177462 3298534883328 354785214769157541682 373546567492618420224 (by decide +kernel) (by decide +kernel)
theorem p9 : Ready 484400079898231645704754 510015580149921683079168 :=
  interior .b41472_12772Path 0 (by decide +kernel) 484400079898231645704754 510015580149921683079168 (by decide +kernel) (by decide +kernel)
theorem p10 : Ready 161466693299410549547314 170005193383307227693056 :=
  interior .b124416_106674Path 4 (by decide +kernel) 161466693299410549547314 170005193383307227693056 (by decide +kernel) (by decide +kernel)
theorem p11 : Ready 5166934185580021708738354 5440166188265831286177792 :=
  called .of729_212 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 273754023741617292 288230376151711744 5166934185580021708738354 5440166188265831286177792 (by decide +kernel) (by decide +kernel)
theorem p12 : Ready 2583467092790011796523058 2720083094132915643088896 :=
  interior .b41472_22194Path 0 (by decide +kernel) 2583467092790011796523058 2720083094132915643088896 (by decide +kernel) (by decide +kernel)
theorem p13 : Ready 544950089885393128732978 573767527668661893464064 :=
  called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 14436247345749354 15199648742375424 544950089885393128732978 573767527668661893464064 (by decide +kernel) (by decide +kernel)
theorem p14 : Ready 8719201438166291605710130 9180280442698590295425024 :=
  interior .b41472_28338Path 0 (by decide +kernel) 8719201438166291605710130 9180280442698590295425024 (by decide +kernel) (by decide +kernel)
theorem p15 : Ready 4359600719083171729246258 4590140221349295147712512 :=
  interior .b41472_22194Path 0 (by decide +kernel) 4359600719083171729246258 4590140221349295147712512 (by decide +kernel) (by decide +kernel)
theorem p16 : Ready 3875200639185017069408818 4080124641199373464633344 :=
  interior .b41472_12772Path 0 (by decide +kernel) 3875200639185017069408818 4080124641199373464633344 (by decide +kernel) (by decide +kernel)
theorem p17 : Ready 322933386598753676071474 340010386766614455386112 :=
  interior .b41472_2404Path 0 (by decide +kernel) 322933386598753676071474 340010386766614455386112 (by decide +kernel) (by decide +kernel)
theorem p18 : Ready 68118761235676279228210 71720940958582736683008 :=
  interior .b41472_40420Path 0 (by decide +kernel) 68118761235676279228210 71720940958582736683008 (by decide +kernel) (by decide +kernel)
theorem p19 : Ready 86212807188902790897970 90771815900706276114432 :=
  interior .b41472_40420Path 6 (by decide +kernel) 86212807188902790897970 90771815900706276114432 (by decide +kernel) (by decide +kernel)
theorem p20 : Ready 69753611505332556799874866 73442243541588722363400192 :=
  interior .b124416_79026Path 15 (by decide +kernel) 69753611505332556799874866 73442243541588722363400192 (by decide +kernel) (by decide +kernel)
theorem p21 : Ready 31001605113481140877002802 32640997129594987717066752 :=
  interior .b41472_22194Path 0 (by decide +kernel) 31001605113481140877002802 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
theorem p22 : Ready 46502407670223021628232242 48961495694392481575600128 :=
  interior .b41472_23140Path 0 (by decide +kernel) 46502407670223021628232242 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
theorem p23 : Ready 9809101617937701665720626 10327815498035914082353152 :=
  called .of729_13 .of81_28 9 0 (by decide +kernel) (by decide +kernel) 75188788259115 79164837199872 9809101617937701665720626 10327815498035914082353152 (by decide +kernel) (by decide +kernel)
theorem p24 : Ready 44140957280718259537912114 46475169741161613370589184 :=
  interior .b41472_26596Path 5 (by decide +kernel) 44140957280718259537912114 46475169741161613370589184 (by decide +kernel) (by decide +kernel)
theorem p25 : Ready 8719201438166570199404338 9180280442698590295425024 :=
  interior .b41472_37042Path 0 (by decide +kernel) 8719201438166570199404338 9180280442698590295425024 (by decide +kernel) (by decide +kernel)
theorem p26 : Ready 20667736742320760840750386 21760664753063325144711168 :=
  called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 4380064379866019532 4611686018427387904 20667736742320760840750386 21760664753063325144711168 (by decide +kernel) (by decide +kernel)
theorem p27 : Ready 19158401597533966789426 20171514644601394692096 :=
  interior .b41472_13490Path 1 (by decide +kernel) 19158401597533966789426 20171514644601394692096 (by decide +kernel) (by decide +kernel)
theorem p28 : Ready 14713652426906086528683826 15491723247053871123529728 :=
  called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 129926226111748364 136796838681378816 14713652426906086528683826 15491723247053871123529728 (by decide +kernel) (by decide +kernel)
theorem p29 : Ready 66211435921077397692025138 69712754611742420055883776 :=
  called .of729_220 .of729_507 3 8 (by decide +kernel) (by decide +kernel) 109625253281787695 115422332637413376 66211435921077397692025138 69712754611742420055883776 (by decide +kernel) (by decide +kernel)
theorem p30 : Ready 31001605113481141033423666 32640997129594987717066752 :=
  by
    apply admitFloor (by decide +kernel)
    intro z
    refine .inl (.inr (.inr (.inl ?_)))
    exact (show 31001605113481141033423666+32640997129594987717066752*z=678889313074+463856467968*(66834478452544+70368744177664*z) by ring).symm ▸ Row314DirectSupport.Donors.gate9 (66834478452544+70368744177664*z)
theorem p31 : Ready 57475204792601899645234 60514543933804184076288 :=
  called .of729_90 .of243_107 0 0 (by decide +kernel) (by decide +kernel) 1522572962247050 1603087953297408 57475204792601899645234 60514543933804184076288 (by decide +kernel) (by decide +kernel)
theorem p32 : Ready 7356826213453043313559858 7745861623526935561764864 :=
  interior .b41472_10468Path 0 (by decide +kernel) 7356826213453043313559858 7745861623526935561764864 (by decide +kernel) (by decide +kernel)
theorem p33 : Ready 1291733546395047402898738 1360041547066457821544448 :=
  called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 273754023741626188 288230376151711744 1291733546395047402898738 1360041547066457821544448 (by decide +kernel) (by decide +kernel)
theorem p34 : Ready 39236406471749566840250674 41311261992143656329412608 :=
  interior .b4608_1202Path 2 (by decide +kernel) 39236406471749566840250674 41311261992143656329412608 (by decide +kernel) (by decide +kernel)
theorem p35 : Ready 34876805752672043961288754 36721121770794361181700096 :=
  interior .b41472_22194Path 0 (by decide +kernel) 34876805752672043961288754 36721121770794361181700096 (by decide +kernel) (by decide +kernel)
theorem p36 : Ready 7750401278370284181675826 8160249282398746929266688 :=
  interior .b41472_3762Path 0 (by decide +kernel) 7750401278370284181675826 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
theorem p37 : Ready 62003210226962282182923058 65281994259189975434133504 :=
  called .of729_413 .of729_87 0 5 (by decide +kernel) (by decide +kernel) 2190032189933009754 2305843009213693952 62003210226962282182923058 65281994259189975434133504 (by decide +kernel) (by decide +kernel)
end CollatzConjecture.RayEighthTicket

namespace CollatzConjecture.RayEighthTicket
set_option maxRecDepth 70000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
theorem p39 : Ready 157682317675174709554 166020696663385964544 :=
  interior .b41472_10468Path 0 (by decide +kernel) 157682317675174709554 166020696663385964544 (by decide +kernel) (by decide +kernel)
theorem p40 : Ready 6539401078624845753520690 6885210332023942721568768 :=
  interior .b41472_12772Path 0 (by decide +kernel) 6539401078624845753520690 6885210332023942721568768 (by decide +kernel) (by decide +kernel)
theorem p41 : Ready 12772267731689151909682 13447676429734263128064 :=
  interior .b41472_37042Path 0 (by decide +kernel) 12772267731689151909682 13447676429734263128064 (by decide +kernel) (by decide +kernel)
theorem p42 : Ready 18270875546964370 19237055439568896 :=
  by
    apply shielded (by decide +kernel)
    intro z
    rw [show 18270875546964370+19237055439568896*z=6005282197906+4696546738176*(3889+4096*z) by ring]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray30 _)
theorem p43 : Ready 5413592754656146 5699868278390784 :=
  by
    apply shielded (by decide +kernel)
    intro z
    rw [show 5413592754656146+5699868278390784*z=1779342873490+1391569403904*(3889+4096*z) by ring]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray24 _)
theorem p44 : Ready 8120389131987346 8549802417586176 :=
  by
    apply shielded (by decide +kernel)
    intro z
    let t := 746932+786432*z
    have edge : Row314CarrySix.Edge (45426610+30233088*t) (8120389131987346+8549802417586176*z) := by
      refine ⟨_,_,.b6561_3297,Row314FootRank.b6561_3297[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),t,rfl,?_⟩
      change 8120389131987346+8549802417586176*z=16335137170+10871635968*t
      unfold t;ring
    have legacy : Row314RebookCompSix.LegacyH1 (8120389131987346+8549802417586176*z) := by
      refine ⟨by omega,_,.of6561_3297,(by decide +kernel),Row314FootRank.b6561_3297[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (8120389131987346+8549802417586176*z)%10871635968=16335137170%10871635968
      omega
    have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (45426610+30233088*t) := by
      apply Or.inr;apply Or.inr
      rw [show 45426610+30233088*t=7422300082+5804752896*(3889+4096*z) by unfold t;ring]
      exact .ray11 _ (by omega)
    exact .seed (.seed (.inl legacy)) (.inr ⟨_,cheap,edge⟩)
theorem p45 : Ready 6173383313213074 6499837226778624 :=
  shielded (by decide +kernel) (Row314BinarySeed.seed .b81_73 .of81_73 .breplace243_158 0 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    9303541112 9795520512 24227970 25509168 6173383313213074 6499837226778624 (by decide +kernel))
theorem p46 : Ready 121100019974531044097842 127503895037480420769792 :=
  called .of729_653 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 6265732354924 6597069766656 121100019974531044097842 127503895037480420769792 (by decide +kernel) (by decide +kernel)
theorem p47 : Ready 242200039949069104938034 255007790074960841539584 :=
  called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 25664439725777212 27021597764222976 242200039949069104938034 255007790074960841539584 (by decide +kernel) (by decide +kernel)
theorem p48 : Ready 2583467092790092638229042 2720083094132915643088896 :=
  interior .b41472_33508Path 0 (by decide +kernel) 2583467092790092638229042 2720083094132915643088896 (by decide +kernel) (by decide +kernel)
theorem p49 : Ready 6539401078624921991417650 6885210332023942721568768 :=
  called .of729_600 .of729_257 0 18 (by decide +kernel) (by decide +kernel) 57744989382999225 60798594969501696 6539401078624921991417650 6885210332023942721568768 (by decide +kernel) (by decide +kernel)
theorem p50 : Ready 10776600898612847481394 11346476987588284514304 :=
  interior .b41472_12772Path 0 (by decide +kernel) 10776600898612847481394 11346476987588284514304 (by decide +kernel) (by decide +kernel)
theorem p51 : Ready 322933386598761727512370 340010386766614455386112 :=
  interior .b41472_37042Path 0 (by decide +kernel) 322933386598761727512370 340010386766614455386112 (by decide +kernel) (by decide +kernel)
theorem p52 : Ready 2452275404484351002544178 2581953874508978520588288 :=
  interior .b41472_22194Path 0 (by decide +kernel) 2452275404484351002544178 2581953874508978520588288 (by decide +kernel) (by decide +kernel)
theorem p53 : Ready 645866773197524543420722 680020773533228910772224 :=
  called .of729_90 .of243_107 0 0 (by decide +kernel) (by decide +kernel) 17109626483851658 18014398509481984 645866773197524543420722 680020773533228910772224 (by decide +kernel) (by decide +kernel)
theorem p54 : Ready 7750401278370311759327794 8160249282398746929266688 :=
  interior .b124416_75954Path 1 (by decide +kernel) 7750401278370311759327794 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
theorem p55 : Ready 218226168196911115061554 229766158998662761414656 :=
  interior .b124416_23730Path 0 (by decide +kernel) 218226168196911115061554 229766158998662761414656 (by decide +kernel) (by decide +kernel)
theorem p56 : Ready 31001605113481327444722994 32640997129594987717066752 :=
  called .of729_76 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 6570096569799068756 6917529027641081856 31001605113481327444722994 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
theorem p57 : Ready 306534425560539847248178 322744234313622315073536 :=
  interior .b124416_23730Path 0 (by decide +kernel) 306534425560539847248178 322744234313622315073536 (by decide +kernel) (by decide +kernel)
theorem p58 : Ready 2906400479388822086920498 3060093480899530098475008 :=
  interior .b41472_1714Path 9 (by decide +kernel) 2906400479388822086920498 3060093480899530098475008 (by decide +kernel) (by decide +kernel)
theorem p59 : Ready 68118761235675517588018 71720940958582736683008 :=
  interior .b41472_23140Path 0 (by decide +kernel) 68118761235675517588018 71720940958582736683008 (by decide +kernel) (by decide +kernel)
theorem p60 : Ready 306534425560540713980722 322744234313622315073536 :=
  interior .b124416_113842Path 3 (by decide +kernel) 306534425560540713980722 322744234313622315073536 (by decide +kernel) (by decide +kernel)
theorem p61 : Ready 12772267731689254195762 13447676429734263128064 :=
  interior .b41472_33508Path 0 (by decide +kernel) 12772267731689254195762 13447676429734263128064 (by decide +kernel) (by decide +kernel)
theorem p62 : Ready 2583467092790103501669682 2720083094132915643088896 :=
  called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 547508047483254220 576460752303423488 2583467092790103501669682 2720083094132915643088896 (by decide +kernel) (by decide +kernel)
theorem p63 : Ready 2906400479388884530151986 3060093480899530098475008 :=
  interior .b124416_44722Path 7 (by decide +kernel) 2906400479388884530151986 3060093480899530098475008 (by decide +kernel) (by decide +kernel)
theorem p64 : Ready 80733346649689202021170 85002596691653613846528 :=
  interior .b13824_178Path 5 (by decide +kernel) 80733346649689202021170 85002596691653613846528 (by decide +kernel) (by decide +kernel)
theorem p65 : Ready 6207322117600908450715186 6535570744850851880239104 :=
  interior .b13824_178Path 4 (by decide +kernel) 6207322117600908450715186 6535570744850851880239104 (by decide +kernel) (by decide +kernel)
theorem p66 : Ready 1089900179770804227286066 1147535055337323786928128 :=
  interior .b13824_178Path 3 (by decide +kernel) 1089900179770804227286066 1147535055337323786928128 (by decide +kernel) (by decide +kernel)
theorem p67 : Ready 2179800359541608454572338 2295070110674647573856256 :=
  interior .b13824_178Path 2 (by decide +kernel) 2179800359541608454572338 2295070110674647573856256 (by decide +kernel) (by decide +kernel)
theorem p68 : Ready 2583467092790064846964018 2720083094132915643088896 :=
  called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 547508047483246028 576460752303423488 2583467092790064846964018 2720083094132915643088896 (by decide +kernel) (by decide +kernel)
theorem p69 : Ready 80733346649690324165938 85002596691653613846528 :=
  interior .b41472_28338Path 0 (by decide +kernel) 80733346649690324165938 85002596691653613846528 (by decide +kernel) (by decide +kernel)
theorem p70 : Ready 17029690308919125231922 17930235239645684170752 :=
  interior .b124416_6322Path 19 (by decide +kernel) 17029690308919125231922 17930235239645684170752 (by decide +kernel) (by decide +kernel)
theorem p71 : Ready 726600119847216822915634 765023370224882524618752 :=
  interior .b41472_12772Path 0 (by decide +kernel) 726600119847216822915634 765023370224882524618752 (by decide +kernel) (by decide +kernel)
theorem p72 : Ready 229900819170408988900402 242058175735216736305152 :=
  called .of729_220 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 24361167395952964 25649407252758528 229900819170408988900402 242058175735216736305152 (by decide +kernel) (by decide +kernel)
theorem p73 : Ready 5676563436307295390002 5976745079881894723584 :=
  interior .b41472_31204Path 0 (by decide +kernel) 5676563436307295390002 5976745079881894723584 (by decide +kernel) (by decide +kernel)
theorem p74 : Ready 459801638340814625870386 484116351470433472610304 :=
  interior .b41472_12772Path 0 (by decide +kernel) 459801638340814625870386 484116351470433472610304 (by decide +kernel) (by decide +kernel)
theorem p75 : Ready 11625601917555422072879410 12240373923598120393900032 :=
  called .of729_90 .of729_328 0 0 (by decide +kernel) (by decide +kernel) 307973276709329341 324259173170675712 11625601917555422072879410 12240373923598120393900032 (by decide +kernel) (by decide +kernel)
theorem p76 : Ready 23251203835110857950463026 24480747847196240787800064 :=
  interior .b13824_11442Path 12 (by decide +kernel) 23251203835110857950463026 24480747847196240787800064 (by decide +kernel) (by decide +kernel)
theorem p77 : Ready 46502407670221762849972018 48961495694392481575600128 :=
  interior .b41472_34660Path 14 (by decide +kernel) 46502407670221762849972018 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
theorem p78 : Ready 5166934185580196160489778 5440166188265831286177792 :=
  interior .b41472_10468Path 0 (by decide +kernel) 5166934185580196160489778 5440166188265831286177792 (by decide +kernel) (by decide +kernel)
theorem p79 : Ready 8719201438166636135486002 9180280442698590295425024 :=
  interior .b41472_2404Path 0 (by decide +kernel) 8719201438166636135486002 9180280442698590295425024 (by decide +kernel) (by decide +kernel)
theorem p80 : Ready 20667736742320746556636978 21760664753063325144711168 :=
  interior .b41472_34660Path 0 (by decide +kernel) 20667736742320746556636978 21760664753063325144711168 (by decide +kernel) (by decide +kernel)
theorem p81 : Ready 3269700539312463620999218 3442605166011971360784384 :=
  interior .b41472_22194Path 0 (by decide +kernel) 3269700539312463620999218 3442605166011971360784384 (by decide +kernel) (by decide +kernel)
theorem p82 : Ready 62003210226962275159020082 65281994259189975434133504 :=
  interior .b41472_12772Path 0 (by decide +kernel) 62003210226962275159020082 65281994259189975434133504 (by decide +kernel) (by decide +kernel)
theorem p83 : Ready 3875200639185142903700530 4080124641199373464633344 :=
  called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 410631035612439356 432345564227567616 3875200639185142903700530 4080124641199373464633344 (by decide +kernel) (by decide +kernel)
theorem p84 : Ready 86212807188902873627698 90771815900706276114432 :=
  called .of729_220 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 9135437773482308 9618527719784448 86212807188902873627698 90771815900706276114432 (by decide +kernel) (by decide +kernel)
theorem p85 : Ready 23251203835110882710164018 24480747847196240787800064 :=
  interior .b41472_33508Path 0 (by decide +kernel) 23251203835110882710164018 24480747847196240787800064 (by decide +kernel) (by decide +kernel)
theorem p86 : Ready 46502407670221973864198962 48961495694392481575600128 :=
  interior .b4608_1202Path 21 (by decide +kernel) 46502407670221973864198962 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
theorem p87 : Ready 4359600719083233450097714 4590140221349295147712512 :=
  called .of729_220 .of243_130 0 8 (by decide +kernel) (by decide +kernel) 461959915063988732 486388759756013568 4359600719083233450097714 4590140221349295147712512 (by decide +kernel) (by decide +kernel)
theorem p88 : Ready 24829288470403728103063090 26142282979403407520956416 :=
  called .of729_76 .of81_28 15 0 (by decide +kernel) (by decide +kernel) 438501013127145556 461689330549653504 24829288470403728103063090 26142282979403407520956416 (by decide +kernel) (by decide +kernel)
theorem p89 : Ready 121100019974535655807282 127503895037480420769792 :=
  interior .b124416_8370Path 1 (by decide +kernel) 121100019974535655807282 127503895037480420769792 (by decide +kernel) (by decide +kernel)
theorem p90 : Ready 5517619660089783139283506 5809396217645201671323648 :=
  interior .b13824_12978Path 1 (by decide +kernel) 5517619660089783139283506 5809396217645201671323648 (by decide +kernel) (by decide +kernel)
theorem p91 : Ready 5812800958777714353439282 6120186961799060196950016 :=
  interior .b124416_51378Path 1 (by decide +kernel) 5812800958777714353439282 6120186961799060196950016 (by decide +kernel) (by decide +kernel)
theorem p92 : Ready 1937600319592576876425778 2040062320599686732316672 :=
  interior .b13824_11442Path 11 (by decide +kernel) 1937600319592576876425778 2040062320599686732316672 (by decide +kernel) (by decide +kernel)
theorem p93 : Ready 13078802157249849792537394 13770420664047885443137536 :=
  called .of729_548 .of243_116 0 6 (by decide +kernel) (by decide +kernel) 2771759490383964069 2918332558536081408 13078802157249849792537394 13770420664047885443137536 (by decide +kernel) (by decide +kernel)
theorem p94 : Ready 82670946969283023078844210 87042659012253300578844672 :=
  interior .b13824_10930Path 1 (by decide +kernel) 82670946969283023078844210 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
theorem p95 : Ready 7750401278370284116415026 8160249282398746929266688 :=
  interior .b41472_23140Path 0 (by decide +kernel) 7750401278370284116415026 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
theorem p96 : Ready 11625601917555427081001266 12240373923598120393900032 :=
  interior .b4608_1202Path 3 (by decide +kernel) 11625601917555427081001266 12240373923598120393900032 (by decide +kernel) (by decide +kernel)
theorem p97 : Ready 11625601917555427261512754 12240373923598120393900032 :=
  called .of729_220 .of243_157 0 1 (by decide +kernel) (by decide +kernel) 1231893106837317917 1297036692682702848 11625601917555427261512754 12240373923598120393900032 (by decide +kernel) (by decide +kernel)
theorem p98 : Ready 15500802556740590323946290 16320498564797493858533376 :=
  called .of729_170 .of729_498 0 2 (by decide +kernel) (by decide +kernel) 547508047483253136 576460752303423488 15500802556740590323946290 16320498564797493858533376 (by decide +kernel) (by decide +kernel)
theorem p99 : Ready 46502407670221715958715186 48961495694392481575600128 :=
  called .of729_413 .of81_37 0 16 (by decide +kernel) (by decide +kernel) 1642524142449757468 1729382256910270464 46502407670221715958715186 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
theorem p100 : Ready 46502407670221704856828978 48961495694392481575600128 :=
  called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 4927572427349271228 5188146770730811392 46502407670221704856828978 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
theorem p101 : Ready 46502407670221711972465714 48961495694392481575600128 :=
  called .of729_220 .of6561_3663 0 12 (by decide +kernel) (by decide +kernel) 4927572427349271982 5188146770730811392 46502407670221711972465714 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
end CollatzConjecture.RayEighthTicket

namespace CollatzConjecture.RayEighthGraphBook
open RayEighthLabelGraph (B U X Need)
open RayEighthTicket (Ready)
open ThreeLowPairRank (Q)
set_option maxRecDepth 70000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

def Valid (z c : ℕ) : Prop :=
  (Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors c ∧ c%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*B z) ∨
  (Row314TwoFamilyIndependentFootprints.Shield c ∧ c%576=82 ∧ c<B z)

theorem all_labels {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (pay : ∀ {a s}, Ready a s → Need P H a s) :
    Row314BinaryJoin.Result H (X P false) (X P true) 0 1 := by
  apply close inv
  · exact ⟨⟨⟨⟨⟨pay RayEighthTicket.p1,
    pay RayEighthTicket.p2⟩,
    ⟨pay RayEighthTicket.p3,
    pay RayEighthTicket.p4⟩⟩,
    ⟨⟨pay RayEighthTicket.p5,
    pay RayEighthTicket.p6⟩,
    ⟨pay RayEighthTicket.p7,
    ⟨pay RayEighthTicket.p8,
    pay RayEighthTicket.p9⟩⟩⟩⟩,
    ⟨⟨⟨pay RayEighthTicket.p10,
    pay RayEighthTicket.p11⟩,
    ⟨pay RayEighthTicket.p12,
    pay RayEighthTicket.p13⟩⟩,
    ⟨⟨pay RayEighthTicket.p14,
    pay RayEighthTicket.p15⟩,
    ⟨pay RayEighthTicket.p16,
    ⟨pay RayEighthTicket.p17,
    pay RayEighthTicket.p18⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayEighthTicket.p19,
    pay RayEighthTicket.p20⟩,
    ⟨pay RayEighthTicket.p21,
    pay RayEighthTicket.p22⟩⟩,
    ⟨⟨pay RayEighthTicket.p23,
    pay RayEighthTicket.p24⟩,
    ⟨pay RayEighthTicket.p25,
    ⟨pay RayEighthTicket.p26,
    pay RayEighthTicket.p27⟩⟩⟩⟩,
    ⟨⟨⟨pay RayEighthTicket.p28,
    pay RayEighthTicket.p29⟩,
    ⟨pay RayEighthTicket.p30,
    ⟨pay RayEighthTicket.p31,
    pay RayEighthTicket.p32⟩⟩⟩,
    ⟨⟨pay RayEighthTicket.p33,
    pay RayEighthTicket.p34⟩,
    ⟨pay RayEighthTicket.p35,
    ⟨pay RayEighthTicket.p36,
    pay RayEighthTicket.p37⟩⟩⟩⟩⟩⟩
  · exact ⟨⟨⟨⟨⟨pay RayEighthTicket.p39,
    ⟨pay RayEighthTicket.p40,
    pay RayEighthTicket.p41⟩⟩,
    ⟨⟨pay RayEighthTicket.p42,
    pay RayEighthTicket.p43⟩,
    ⟨pay RayEighthTicket.p44,
    pay RayEighthTicket.p45⟩⟩⟩,
    ⟨⟨⟨pay RayEighthTicket.p46,
    pay RayEighthTicket.p47⟩,
    ⟨pay RayEighthTicket.p48,
    pay RayEighthTicket.p49⟩⟩,
    ⟨⟨pay RayEighthTicket.p50,
    pay RayEighthTicket.p51⟩,
    ⟨pay RayEighthTicket.p52,
    pay RayEighthTicket.p53⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayEighthTicket.p54,
    pay RayEighthTicket.p55⟩,
    ⟨pay RayEighthTicket.p56,
    pay RayEighthTicket.p57⟩⟩,
    ⟨⟨pay RayEighthTicket.p58,
    pay RayEighthTicket.p59⟩,
    ⟨pay RayEighthTicket.p60,
    pay RayEighthTicket.p61⟩⟩⟩,
    ⟨⟨⟨pay RayEighthTicket.p62,
    pay RayEighthTicket.p63⟩,
    ⟨pay RayEighthTicket.p64,
    pay RayEighthTicket.p65⟩⟩,
    ⟨⟨pay RayEighthTicket.p66,
    pay RayEighthTicket.p67⟩,
    ⟨pay RayEighthTicket.p68,
    pay RayEighthTicket.p69⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayEighthTicket.p70,
    pay RayEighthTicket.p71⟩,
    ⟨pay RayEighthTicket.p72,
    pay RayEighthTicket.p73⟩⟩,
    ⟨⟨pay RayEighthTicket.p74,
    pay RayEighthTicket.p75⟩,
    ⟨pay RayEighthTicket.p76,
    pay RayEighthTicket.p77⟩⟩⟩,
    ⟨⟨⟨pay RayEighthTicket.p78,
    pay RayEighthTicket.p79⟩,
    ⟨pay RayEighthTicket.p80,
    pay RayEighthTicket.p81⟩⟩,
    ⟨⟨pay RayEighthTicket.p82,
    pay RayEighthTicket.p83⟩,
    ⟨pay RayEighthTicket.p84,
    pay RayEighthTicket.p85⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayEighthTicket.p86,
    pay RayEighthTicket.p87⟩,
    ⟨pay RayEighthTicket.p88,
    pay RayEighthTicket.p89⟩⟩,
    ⟨⟨pay RayEighthTicket.p90,
    pay RayEighthTicket.p91⟩,
    ⟨pay RayEighthTicket.p92,
    pay RayEighthTicket.p93⟩⟩⟩,
    ⟨⟨⟨pay RayEighthTicket.p94,
    pay RayEighthTicket.p95⟩,
    ⟨pay RayEighthTicket.p96,
    pay RayEighthTicket.p97⟩⟩,
    ⟨⟨pay RayEighthTicket.p98,
    pay RayEighthTicket.p99⟩,
    ⟨pay RayEighthTicket.p100,
    pay RayEighthTicket.p101⟩⟩⟩⟩⟩⟩

theorem all_z {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (budget : ∀ c, Valid z c → Q P c) : Q P (B z) := by
  have h : ∀ {a s}, Ready a s → Need P (fun n => n=z) a s := by
    intro a s cert k eq
    change k=z at eq
    subst k
    exact budget _ (cert z)
  have r := all_labels inv h z
  rw [Nat.one_mul,Nat.zero_add] at r
  exact r rfl

#print axioms all_labels
#print axioms all_z
end CollatzConjecture.RayEighthGraphBook

namespace CollatzConjecture.RayEighthClass3889
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open RayEighthLabelGraph (B)
open RayEighthGraphBook (Valid)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/- Definitionally FifthBatchPhysical.cost. Keep the common dependency
independent of either path for Row314BatchShieldGeometry. -/
noncomputable abbrev cost (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra
open RayFortyClass1841 (stock)
abbrev Mark (extra : ℕ → Prop) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
abbrev t (z : ℕ) := 3889+4096*z

theorem on_ray (z : ℕ) : B z=27023769890578+21134460321792*t z := by unfold B t;ring

theorem buyer (extra : ℕ → Prop) (z : ℕ) : cost extra (B z)=Row314CostedPointed.K*(2^30*B z) := by
  classical
  have clear : ¬Mark extra (B z) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold B;omega)
  have sh : Shield (B z) := by
    rw [on_ray]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 (t z))
  have sc : stock (B z)=2^30*B z := shield_stock (by unfold B;omega) sh
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

theorem wallet (extra : ℕ → Prop) {z c : ℕ} (valid : Valid z c) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (B z) := by
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  have buy (fit : stock c<2^30*B z) (physical : c<2^30*B z) :
      cost extra c<cost extra (B z) := by
    rw [buyer]
    by_cases hit : Mark extra c
    · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount hit]
      exact physical.trans_le (Nat.le_mul_of_pos_left _ k)
    rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained hit]
    exact Nat.mul_lt_mul_of_pos_left fit k
  rcases valid with ⟨fl,five,nr,lt⟩|⟨sh,one,lt⟩
  · exact ⟨by omega,by omega,buy (by rw [RayFortyClass1841.floor_stock five nr fl];exact lt) lt⟩
  · have sc : stock c=2^30*c := shield_stock one sh
    exact ⟨by omega,by omega,buy
      (by rw [sc];exact Nat.mul_lt_mul_of_pos_left lt (by decide))
      (lt.trans_le (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem all_extra {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ) (below : Below (cost extra) P (B z)) : Q P (B z) := by
  apply RayEighthGraphBook.all_z inv
  intro c valid
  obtain ⟨pos,one,lt⟩:=wallet extra valid
  exact below c pos one lt

theorem original_rank {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (B z)) : Q P (B z) :=
  all_extra inv Extra z below

theorem support (z : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (B z) → Q P (B z) :=
  fun _ inv => original_rank inv z

abbrev family (w : ℕ) := 27023769890578+21134460321792*(1841+2048*w)

theorem family_all {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (w : ℕ) (below : Below (cost extra) P (family w)) :
    Q P (family w) := by
  have parity : w%2=0 ∨ w%2=1 := by omega
  rcases parity with even|odd
  · have eq : family w=RayQuarterClass5937.family (w/2) := by
      unfold family RayQuarterClass5937.family
      omega
    rw [eq] at below ⊢
    exact RayQuarterClass5937.family_all inv extra _ below
  · have eq : family w=B (w/2) := by
      unfold family B
      omega
    rw [eq] at below ⊢
    exact all_extra inv extra _ below

theorem family_support (w : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (family w) → Q P (family w) :=
  fun _ inv => family_all inv Extra w

#print axioms family_all
#print axioms family_support
#print axioms buyer
#print axioms wallet
#print axioms all_extra
#print axioms original_rank
#print axioms support
end CollatzConjecture.RayEighthClass3889
