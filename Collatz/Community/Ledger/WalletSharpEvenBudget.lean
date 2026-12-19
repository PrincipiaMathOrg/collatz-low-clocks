import Collatz.Community.Ledger.WalletSoleLockPurchases
namespace CollatzConjecture.WalletSharpEvenBudget
local notation "T" => shortcutStep
open private short from Collatz.Community.Ledger.WalletSoleLockPurchases
set_option maxHeartbeats 700000
def bits (j x : ℕ) : List ℕ :=(List.range j).map (fun k=>(T^[k] x)%2)
def y1 (v : ℕ) := 2185474636+31381059609*v
def b1 (v : ℕ) := 283925458+4076863488*v
theorem row1 (k : ℕ) :
    let v:=0+4*k
    let n:=546368659+31381059609*k
    0<n ∧ n≤2*b1 v ∧ T^[0] n=T^[2] (y1 v) ∧ bits 2 (y1 v)=[0,0] :=by
  let v:=0+4*k
  let n:=546368659+31381059609*k
  have base : y1 v=2185474636+125524238436*k :=by unfold y1 v;ring
  have p0 : T^[0] (y1 v)=2185474636+125524238436*k :=by rw [base];exact short (j:=0) (by decide +kernel) k
  have p1 : T^[1] (y1 v)=1092737318+62762119218*k :=by rw [base];exact short (j:=1) (by decide +kernel) k
  have p2 : T^[2] (y1 v)=546368659+31381059609*k :=by rw [base];exact short (j:=2) (by decide +kernel) k
  have small : n≤2*b1 v :=by unfold n v b1;omega
  refine ⟨by change 0<n;unfold n;omega,small,?_,?_⟩
  · change T^[0] n=T^[2] (y1 v)
    rw [p2];exact short (a:=546368659) (s:=31381059609) (j:=0) (by decide +kernel) k
  · change bits 2 (y1 v)=_
    have e : List.range 2=[0, 1] :=rfl
    simp only [bits,e,List.map_cons,List.map_nil,p0,p1]
    congr 1 <;> first | rfl | omega | (simp;omega)
def y2 (v : ℕ) := 2416530168341+2541865828329*v
def b2 (v : ℕ) := 31006714834+32614907904*v
theorem row2 (k : ℕ) :
    let v:=13+64*k
    let n:=738766373679+3389154437772*k
    0<n ∧ n≤2*b2 v ∧ T^[2] n=T^[6] (y2 v) ∧ bits 6 (y2 v)=[0,1,0,0,0,0] :=by
  let v:=13+64*k
  let n:=738766373679+3389154437772*k
  have base : y2 v=35460785936618+162679413013056*k :=by unfold y2 v;ring
  have p0 : T^[0] (y2 v)=35460785936618+162679413013056*k :=by rw [base];exact short (j:=0) (by decide +kernel) k
  have p1 : T^[1] (y2 v)=17730392968309+81339706506528*k :=by rw [base];exact short (j:=1) (by decide +kernel) k
  have p2 : T^[2] (y2 v)=26595589452464+122009559759792*k :=by rw [base];exact short (j:=2) (by decide +kernel) k
  have p3 : T^[3] (y2 v)=13297794726232+61004779879896*k :=by rw [base];exact short (j:=3) (by decide +kernel) k
  have p4 : T^[4] (y2 v)=6648897363116+30502389939948*k :=by rw [base];exact short (j:=4) (by decide +kernel) k
  have p5 : T^[5] (y2 v)=3324448681558+15251194969974*k :=by rw [base];exact short (j:=5) (by decide +kernel) k
  have p6 : T^[6] (y2 v)=1662224340779+7625597484987*k :=by rw [base];exact short (j:=6) (by decide +kernel) k
  have small : n≤2*b2 v :=by unfold n v b2;omega
  refine ⟨by change 0<n;unfold n;omega,small,?_,?_⟩
  · change T^[2] n=T^[6] (y2 v)
    rw [p6];exact short (a:=738766373679) (s:=3389154437772) (j:=2) (by decide +kernel) k
  · change bits 6 (y2 v)=_
    have e : List.range 6=[0, 1, 2, 3, 4, 5] :=rfl
    simp only [bits,e,List.map_cons,List.map_nil,p0,p1,p2,p3,p4,p5]
    congr 1 <;> first | rfl | omega | (simp;omega)
def y3 (v : ℕ) := 321136485767342+617673396283947*v
def b3 (v : ℕ) := 8681941830610+16698832846848*v
theorem row3 (k : ℕ) :
    let v:=6+16*k
    let n:=167799035977959+411782264189298*k
    0<n ∧ n≤2*b3 v ∧ T^[1] n=T^[4] (y3 v) ∧ bits 4 (y3 v)=[0,0,0,0] :=by
  let v:=6+16*k
  let n:=167799035977959+411782264189298*k
  have base : y3 v=4027176863471024+9882774340543152*k :=by unfold y3 v;ring
  have p0 : T^[0] (y3 v)=4027176863471024+9882774340543152*k :=by rw [base];exact short (j:=0) (by decide +kernel) k
  have p1 : T^[1] (y3 v)=2013588431735512+4941387170271576*k :=by rw [base];exact short (j:=1) (by decide +kernel) k
  have p2 : T^[2] (y3 v)=1006794215867756+2470693585135788*k :=by rw [base];exact short (j:=2) (by decide +kernel) k
  have p3 : T^[3] (y3 v)=503397107933878+1235346792567894*k :=by rw [base];exact short (j:=3) (by decide +kernel) k
  have p4 : T^[4] (y3 v)=251698553966939+617673396283947*k :=by rw [base];exact short (j:=4) (by decide +kernel) k
  have small : n≤2*b3 v :=by unfold n v b3;omega
  refine ⟨by change 0<n;unfold n;omega,small,?_,?_⟩
  · change T^[1] n=T^[4] (y3 v)
    rw [p4];exact short (a:=167799035977959) (s:=411782264189298) (j:=1) (by decide +kernel) k
  · change bits 4 (y3 v)=_
    have e : List.range 4=[0, 1, 2, 3] :=rfl
    simp only [bits,e,List.map_cons,List.map_nil,p0,p1,p2,p3]
    congr 1 <;> first | rfl | omega | (simp;omega)

#print axioms row1
#print axioms row2
#print axioms row3
end CollatzConjecture.WalletSharpEvenBudget
