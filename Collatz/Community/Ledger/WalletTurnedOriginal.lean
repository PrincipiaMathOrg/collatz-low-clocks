import Collatz.Community.Ledger.WalletEveryShellOriginal
namespace CollatzConjecture.WalletRationalWord
open WalletPositiveFareFloor (Path)
open WalletPortWordAssembly (append)
/-- An inverse word is stored from the first forward step. True denotes an odd original input. -/
def oddCount : List Bool → ℕ
  | [] => 0
  | true::w => oddCount w+1
  | false::w => oddCount w
def offset : List Bool → ℕ
  | [] => 0
  | true::w => 2*offset w
  | false::w => 2*offset w+3^(oddCount w)

theorem reconstruct (w:List Bool) (X Y:ℤ)
    (line:3^(oddCount w)*X+(offset w:ℤ)=2^(w.length)*Y):Path w.length (oddCount w) X Y:=by
  induction w generalizing X with
  | nil =>
    simp only [oddCount,offset,Nat.cast_zero,pow_zero,one_mul,add_zero,List.length_nil] at line
    subst X;exact .nil Y
  | cons b w ih =>
    cases b with
    | false =>
      simp only [oddCount,offset,List.length_cons,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at line
      have odd3:Odd ((3:ℤ)^(oddCount w)) := (by decide:Odd (3:ℤ)).pow
      obtain ⟨k,hk⟩:=odd3
      have parity:2∣X+1:=by
        use 2^(w.length)*Y-offset w-k*(X+1)
        rw [hk] at line;linear_combination line
      obtain ⟨z,hz⟩:=parity
      have one:Path 1 0 X z:=.even (.nil X) (by omega)
      have rest:=ih z (by
        apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
        linear_combination line-3^(oddCount w)*hz)
      simpa only [oddCount,List.length_cons,Nat.add_comm,Nat.zero_add] using append one rest
    | true =>
      simp only [oddCount,offset,List.length_cons,pow_succ,Nat.cast_mul,Nat.cast_ofNat] at line
      have odd3:Odd ((3:ℤ)^(oddCount w)) := (by decide:Odd (3:ℤ)).pow
      obtain ⟨k,hk⟩:=odd3
      have parity:2∣3*X:=by
        use 2^(w.length)*Y-offset w-k*(3*X)
        rw [hk] at line;linear_combination line
      obtain ⟨z,hz⟩:=parity
      have one:Path 1 1 X z:=.odd (.nil X) (by omega)
      have rest:=ih z (by
        apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
        linear_combination line-3^(oddCount w)*hz)
      simpa only [oddCount,List.length_cons,Nat.add_comm] using append one rest
#print axioms reconstruct
end CollatzConjecture.WalletRationalWord
namespace CollatzConjecture.WalletTurnedWords
open WalletPositiveFareFloor (Path)
open WalletPortWordAssembly (append)
open WalletRationalWord (reconstruct)
inductive Token where | half | seven | eight deriving DecidableEq
def d : Token→ℕ | .half=>1 | .seven=>7 | .eight=>8
def q : Token→ℕ | .half=>1 | .seven=>3 | .eight=>3
def c : Token→ℕ | .half=>0 | .seven=>43 | .eight=>95
def clock (w:List Token):ℕ:=(w.map d).sum
def ternary (w:List Token):ℕ:=(w.map q).sum
def Edge (i:Token) (x y:ℕ):Prop:= 2^(d i)*y=3^(q i)*x+c i
inductive Chain : List Token→ℕ→ℕ→Prop
  | nil (x):Chain [] x x
  | cons {i w x z y}:Edge i x z→Chain w z y→Chain (i::w) x y
def Joint (j:ℕ) (a b y z:ℤ):Prop:=
  (∃l h,Path j l a y ∧ Path j h b z) ∨ (∃l h,Path j l a z ∧ Path j h b y)
theorem comp {i j a b u v y z} (p:Joint i a b u v) (r:Joint j u v y z):Joint (i+j) a b y z:=by
  rcases p with ⟨_,_,p1,p2⟩|⟨_,_,p1,p2⟩ <;> rcases r with ⟨_,_,r1,r2⟩|⟨_,_,r1,r2⟩
  · exact Or.inl ⟨_,_,append p1 r1,append p2 r2⟩
  · exact Or.inr ⟨_,_,append p1 r1,append p2 r2⟩
  · exact Or.inr ⟨_,_,append p1 r2,append p2 r1⟩
  · exact Or.inl ⟨_,_,append p1 r2,append p2 r1⟩
theorem token {i x y} (edge:Edge i x y):Joint (d i) (3*x) (9*x) (3*y) (9*y):=by
  cases i with
  | half =>
    have e:2*(y:ℤ)=3*x:=by exact_mod_cast (show 2*y=3*x by simpa [Edge,d,q,c] using edge)
    exact Or.inl ⟨1,1,.odd (.nil _) (by linear_combination 3*e),.odd (.nil _) (by linear_combination 9*e)⟩
  | seven =>
    have e:128*(y:ℤ)=27*x+43:=by exact_mod_cast (show 128*y=27*x+43 from edge)
    have p3:Path 7 4 (3*(x:ℤ)) (9*(y:ℤ)):=by
      apply reconstruct [false,false,true,true,false,true,true]
      change 81*(3*(x:ℤ))+387=128*(9*(y:ℤ))
      linear_combination -9*e
    have p9:Path 7 2 (9*(x:ℤ)) (3*(y:ℤ)):=by
      apply reconstruct [false,true,true,false,false,false,false]
      change 9*(9*(x:ℤ))+129=128*(3*(y:ℤ))
      linear_combination -3*e
    exact Or.inr ⟨_,_,p3,p9⟩
  | eight =>
    have e:256*(y:ℤ)=27*x+95:=by exact_mod_cast (show 256*y=27*x+95 from edge)
    have p3:Path 8 4 (3*(x:ℤ)) (9*(y:ℤ)):=by
      apply reconstruct [false,false,false,true,true,false,true,true]
      change 81*(3*(x:ℤ))+855=256*(9*(y:ℤ))
      linear_combination -9*e
    have p9:Path 8 2 (9*(x:ℤ)) (3*(y:ℤ)):=by
      apply reconstruct [false,true,false,false,false,true,false,false]
      change 9*(9*(x:ℤ))+285=256*(3*(y:ℤ))
      linear_combination -3*e
    exact Or.inr ⟨_,_,p3,p9⟩

theorem sound {w x y} (ch:Chain w x y):
    Joint (clock w) (3*x) (9*x) (3*y) (9*y) ∧ 3^(ternary w)*x≤2^(clock w)*y:=by
  induction ch with
  | nil x => exact ⟨Or.inl ⟨_,_,.nil _,.nil _⟩,by simp [clock,ternary]⟩
  | @cons i w x z y edge _ ih =>
    have r:=comp (token edge) ih.1
    have e:3^(q i)*x≤2^(d i)*z:=by unfold Edge at edge;omega
    refine ⟨r,?_⟩
    change 3^(q i+ternary w)*x≤2^(d i+clock w)*y
    rw [pow_add,pow_add]
    calc
      _=3^(ternary w)*(3^(q i)*x):=by ring
      _≤3^(ternary w)*(2^(d i)*z):=Nat.mul_le_mul_left _ e
      _=2^(d i)*(3^(ternary w)*z):=by ring
      _≤2^(d i)*(2^(clock w)*y):=Nat.mul_le_mul_left _ ih.2
      _=_:=by ring
#print axioms token
#print axioms sound
end CollatzConjecture.WalletTurnedWords
namespace CollatzConjecture.WalletTurnedClasses
open WalletTurnedWords (Token d q c Edge Chain clock ternary)
open WalletEveryShellCore (D)
open WalletEveryShellClass (a S)
open private affine takeDigits from Collatz.Community.Ledger.WalletEveryShellOriginal
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem one_chart (i:Token) (b r:ℕ):∃s<3^(q i+b),∀y,s≡y [MOD 3^(q i+b)]→0<y→
    ∃x,0<x ∧ Edge i x y ∧ x≡r [MOD 3^b]:=by
  have cop:Nat.Coprime (2^(d i)) (3^(q i+b)):=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨s,eq⟩:=affine cop 0 (c i+3^(q i)*r) (by positivity)
  refine ⟨s%3^(q i+b),Nat.mod_lt _ (by positivity),?_⟩
  intro y hit pos
  have same:y≡s [MOD 3^(q i+b)]:=hit.symm.trans (Nat.mod_modEq _ _)
  have raw:2^(d i)*y≡ c i+3^(q i)*r [MOD 3^(q i)*3^b]:=by
    rw [←pow_add]
    exact (same.mul_left _).trans (by simpa only [zero_add] using eq)
  have small:c i < 2^(d i)*y:=by
    calc
      _<2^(d i):=by cases i <;> decide
      _≤_:=Nat.le_mul_of_pos_right _ pos
  obtain ⟨x,px,hx,hr⟩:=takeDigits (by positivity) small raw
  exact ⟨x,px,by unfold Edge;omega,hr⟩

theorem chart (w:List Token) (b r:ℕ):∃s<3^(ternary w+b),∀y,s≡y [MOD 3^(ternary w+b)]→0<y→
    ∃x,0<x ∧ Chain w x y ∧ x≡r [MOD 3^b]:=by
  induction w generalizing b r with
  | nil =>
    refine ⟨r%3^b,by simpa [ternary] using Nat.mod_lt r (show 0<3^b by positivity),?_⟩
    intro y hit pos
    exact ⟨y,pos,.nil _,(show y≡r%3^b [MOD 3^b] by simpa [ternary] using hit.symm).trans (Nat.mod_modEq _ _)⟩
  | cons i w ih =>
    obtain ⟨m,_,one⟩:=one_chart i b r
    obtain ⟨s,sb,many⟩:=ih (q i+b) m
    have e:ternary (i::w)+b=ternary w+(q i+b):=by simp [ternary];omega
    rw [e]
    refine ⟨s,sb,?_⟩
    intro y h pos
    obtain ⟨z,pz,ch,hz⟩:=many y h pos
    obtain ⟨x,px,edge,hx⟩:=one z hz.symm pz
    exact ⟨x,px,.cons edge ch,hx⟩

def residue : Token→ℕ | .half=>0 | .seven=>17 | .eight=>26
theorem address {i x y} (edge:Edge i x y):y%(3^(q i))=residue i:=by
  cases i <;> simp [Edge,d,q,c] at edge <;> simp [q,residue] <;> omega
theorem unique {i k x z y} (l:Edge i x y) (r:Edge k z y):i=k ∧ x=z:=by
  have a:=address l;have b:=address r
  cases i <;> cases k <;> simp [q,residue] at a b <;> simp [Edge,d,q,c] at l r <;> constructor <;> first | rfl | omega
#print axioms one_chart
#print axioms chart
#print axioms unique
end CollatzConjecture.WalletTurnedClasses
namespace CollatzConjecture.WalletTurnedRoutes
open WalletGlobalFloorFamily (B U)
open WalletLadderWords (up)
open WalletEveryShellCore (D)
open WalletTurnedWords (Token d q c Edge Chain clock ternary Joint comp)
open WalletPositiveFareFloor (Path)
open WalletRationalWord (reconstruct)
open private takeDigits affine from Collatz.Community.Ledger.WalletEveryShellOriginal
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
def base:ℕ:=52671823998626660660117
theorem start {x:ℕ} (pos:0<x) (hit:x≡base [MOD 3^49]):∃w,0<w ∧ 3^34*w+43=128*x ∧
    ∃n,D 0 w=WalletEveryShellClass.a+WalletEveryShellClass.S*n:=by
  have p:=hit.mul_left 128
  have raw:128*x≡43+3^34*2495161 [MOD 3^34*3^15]:=by
    rw [←pow_add]
    exact p.trans (by decide +kernel)
  obtain ⟨w,pw,addr,fare⟩:=takeDigits (by positivity) (by omega:43<128*x) raw
  refine ⟨w,pw,by omega,WalletEveryShellClass.member pw ?_⟩
  exact (fare.mul_left (2^76)).trans (by decide +kernel)
theorem entry {w x:ℕ} (pw:0<w) (ad:3^34*w+43=128*x):Joint 83 ((D 0 w:ℤ)+1) ((up (D 0 w):ℤ)+1) (3*x) (9*x):=by
  have dx:(D 0 w:ℤ)+123993294=2^76*(w:ℤ):=by exact_mod_cast (WalletEveryShellCore.physical 0 w pw).2
  have adr:(3:ℤ)^34*w+43=128*x:=by exact_mod_cast ad
  have pd:0<D 0 w:=(WalletEveryShellCore.physical 0 w pw).1
  have ud:(up (D 0 w):ℤ)+1=9*(D 0 w:ℤ):=by unfold up;rw [Nat.cast_sub (by omega:1≤9*D 0 w)];push_cast;ring
  rw [ud]
  apply Or.inl
  refine ⟨35,34,?_,?_⟩
  · apply reconstruct [false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,false,false,false,true,false,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,true,false,false,false,false]
    change 50031545098999707*((D 0 w:ℤ)+1)+15950540451345932398033695=2^83*(3*(x:ℤ))
    linear_combination 50031545098999707*dx+3*2^76*adr
  · apply reconstruct [true,false,true,false,true,false,false,true,false,true,false,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,true,false,true,true]
    change 16677181699666569*(9*(D 0 w:ℤ))+47851621504132432491100206=2^83*(9*(x:ℤ))
    linear_combination 150094635296999121*dx+9*2^76*adr

theorem receiver (h:ℕ):Joint 10 (3*(U h:ℤ)) (9*(U h:ℤ)) (72+243*(h:ℤ)) (624+2187*(h:ℤ)):=by
  apply Or.inl
  refine ⟨4,5,?_,?_⟩
  · apply reconstruct [false,false,false,true,false,false,true,false,true,true]
    change 81*(3*(U h:ℤ))+3015=2^10*(72+243*(h:ℤ))
    unfold U;push_cast;ring
  · apply reconstruct [false,true,false,false,true,true,false,true,false,true]
    change 243*(9*(U h:ℤ))+2559=2^10*(624+2187*(h:ℤ))
    unfold U;push_cast;ring

theorem physical {lst w x h} (pw:0<w) (addr:3^34*w+43=128*x) (ch:Chain lst x (U h)):
    Joint (83+clock lst+10) ((D 0 w:ℤ)+1) ((up (D 0 w):ℤ)+1) (72+243*(h:ℤ)) (624+2187*(h:ℤ)) :=
  comp (comp (entry pw addr) (WalletTurnedWords.sound ch).1) (receiver h)
theorem ratio {lst w x h} (pw:0<w) (addr:3^34*w+43=128*x) (ch:Chain lst x (U h)):
    3^(36+ternary lst)*D 0 w<2^(88+clock lst)*B h:=by
  have dx:=(WalletEveryShellCore.physical 0 w pw).2
  have base:3^34*D 0 w<2^83*x:=by linear_combination (norm:=omega) 3^34*dx + 2^76*addr
  have fee:9*U h<32*B h:=by unfold U B;omega
  calc
    _=9*3^(ternary lst)*(3^34*D 0 w):=by ring
    _<9*3^(ternary lst)*(2^83*x):=Nat.mul_lt_mul_of_pos_left base (by positivity)
    _=9*2^83*(3^(ternary lst)*x):=by ring
    _≤9*2^83*(2^(clock lst)*U h):=Nat.mul_le_mul_left _ (WalletTurnedWords.sound ch).2
    _=2^(83+clock lst)*(9*U h):=by ring
    _<2^(83+clock lst)*(32*B h):=Nat.mul_lt_mul_of_pos_left fee (by positivity)
    _=_:=by ring
theorem progression (lst:List Token):∃r<3^(ternary lst+49),∀h,r≡h [MOD 3^(ternary lst+49)] →
    ∃w x,0<w ∧ 3^34*w+43=128*x ∧ Chain lst x (U h) ∧ ∃n,D 0 w=WalletEveryShellClass.a+WalletEveryShellClass.S*n:=by
  obtain ⟨s,_,classify⟩:=WalletTurnedClasses.chart lst 49 base
  have cop:Nat.Coprime (2^10) (3^(ternary lst+49)):=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨r,hr⟩:=affine cop 291 s (by positivity)
  refine ⟨r%3^(ternary lst+49),Nat.mod_lt _ (by positivity),?_⟩
  intro h hit
  have eq:h≡r [MOD 3^(ternary lst+49)]:=hit.symm.trans (Nat.mod_modEq _ _)
  have hu:U h≡s [MOD 3^(ternary lst+49)]:=((Nat.ModEq.refl 291).add (eq.mul_left (2^10))).trans hr
  obtain ⟨x,px,ch,res⟩:=classify (U h) hu.symm (by unfold U;omega)
  obtain ⟨w,pw,addr,fee⟩:=start px res
  exact ⟨w,x,pw,addr,ch,fee⟩
#print axioms physical
#print axioms ratio
#print axioms progression
end CollatzConjecture.WalletTurnedRoutes
namespace CollatzConjecture.WalletTurnedOriginal
open WalletGlobalFloorFamily (B U)
open WalletEveryShellCore (D)
open WalletTurnedWords (Token clock ternary Chain)
open WalletChartNaturalPorts (forward)
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314PaidCrossed (PaidCrossed)
open Row314ResidualBuyerRank (Source)
set_option maxHeartbeats 3000000
theorem payment {lst w x h F} (pf:0<F) (pw:0<w) (addr:3^34*w+43=128*x) (ch:Chain lst x (U h))
    (mem:∃n,D 0 w=WalletEveryShellClass.a+WalletEveryShellClass.S*n)
    (enough : F*K*2^(88+clock lst) ≤ 3^(36+ternary lst)):
    F*old (D 0 w)<old (parent h) ∧ PaidCrossed old h:=by
  obtain ⟨tar,res⟩:=WalletEveryShellOriginal.ticket mem
  have less:F*old (D 0 w)<old (parent h):=by
    rw [tar,←Nat.mul_assoc]
    apply Nat.lt_of_lt_of_le _ (WalletCurrentGateBlocks.floor _)
    change F*K*D 0 w<B h
    apply Nat.lt_of_mul_lt_mul_left (a:=3^(36+ternary lst))
    calc
      _=(F*K)*(3^(36+ternary lst)*D 0 w):=by ring
      _<(F*K)*(2^(88+clock lst)*B h):=Nat.mul_lt_mul_of_pos_left (WalletTurnedRoutes.ratio pw addr ch)
        (Nat.mul_pos pf (Nat.succ_pos _))
      _=(F*K*2^(88+clock lst))*B h:=by ring
      _≤_:=Nat.mul_le_mul_right _ enough
  have cost:old (D 0 w)<old (parent h):=(Nat.le_mul_of_pos_left _ pf).trans_lt less
  have pos:0<D 0 w:=(WalletEveryShellCore.physical 0 w pw).1
  have links:=WalletTurnedRoutes.physical pw addr ch
  obtain ⟨lb,hb⟩:=WalletGlobalFloorFamily.buyer h
  refine ⟨less,?_⟩
  rcases links with ⟨_,_,p1,p2⟩|⟨_,_,p1,p2⟩
  · have a:=forward p1;have b:=forward p2
    have h1:shortcutStep^[5] (B h)=shortcutStep^[83+clock lst+10] (D 0 w):=by rw [lb];omega
    have h2:shortcutStep^[5] (WalletLadderWords.up (B h))=shortcutStep^[83+clock lst+10] (WalletLadderWords.up (D 0 w)):=by rw [hb];omega
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨D 0 w,pos,res,cost,
      ⟨5,83+clock lst+10,h1⟩,
      ⟨5,83+clock lst+10,h2⟩⟩)))
  · have a:=forward p1;have b:=forward p2
    have h1:shortcutStep^[5] (B h)=shortcutStep^[83+clock lst+10] (WalletLadderWords.up (D 0 w)):=by rw [lb];omega
    have h2:shortcutStep^[5] (WalletLadderWords.up (B h))=shortcutStep^[83+clock lst+10] (D 0 w):=by rw [hb];omega
    exact Or.inr ⟨D 0 w,pos,res,cost,
      ⟨5,83+clock lst+10,h1⟩,
      ⟨5,83+clock lst+10,h2⟩⟩

theorem original_class (lst:List Token) (F:ℕ) (pf:0<F)
    (enough : F*K*2^(88+clock lst) ≤ 3^(36+ternary lst)):
    ∃r<3^(ternary lst+49),∀h,r≡h [MOD 3^(ternary lst+49)] →
    (∃w,F*old (D 0 w)<old (parent h)) ∧ PaidCrossed old h ∧ ¬Source h:=by
  obtain ⟨r,rb,cover⟩:=WalletTurnedRoutes.progression lst
  refine ⟨r,rb,?_⟩
  intro h atClass
  obtain ⟨w,x,pw,addr,ch,mem⟩:=cover h atClass
  obtain ⟨cheap,paid⟩:=payment pf pw addr ch mem enough
  exact ⟨⟨w,cheap⟩,paid,fun src=>src.crossed paid⟩
#print axioms payment
#print axioms original_class
end CollatzConjecture.WalletTurnedOriginal
