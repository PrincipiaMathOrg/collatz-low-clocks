import Collatz.Community.Ledger.WalletInverseTransfer
import Collatz.Community.Ledger.WalletPairedWords

namespace CollatzConjecture.WalletTritAlphabet
open WalletPairedWords (Arm val)
local notation "T" => shortcutStep
abbrev Word:=List Bool
def accepts : Word→ℕ→Prop
  | [],_=>True
  | p::w,x=> x%2=p.toNat ∧ accepts w (T x)
theorem realize (p:Arm) (w:Word) :
    ∃ r<2^w.length,∀ t,accepts w (val p (r+2^w.length*t)) :=by
  induction w generalizing p with
  | nil=>exact ⟨0,by decide,fun _=>trivial⟩
  | cons c w ih=>
    have cb:c.toNat<2:=by cases c <;> decide
    obtain ⟨e,eb,hp⟩:=WalletPairedWords.choose p c.toNat cb
    obtain ⟨s,sb,hit⟩:=ih (WalletPairedWords.next p e)
    refine ⟨e+2*s,by simp only [List.length_cons,pow_succ];omega,?_⟩
    intro t
    have h:e+2*s+2^(c::w).length*t=e+2*(s+2^w.length*t):=by simp only [List.length_cons,pow_succ];ring
    rw [h];refine ⟨WalletPairedWords.parity p _ hp,?_⟩
    rw [←WalletPairedWords.change];exact hit t

theorem cat (u v:Word) (x:ℕ) : accepts (u++v) x ↔ accepts u x ∧ accepts v (T^[u.length] x) :=by
  induction u generalizing x with
  | nil=>simp [accepts]
  | cons p w ih=>simp only [List.cons_append,accepts,List.length_cons,Function.iterate_succ_apply,ih,and_assoc]

theorem inverse (w:Word) {x y:ℕ} (hx:accepts w x) (hy:accepts w y)
    (eq:T^[w.length] x=T^[w.length] y) : x=y :=by
  induction w generalizing x y with
  | nil=>exact eq
  | cons b w ih=>
    have e:T x=T y:=ih hx.2 hy.2 (by simpa only [List.length_cons,Function.iterate_succ_apply] using eq)
    have xm:=hx.1;have ym:=hy.1
    unfold shortcutStep at e
    cases b <;> simp at xm ym
    · rw [if_pos (Nat.even_iff.mpr xm),if_pos (Nat.even_iff.mpr ym)] at e;omega
    · rw [if_neg (by rw [Nat.even_iff];omega),if_neg (by rw [Nat.even_iff];omega)] at e;omega

def ones : Word→ℕ
 | []=>0
 | b::w=>b.toNat+ones w
def num : Word→ℕ
 | []=>0
 | b::w=>b.toNat*3^(ones w)+2*num w
theorem affine (w:Word) (x:ℕ) (ok:accepts w x) :
    2^w.length*T^[w.length] x=3^(ones w)*x+num w :=by
  induction w generalizing x with
  | nil=>simp [ones,num]
  | cons b w ih=>
    have recur:=ih (T x) ok.2
    have parityH:=ok.1
    have one:2*T x=3^b.toNat*x+b.toNat:=by
      unfold shortcutStep
      cases b <;> simp at parityH ⊢
      · rw [if_pos (Nat.even_iff.mpr parityH)];omega
      · rw [if_neg (by rw [Nat.even_iff];omega)];omega
    rw [List.length_cons,Function.iterate_succ_apply,pow_succ',Nat.mul_assoc,recur,ones,num,pow_add]
    calc
      _=3^(ones w)*(2*T x)+2*num w:=by ring
      _=_:=by rw [one];ring

theorem terminal {w:Word} {x r:ℕ} (ok:accepts w x) (test:2^w.length*r≡num w [MOD 3^(ones w)]) :
    T^[w.length] x≡r [MOD 3^(ones w)] :=by
  have cop:(3^(ones w)).Coprime (2^w.length):=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  apply Nat.ModEq.cancel_left_of_coprime cop
  exact ((affine w x ok) ▸ (show 3^(ones w)*x+num w≡num w [MOD 3^(ones w)] by
    simp [Nat.ModEq,Nat.add_mod])).trans test.symm
#print axioms realize
#print axioms inverse
#print axioms terminal
end CollatzConjecture.WalletTritAlphabet

namespace CollatzConjecture.WalletTritBlockBound
open WalletTritAlphabet (Word accepts)
open WalletPairedWords (Arm val)
local notation "T" => shortcutStep
variable {ι:Type*}
def Spelling (code:ι→Word) : List ι→Word
 | []=>[]
 | i::q=>Spelling code q++code i
def Ends (code:ι→Word) : List ι→ℕ→Prop
 | [],_=>True
 | i::q,y=>∃ x,accepts (code i) x ∧ T^[(code i).length] x=y ∧ Ends code q x
def Separated (code:ι→Word) :=∀ i j x y,accepts (code i) x → accepts (code j) y →
    T^[(code i).length] x=T^[(code j).length] y → i=j
theorem decode {code:ι→Word} (disj:Separated code) (u v:List ι) {z:ℕ}
    (a:Ends code u z) (b:Ends code v z) : u<+:v ∨ v<+:u :=by
  induction u generalizing v z with
  | nil=>exact Or.inl ⟨v,rfl⟩
  | cons i u ih=>
    cases v with
    | nil=>exact Or.inr ⟨_,rfl⟩
    | cons j v=>
      obtain ⟨x,hx,ex,xx⟩:=a
      obtain ⟨y,hy,ey,yy⟩:=b
      have agree:=ex.trans ey.symm
      obtain rfl:=disj i j x y hx hy agree
      obtain rfl:=WalletTritAlphabet.inverse _ hx hy agree
      rcases ih v xx yy with ⟨s,rfl⟩|⟨s,rfl⟩
      · exact Or.inl ⟨s,rfl⟩
      · exact Or.inr ⟨s,rfl⟩

theorem finish (code:ι→Word) (u:List ι) (x:ℕ) (ok:accepts (Spelling code u) x) :
    Ends code u (T^[(Spelling code u).length] x) :=by
  induction u generalizing x with
  | nil=>trivial
  | cons i u ih=>
    obtain ⟨pre,last⟩:=(WalletTritAlphabet.cat (Spelling code u) (code i) x).mp ok
    refine ⟨T^[(Spelling code u).length] x,last,?_,ih _ pre⟩
    simp only [Spelling,List.length_append,Nat.add_comm (Spelling code u).length,Function.iterate_add_apply]

theorem witness (p:Arm) (code:ι→Word) (u:List ι) (k:ℕ) (len:(Spelling code u).length≤k) :
    ∃ r<2^k,Ends code u (T^[k] (val p r)) :=by
  let w:=Spelling code u
  let v:=List.replicate (k-w.length) false
  have size:(v++w).length=k:=by simp only [List.length_append,v,List.length_replicate];exact Nat.sub_add_cancel len
  obtain ⟨r,small,hab⟩:=WalletTritAlphabet.realize p (v++w)
  rw [size] at small
  have ok:accepts (v++w) (val p r):=by simpa using hab 0
  have wd:accepts w (T^[v.length] (val p r)):=((WalletTritAlphabet.cat v w _).mp ok).2
  refine ⟨r,small,?_⟩
  have ee:w.length+v.length=k:=by simpa only [List.length_append,Nat.add_comm] using size
  rw [←ee,Function.iterate_add_apply]
  exact finish code u _ wd

theorem bound (p:Arm) (code:ι→Word) (disj:Separated code) (S:Finset (List ι))
    (antichain:∀ u∈S,∀ v∈S,u<+:v→u=v) (k h z:ℕ)
    (budget:∀ u∈S,(Spelling code u).length≤k) (meet:∀ r<2^k,T^[k+h] (val p r)=z) :
    20^h*S.card≤400*27^h :=by
  classical
  have choices (u:List ι) (m:u∈S) : ∃ y∈WalletInverseBudget.pre h z,Ends code u y:=by
    obtain ⟨r,sr,ok⟩:=witness p code u k (budget u m)
    refine ⟨_,(WalletInverseBudget.mem _ _ _).mpr ?_,ok⟩
    rw [←Function.iterate_add_apply,Nat.add_comm h];exact meet r sr
  choose fn contains ends using choices
  have cap:S.card≤(WalletInverseBudget.pre h z).card:=by
    apply Finset.card_le_card_of_injOn (fun u=>if m:u∈S then fn u m else 0)
    · intro u hu
      change u∈S at hu
      change (if m:u∈S then fn u m else 0)∈WalletInverseBudget.pre h z
      rw [dif_pos hu];exact contains u hu
    · intro u hu v hv same
      change u∈S at hu
      change v∈S at hv
      dsimp only at same
      simp only [dif_pos hu,dif_pos hv] at same
      rcases decode disj u v (ends u hu) (same.symm ▸ ends v hv) with a|b
      · exact antichain u hu v hv a
      · exact (antichain v hv u hu b).symm
  exact (Nat.mul_le_mul_left _ cap).trans (WalletInverseBudget.count h z)
#print axioms bound
end CollatzConjecture.WalletTritBlockBound

namespace CollatzConjecture.WalletWordCapacity
variable {ι:Type*} [DecidableEq ι]
def addHead (i:ι) (w:Finset (List ι)) : Finset (List ι) :=
    w.map ⟨List.cons i,fun _ _ eq=> (List.cons.inj eq).2⟩
def layers (A:Finset ι) (c:ι→ℕ) : ℕ→ℕ→Finset (List ι)
 | 0,_=>{[]}
 | n+1,k=>if k=0 then {[]} else A.biUnion (fun i=>addHead i (layers A c n (k-c i)))
def cost (c:ι→ℕ) : List ι→ℕ
 | []=>0
 | x::q=>c x+cost c q
theorem card_heads (A:Finset ι) (S:ι→Finset (List ι)) :
    (A.biUnion (fun i=>addHead i (S i))).card=∑i∈A,(S i).card :=by
  rw [Finset.card_biUnion];simp [addHead]
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro v hx hy
  obtain ⟨x,_,xe⟩:=Finset.mem_map.mp hx
  obtain ⟨y,_,ye⟩:=Finset.mem_map.mp hy
  exact ne (List.cons.inj (xe.trans ye.symm)).1
theorem count (A:Finset ι) (c:ι→ℕ) (cp:∀ i∈A,0<c i) (L:ℚ) (base:1≤L)
    (kraft:1≤∑i∈A,(L^(c i))⁻¹) (fuel k:ℕ) (enough:k≤fuel):
    L^k≤((layers A c fuel k).card:ℚ) :=by
  have lp:0<L:=lt_of_lt_of_le (by decide) base
  induction fuel generalizing k with
  | zero=>have h:k=0:=by omega
          simp [h,layers]
  | succ n ih=>
    by_cases zero:k=0
    · simp [zero,layers]
    rw [layers,if_neg zero,card_heads,Nat.cast_sum]
    calc
      L^k=L^k*1:=by ring
      _≤L^k*(∑ i∈A,(L^(c i))⁻¹):=mul_le_mul_of_nonneg_left kraft (by positivity)
      _=∑ i∈A,L^k*(L^(c i))⁻¹:=Finset.mul_sum ..
      _≤_:=by
        apply Finset.sum_le_sum
        intro i mem
        have lo:=cp i mem
        apply le_trans _ (ih (k-c i) (by omega))
        rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),←pow_add]
        exact pow_le_pow_right₀ base (by omega)
theorem members (A:Finset ι) (c:ι→ℕ) (M:ℕ) (cap:∀ i∈A,c i≤M) (fuel k:ℕ)
    {w:List ι} (mem:w∈layers A c fuel k) : cost c w≤k+(M-1) :=by
  induction fuel generalizing k w with
  | zero=>simp only [layers,Finset.mem_singleton] at mem;subst w;simp [cost]
  | succ n ih=>
    by_cases z:k=0
    · simp only [layers,if_pos z,Finset.mem_singleton] at mem;subst w;simp [cost]
    simp only [layers,if_neg z,Finset.mem_biUnion] at mem
    obtain ⟨i,hi,hh⟩:=mem
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hh
    change c i+cost c q≤_
    by_cases le:c i≤k
    · have bound:=ih (k-c i) hq;omega
    · have zk:k-c i=0:=by omega
      have empty:layers A c n 0={[]}:=by cases n <;> simp [layers]
      rw [zk,empty,Finset.mem_singleton] at hq;subst q
      simp only [cost,Nat.add_zero];have:=cap i hi;omega

theorem antichain (A:Finset ι) (c:ι→ℕ) (fuel k:ℕ) {u v:List ι}
    (mu:u∈layers A c fuel k) (mv:v∈layers A c fuel k) (pre:u<+:v) : u=v :=by
  induction fuel generalizing u v k with
  | zero=>simp only [layers,Finset.mem_singleton] at mu mv;exact mu.trans mv.symm
  | succ n ih=>
    by_cases z:k=0
    · simp only [layers,if_pos z,Finset.mem_singleton] at mu mv;exact mu.trans mv.symm
    simp only [layers,if_neg z,Finset.mem_biUnion] at mu mv
    obtain ⟨i,_,hu⟩:=mu
    obtain ⟨j,_,hv⟩:=mv
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hu
    obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hv
    obtain ⟨s,eq⟩:=pre
    change i::(a++s)=j::b at eq
    obtain ⟨rfl,eq'⟩:=List.cons.inj eq
    exact congrArg (List.cons i) (ih _ ha hb ⟨s,eq'⟩)
#print axioms count
#print axioms members
#print axioms antichain
end CollatzConjecture.WalletWordCapacity

namespace CollatzConjecture.WalletTritCapacity
open WalletTritAlphabet (Word ones num)
open WalletTritBlockBound (Spelling Separated)
open WalletWordCapacity (layers cost)
open WalletPairedWords (Arm val)
local notation "T" => shortcutStep
variable {ι:Type*} [DecidableEq ι]
theorem spell (code:ι→Word) (w:List ι) :
    (Spelling code w).length=cost (fun i=>(code i).length) w:=by
  induction w with
  | nil=>rfl
  | cons i w ih=>simp [Spelling,cost,ih,Nat.add_comm]
theorem separate {code:ι→Word} {J:ℕ} (r:ι→ℕ) (inj:Function.Injective r)
    (sm:∀ i,r i<3^J) (j:∀ i,ones (code i)=J)
    (ok:∀ i,2^(code i).length*r i≡num (code i) [MOD 3^J]) : Separated code :=by
  intro i k x y hx hy eq
  have law (d:ι) {a:ℕ} (ha:WalletTritAlphabet.accepts (code d) a) :
      T^[(code d).length] a≡r d [MOD 3^J]:=by
    simpa only [j d] using WalletTritAlphabet.terminal ha (by simpa only [j d] using ok d)
  have left:=law i hx;have right:=law k hy
  rw [eq] at left
  apply inj
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (sm i),Nat.mod_eq_of_lt (sm k)] using left.symm.trans right
theorem capacity (p:Arm) (A:Finset ι) (code:ι→Word) (disj:Separated code) (M:ℕ)
    (pos:∀ i∈A,0<(code i).length) (maximal:∀ i∈A,(code i).length≤M)
    (L:ℚ) (base:1≤L) (mass:1≤∑ i∈A,(L^(code i).length)⁻¹) (k h z:ℕ)
    (meet:∀ r<2^(k+(M-1)),T^[k+(M-1)+h] (val p r)=z) :
    L^k≤400*(27/20:ℚ)^h :=by
  let c (i:ι):=(code i).length
  let S:=layers A c k k
  have lo:=WalletWordCapacity.count A c pos L base mass k k le_rfl
  have cap:=WalletTritBlockBound.bound p code disj S (fun a ha b hb=>WalletWordCapacity.antichain A c k k ha hb)
    (k+(M-1)) h z (fun u hu=>by rw [spell];exact WalletWordCapacity.members A c M maximal k k hu) meet
  have realCap:(20:ℚ)^h*S.card≤400*27^h:=by exact_mod_cast cap
  apply le_trans lo
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact realCap
theorem five (a:ℕ) : T^[5] (Row314CommonRank.parent a)=71+243*a :=by
  change T^[5] (82+288*a)=_
  rw [show 288*a=2^5*(9*a) by ring,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
  have x:T^[5] 82=71:=by decide
  have y:shortcutOddCount 5 82=3:=by decide
  rw [x,y];ring
theorem physical (A:Finset ι) (code:ι→Word) (disj:Separated code) (M:ℕ)
    (pos:∀ i∈A,0<(code i).length) (maximal:∀ i∈A,(code i).length≤M)
    (L:ℚ) (base:1≤L) (mass:1≤∑ i∈A,(L^(code i).length)⁻¹) (k h z a:ℕ)
    (meet:∀ r<2^(k+(M-1)),T^[5+(k+(M-1)+h)] (Row314CommonRank.parent (a+r))=z) :
    L^k≤400*(27/20:ℚ)^h :=by
  apply capacity ⟨71+243*a,243,by decide⟩ A code disj M pos maximal L base mass k h z
  intro r hr
  have eq:=meet r hr
  rw [Nat.add_comm 5,Function.iterate_add_apply,five,Nat.mul_add,←Nat.add_assoc] at eq
  exact eq
#print axioms physical
end CollatzConjecture.WalletTritCapacity

namespace CollatzConjecture.WalletTritPorts
open WalletTritAlphabet (Word)
open WalletTritBlockBound (Spelling Separated Ends)
open WalletPairedWords (Arm val)
open WalletInverseBudget (pre)
local notation "T" => shortcutStep
def mid (p:Arm) (k:ℕ) := (Finset.range (2^k)).image (fun r=>T^[k] (val p r))
def miss (p:Arm) (k h:ℕ) (Z:Finset ℕ):=
  (Finset.range (2^k)).filter (fun r=>T^[k+h] (val p r)∉Z)
theorem lower {ι:Type*} (p:Arm) (k:ℕ) (code:ι→Word) (d:Separated code) (S:Finset (List ι))
    (ant:∀ x∈S,∀ y∈S,x<+:y→x=y) (cap:∀ w∈S,(Spelling code w).length≤k) :
    S.card≤(mid p k).card :=by
  classical
  have chooseY (u:List ι) (m:u∈S) : ∃ y∈mid p k,Ends code u y:=by
    obtain ⟨r,sm,e⟩:=WalletTritBlockBound.witness p code u k (cap u m)
    exact ⟨_,Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr sm,rfl⟩,e⟩
  choose f mem ends using chooseY
  apply Finset.card_le_card_of_injOn (fun u=>if m:u∈S then f u m else 0)
  · intro u hu
    change u∈S at hu
    change (if m:u∈S then f u m else 0)∈mid p k
    rw [dif_pos hu];exact mem u hu
  · intro u hu v hv eq
    change u∈S at hu;change v∈S at hv
    dsimp only at eq
    simp only [dif_pos hu,dif_pos hv] at eq
    rcases WalletTritBlockBound.decode d u v (ends u hu) (eq.symm ▸ ends v hv) with a|b
    · exact ant u hu v hv a
    · exact (ant v hv u hu b).symm
theorem inventory (p:Arm) (k h:ℕ) (Z:Finset ℕ) :
    20^h*(mid p k).card≤20^h*(miss p k h Z).card+Z.card*(400*27^h) :=by
  let a:ℕ→ℕ:=fun r=>T^[k] (val p r)
  have incl:mid p k⊆(miss p k h Z).image a ∪ Z.biUnion (pre h):=by
    intro y mem
    obtain ⟨r,small,rfl⟩:=Finset.mem_image.mp mem
    by_cases inside:T^[k+h] (val p r)∈Z
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨_,inside,(WalletInverseBudget.mem _ _ _).mpr ?_⟩
      rw [←Function.iterate_add_apply,Nat.add_comm h]
    · apply Finset.mem_union_left;exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨small,inside⟩,rfl⟩
  have n:(mid p k).card≤(miss p k h Z).card+∑y∈Z,(pre h y).card:=
    (Finset.card_le_card incl).trans (Finset.card_union_le .. |>.trans (Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le))
  calc
    _≤20^h*((miss p k h Z).card+∑y∈Z,(pre h y).card):=Nat.mul_le_mul_left _ n
    _=20^h*(miss p k h Z).card+∑y∈Z,20^h*(pre h y).card:=by rw [Nat.mul_add,Finset.mul_sum]
    _≤_:=by
      apply Nat.add_le_add_left
      calc ∑ y∈Z,20^h*(pre h y).card≤∑_y∈Z,400*27^h:=Finset.sum_le_sum (fun y _=>WalletInverseBudget.count h y)
           _=_:=by simp
theorem spread {ι:Type*} [DecidableEq ι] (p:Arm) (A:Finset ι) (code:ι→Word) (dis:Separated code) (M:ℕ)
    (pos:∀ i∈A,0<(code i).length) (maximal:∀ i∈A,(code i).length≤M)
    (L:ℚ) (base:1≤L) (mass:1≤∑ i∈A,(L^(code i).length)⁻¹) (n h:ℕ) (Z:Finset ℕ) :
    L^n≤(miss p (n+(M-1)) h Z).card+Z.card*(400*(27/20:ℚ)^h) :=by
  let c (i:ι):=(code i).length
  let S:=WalletWordCapacity.layers A c n n
  have first:=WalletWordCapacity.count A c pos L base mass n n le_rfl
  have low:=lower p (n+(M-1)) code dis S (fun _ ha _ hb=>WalletWordCapacity.antichain A c n n ha hb)
      (fun u hu=>by rw [WalletTritCapacity.spell];exact WalletWordCapacity.members A c M maximal n n hu)
  have endcap:=inventory p (n+(M-1)) h Z
  have cast:(20:ℚ)^h*(mid p (n+(M-1))).card≤20^h*(miss p (n+(M-1)) h Z).card+Z.card*(400*27^h):=by exact_mod_cast endcap
  apply (first.trans (Nat.cast_le.mpr low)).trans
  apply le_of_mul_le_mul_left (a:=(20:ℚ)^h) _ (by positivity)
  calc
   _≤_:=cast
   _=_:=by rw [div_pow];field_simp
#print axioms spread
end CollatzConjecture.WalletTritPorts

namespace CollatzConjecture.WalletTritSmall
open WalletTritAlphabet (Word ones num)
open WalletTritBlockBound (Separated)
local notation "T" => shortcutStep
def code (i:Fin 18) : Word := (![[true,false,true,false,true,false],[true,false,true,false,true],[true,false,true,false,false,true,false],[true,true,false,true,false,false],[true,false,true,false,true,false,false,false],[true,false,true,false,false,true],[true,true,false,true,false],[true,false,true,true,false,false],[true,true,true,false],[true,false,true,false,true,false,false],[true,true,false,true,false,false,false],[true,false,true,true],[true,false,true,true,false,false,false],[true,true,false,true],[true,false,true,true,false],[true,false,true,true,false,false,false,false],[true,false,true,true,false,false,false,false,false],[true,true,true]] : Fin 18→Word) i
def tag (i:Fin 18) :=3*(i.val/2)+i.val%2+1
theorem distinct : Separated code :=by
  apply WalletTritCapacity.separate (J:=3) tag
  · intro i j eq;apply Fin.ext;unfold tag at eq;omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem clock (k h z a:ℕ)
    (meet:∀ r<2^(k+8),T^[5+(k+8+h)] (Row314CommonRank.parent (a+r))=z) :
    (69/40:ℚ)^k≤400*(27/20:ℚ)^h :=
  WalletTritCapacity.physical Finset.univ code distinct 9 (by decide +kernel) (by decide +kernel)
    (69/40) (by norm_num) (by decide +kernel) k h z a meet
#print axioms clock
end CollatzConjecture.WalletTritSmall
