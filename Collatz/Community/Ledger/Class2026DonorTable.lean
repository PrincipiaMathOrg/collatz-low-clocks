import Collatz.Community.Ledger.FundedPopulationCompanionDonor
import Collatz.Community.Ledger.ThreeOriginalPrices

/-!
The 63-row class-2026 donor table (note n-09d972d01b) for the funded row303
population.  With `p=853+1512*m`, `w=gate p=243*2^p-1430` and `m=m0+M*z`, a row
`(s,P,d,kind,ori,m0,M,i,j,k,l)` names the donor `n=(2^(p+P)-d)/3^s`.  One decidable
predicate `Good` on a row (period of 2 modulo `3^(s+2)`, integrality, the two
contacts with equal slopes at the representative, the row tariff exclusions and the
price) gives for every `z`: `n%9=1`, `W n≤1000*factor*n<81000*(100*2^p)` and the
two contacts, with the `w` arms exchanged when `ori≠0`.  The whole table is checked
by `table_good`; `union_count` is the exact count 273 of paid classes modulo 6561.
`frontier` removes every paid gate from `FundedPopulationCompanion.frontier`.
kind 0, 1, 2 = row224, row303, row314 with factor 128, 122, 243.
-/
namespace CollatzConjecture.Class2026DonorTable
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open FundedPopulationStrip (E b)
open FundedPopulationCompanion (retained p member physical_window retained_info exponent many)
open AllDyadicPhysicalGates (gate)
open IndependentParentFrontier (Q)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400000

structure Row where
  s : ℕ
  P : ℕ
  d : ℕ
  kind : ℕ
  ori : ℕ
  m0 : ℕ
  M : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
deriving DecidableEq

def Row.q (r : Row) : ℕ := 3^(r.s+2)
def Row.ord (r : Row) : ℕ := 2*3^(r.s+1)
def Row.x0 (r : Row) : ℕ := 2^((826+1512*r.m0)%r.ord)%r.q
def Row.n0 (r : Row) : ℕ := (2^(r.P+27)*r.x0-r.d)/3^r.s
def Row.w0 (r : Row) : ℕ := 32614907904*r.x0-1430
def Row.u1 (r : Row) : ℕ := if r.ori=0 then r.w0 else 9*r.w0-1
def Row.c1 (r : Row) : ℕ := if r.ori=0 then 243*r.q else 2187*r.q
def Row.u2 (r : Row) : ℕ := if r.ori=0 then 9*r.w0-1 else r.w0
def Row.c2 (r : Row) : ℕ := if r.ori=0 then 2187*r.q else 243*r.q

def fac (kind : ℕ) : ℕ := if kind=0 then 128 else if kind=1 then 122 else 243

/-- The modular exclusions under which the original fee is the plain row tariff. -/
abbrev Tariff (kind n : ℕ) : Prop :=
  (kind=0 → n%288=244 ∧ (56+72*(n/288))%524288≠0) ∧
  (kind=1 → n%144=91 ∧ (3*n-1)%8388608≠0) ∧
  (2≤kind → n%288=82 ∧ (46+162*(n/288))%4194304≠0 ∧ (46+162*(n/288))%8≠4 ∧ n/288%4≠3)

/-- The single checker of a table row. -/
abbrev Good (r : Row) : Prop :=
  2^r.ord%r.q=1 ∧ 1512*r.M%r.ord=0 ∧
  r.d≤2^(r.P+27)*r.x0 ∧ (2^(r.P+27)*r.x0-r.d)%3^r.s=0 ∧ 1≤r.x0 ∧ r.n0%9=1 ∧
  15≤r.P ∧ r.i≤r.P+27 ∧ r.k≤r.P+27 ∧ r.j≤27 ∧ r.l≤27 ∧
  shortcutStep^[r.i] r.n0=shortcutStep^[r.j] r.u1 ∧
  shortcutSlope r.i r.n0*(2^(r.P+27-r.i)*9)=shortcutSlope r.j r.u1*(2^(27-r.j)*r.c1) ∧
  shortcutStep^[r.k] (9*r.n0-1)=shortcutStep^[r.l] r.u2 ∧
  shortcutSlope r.k (9*r.n0-1)*(2^(r.P+27-r.k)*81)=shortcutSlope r.l r.u2*(2^(27-r.l)*r.c2) ∧
  Tariff r.kind r.n0 ∧
  1000*fac r.kind*r.n0<1087163596800000*r.x0 ∧
  1000*fac r.kind*(2^(r.P+27)*9)≤1087163596800000*r.q

def height (r : Row) (z : ℕ) : ℕ := 853+1512*(r.m0+r.M*z)
def donor (r : Row) (z : ℕ) : ℕ := (2^(height r z+r.P)-r.d)/3^r.s

/-! ### The row tariff -/

theorem base {x c : ℕ} (bot : Bottom x) (big : 61≤c) (hc : residueMultiplier x≤c)
    (n1 : ¬(x%288=244 ∧ 2^19 ∣ 56+72*(x/288)))
    (n2 : ¬(x%144=91 ∧ 2^23 ∣ 3*x-1))
    (n3 : ¬(x%288=82 ∧ 2^22 ∣ 46+162*(x/288)))
    (n4 : ¬(x%288=82 ∧ 4 ∣ 46+162*(x/288) ∧ ¬8 ∣ 46+162*(x/288))) : W x≤1000*c*x := by
  have e : ThreeExtendedSkipRank.W x≤c*x := by
    unfold ThreeExtendedSkipRank.W
    rw [if_neg (by
      rintro (h|⟨u,v,_⟩|h|h)
      · exact h bot
      · exact n1 ⟨u,v⟩
      · exact n2 h
      · exact n3 h),if_neg n4]
    unfold residueRank
    rw [ThreeOriginalPrices.rank_bottom x bot]
    exact Nat.mul_le_mul_right x hc
  have s1 : 60831*x≤1000*c*x := Nat.mul_le_mul_right x (by omega)
  have s2 : 1000*ThreeExtendedSkipRank.W x≤1000*c*x := by
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 1000 e
  unfold W ThreeLow224RankWindow.W
  split_ifs
  all_goals first | exact s1 | exact s2 | (rw [Nat.mul_one];exact s2) | (simpa using s2)

theorem fee {kind n : ℕ} (h : Tariff kind n) : W n≤1000*fac kind*n := by
  obtain ⟨h0,h1,h2⟩:=h
  by_cases k0 : kind=0
  · obtain ⟨row,low⟩:=h0 k0
    rw [show fac kind=128 by unfold fac;rw [if_pos k0]]
    refine base (Or.inl row) (by omega) ?_ ?_ ?_ ?_ ?_
    · unfold residueMultiplier weight224;split_ifs <;> omega
    · rintro ⟨_,dv⟩;exact low (Nat.mod_eq_zero_of_dvd dv)
    · rintro ⟨u,_⟩;omega
    · rintro ⟨u,_⟩;omega
    · rintro ⟨u,_⟩;omega
  by_cases k1 : kind=1
  · obtain ⟨row,low⟩:=h1 k1
    rw [show fac kind=122 by unfold fac;rw [if_neg k0,if_pos k1]]
    refine base (Or.inr (Or.inl row)) (by omega) ?_ ?_ ?_ ?_ ?_
    · unfold residueMultiplier weight224;split_ifs <;> omega
    · rintro ⟨u,_⟩;omega
    · rintro ⟨_,dv⟩;exact low (Nat.mod_eq_zero_of_dvd dv)
    · rintro ⟨u,_⟩;omega
    · rintro ⟨u,_⟩;omega
  · obtain ⟨row,low,mid,quad⟩:=h2 (by omega)
    rw [show fac kind=243 by unfold fac;rw [if_neg k0,if_neg k1]]
    refine base (Or.inr (Or.inr row)) (by omega) ?_ ?_ ?_ ?_ ?_
    · unfold residueMultiplier weight224;split_ifs <;> omega
    · rintro ⟨u,_⟩;omega
    · rintro ⟨u,_⟩;omega
    · rintro ⟨_,dv⟩;exact low (Nat.mod_eq_zero_of_dvd dv)
    · rintro ⟨_,u,v⟩;omega

theorem shift {kind n : ℕ} (u : ℕ) (h : Tariff kind n) :
    Tariff kind (n+39582418599936*u) := by
  obtain ⟨h0,h1,h2⟩:=h
  have dq : (n+39582418599936*u)/288=n/288+137438953472*u := by omega
  refine ⟨fun k=>?_,fun k=>?_,fun k=>?_⟩
  · obtain ⟨x,y⟩:=h0 k
    rw [dq];exact ⟨by omega,by omega⟩
  · obtain ⟨x,y⟩:=h1 k
    exact ⟨by omega,by omega⟩
  · obtain ⟨x,y,v,w⟩:=h2 k
    rw [dq];exact ⟨by omega,by omega,by omega,by omega⟩

/-! ### The affine address of a row -/

theorem phase {r : Row} (per : 2^r.ord%r.q=1) (mul : 1512*r.M%r.ord=0) (z : ℕ) :
    2^(826+1512*(r.m0+r.M*z))%r.q=r.x0 := by
  obtain ⟨c,hc⟩ : r.ord ∣ 1512*r.M := Nat.dvd_of_mod_eq_zero mul
  have e : 826+1512*(r.m0+r.M*z)=
      (826+1512*r.m0)%r.ord+r.ord*((826+1512*r.m0)/r.ord+c*z) := by
    have h:=Nat.mod_add_div (826+1512*r.m0) r.ord
    calc 826+1512*(r.m0+r.M*z)=(826+1512*r.m0)+1512*r.M*z := by ring
      _ = ((826+1512*r.m0)%r.ord+r.ord*((826+1512*r.m0)/r.ord))+r.ord*c*z := by rw [h,hc]
      _ = _ := by ring
  have q3 : 1<r.q := by
    unfold Row.q;exact Nat.one_lt_pow (by omega) (by decide)
  have one : (2^r.ord)^((826+1512*r.m0)/r.ord+c*z)%r.q=1 := by
    rw [Nat.pow_mod,per,Nat.one_pow];exact Nat.mod_eq_of_lt q3
  rw [e,pow_add,pow_mul,Nat.mul_mod,one,Nat.mul_one]
  exact Nat.mod_mod _ _

theorem quot {A x d S n q t : ℕ} (hS : 0<S) (le : d≤A*x) (hn : A*x-d=S*n) (hq : q=S*9) :
    (A*(x+q*t)-d)/S=n+A*(9*t) := by
  have key : A*(x+q*t)-d=S*(n+A*(9*t)) := by
    have e : A*(x+q*t)=A*x+S*(A*(9*t)) := by rw [hq];ring
    rw [e,Nat.sub_add_comm le,hn];ring
  rw [key,Nat.mul_div_cancel_left _ hS]

theorem address {r : Row} (g : Good r) (z : ℕ) :
    ∃ t, donor r z=r.n0+2^(r.P+27)*(9*t) ∧ (2:ℕ)^(height r z)=134217728*(r.x0+r.q*t) := by
  obtain ⟨per,mul,dle,dmod,xpos,unit,P15,hi,hk,hj,hl,c1,s1,c2,s2,tar,pr1,pr2⟩:=g
  have ph:=phase per mul z
  have hX : (2:ℕ)^(826+1512*(r.m0+r.M*z))=
      r.x0+r.q*((2:ℕ)^(826+1512*(r.m0+r.M*z))/r.q) := by
    have h:=Nat.mod_add_div ((2:ℕ)^(826+1512*(r.m0+r.M*z))) r.q
    rw [ph] at h;exact h.symm
  generalize (2:ℕ)^(826+1512*(r.m0+r.M*z))/r.q=t at hX
  have Spos : 0<3^r.s := Nat.pow_pos (by decide)
  have hq : r.q=3^r.s*9 := by unfold Row.q;ring
  have hn0 : 2^(r.P+27)*r.x0-r.d=3^r.s*r.n0 :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dmod)).symm
  have pw : (2:ℕ)^(height r z+r.P)=2^(r.P+27)*(r.x0+r.q*t) := by
    rw [show height r z+r.P=(r.P+27)+(826+1512*(r.m0+r.M*z)) by unfold height;omega,
      pow_add 2 (r.P+27) (826+1512*(r.m0+r.M*z)),hX]
  refine ⟨t,?_,?_⟩
  · unfold donor;rw [pw];exact quot Spos dle hn0 hq
  · rw [show height r z=27+(826+1512*(r.m0+r.M*z)) by unfold height;omega,
      pow_add 2 27 (826+1512*(r.m0+r.M*z)),hX]
    all_goals first | rfl | norm_num

theorem unit {r : Row} (g : Good r) (z : ℕ) : donor r z%9=1 := by
  obtain ⟨t,hn,_⟩:=address g z
  obtain ⟨_,_,_,_,_,un,_⟩:=g
  rw [hn,show 2^(r.P+27)*(9*t)=9*(2^(r.P+27)*t) by ring];omega

theorem tariff {r : Row} (g : Good r) (z : ℕ) : W (donor r z)≤1000*fac r.kind*donor r z := by
  obtain ⟨t,hn,_⟩:=address g z
  obtain ⟨_,_,_,_,_,_,P15,_,_,_,_,_,_,_,_,tar,_,_⟩:=g
  have e42 : (2:ℕ)^(r.P+27)=4398046511104*2^(r.P-15) := by
    rw [show r.P+27=42+(r.P-15) by omega,pow_add 2 42 (r.P-15)]
    all_goals first | rfl | norm_num
  have form : donor r z=r.n0+39582418599936*(2^(r.P-15)*t) := by rw [hn,e42];ring
  rw [form];exact fee (shift _ tar)

theorem price {r : Row} (g : Good r) (z : ℕ) :
    1000*fac r.kind*donor r z<81000*(100*2^(height r z)) := by
  obtain ⟨t,hn,gp⟩:=address g z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr1,pr2⟩:=g
  rw [hn,gp]
  calc 1000*fac r.kind*(r.n0+2^(r.P+27)*(9*t))
      =1000*fac r.kind*r.n0+1000*fac r.kind*(2^(r.P+27)*9)*t := by ring
    _ < 1087163596800000*r.x0+1087163596800000*r.q*t :=
      Nat.add_lt_add_of_lt_of_le pr1 (Nat.mul_le_mul_right t pr2)
    _ = 81000*(100*(134217728*(r.x0+r.q*t))) := by ring

/-! ### The two contacts -/

theorem meet {x y A B i j I J : ℕ} (hi : i≤I) (hj : j≤J)
    (h0 : shortcutStep^[i] x=shortcutStep^[j] y)
    (hs : shortcutSlope i x*(2^(I-i)*A)=shortcutSlope j y*(2^(J-j)*B)) (t : ℕ) :
    shortcutStep^[i] (x+2^I*(A*t))=shortcutStep^[j] (y+2^J*(B*t)) := by
  have ex : x+2^I*(A*t)=x+2^i*(2^(I-i)*A*t) := by
    rw [show (2:ℕ)^I=2^i*2^(I-i) by rw [←pow_add,Nat.add_sub_of_le hi]];ring
  have ey : y+2^J*(B*t)=y+2^j*(2^(J-j)*B*t) := by
    rw [show (2:ℕ)^J=2^j*2^(J-j) by rw [←pow_add,Nat.add_sub_of_le hj]];ring
  have key : shortcutSlope i x*(2^(I-i)*A*t)=shortcutSlope j y*(2^(J-j)*B*t) := by
    calc shortcutSlope i x*(2^(I-i)*A*t)=shortcutSlope i x*(2^(I-i)*A)*t := by ring
      _ = shortcutSlope j y*(2^(J-j)*B)*t := by rw [hs]
      _ = _ := by ring
  rw [ex,ey,shortcutIterate_add_pow,shortcutIterate_add_pow,h0,key]

theorem gate_low (x y : ℕ) (hx : 1≤x) :
    243*(134217728*(x+y))-1430=(32614907904*x-1430)+134217728*(243*y) := by omega

theorem gate_high (x y : ℕ) (hx : 1≤x) :
    9*(243*(134217728*(x+y))-1430)-1=(9*(32614907904*x-1430)-1)+134217728*(2187*y) := by omega

/-- The two table contacts; the `w` arms are exchanged when `ori≠0`. -/
theorem contact {r : Row} (g : Good r) (z : ℕ) :
    shortcutStep^[r.i] (donor r z)=shortcutStep^[r.j]
      (if r.ori=0 then gate (height r z) else 9*gate (height r z)-1) ∧
    shortcutStep^[r.k] (9*donor r z-1)=shortcutStep^[r.l]
      (if r.ori=0 then 9*gate (height r z)-1 else gate (height r z)) := by
  obtain ⟨t,hn,gp⟩:=address g z
  obtain ⟨per,mul,dle,dmod,xpos,unit,P15,hi,hk,hj,hl,c1,s1,c2,s2,tar,pr1,pr2⟩:=g
  have two : (2:ℕ)^27=134217728 := by norm_num
  have hw : gate (height r z)=r.w0+2^27*(243*r.q*t) := by
    unfold gate Row.w0
    rw [gp,two,show 243*r.q*t=243*(r.q*t) by ring]
    exact gate_low _ _ xpos
  have hw9 : 9*gate (height r z)-1=(9*r.w0-1)+2^27*(2187*r.q*t) := by
    unfold gate Row.w0
    rw [gp,two,show 2187*r.q*t=2187*(r.q*t) by ring]
    exact gate_high _ _ xpos
  have hn9 : 9*donor r z-1=(9*r.n0-1)+2^(r.P+27)*(81*t) := by
    rw [hn]
    have e : 2^(r.P+27)*(81*t)=9*(2^(r.P+27)*(9*t)) := by ring
    omega
  by_cases ho : r.ori=0
  · have eu1 : r.u1=r.w0 := by unfold Row.u1;exact if_pos ho
    have ec1 : r.c1=243*r.q := by unfold Row.c1;exact if_pos ho
    have eu2 : r.u2=9*r.w0-1 := by unfold Row.u2;exact if_pos ho
    have ec2 : r.c2=2187*r.q := by unfold Row.c2;exact if_pos ho
    rw [eu1] at c1 s1
    rw [ec1] at s1
    rw [eu2] at c2 s2
    rw [ec2] at s2
    rw [if_pos ho,if_pos ho,hn9,hw9,hn,hw]
    exact ⟨meet hi hj c1 s1 t,meet hk hl c2 s2 t⟩
  · have eu1 : r.u1=9*r.w0-1 := by unfold Row.u1;exact if_neg ho
    have ec1 : r.c1=2187*r.q := by unfold Row.c1;exact if_neg ho
    have eu2 : r.u2=r.w0 := by unfold Row.u2;exact if_neg ho
    have ec2 : r.c2=243*r.q := by unfold Row.c2;exact if_neg ho
    rw [eu1] at c1 s1
    rw [ec1] at s1
    rw [eu2] at c2 s2
    rw [ec2] at s2
    rw [if_neg ho,if_neg ho,hn9,hw9,hn,hw]
    exact ⟨meet hi hj c1 s1 t,meet hk hl c2 s2 t⟩

theorem transfer {Pr : ℕ→Prop} (inv : ∀ n, Pr n↔Pr (shortcutStep n))
    {x y i j : ℕ} (eq : shortcutStep^[i] x=shortcutStep^[j] y) : Pr x↔Pr y := by
  have stable (n k : ℕ) : Pr n↔Pr (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k step => rw [iterate_succ_apply'];exact step.trans (inv _)
  have right := (stable y j).symm
  rw [←eq] at right
  exact (stable x i).trans right

/-- A good row buys the physical gate of every height of its progression from the
single cheaper donor below any caller that is rich enough. -/
theorem purchase {Pr : ℕ→Prop} (inv : ∀ n, Pr n↔Pr (shortcutStep n)) {r : Row} (g : Good r)
    (z : ℕ) {B : ℕ} (below : TriplingAgreementBelowWith W Pr B)
    (cash : 81000*(100*2^(height r z))≤W B) : Q Pr (gate (height r z)) := by
  have un:=unit g z
  have cheap : W (donor r z)<W B := lt_of_le_of_lt (tariff g z) ((price g z).trans_le cash)
  have agree : Q Pr (donor r z) := below _ (by omega) un cheap
  obtain ⟨lo,hi⟩:=contact g z
  by_cases ho : r.ori=0
  · rw [if_pos ho] at lo hi
    exact (transfer inv lo).symm.trans (agree.trans (transfer inv hi))
  · rw [if_neg ho] at lo hi
    exact (transfer inv hi).symm.trans (agree.symm.trans (transfer inv lo))

/-! ### The table -/

def table : List Row := [
  ⟨6,15,214828,0,0,35,81,34,19,39,24⟩,
  ⟨7,17,866116,0,0,38,243,36,19,41,24⟩,
  ⟨7,16,381623,1,0,52,243,35,19,43,27⟩,
  ⟨8,18,1668485,1,1,147,729,42,24,37,19⟩,
  ⟨8,18,1527221,1,0,664,729,37,19,45,27⟩,
  ⟨8,18,1525925,1,0,425,729,37,19,45,27⟩,
  ⟨8,16,434030,2,0,566,729,35,19,40,24⟩,
  ⟨8,15,227950,2,0,215,729,34,19,39,24⟩,
  ⟨8,15,218149,1,0,214,729,34,19,39,24⟩,
  ⟨9,20,6955172,0,0,1550,2187,39,19,44,24⟩,
  ⟨9,20,6676127,1,1,1335,2187,44,24,39,19⟩,
  ⟨9,20,6672239,1,1,609,2187,44,24,39,19⟩,
  ⟨9,20,6654095,1,1,1190,2187,44,24,39,19⟩,
  ⟨9,20,6195311,1,1,329,2187,47,27,39,19⟩,
  ⟨9,20,6111071,1,0,1852,2187,39,19,47,27⟩,
  ⟨9,20,6107183,1,0,883,2187,39,19,47,27⟩,
  ⟨9,20,6105887,1,0,884,2187,39,19,47,27⟩,
  ⟨9,20,6101999,1,0,1859,2187,39,19,47,27⟩,
  ⟨9,19,3479530,2,0,1061,2187,38,19,43,24⟩,
  ⟨9,19,3471754,2,0,1316,2187,38,19,43,24⟩,
  ⟨9,19,3442351,1,0,845,2187,38,19,43,24⟩,
  ⟨9,19,3440650,2,0,1607,2187,38,19,43,24⟩,
  ⟨9,19,3093322,2,0,442,2187,38,19,43,24⟩,
  ⟨9,19,3056143,1,0,226,2187,38,19,46,27⟩,
  ⟨9,18,1737578,2,0,764,2187,37,19,42,24⟩,
  ⟨9,18,1734986,2,0,1987,2187,37,19,42,24⟩,
  ⟨9,17,913258,2,0,611,2187,36,19,41,24⟩,
  ⟨9,17,874783,1,0,1699,2187,36,19,41,24⟩,
  ⟨9,17,870895,1,0,1966,2187,36,19,41,24⟩,
  ⟨10,21,14877484,0,0,5642,6561,40,19,45,24⟩,
  ⟨10,21,14566444,0,0,3818,6561,40,19,45,24⟩,
  ⟨10,21,14550892,0,0,665,6561,40,19,45,24⟩,
  ⟨10,21,13965181,1,0,3769,6561,40,19,45,24⟩,
  ⟨10,21,13873165,1,0,3197,6561,40,19,45,24⟩,
  ⟨10,21,13775965,1,0,440,6561,40,19,45,24⟩,
  ⟨10,21,13764301,1,0,5183,6561,40,19,45,24⟩,
  ⟨10,21,13372909,1,1,4281,6561,45,24,40,19⟩,
  ⟨10,21,13367725,1,1,2420,6561,45,24,40,19⟩,
  ⟨10,21,13357357,1,1,2829,6561,45,24,40,19⟩,
  ⟨10,21,12232429,1,0,1157,6561,40,19,48,27⟩,
  ⟨10,21,12231133,1,0,4195,6561,40,19,48,27⟩,
  ⟨10,21,12227245,1,0,4804,6561,40,19,48,27⟩,
  ⟨10,21,12219469,1,0,3835,6561,40,19,48,27⟩,
  ⟨10,21,12216877,1,0,3107,6561,40,19,48,27⟩,
  ⟨10,20,7723052,0,0,4238,6561,39,19,44,24⟩,
  ⟨10,20,7303148,0,0,4562,6561,39,19,44,24⟩,
  ⟨10,20,7007741,1,0,583,6561,39,19,44,24⟩,
  ⟨10,20,6967646,2,0,295,6561,39,19,44,24⟩,
  ⟨10,20,6967565,1,0,1829,6561,39,19,44,24⟩,
  ⟨10,20,6962462,2,0,2972,6561,39,19,44,24⟩,
  ⟨10,20,6954686,2,0,4193,6561,39,19,44,24⟩,
  ⟨10,20,6946910,2,0,4685,6561,39,19,44,24⟩,
  ⟨10,20,6944318,2,0,3229,6561,39,19,44,24⟩,
  ⟨10,20,6936542,2,0,562,6561,39,19,44,24⟩,
  ⟨10,20,6884702,2,0,2060,6561,39,19,44,24⟩,
  ⟨10,20,6721325,1,1,723,6561,44,24,39,19⟩,
  ⟨10,20,6659117,1,0,2229,6561,39,19,44,24⟩,
  ⟨10,19,3657406,2,0,5282,6561,38,19,43,24⟩,
  ⟨10,19,3505693,1,0,79,6561,38,19,43,24⟩,
  ⟨10,19,3494029,1,0,3013,6561,38,19,43,24⟩,
  ⟨10,19,3490141,1,0,346,6561,38,19,43,24⟩,
  ⟨10,19,3478477,1,0,1093,6561,38,19,43,24⟩,
  ⟨10,18,1754669,1,0,5632,6561,37,19,42,24⟩]

theorem table_good : ∀ r∈table, Good r := by decide +kernel

/-- Scales `m` paid by some table row. -/
def paid (m : ℕ) : Bool := table.any fun r => m%r.M==r.m0

/-- The exact union of the 63 progressions modulo 6561. -/
theorem union_count : ((List.range 6561).filter paid).length=273 := by decide +kernel

theorem table_moduli : ∀ r∈table, r.M ∣ 6561 := by decide +kernel

theorem paid_row {m : ℕ} (h : paid m=true) : ∃ r∈table, ∃ z, m=r.m0+r.M*z := by
  obtain ⟨r,mem,e⟩:=List.any_eq_true.mp h
  have e' : m%r.M=r.m0 := by first | exact eq_of_beq e | simpa using e
  refine ⟨r,mem,m/r.M,?_⟩
  rw [←e'];exact (Nat.mod_add_div m r.M).symm

/-- Every table row certifies its whole progression of scales. -/
theorem certified {Pr : ℕ→Prop} (inv : ∀ n, Pr n↔Pr (shortcutStep n)) {m B : ℕ}
    (pd : paid m=true) (below : TriplingAgreementBelowWith W Pr B)
    (cash : 81000*(100*2^(853+1512*m))≤W B) : Q Pr (gate (853+1512*m)) := by
  obtain ⟨r,mem,z,hm⟩:=paid_row pd
  rw [hm] at cash ⊢
  exact purchase inv (table_good r mem) z below cash

/-! ### The filtered frontier -/

/-- Discount the exact physical dyadic callback of a paid scale. -/
def Buy (B w : ℕ) : Prop :=
  let q:=((w+1430)/243).log2
  w=gate q ∧ 853≤q ∧ (q-853)%1512=0 ∧ paid ((q-853)/1512)=true ∧ 81000*(100*2^q)≤W B

instance (B w : ℕ) : Decidable (Buy B w) := by unfold Buy;infer_instance

theorem funded {Pr : ℕ→Prop} (inv : ∀ n, Pr n↔Pr (shortcutStep n))
    {B w : ℕ} (below : TriplingAgreementBelowWith W Pr B) (buy : Buy B w) : Q Pr w := by
  let q:=((w+1430)/243).log2
  change w=gate q ∧ 853≤q ∧ (q-853)%1512=0 ∧ paid ((q-853)/1512)=true ∧
    81000*(100*2^q)≤W B at buy
  obtain ⟨shape,lo,dv,pd,cash⟩:=buy
  have exp : q=853+1512*((q-853)/1512) := by omega
  rw [shape,exp]
  rw [exp] at cash
  exact certified inv pd below cash

def frontier (B : ℕ) := (FundedPopulationCompanion.frontier B).filter fun w => ¬Buy B w

/-- The new menu keeps every earlier payment and removes the table's gates. -/
theorem refines : IndependentParentFrontier.Refines FundedPopulationCompanion.frontier frontier := by
  apply IndependentParentFrontier.filter_paid _ Buy
  intro Pr inv B below w buy
  exact funded inv below buy

theorem refines_full : IndependentParentFrontier.Refines FundedFullFrontier.frontier frontier :=
  IndependentParentFrontier.trans FundedPopulationCompanion.refines refines

theorem criterion {Pr : ℕ→Prop} (inv : ∀ n, Pr n↔Pr (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q Pr n) ↔
    (∀ B,Bottom B → TriplingAgreementBelowWith W Pr B → ∀ d∈frontier B,Q Pr d) := by
  constructor
  · intro all B bot below d mem
    exact (FundedPopulationCompanion.criterion inv).mp all B bot below d (refines.1 B mem)
  intro all
  apply (FundedPopulationCompanion.criterion inv).mpr
  intro B bot below d mem
  exact refines.2 inv below mem (all B bot below d)

private theorem gate_address (q : ℕ) (large : 3≤q) : (gate q+1430)/243=2^q := by
  have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
  unfold gate;omega

/-- On every paid scale the class-2026 gate of every retained caller leaves the menu. -/
theorem strict {m v : ℕ} (np : 0 < m) (pd : paid m=true) (mem : v∈retained m) :
    gate (p m)∈FundedFullFrontier.frontier (b m v) ∧ gate (p m)∉frontier (b m v) := by
  have first:=member np mem
  obtain ⟨good,_⟩:=retained_info mem
  obtain ⟨hi,lo,phase,_⟩:=FundedPopulationHorizon.info np good
  obtain ⟨_,fee,_,_,_⟩:=FundedPopulationFees.fees (m:=m) phase lo hi
  obtain ⟨_,_,money⟩:=physical_window np mem
  have pe:=exponent m
  have address:=gate_address (p m) (by omega)
  have buy : Buy (b m v) (gate (p m)) := by
    unfold Buy
    rw [address,Nat.log2_two_pow]
    refine ⟨rfl,by omega,by omega,?_,by rw [fee];omega⟩
    rw [show (p m-853)/1512=m by omega];exact pd
  exact ⟨first,fun h=>(mem_filter.mp h).2 buy⟩

/-- Strict cofinal improvement outside the base family `m=35 mod 81`: arbitrarily
large retained callers whose gate survives the base menu and is removed here. -/
theorem cofinal (N : ℕ) : ∃ m v, m%81≠35 ∧ v∈retained m ∧ N<b m v ∧
    gate (p m)∈FundedPopulationCompanion.frontier (b m v) ∧ gate (p m)∉frontier (b m v) := by
  obtain ⟨m,hm⟩ : ∃ m, m=38+243*(N+2^22) := ⟨_,rfl⟩
  have large : 2^22≤9*m := by omega
  have np : 0 < m := by omega
  have nonempty : (retained m).Nonempty := by
    apply card_pos.mp
    have count:=many large
    have pos:=Nat.two_pow_pos (E m)
    omega
  obtain ⟨v,mem⟩:=nonempty
  obtain ⟨_,_,cash⟩:=physical_window np mem
  have pe:=exponent m
  have p_big : N<100*2^(p m) := by
    have index : N<p m := by omega
    exact (index.trans (Nat.lt_two_pow_self (n:=p m))).trans_le
      (Nat.le_mul_of_pos_left _ (by decide))
  have pd : paid m=true := by
    apply List.any_eq_true.mpr
    refine ⟨⟨7,17,866116,0,0,38,243,36,19,41,24⟩,by decide +kernel,?_⟩
    have e : m%243=38 := by omega
    change (m%243==38)=true
    rw [e];rfl
  obtain ⟨full,gone⟩:=strict np pd mem
  have kept : gate (p m)∈FundedPopulationCompanion.frontier (b m v) := by
    refine mem_filter.mpr ⟨full,?_⟩
    intro buy
    obtain ⟨_,ph,_⟩ : _ ∧ ((gate (p m)+1430)/243).log2%122472=53773 ∧ _ := buy
    rw [gate_address (p m) (by omega),Nat.log2_two_pow] at ph
    omega
  exact ⟨m,v,by omega,mem,p_big.trans_le cash,kept,gone⟩

#print axioms table_good
#print axioms union_count
#print axioms purchase
#print axioms certified
#print axioms refines
#print axioms criterion
#print axioms strict
#print axioms cofinal
end CollatzConjecture.Class2026DonorTable
