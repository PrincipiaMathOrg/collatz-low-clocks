import Collatz.Community.Ledger.WalletCertifiedSharpTail
namespace CollatzConjecture.WalletAffineWordEdges
open WalletPairedWords (Arm val)
open PairedWalk (Win words fraction)
noncomputable section
open scoped Classical
def port (a e:ℕ):Arm:=PairedWalk.armAfter 20 a (3^e) (show Odd (3:ℕ) by decide).pow
def raw (a e t:ℕ):ℕ:=a+2^20*3^e*t
private theorem port_val (a e t:ℕ): val (port a e) t=shortcutStep^[20] (raw a e t):=
  PairedWalk.after_val _ _ _ _ _
structure Profile where
  a:ℕ
  e:ℕ
  b:ℕ
  f:ℕ
def budget (P:Profile) (d:ℕ):Finset ℕ:=(Finset.range (2^d))\words (port P.a P.e) (port P.b P.f) d
theorem prof_cap (P:Profile):∃ L:ℝ,0≤L ∧ ∀ d:ℕ,0<d →
    (d.sqrt:ℝ)*((budget P d).card:ℝ)≤L*2^d:=by
  let p:=port P.a P.e;let q:=port P.b P.f
  have compat:WalletPairedAll.Compatible p q:=by
    refine ⟨shortcutOddCount 20 P.b+P.f,shortcutOddCount 20 P.a+P.e,?_⟩
    simp only [p,q,port,PairedWalk.armAfter,pow_add];ring
  have cap:∃ L:ℝ,0≤L ∧ ∀ d:ℕ,0<d → (d.sqrt:ℝ)*(1-fraction p q d)≤L:=by
    by_cases same:∀n,val p n=val q n
    · refine ⟨0,le_rfl,fun d _=>?_⟩
      have all:words p q d=Finset.range (2^d):=by unfold words;apply Finset.filter_true_of_mem;intro i hi n;rw [same]
      simp [fraction,PairedWalk.count,all]
    · obtain ⟨⟨a,b,_,bp,h⟩,_⟩:=WalletFairTail.compatible compat same
      exact ⟨b,bp.le,fun d dp=>(h d dp).2⟩
  obtain ⟨L,Lp,h⟩:=cap
  refine ⟨L,Lp,fun d dp=>?_⟩
  have subset:words p q d⊆Finset.range (2^d):=Finset.filter_subset _ _
  have le:=(Finset.card_le_card subset)
  rw [Finset.card_range] at le
  have e:((budget P d).card:ℝ)=2^d*(1-fraction p q d):=by
    unfold budget;change (( (Finset.range (2^d) \ words p q d).card):ℝ)=_
    rw [Finset.card_sdiff_of_subset subset,Finset.card_range,Nat.cast_sub le,fraction,PairedWalk.count]
    push_cast;field_simp
  rw [e];have u:=mul_le_mul_of_nonneg_right (h d dp) (show (0:ℝ)≤2^d by positivity)
  linarith
structure Edge where
  profile:Profile
  shift:ℕ
  scale:ℕ
  odd:Odd scale
def misses (e:Edge) (d:ℕ):Finset ℕ:=(Finset.range (2^d)).filter fun r=>(e.shift+e.scale*r)%(2^d)∈budget e.profile d
theorem misses_le (e:Edge) (d:ℕ) : (misses e d).card≤(budget e.profile d).card:=by
  classical
  apply Finset.card_le_card_of_injOn (fun r=>(e.shift+e.scale*r)%(2^d))
  · intro i hi;exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj eq
    have ai:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have aj:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have eq':Nat.ModEq (2^d) i j:=Nat.ModEq.cancel_left_of_coprime
      (e.odd.coprime_two_left.pow_left d) (Nat.ModEq.add_left_cancel' e.shift eq)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ai,Nat.mod_eq_of_lt aj] using eq'
def blocked : List Edge→ℕ→Finset ℕ
  | [], _ => ∅
  | e :: es, d => misses e d∪blocked es d
theorem aggregate {es:List Edge} {L:ℝ} (lp:0≤L) (d:ℕ)
    (cap:∀e∈es,(d.sqrt:ℝ)*((budget e.profile d).card:ℝ)≤L*2^d) :
    (d.sqrt:ℝ)*((blocked es d).card:ℝ)≤es.length*(L*2^d):=by
  induction es with
  | nil=>simp [blocked]
  | cons e es ih=>
    have a:=ih (fun t mem=>cap t (List.mem_cons_of_mem _ mem))
    have b:=cap e List.mem_cons_self
    have c:( (blocked (e::es) d).card:ℝ)≤(budget e.profile d).card+(blocked es d).card:=by
      exact_mod_cast ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (misses_le e d) _))
    have u:=mul_le_mul_of_nonneg_left c (show (0:ℝ)≤d.sqrt by positivity)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith
theorem step {es:List Edge} {e:Edge} (mem:e∈es) {d r:ℕ} (small:r<2^d) (clear:r∉blocked es d) (n:ℕ) :
    let t:=e.shift+e.scale*(r+2^d*n)
    shortcutStep^[20+d] (raw e.profile.a e.profile.e t)=shortcutStep^[20+d] (raw e.profile.b e.profile.f t) :=by
  have sub:misses e d⊆blocked es d:=by
    induction es with
    | nil=>contradiction
    | cons x l ih=>
      rcases List.mem_cons.mp mem with same|tail
      · subst e;exact Finset.subset_union_left
      · exact fun y hy=>Finset.mem_union_right _ (ih tail (by intro h;apply clear;exact Finset.mem_union_right _ h) hy)
  have good:(e.shift+e.scale*r)%(2^d)∈words (port e.profile.a e.profile.e) (port e.profile.b e.profile.f) d:=by
    by_contra bad;apply clear;apply sub;apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr small,Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),bad⟩⟩
  let t:=e.shift+e.scale*(r+2^d*n)
  have eq:t%2^d=(e.shift+e.scale*r)%(2^d):=by
    change (e.shift+e.scale*(r+2^d*n))%_=_
    rw [show e.shift+e.scale*(r+2^d*n)=e.shift+e.scale*r+2^d*(e.scale*n) by ring,Nat.add_mul_mod_self_left]
  rw [←eq] at good
  have w:=(Finset.mem_filter.mp good).2 (t/2^d)
  rw [Nat.mod_add_div,port_val,port_val] at w
  change shortcutStep^[20+d] _=shortcutStep^[20+d] _
  simpa only [show 20+d=d+20 by omega,Function.iterate_add_apply] using w
end
end CollatzConjecture.WalletAffineWordEdges
namespace CollatzConjecture.WalletLadderWords
open WalletAffineWordEdges (Edge Profile blocked budget misses)
noncomputable section
def base (r:ℕ):ℕ:=82+288*r
def C (t:ℕ):ℕ:=170422476850+61917364224*t
def x (G t i:ℕ):ℕ:=base (5049+2^15*3^(217+G)*t+i)
def up (a:ℕ):ℕ:=9*a-1
def adjacent (r:ℕ):Profile:=⟨base r,2,base (r+1),2⟩
def upper (r:ℕ):Profile:=⟨base r,2,up (base r),4⟩
def dc:Profile:=⟨C 0,10,up (C 0),12⟩
def dc3:Profile:=⟨C 0,10,C 0,11⟩
def bridge:Profile:=⟨base 5049,219,C 0,10⟩
def phases:List Profile:=(List.range (2^15)).map adjacent ++ (List.range (2^15)).map upper ++ [dc,dc3,bridge]
def fixed (P:Profile) (a e:ℕ):Edge:=⟨P,a,3^e,(show Odd (3:ℕ) by decide).pow⟩
def bEdge (P:ℕ→Profile) (G i:ℕ):Edge:=fixed (P ((5049+i)%2^15)) ((5049+i)/2^15) (217+G)
def book (G N:ℕ):List Edge:=
  (List.range N).map (bEdge adjacent G) ++ (List.range N).map (bEdge upper G) ++
  (List.range (G+1)).map (fixed dc 0) ++ (List.range G).map (fixed dc3 0) ++ [fixed bridge 0 G]
theorem book_len (G N:ℕ): (book G N).length=2*N+2*G+2:=by simp [book];omega
theorem member {G N:ℕ} {e:Edge} (mem:e∈book G N):e.profile∈phases:=by
  simp only [book,List.mem_append,List.mem_map,List.mem_singleton,List.mem_range] at mem
  simp only [phases,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,List.mem_range,or_false]
  rcases mem with ((((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)|rfl)
  · exact Or.inl (Or.inl ⟨_,Nat.mod_lt _ (by decide),rfl⟩)
  · exact Or.inl (Or.inr ⟨_,Nat.mod_lt _ (by decide),rfl⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
private theorem uniform_list (ps:List Profile):∃ L:ℝ,0≤L ∧ ∀ p∈ps,∀ d:ℕ,0<d →
    (d.sqrt:ℝ)*((budget p d).card:ℝ)≤L*2^d:=by
  induction ps with
  | nil=>exact ⟨0,le_rfl,by simp⟩
  | cons p ps ih=>
    obtain ⟨A,Ap,f⟩:=WalletAffineWordEdges.prof_cap p
    obtain ⟨B,Bp,h⟩:=ih
    refine ⟨A+B,by linarith,fun t mt d dp=>?_⟩
    rcases List.mem_cons.mp mt with rfl|rest
    · exact (f d dp).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · exact (h t rest d dp).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
theorem words : ∃ L:ℝ,0≤L ∧ ∀ G N d:ℕ,0<d →
    (d.sqrt:ℝ)*((blocked (book G N) d).card:ℝ) ≤ (2*N+2*G+2:ℕ)*(L*2^d):=by
  obtain ⟨L,Lp,gate⟩:=uniform_list phases
  refine ⟨L,Lp,fun G N d dp=>?_⟩
  rw [←book_len]
  exact WalletAffineWordEdges.aggregate Lp d (fun _ he=>gate _ (member he) d dp)
#print axioms words
end
end CollatzConjecture.WalletLadderWords
namespace CollatzConjecture.WalletLadderGeometry
open WalletLadderWords
open WalletAffineWordEdges (raw)
theorem present (t:ℕ) : C t=raw (C 0) 10 t :=by unfold C raw;norm_num
theorem other (t:ℕ) : up (C t)=raw (up (C 0)) 12 t:=by
  unfold up C raw;norm_num;omega
theorem triple (t:ℕ) : C (3*t)=raw (C 0) 11 t:=by unfold C raw;norm_num;omega
theorem bridge_low (G t:ℕ) : x G t 0=raw (base 5049) 219 (3^G*t):=by
  unfold x raw base;rw [pow_add];ring
theorem owner (i G t:ℕ) :
    x G t i=raw (base ((5049+i)%2^15)) 2 ((5049+i)/2^15+3^(217+G)*t) :=by
  have split:=Nat.mod_add_div (5049+i) (2^15)
  unfold x raw base
  calc
    _=82+288*((5049+i)+2^15*(3^(217+G)*t)):=by ring
    _=82+288*(((5049+i)%2^15+2^15*((5049+i)/2^15))+2^15*(3^(217+G)*t)):=by rw [split]
    _=_:=by ring
theorem sibling (i G t:ℕ) :
    x G t (i+1)=raw (base (((5049+i)%2^15)+1)) 2 ((5049+i)/2^15+3^(217+G)*t) :=by
  have h:=owner i G t
  have lhs:x G t (i+1)=x G t i+288:=by unfold x base;ring
  rw [lhs,h];unfold raw base;ring
theorem owner_high (i G t:ℕ):
    up (x G t i)=raw (up (base ((5049+i)%2^15))) 4 ((5049+i)/2^15+3^(217+G)*t) :=by
  rw [owner i G t];unfold up raw base
  generalize (5049+i)%2^15=w
  generalize (5049+i)/2^15+3^(217+G)*t=z
  norm_num;omega
end CollatzConjecture.WalletLadderGeometry
namespace CollatzConjecture.WalletLadderReplay
open WalletLadderWords
open WalletAffineWordEdges (blocked)
local notation "T" => shortcutStep
theorem all {G N d r:ℕ} (small:r<2^d) (good:r∉blocked (book G N) d) (l:ℕ) :
    let t:=r+2^d*l
    (∀ i<N,T^[20+d] (x G t i)=T^[20+d] (C t) ∧ T^[20+d] (up (x G t i))=T^[20+d] (C t)) ∧
    (∀ a≤G,T^[20+d] (C (3^a*t))=T^[20+d] (C t) ∧ T^[20+d] (up (C (3^a*t)))=T^[20+d] (C t)) :=by
  let t:=r+2^d*l
  have run {e} (mem:e∈book G N):=WalletAffineWordEdges.step mem small good l
  have dad (i:ℕ) (hi:i<N):T^[20+d] (x G t i)=T^[20+d] (x G t (i+1)):=by
    have m:bEdge adjacent G i∈book G N:=by
      simp only [book,List.mem_append,List.mem_map,List.mem_range];exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i,hi,rfl⟩)))
    simpa only [t,bEdge,fixed,adjacent,←WalletLadderGeometry.owner,←WalletLadderGeometry.sibling] using run m
  have both (i:ℕ) (hi:i<N):T^[20+d] (x G t i)=T^[20+d] (up (x G t i)):=by
    have m:bEdge upper G i∈book G N:=by
      simp only [book,List.mem_append,List.mem_map,List.mem_range];exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i,hi,rfl⟩)))
    simpa only [t,bEdge,fixed,upper,←WalletLadderGeometry.owner,←WalletLadderGeometry.owner_high] using run m
  have jump (a:ℕ) (ad:a<G):T^[20+d] (C (3^a*t))=T^[20+d] (C (3^(a+1)*t)):=by
    have m:fixed dc3 0 a∈book G N:=by
      simp only [book,List.mem_append,List.mem_map,List.mem_range];exact Or.inl (Or.inr ⟨a,ad,rfl⟩)
    have p:=run m
    simpa only [t,fixed,dc3,zero_add,←WalletLadderGeometry.present,←WalletLadderGeometry.triple,pow_succ',Nat.mul_assoc] using p
  have db (a:ℕ) (ad:a≤G):T^[20+d] (C (3^a*t))=T^[20+d] (up (C (3^a*t))):=by
    have m:fixed dc 0 a∈book G N:=by
      simp only [book,List.mem_append,List.mem_map,List.mem_range];exact Or.inl (Or.inl (Or.inr ⟨a,by omega,rfl⟩))
    simpa only [t,fixed,dc,zero_add,←WalletLadderGeometry.present,←WalletLadderGeometry.other] using run m
  have meet:T^[20+d] (x G t 0)=T^[20+d] (C (3^G*t)):=by
    have m:fixed bridge 0 G∈book G N:=by simp [book]
    simpa only [t,fixed,bridge,zero_add,←WalletLadderGeometry.bridge_low,←WalletLadderGeometry.present] using run m
  have donors (a:ℕ) (ad:a≤G): T^[20+d] (C (3^a*t))=T^[20+d] (C t):=by
    induction a with
    | zero=>simp
    | succ a ih=>exact (jump a (by omega)).symm.trans (ih (by omega))
  have owners (i:ℕ) (hi:i≤N):T^[20+d] (x G t i)=T^[20+d] (C t):=by
    induction i with
    | zero=>exact meet.trans (donors G le_rfl)
    | succ i ih=>exact (dad i (by omega)).symm.trans (ih (by omega))
  exact ⟨fun i hi=>⟨owners i hi.le,(both i hi).symm.trans (owners i hi.le)⟩,
    fun a ad=>⟨donors a ad,(db a ad).symm.trans (donors a ad)⟩⟩
#print axioms all
end CollatzConjecture.WalletLadderReplay
namespace CollatzConjecture.WalletLadderTariffs
open WalletLadderWords (C x base)
set_option exponentiation.threshold 1024
theorem ternary {a G t:ℕ} (grade:a≤G) (pos:0<t) (i:ℕ) :
    3^(G-a)*(2^329*C (3^a*t))<x G t i :=by
  have u:0<3^a*t:=Nat.mul_pos (by positivity) pos
  have v:0<3^G*t:=Nat.mul_pos (by positivity) pos
  have scale:3^(G-a)*3^a=(3:ℕ)^G:=by rw [←pow_add];congr 1;omega
  have basepay:C (3^a*t)≤(170422476850+61917364224)*(3^a*t):=by
    unfold C
    have h:=Nat.le_mul_of_pos_right 170422476850 u
    rw [Nat.add_mul];omega
  have A:=Nat.mul_le_mul_left (3^(G-a)*2^329) basepay
  have bound:2^329*(170422476850+61917364224)<3^209*61917364224:=by decide
  have h:=Nat.mul_lt_mul_of_pos_right bound v
  calc
    _≤(2^329*(170422476850+61917364224))*(3^G*t):=by
      calc
        _=(3^(G-a)*2^329)*C (3^a*t):=by ac_rfl
        _≤_:=A
        _=(2^329*(170422476850+61917364224))*((3^(G-a)*3^a)*t):=by ac_rfl
        _=_:=by rw [scale]
    _<(3^209*61917364224)*(3^G*t):=h
    _<x G t i:=by
      have coeff:3^209*61917364224=288*(2^15*3^217):=by decide
      rw [coeff];unfold x base;rw [pow_add]
      calc
        _=288*(2^15*(3^217*3^G)*t):=by ac_rfl
        _<82+288*(5049+2^15*(3^217*3^G)*t+i):=by omega
theorem actual {fee:ℕ→ℕ} (ceil:∀ n,fee (C n)≤2^329*C n) (floor:∀ n,n≤fee n)
    {a G t:ℕ} (grade:a≤G) (pos:0<t) (i:ℕ) :
    3^(G-a)*fee (C (3^a*t))<fee (x G t i) :=
  (Nat.mul_le_mul_left _ (ceil _)).trans_lt ((ternary grade pos i).trans_le (floor _))
theorem distinct {a b t:ℕ} (rank:a<b) (tp:0<t) : C (3^a*t)<C (3^b*t) :=by
  have h:=(Nat.pow_lt_pow_right (a:=3) (by decide) rank)
  unfold C
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h tp) (by decide)) _
#print axioms actual
end CollatzConjecture.WalletLadderTariffs
namespace CollatzConjecture.WalletLadderDensity
open WalletLadderWords
open WalletAffineWordEdges (blocked)
open PairedWalk (fraction words)
local notation "T" => shortcutStep
noncomputable section
open scoped Classical
def Joined (G N d r:ℕ):Prop:=∀ l:ℕ,
    let t:=r+2^d*l
    (∀ i<N,T^[20+d] (x G t i)=T^[20+d] (C t) ∧ T^[20+d] (up (x G t i))=T^[20+d] (C t)) ∧
    (∀ a≤G,T^[20+d] (C (3^a*t))=T^[20+d] (C t) ∧ T^[20+d] (up (C (3^a*t)))=T^[20+d] (C t))
def wins (G N d:ℕ):Finset ℕ:=(Finset.range (2^d)).filter (Joined G N d)
def failures (G N d:ℕ):Finset ℕ:=Finset.range (2^d) \ wins G N d
theorem screened (G N d:ℕ) : failures G N d ⊆blocked (book G N) d :=by
  intro r hr
  obtain ⟨inside,miss⟩:=Finset.mem_sdiff.mp hr
  by_contra good
  exact miss (Finset.mem_filter.mpr ⟨inside,WalletLadderReplay.all (Finset.mem_range.mp inside) good⟩)
theorem tail : ∃ L:ℝ,0≤L ∧ ∀ G N d:ℕ,0<d →
    (d.sqrt:ℝ)*((failures G N d).card:ℝ) ≤ (2*N+2*G+2:ℕ)*(L*2^d):=by
  obtain ⟨L,h,bound⟩:=WalletLadderWords.words
  exact ⟨L,h,fun G N d dp=>(mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (screened G N d)) (by positivity)).trans (bound G N d dp)⟩
theorem sizes (G N d:ℕ): (wins G N d).card+(failures G N d).card=2^d:=by
  unfold failures
  have sub:wins G N d ⊆Finset.range (2^d):=Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset sub, Finset.card_range]
  have h:=(Finset.card_le_card (Finset.filter_subset (Joined G N d) (Finset.range (2^d))))
  change (wins G N d).card≤_ at h
  rw [Finset.card_range] at h;omega
theorem median_upper : ∃ A:ℕ,∀ G N:ℕ,
    let d:=(2*A*(2*N+2*G+2)+1)^2
    2^d≤2*(wins G N d).card:=by
  obtain ⟨L,_,h⟩:=tail
  obtain ⟨A,hA⟩:=exists_nat_ge L
  refine ⟨A,fun G N=>?_⟩
  let q:=2*N+2*G+2
  let D:=2*A*q+1
  let d:=D^2
  change 2^d≤2*(wins G N d).card
  have pos:0<d:=by dsimp [d,D];positivity
  have H:=h G N d pos
  change ((D^2).sqrt:ℝ)*((failures G N d).card:ℝ)≤(q:ℝ)*(L*2^d) at H
  rw [pow_two,Nat.sqrt_eq] at H
  have aa:(q:ℝ)*(L*2^d)≤q*((A:ℝ)*2^d):=by gcongr
  have DD:(D:ℝ)=2*(A:ℝ)*q+1:=by simp [D]
  have sp:0<(D:ℝ):=by rw [DD];positivity
  have H':(D:ℝ)*(2*(failures G N d).card)≤D*(2:ℝ)^d:=by
    calc
      _≤2*(q*((A:ℝ)*2^d)):=by linarith [H.trans aa]
      _≤D*(2:ℝ)^d:=by rw [DD];nlinarith [show (0:ℝ)≤2^d by positivity]
  have H'':2*(failures G N d).card≤2^d:=by exact_mod_cast (le_of_mul_le_mul_left H' sp)
  have sz:=sizes G N d;omega
theorem median_lower {G N d:ℕ} (width:0<N) (half:2^d≤2*(wins G N d).card) :
    (205+G)^2≤2*d:=by
  apply WalletGainMedian.half_time
  have sub:wins G N d ⊆words WalletGainMedian.low (WalletGainMedian.high G) d:=by
    intro r hr;obtain ⟨hd,h⟩:=Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr;refine ⟨hd,(WalletGainMedian.clock_iff G d r).mpr ?_⟩
    intro l
    simpa only [x,base,Nat.add_zero,WalletGainMedian.buyer,WalletGainMedian.donor,C] using ((h l).1 0 width).1.symm
  have nn:=Finset.card_le_card sub
  have card:2^d≤2*(words WalletGainMedian.low (WalletGainMedian.high G) d).card:=by omega
  unfold fraction PairedWalk.count;apply (le_div_iff₀ (by positivity)).mpr
  have real:(2:ℝ)^d≤2*((words WalletGainMedian.low (WalletGainMedian.high G) d).card:ℝ):=by exact_mod_cast card
  linarith
#print axioms median_upper
#print axioms median_lower
end
end CollatzConjecture.WalletLadderDensity
