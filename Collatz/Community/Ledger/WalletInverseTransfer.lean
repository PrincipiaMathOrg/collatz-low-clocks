import Collatz.Community.Ledger.WalletParentDistanceBook
import Collatz.Community.Ledger.WalletBinaryScalar
import Collatz.Community.Ledger.WalletPhysicalTail

namespace CollatzConjecture.WalletInverseBudget
local notation "T" => shortcutStep
def pre : ℕ → ℕ → Finset ℕ
  | 0,m=>{m}
  | d+1,m=>pre d (2*m) ∪ if m%3=2 then pre d ((2*m-1)/3) else ∅
theorem last (v m:ℕ) : T v=m ↔ v=2*m ∨ m%3=2 ∧ v=(2*m-1)/3 :=by
  unfold shortcutStep
  by_cases h:Even v <;> simp only [h,ite_true,ite_false]
  · rw [Nat.even_iff] at h;omega
  · rw [Nat.even_iff] at h;omega
theorem mem (v d m:ℕ) : v∈pre d m ↔ T^[d] v=m :=by
  induction d generalizing m with
  | zero=>simp [pre]
  | succ d ih=>
    rw [pre,Function.iterate_succ_apply',last]
    by_cases h:m%3=2 <;> simp [h,ih]

def wt (M:ℕ) (w:Array ℕ) (x:ℕ) := w[x%M]?.getD 0
def children (f:ℕ→ℕ) (m:ℕ) := f (2*m)+(if m%3=2 then f ((2*m-1)/3) else 0)
theorem cheap {M P Q:ℕ} {w:Array ℕ} (pos:0<M)
    (row:∀ r:Fin (3*M), Q*children (wt M w) r≤P*wt M w r) (m:ℕ) :
    Q*children (wt M w) m≤P*wt M w m :=by
  let r:=m%(3*M)
  let z:=m/(3*M)
  have rep:r+3*M*z=m:=Nat.mod_add_div ..
  have self:wt M w r=wt M w m:=by
    unfold wt;rw [←rep,show r+3*M*z=r+M*(3*z) by ring,Nat.add_mul_mod_self_left]
  have first:wt M w (2*r)=wt M w (2*m):=by
    unfold wt;rw [←rep,show 2*(r+3*M*z)=2*r+M*(6*z) by ring,Nat.add_mul_mod_self_left]
  have tag:r%3=m%3:=by rw [←rep,show r+3*M*z=r+3*(M*z) by ring,Nat.add_mul_mod_self_left]
  have kids:children (wt M w) r=children (wt M w) m:=by
    unfold children;rw [first,tag]
    split
    next h =>
      have rp:0<r:=by rw [←tag] at h;omega
      have f:(2*m-1)/3=(2*r-1)/3+M*(2*z):=by
        rw [←rep,show 2*(r+3*M*z)-1=(2*r-1)+3*(M*(2*z)) by
          have pad:2*r-1+1=2*r:=by omega
          rw [Nat.mul_add]
          have :2*(3*M*z)=3*(M*(2*z)):=by ring
          omega]
        rw [Nat.add_mul_div_left _ _ (by decide)]
      unfold wt;rw [f,Nat.add_mul_mod_self_left]
    next h=>rfl
  have result:=row ⟨r,Nat.mod_lt _ (by positivity)⟩
  change Q*children (wt M w) r≤P*wt M w r at result
  rwa [self,kids] at result

theorem weighted (F:ℕ→ℕ) (P Q:ℕ) (pos:∀ m,0<F m) (rule:∀ m,Q*children F m≤P*F m) (d m:ℕ) :
    Q^d*(pre d m).card≤P^d*F m :=by
  induction d generalizing m with
  | zero=>simpa [pre] using (show 1≤F m from pos m)
  | succ d ih=>
    let A:=pre d (2*m)
    let B:=if m%3=2 then pre d ((2*m-1)/3) else ∅
    have f:Q^d*B.card≤P^d*(if m%3=2 then F ((2*m-1)/3) else 0):=by
      dsimp [B];split
      · exact ih _
      · simp
    have step:Q^d*(pre (d+1) m).card≤P^d*children F m:=by
      calc
        _≤Q^d*(A.card+B.card):=Nat.mul_le_mul_left _ (Finset.card_union_le A B)
        _=Q^d*A.card+Q^d*B.card:=Nat.mul_add ..
        _≤_:=by unfold children;rw [Nat.mul_add];exact Nat.add_le_add (ih _) f
    calc
      _=Q*(Q^d*(pre (d+1) m).card):=by rw [pow_succ'];ring
      _≤Q*(P^d*children F m):=Nat.mul_le_mul_left _ step
      _=P^d*(Q*children F m):=by ring
      _≤P^d*(P*F m):=Nat.mul_le_mul_left _ (rule m)
      _=_:=by rw [pow_succ];ring

#print axioms weighted
end CollatzConjecture.WalletInverseBudget

namespace CollatzConjecture.WalletInverseBudget
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
def w243:Array ℕ := #[1,243,328,1,195,208,1,140,263,1,279,287,1,244,189,1,134,312,1,234,376,1,240,163,1,119,329,1,254,301,1,187,180,1,123,222,1,242,315,1,224,184,1,147,324,1,219,343,1,229,160,1,123,272,1,220,342,1,172,208,1,135,252,1,242,294,1,210,166,1,134,358,1,204,326,1,295,163,1,113,302,1,247,309,1,183,198,1,136,260,1,297,295,1,273,198,1,141,309,1,215,359,1,278,165,1,121,382,1,246,297,1,182,191,1,118,232,1,279,295,1,268,181,1,155,351,1,213,326,1,232,175,1,121,283,1,223,359,1,165,180,1,137,256,1,255,275,1,202,164,1,155,397,1,218,362,1,266,152,1,121,367,1,229,333,1,193,221,1,147,246,1,266,298,1,283,183,1,142,321,1,219,400,1,260,159,1,130,368,1,266,286,1,190,190,1,122,245,1,269,289,1,272,171,1,164,375,1,221,345,1,238,163,1,118,286,1,212,331,1,182,200,1,127,245,1,256,292,1,212,158,1,149,373,1,217,376,1,277,162,1,120,361]
def good243 (r:ℕ):Bool:=decide (1≤wt 243 w243 r ∧ wt 243 w243 r≤400 ∧ 20*children (wt 243 w243) r≤27*wt 243 w243 r)
private theorem e0: (List.range 27).all (fun i=>good243 (0+i))=true:=by decide +kernel
private theorem e1: (List.range 27).all (fun i=>good243 (27+i))=true:=by decide +kernel
private theorem e2: (List.range 27).all (fun i=>good243 (54+i))=true:=by decide +kernel
private theorem e3: (List.range 27).all (fun i=>good243 (81+i))=true:=by decide +kernel
private theorem e4: (List.range 27).all (fun i=>good243 (108+i))=true:=by decide +kernel
private theorem e5: (List.range 27).all (fun i=>good243 (135+i))=true:=by decide +kernel
private theorem e6: (List.range 27).all (fun i=>good243 (162+i))=true:=by decide +kernel
private theorem e7: (List.range 27).all (fun i=>good243 (189+i))=true:=by decide +kernel
private theorem e8: (List.range 27).all (fun i=>good243 (216+i))=true:=by decide +kernel
private theorem e9: (List.range 27).all (fun i=>good243 (243+i))=true:=by decide +kernel
private theorem e10: (List.range 27).all (fun i=>good243 (270+i))=true:=by decide +kernel
private theorem e11: (List.range 27).all (fun i=>good243 (297+i))=true:=by decide +kernel
private theorem e12: (List.range 27).all (fun i=>good243 (324+i))=true:=by decide +kernel
private theorem e13: (List.range 27).all (fun i=>good243 (351+i))=true:=by decide +kernel
private theorem e14: (List.range 27).all (fun i=>good243 (378+i))=true:=by decide +kernel
private theorem e15: (List.range 27).all (fun i=>good243 (405+i))=true:=by decide +kernel
private theorem e16: (List.range 27).all (fun i=>good243 (432+i))=true:=by decide +kernel
private theorem e17: (List.range 27).all (fun i=>good243 (459+i))=true:=by decide +kernel
private theorem e18: (List.range 27).all (fun i=>good243 (486+i))=true:=by decide +kernel
private theorem e19: (List.range 27).all (fun i=>good243 (513+i))=true:=by decide +kernel
private theorem e20: (List.range 27).all (fun i=>good243 (540+i))=true:=by decide +kernel
private theorem e21: (List.range 27).all (fun i=>good243 (567+i))=true:=by decide +kernel
private theorem e22: (List.range 27).all (fun i=>good243 (594+i))=true:=by decide +kernel
private theorem e23: (List.range 27).all (fun i=>good243 (621+i))=true:=by decide +kernel
private theorem e24: (List.range 27).all (fun i=>good243 (648+i))=true:=by decide +kernel
private theorem e25: (List.range 27).all (fun i=>good243 (675+i))=true:=by decide +kernel
private theorem e26: (List.range 27).all (fun i=>good243 (702+i))=true:=by decide +kernel
private theorem seen (r:ℕ) (cap:r<729):good243 r=true:=by
  by_cases h0: r<27
  · have index:r=0+(r-0):=by omega
    exact index ▸ List.all_eq_true.mp e0 (r-0) (List.mem_range.mpr (by omega))
  by_cases h1: r<54
  · have index:r=27+(r-27):=by omega
    exact index ▸ List.all_eq_true.mp e1 (r-27) (List.mem_range.mpr (by omega))
  by_cases h2: r<81
  · have index:r=54+(r-54):=by omega
    exact index ▸ List.all_eq_true.mp e2 (r-54) (List.mem_range.mpr (by omega))
  by_cases h3: r<108
  · have index:r=81+(r-81):=by omega
    exact index ▸ List.all_eq_true.mp e3 (r-81) (List.mem_range.mpr (by omega))
  by_cases h4: r<135
  · have index:r=108+(r-108):=by omega
    exact index ▸ List.all_eq_true.mp e4 (r-108) (List.mem_range.mpr (by omega))
  by_cases h5: r<162
  · have index:r=135+(r-135):=by omega
    exact index ▸ List.all_eq_true.mp e5 (r-135) (List.mem_range.mpr (by omega))
  by_cases h6: r<189
  · have index:r=162+(r-162):=by omega
    exact index ▸ List.all_eq_true.mp e6 (r-162) (List.mem_range.mpr (by omega))
  by_cases h7: r<216
  · have index:r=189+(r-189):=by omega
    exact index ▸ List.all_eq_true.mp e7 (r-189) (List.mem_range.mpr (by omega))
  by_cases h8: r<243
  · have index:r=216+(r-216):=by omega
    exact index ▸ List.all_eq_true.mp e8 (r-216) (List.mem_range.mpr (by omega))
  by_cases h9: r<270
  · have index:r=243+(r-243):=by omega
    exact index ▸ List.all_eq_true.mp e9 (r-243) (List.mem_range.mpr (by omega))
  by_cases h10: r<297
  · have index:r=270+(r-270):=by omega
    exact index ▸ List.all_eq_true.mp e10 (r-270) (List.mem_range.mpr (by omega))
  by_cases h11: r<324
  · have index:r=297+(r-297):=by omega
    exact index ▸ List.all_eq_true.mp e11 (r-297) (List.mem_range.mpr (by omega))
  by_cases h12: r<351
  · have index:r=324+(r-324):=by omega
    exact index ▸ List.all_eq_true.mp e12 (r-324) (List.mem_range.mpr (by omega))
  by_cases h13: r<378
  · have index:r=351+(r-351):=by omega
    exact index ▸ List.all_eq_true.mp e13 (r-351) (List.mem_range.mpr (by omega))
  by_cases h14: r<405
  · have index:r=378+(r-378):=by omega
    exact index ▸ List.all_eq_true.mp e14 (r-378) (List.mem_range.mpr (by omega))
  by_cases h15: r<432
  · have index:r=405+(r-405):=by omega
    exact index ▸ List.all_eq_true.mp e15 (r-405) (List.mem_range.mpr (by omega))
  by_cases h16: r<459
  · have index:r=432+(r-432):=by omega
    exact index ▸ List.all_eq_true.mp e16 (r-432) (List.mem_range.mpr (by omega))
  by_cases h17: r<486
  · have index:r=459+(r-459):=by omega
    exact index ▸ List.all_eq_true.mp e17 (r-459) (List.mem_range.mpr (by omega))
  by_cases h18: r<513
  · have index:r=486+(r-486):=by omega
    exact index ▸ List.all_eq_true.mp e18 (r-486) (List.mem_range.mpr (by omega))
  by_cases h19: r<540
  · have index:r=513+(r-513):=by omega
    exact index ▸ List.all_eq_true.mp e19 (r-513) (List.mem_range.mpr (by omega))
  by_cases h20: r<567
  · have index:r=540+(r-540):=by omega
    exact index ▸ List.all_eq_true.mp e20 (r-540) (List.mem_range.mpr (by omega))
  by_cases h21: r<594
  · have index:r=567+(r-567):=by omega
    exact index ▸ List.all_eq_true.mp e21 (r-567) (List.mem_range.mpr (by omega))
  by_cases h22: r<621
  · have index:r=594+(r-594):=by omega
    exact index ▸ List.all_eq_true.mp e22 (r-594) (List.mem_range.mpr (by omega))
  by_cases h23: r<648
  · have index:r=621+(r-621):=by omega
    exact index ▸ List.all_eq_true.mp e23 (r-621) (List.mem_range.mpr (by omega))
  by_cases h24: r<675
  · have index:r=648+(r-648):=by omega
    exact index ▸ List.all_eq_true.mp e24 (r-648) (List.mem_range.mpr (by omega))
  by_cases h25: r<702
  · have index:r=675+(r-675):=by omega
    exact index ▸ List.all_eq_true.mp e25 (r-675) (List.mem_range.mpr (by omega))
  by_cases h26: r<729
  · have index:r=702+(r-702):=by omega
    exact index ▸ List.all_eq_true.mp e26 (r-702) (List.mem_range.mpr (by omega))
  omega
theorem cap243 (m:ℕ): 1≤wt 243 w243 m ∧ wt 243 w243 m≤400:=by
  have ans:=(decide_eq_true_eq.mp (seen (m%243) (by omega)))
  simpa only [wt,Nat.mod_mod] using And.intro ans.1 ans.2.1
theorem rule243 (m:ℕ):20*children (wt 243 w243) m≤27*wt 243 w243 m:=by
  apply cheap (by decide)
  intro r
  exact (decide_eq_true_eq.mp (seen r r.isLt)).2.2
theorem count (d m:ℕ) : 20^d*(pre d m).card≤400*27^d :=
  (weighted _ _ _ (fun m=>(cap243 m).1) rule243 d m).trans (by rw [Nat.mul_comm 400];exact Nat.mul_le_mul_left _ (cap243 m).2)
#print axioms count
end CollatzConjecture.WalletInverseBudget

namespace CollatzConjecture.WalletSmallEndpointCut
open WalletPairedWords (Arm val)
open PairedWalk (Holds Win)
local notation "T" => shortcutStep
def charge (v:ℕ) := if Even v then 1 else 3
theorem telescope_step {d j v:ℕ} (early:j<d) (big:d≤v) :
    2*T v*(2*d-(j+1))≤charge v*v*(2*d-j) :=by
  have balance:2*d-j=(2*d-(j+1))+1:=by omega
  by_cases h:Even v
  · have eq:2*T v=v:=by unfold shortcutStep;rw [ite_eq_left h];rw [Nat.even_iff] at h;omega
    rw [eq,charge,ite_eq_left h,one_mul,balance];exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · have eq:2*T v=3*v+1:=by unfold shortcutStep;rw [ite_eq_right h];rw [Nat.even_iff] at h;omega
    rw [eq,charge,ite_eq_right h,balance,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem upper (d x:ℕ) (no:∀ j<d,d≤T^[j] x) :
    2^d*T^[d] x≤2*shortcutSlope d x*x :=by
  have grow (j:ℕ) (cap:j≤d) :
      2^j*T^[j] x*(2*d-j)≤2*d*shortcutSlope j x*x :=by
    induction j with
    | zero=>simp [shortcutSlope,Nat.mul_comm]
    | succ j ih=>
      let v:=T^[j] x
      have early:j<d:=by omega
      have step:=telescope_step early (no j early)
      have old:=ih (by omega)
      have sl:shortcutSlope (j+1) x=shortcutSlope j x*charge v:=by
        rw [shortcutSlope_add];simp [shortcutSlope,charge,v]
      rw [pow_succ,Function.iterate_succ_apply',sl]
      calc
        _=2^j*(2*T v*(2*d-(j+1))):=by dsimp [v];ring
        _≤2^j*(charge v*v*(2*d-j)):=Nat.mul_le_mul_left _ step
        _=charge v*(2^j*T^[j] x*(2*d-j)):=by dsimp [v];ring
        _≤charge v*(2*d*shortcutSlope j x*x):=Nat.mul_le_mul_left _ old
        _=_:=by ring
  by_cases z:d=0
  · subst d;simp [shortcutSlope];omega
  · have endpt:=grow d (Nat.le_refl _)
    rw [show 2*d-d=d by omega,show 2*d*shortcutSlope d x*x=(2*shortcutSlope d x*x)*d by ring] at endpt
    exact Nat.le_of_mul_le_mul_right endpt (by omega)

theorem agree {d k x y:ℕ} {c:ℤ} (line:(y:ℤ)=(3:ℤ)^k*x+c)
    (size:3*c.natAbs<3^k*x) (px:∀ j<d,d≤T^[j] x) (py:∀ j<d,d≤T^[j] y) (hit:T^[d] x=T^[d] y) :
    shortcutSlope d x=shortcutSlope d y*3^k :=by
  let a:=shortcutSlope d x
  let b:=shortcutSlope d y
  let K:ℤ:=3^k
  obtain ⟨e,xeq,_⟩:=WalletBinaryScalar.overhead d x
  obtain ⟨f,yeq,_⟩:=WalletBinaryScalar.overhead d y
  have xlow:a*x≤2^d*T^[d] x:=by rw [xeq];exact Nat.le_add_right ..
  have ylow:b*y≤2^d*T^[d] y:=by rw [yeq];exact Nat.le_add_right ..
  have h1:a*x≤2*b*y:=(hit ▸ xlow).trans (upper d y py)
  have h2:b*y≤2*a*x:=(hit.symm ▸ ylow).trans (upper d x px)
  have i1:(a:ℤ)*x≤2*b*y:=by exact_mod_cast h1
  have i2:(b:ℤ)*y≤2*a*x:=by exact_mod_cast h2
  rw [line] at i1 i2
  change (a:ℤ)*x≤2*b*(K*x+c) at i1
  change (b:ℤ)*(K*x+c)≤2*a*x at i2
  have pp:0<(b:ℤ):=by dsimp [b];rw [shortcutSlope_eq_three_pow];push_cast;positivity
  have far:3*|c|<K*(x:ℤ):=by dsimp [K];rw [←Int.natCast_natAbs];exact_mod_cast size
  have high:=mul_lt_mul_of_pos_left far pp
  let i:=shortcutOddCount d x
  let j:=shortcutOddCount d y+k
  have az:(a:ℤ)=3^i:=by dsimp [a,i];rw [shortcutSlope_eq_three_pow];push_cast;rfl
  have bz:(b:ℤ)*K=3^j:=by dsimp [b,j,K];rw [shortcutSlope_eq_three_pow,pow_add];push_cast;rfl
  rcases lt_trichotomy i j with low|eq|up
  · have ord:(a:ℤ)*3≤b*K:=by rw [az,bz,←pow_succ];exact pow_le_pow_right₀ (by decide) low
    have m:=mul_le_mul_of_nonneg_right ord (show (0:ℤ)≤x by positivity)
    linarith only [m,i2,high,mul_le_mul_of_nonneg_left (neg_le_abs c) pp.le]
  · rw [eq,←bz] at az;dsimp [a,b,K] at az;exact_mod_cast az
  · have ord:(b:ℤ)*K*3≤a:=by rw [az,bz,←pow_succ];exact pow_le_pow_right₀ (by decide) up
    have m:=mul_le_mul_of_nonneg_right ord (show (0:ℤ)≤x by positivity)
    linarith only [m,i1,high,mul_le_mul_of_nonneg_left (le_abs_self c) pp.le,mul_nonneg pp.le (abs_nonneg c)]

theorem small_or_word {p q:Arm} {k d t:ℕ} {c:ℤ} (rel:Holds (k,c) p q)
    (hit:T^[d] (val p t)=T^[d] (val q t)) :
    Win p q d (t%2^d) ∨ 3^k*val p t≤3*c.natAbs ∨
      (∃ j<d,T^[j] (val p t)<d) ∨ ∃ j<d,T^[j] (val q t)<d :=by
  by_contra! bad
  apply bad.1
  apply WalletScalarCylinder.word_of_slope rel _ hit
  exact agree (rel t) bad.2.1 bad.2.2.1 bad.2.2.2 hit
#print axioms small_or_word
end CollatzConjecture.WalletSmallEndpointCut

namespace CollatzConjecture.WalletPhysicalInverseError
open WalletInverseBudget (pre)
open WalletPairedWords (Arm val)
open PairedWalk (Holds Win)
open WalletPhysicalWordCounts (missed physical locate offset)
open Finset
local notation "T" => shortcutStep
def layer (L d:ℕ):Finset ℕ := (range L).biUnion (pre d)
def basin (L:ℕ):ℕ→Finset ℕ
  | 0=>∅
  | d+1=>basin L d ∪ layer L d

theorem layer_bound (L d:ℕ) : 20^d*(layer L d).card≤400*L*27^d:=by
  unfold layer
  calc
    _≤20^d*(∑ m ∈ range L,(pre d m).card):=Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _=∑ m ∈ range L,20^d*(pre d m).card:=Finset.mul_sum ..
    _≤∑ m ∈ range L,400*27^d:=sum_le_sum (fun m _=>WalletInverseBudget.count d m)
    _=_:=by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem basin_bound (L d:ℕ) : 20^d*(basin L d).card≤1200*L*27^d:=by
  induction d with
  | zero=>simp [basin]
  | succ d ih=>
    calc
      _≤20^(d+1)*((basin L d).card+(layer L d).card):=Nat.mul_le_mul_left _ (Finset.card_union_le ..)
      _=20*(20^d*(basin L d).card+20^d*(layer L d).card):=by rw [pow_succ];ring
      _≤20*(1200*L*27^d+400*L*27^d):=Nat.mul_le_mul_left _ (Nat.add_le_add ih (layer_bound ..))
      _≤_:=by rw [pow_succ];nlinarith only [show 0≤L*27^d by positivity]

theorem in_basin {v j L d:ℕ} (clock:j<d) (small:T^[j] v<L) : v∈basin L d:=by
  induction d with
  | zero=>omega
  | succ d ih=>
    apply mem_union.mpr
    by_cases eq:j=d
    · right;apply mem_biUnion.mpr;refine ⟨T^[j] v,mem_range.mpr small,?_⟩
      exact (WalletInverseBudget.mem ..).mpr (by rw [eq])
    · left;exact ih (by omega)

def small (p:Arm) (d a:ℕ) := (range (2^d)).filter (fun i=>val p (a+i)∈basin d d)
theorem inject_arm (p:Arm) : Function.Injective (val p) :=by
  intro u v eq
  have big:0<p.slope:=by obtain ⟨l,h⟩:=p.odd;omega
  exact Nat.eq_of_mul_eq_mul_left big (Nat.add_left_cancel eq)
theorem budget (p:Arm) (d a:ℕ) : (small p d a).card≤(basin d d).card:=by
  apply Finset.card_le_card_of_injOn (fun i=>val p (a+i))
  · intro i hi;exact (mem_filter.mp hi).2
  · intro i _ j _ eq;exact Nat.add_left_cancel (inject_arm p eq)

theorem defect {p q:Arm} {k:ℕ} {c:ℤ} (rel:Holds (k,c) p q) (d a:ℕ) :
    (missed p q d).card ≤ (physical p q d a).card+2*(basin d d).card+(3*c.natAbs+1) :=by
  classical
  let N:=2^d
  let tail:=range (3*c.natAbs+1)
  let good:=physical p q d a
  let A:=small p d a
  let B:=small q d a
  have cover:(missed p q d).card≤(((good ∪ A) ∪ B) ∪ tail).card :=by
    apply Finset.card_le_card_of_injOn (offset a N)
    · intro r hr
      obtain ⟨rb,miss⟩:=mem_filter.mp hr
      obtain ⟨bound,z,_⟩:=locate a (mem_range.mp rb)
      let i:=offset a N r
      have split: i∈good ∨ i∈A ∨ i∈B ∨ i∈tail:=by
        by_cases scalar:T^[d] (val p (a+i))=T^[d] (val q (a+i))
        · rcases WalletSmallEndpointCut.small_or_word rel scalar with wd|low|⟨j,clk,hj⟩|⟨j,clk,hj⟩
          · exact False.elim (miss (z ▸ wd))
          · apply Or.inr;apply Or.inr;apply Or.inr;apply mem_range.mpr
            have ps:0<p.slope:=by obtain ⟨l,h⟩:=p.odd;omega
            have h:i≤val p (a+i):=(Nat.le_add_left ..).trans ((Nat.le_mul_of_pos_left _ ps).trans (Nat.le_add_left ..))
            have g:val p (a+i)≤3^k*val p (a+i):=Nat.le_mul_of_pos_left _ (by positivity)
            omega
          · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_range.mpr bound,in_basin clk hj⟩))
          · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_range.mpr bound,in_basin clk hj⟩)))
        · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr bound,scalar⟩)
      change i∈((good∪A)∪B)∪tail
      simpa only [mem_union,or_assoc] using split
    · intro r hr t ht eq
      have rr:=locate a (mem_range.mp (mem_filter.mp hr).1)
      have tt:=locate a (mem_range.mp (mem_filter.mp ht).1)
      exact rr.2.1.symm.trans ((congrArg (fun w=>(a+w)%N) eq).trans tt.2.1)
  have h1:=Finset.card_union_le ((good∪A)∪B) tail
  have h2:=Finset.card_union_le (good∪A) B
  have h3:=Finset.card_union_le good A
  have h4:=budget p d a
  have h5:=budget q d a
  change A.card≤_ at h4
  change B.card≤_ at h5
  change _≤good.card+_+_
  have sz:tail.card=3*c.natAbs+1:=card_range _
  omega

theorem exponential {p q:Arm} {k:ℕ} {c:ℤ} (rel:Holds (k,c) p q) (d a:ℕ) :
    20^d*((missed p q d).card-(physical p q d a).card) ≤
      2400*d*27^d+20^d*(3*c.natAbs+1) :=by
  have h:=defect rel d a
  have bound:(missed p q d).card-(physical p q d a).card≤2*(basin d d).card+(3*c.natAbs+1):=by omega
  calc
    _≤20^d*(2*(basin d d).card+(3*c.natAbs+1)):=Nat.mul_le_mul_left _ bound
    _=2*(20^d*(basin d d).card)+20^d*(3*c.natAbs+1):=by ring
    _≤_:=by linarith only [basin_bound d d]
theorem global_cap {p q:Arm} {k d:ℕ} {c:ℤ} (rel:Holds (k,c) p q) (S:Finset ℕ)
    (bad:∀ t∈S,T^[d] (val p t)=T^[d] (val q t) ∧ ¬Win p q d (t%2^d)) :
    20^d*S.card≤2400*d*27^d+20^d*(3*c.natAbs+1) :=by
  classical
  let A:=S.filter (fun t=>val p t∈basin d d)
  let B:=S.filter (fun t=>val q t∈basin d d)
  let low:=range (3*c.natAbs+1)
  have sub:S⊆(A∪B)∪low:=by
    intro t ht
    obtain ⟨win,notWord⟩:=bad t ht
    rcases WalletSmallEndpointCut.small_or_word rel win with w|z|⟨j,clk,x⟩|⟨j,clk,y⟩
    · exact False.elim (notWord w)
    · apply mem_union.mpr;right;apply mem_range.mpr
      have ps:0<p.slope:=by obtain ⟨v,h⟩:=p.odd;omega
      have le:t≤val p t:=(Nat.le_mul_of_pos_left _ ps).trans (Nat.le_add_left ..)
      have lb:val p t≤3^k*val p t:=Nat.le_mul_of_pos_left _ (by positivity)
      omega
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ht,in_basin clk x⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨ht,in_basin clk y⟩))))
  have arm (w:Arm) : (S.filter (fun t=>val w t∈basin d d)).card≤(basin d d).card:=by
    apply Finset.card_le_card_of_injOn (val w)
    · intro i hi;exact (mem_filter.mp hi).2
    · intro i _ j _ eq;exact inject_arm w eq
  have ac:=arm p;change A.card≤_ at ac
  have bc:=arm q;change B.card≤_ at bc
  have sc:=card_le_card sub
  have uc:=Finset.card_union_le (A∪B) low
  have uc2:=Finset.card_union_le A B
  have sz:low.card=3*c.natAbs+1:=card_range _
  have cap:S.card≤2*(basin d d).card+(3*c.natAbs+1):=by omega
  calc
    _≤20^d*(2*(basin d d).card+(3*c.natAbs+1)):=Nat.mul_le_mul_left _ cap
    _=2*(20^d*(basin d d).card)+20^d*(3*c.natAbs+1):=by ring
    _≤_:=by linarith only [basin_bound d d]
#print axioms global_cap
#print axioms exponential
end CollatzConjecture.WalletPhysicalInverseError
