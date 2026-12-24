import Collatz.Community.Ledger.Row314RelayStock
import Collatz.Community.Ledger.WalletNativeOwnerBound
import Collatz.Community.Ledger.WalletNinefoldOwner

namespace CollatzConjecture.Row314RelayBand
open Row314CommonRank (parent Guard Below)
open Row314CriticalTransfer (Valid Active Inv)
open Row314CriticalOriginal (old L)
open Row314OrbitSource (Orbit self invariant)
open Row314FirstCut (Genuine early)
open Row314RelayInterval (Contact contact)
open Row314RelayCrown (Apart)
open Row314RelayStock (base)
open Row314RelaySpan (Unused pick_safe bad)
open Row314GraphModularAvoid (In)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314FloorTable (sub subst_value)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open private Discounted Residual Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private miss from Collatz.Community.Ledger.Row314RelaySpan
set_option maxRecDepth 165000
set_option maxHeartbeats 260000000
set_option exponentiation.threshold 8192

variable {n b u t v a s w d k c o h : ℕ}

def four : List (ℕ × ℕ) :=
  [(127461,524288),(58677,262144),(622181,1048576),(11996564,16777216)]
def three : List (ℕ × ℕ) :=
  [(1711,8192),(55841,65536),(18781733,33554432)]
def Address (xs : List (ℕ × ℕ)) (z : ℕ) : Prop :=
  ∃ p∈xs, ∃ t, z=p.1+p.2*t

def Narrow (n c o : ℕ) : Prop :=
  ∃ u, c=91090+165888*u ∧ o=409906+746496*u ∧
    ((Address four u ∧ 4096*n≤6561*c+1774) ∨
     (Address three u ∧ 1024*n≤2187*c+250))

structure Hard (n c o : ℕ) : Prop where
  first : Genuine n
  large : 3*c<2*n
  left : ¬ReachesOne (9*c-1)
  right : ¬ReachesOne (9*o-1)
  keeps : Keep o

structure Reply where
  r : ℕ
  m : ℕ
  owner : Bool
  i : ℕ
  j : ℕ
  y : Form

def slice (x : Form) (p : Reply) : Form :=
  ⟨x.constant+x.slope*p.r,x.slope*p.m⟩

theorem slice_eq (x : Form) (p : Reply) (z : ℕ) :
    value (slice x p) z=value x (p.r+p.m*z) := by
  simp only [value,slice,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

def arm (x : Form) : Form := ⟨9*x.constant-1,9*x.slope⟩
theorem arm_eq (x : Form) (z : ℕ) (pos : 0<x.constant) :
    value (arm x) z=9*value x z-1 := by
  simp only [value,arm,Nat.mul_add,Nat.mul_assoc]
  omega

def Rate (j i e : ℕ) (f g : Form) : Prop :=
  j*g.constant ≤ i*f.constant+e ∧ j*g.slope ≤ i*f.slope
instance (j i e : ℕ) (f g : Form) : Decidable (Rate j i e f g) := by
  unfold Rate
  infer_instance

theorem rate {i j e : ℕ} {f g : Form} (h : Rate j i e f g) (z : ℕ) :
    j*value g z ≤ i*value f z+e := by
  unfold value
  rw [Nat.mul_add,Nat.mul_add i,←Nat.mul_assoc j,←Nat.mul_assoc i]
  have q:=Nat.mul_le_mul_right z h.2
  have r:=h.1
  omega

def Check (x a : Form) (p : Reply) : Prop :=
  p.r<p.m ∧ 0<p.y.constant ∧ p.y.constant%3≠0 ∧ p.y.slope%3=0 ∧
  0<(slice (if p.owner then a else x) p).constant ∧
  Contact (arm (slice (if p.owner then a else x) p)) p.y p.i p.j ∧
  (Rate 2 3 0 (slice x p) p.y ∨
    (x=⟨91090,165888⟩ ∧ a=⟨409906,746496⟩ ∧
      (((p.r,p.m)∈four ∧ Rate 4096 6561 1774 (slice x p) p.y) ∨
       ((p.r,p.m)∈three ∧ Rate 1024 2187 250 (slice x p) p.y))))
instance (x a : Form) (p : Reply) : Decidable (Check x a p) := by
  unfold Check
  infer_instance

theorem checked {x a : Form} {p : Reply} (ok : Check x a p)
    (hard : Hard n (value x u) (value a u)) (hit : u%p.m=p.r) :
    Narrow n (value x u) (value a u) := by
  obtain ⟨_,pos,unit,div,cp,eq,cut⟩:=ok
  obtain ⟨z,rfl⟩ : ∃ z, u=p.r+p.m*z := ⟨u/p.m,by rw [←hit,Nat.mod_add_div]⟩
  have fail : ¬ReachesOne (9*value (if p.owner then a else x) (p.r+p.m*z)-1) := by
    split
    · exact hard.right
    exact hard.left
  have e:=contact reachesOne_shortcut_invariant eq z
  rw [arm_eq _ _ cp,slice_eq] at e
  have low : n≤value p.y z := by
    by_contra! small
    apply fail
    apply e.mpr
    apply early hard.first _ _ small
    · unfold value
      omega
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,div]
    simpa using unit
  rcases cut with easy|⟨rfl,rfl,k⟩
  · have t:=rate easy z
    rw [slice_eq] at t
    have l:=hard.large
    omega
  refine ⟨p.r+p.m*z,rfl,rfl,?_⟩
  rcases k with ⟨row,m⟩|⟨row,m⟩
  · have t:=rate m z
    rw [slice_eq] at t
    exact .inl ⟨⟨(p.r,p.m),row,z,rfl⟩,(Nat.mul_le_mul_left _ low).trans t⟩
  have t:=rate m z
  rw [slice_eq] at t
  exact .inr ⟨⟨(p.r,p.m),row,z,rfl⟩,(Nat.mul_le_mul_left _ low).trans t⟩

/-- It suffices for the gate to force the indicated binary residue on
the native parameter. No membership converse for Keep is needed. -/
def Covers (p : Form) (e : ℕ) (xs : List Reply) (g : Form) : Prop :=
  Apart p.constant p.slope g ∨ ∃ r∈xs, e*r.m ∣ g.slope ∧
    g.constant%(e*r.m)=value p r.r%(e*r.m)
instance (p : Form) (e : ℕ) (xs : List Reply) (g : Form) :
    Decidable (Covers p e xs g) := by unfold Covers; infer_instance

theorem residue {p g : Form} {e q : ℕ} {xs : List Reply}
    (pe : 0<e) (de : p.slope=e*q)
    (all : ∀ z∈xs, Nat.Coprime q z.m)
    (cov : Covers p e xs g)
    (hit : value p u%g.slope=g.constant%g.slope) :
    ∃ z∈xs, u%z.m=z.r%z.m := by
  rcases cov with sep|⟨z,m,dv,phase⟩
  · exact (miss sep hit).elim
  have h : value p u ≡ value p z.r [MOD e*z.m] :=
    (Nat.ModEq.of_dvd dv (show value p u ≡ g.constant [MOD g.slope] from hit)).trans phase
  unfold value at h
  simp only [de,Nat.mul_assoc] at h
  exact ⟨z,m,Nat.ModEq.cancel_left_of_coprime (all _ m).symm
    (Nat.ModEq.mul_left_cancel' pe.ne' (Nat.ModEq.add_left_cancel' p.constant h))⟩

theorem classify {x a : Form} {e q : ℕ} {xs : List Reply}
    (pe : 0<e) (de : a.slope=e*q) (all : ∀ z∈xs, Nat.Coprime q z.m)
    (ok : ∀ z∈xs, Check x a z) (hard : Hard n (value x u) (value a u))
    {g : Form} (cov : Covers a e xs g) (hit : value a u%g.slope=g.constant%g.slope) :
    Narrow n (value x u) (value a u) := by
  obtain ⟨z,m,r⟩:=residue pe de all cov hit
  rw [Nat.mod_eq_of_lt (ok _ m).1] at r
  exact checked (ok _ m) hard r

def book1958 : List Reply := [
  ⟨2,4,false,13,0,⟨338675,531441⟩⟩,
  ⟨0,8,false,14,0,⟨109432,1594323⟩⟩,
  ⟨3,8,false,14,0,⟨707303,1594323⟩⟩,
  ⟨9,16,false,15,1,⟨1903045,3188646⟩⟩,
  ⟨28,32,false,16,0,⟨4267172,4782969⟩⟩,
  ⟨7,64,false,17,0,⟨1692523,14348907⟩⟩,
  ⟨4,64,false,17,0,⟨1019918,14348907⟩⟩,
  ⟨49,64,false,17,0,⟨11108993,14348907⟩⟩,
  ⟨97,128,false,18,1,⟨21870673,28697814⟩⟩,
  ⟨116,128,false,18,1,⟨26130505,28697814⟩⟩,
  ⟨81,256,false,19,0,⟨13712585,43046721⟩⟩,
  ⟨167,256,false,19,0,⟨28173593,43046721⟩⟩,
  ⟨20,256,false,19,5,⟨4095239,51018336⟩⟩,
  ⟨164,512,false,20,1,⟨27669139,86093442⟩⟩,
  ⟨413,512,false,20,1,⟨69538801,86093442⟩⟩,
  ⟨468,512,false,20,6,⟨93377327,102036672⟩⟩,
  ⟨255,512,false,20,1,⟨42970903,86093442⟩⟩,
  ⟨781,1024,false,21,0,⟨98563847,129140163⟩⟩,
  ⟨460,1024,false,21,0,⟨58081433,129140163⟩⟩,
  ⟨12,1024,false,21,4,⟨2813531,229582512⟩⟩,
  ⟨1293,2048,false,22,0,⟨244700893,387420489⟩⟩,
  ⟨271,2048,false,22,0,⟨51368989,387420489⟩⟩,
  ⟨1261,2048,false,22,0,⟨238647448,387420489⟩⟩,
  ⟨1861,2048,false,22,0,⟨352149544,387420489⟩⟩,
  ⟨420,2048,false,22,0,⟨79555343,387420489⟩⟩,
  ⟨449,4096,false,23,1,⟨85041277,774840978⟩⟩,
  ⟨725,16384,false,25,0,⟨154408772,3486784401⟩⟩,
  ⟨4388,16384,false,25,0,⟨933955358,3486784401⟩⟩,
  ⟨7052,16384,false,25,0,⟨1500898330,3486784401⟩⟩,
  ⟨16673,32768,false,26,1,⟨3548405209,6973568802⟩⟩,
  ⟨228,65536,false,27,0,⟨36479255,10460353203⟩⟩,
  ⟨2885,65536,false,27,0,⟨460569197,10460353203⟩⟩,
  ⟨127461,524288,false,30,18,⟨33869146559,139314069504⟩⟩,
  ⟨1711,8192,false,24,14,⟨606391579,2902376448⟩⟩,
  ⟨58677,262144,false,29,17,⟨15591827687,69657034752⟩⟩,
  ⟨622181,1048576,false,31,19,⟨165326392319,278628139008⟩⟩,
  ⟨55841,65536,false,27,17,⟨19784325799,23219011584⟩⟩,
  ⟨18781733,33554432,false,36,26,⟨6654255506047,11888133931008⟩⟩,
  ⟨11996564,16777216,false,35,23,⟨3187733130271,4458050224128⟩⟩]

private theorem check1958 :
    ∀ p∈book1958, Check ⟨91090,165888⟩ ⟨409906,746496⟩ p := by decide +kernel

def book3185 : List Reply := [
  ⟨0,4,false,22,0,⟨20738530,129140163⟩⟩,
  ⟨3,8,true,16,9,⟨123884671,272097792⟩⟩,
  ⟨2,64,true,19,1,⟨95972189,2324522934⟩⟩,
  ⟨14,128,false,27,0,⟨398865179,3486784401⟩⟩,
  ⟨7,128,false,27,0,⟨208181657,3486784401⟩⟩,
  ⟨199,256,false,28,0,⟨8157537388,10460353203⟩⟩,
  ⟨26,256,false,28,0,⟨1088626825,10460353203⟩⟩,
  ⟨217,512,true,22,1,⟨8893030973,20920706406⟩⟩,
  ⟨449,1024,false,30,0,⟨13779544547,31381059609⟩⟩,
  ⟨509,2048,true,24,1,⟨15618278509,62762119218⟩⟩]

private theorem check3185 :
    ∀ p∈book3185, Check ⟨18186130,28311552⟩ ⟨34525234,53747712⟩ p := by decide +kernel

def book4864 : List Reply := [
  ⟨6,8,true,17,0,⟨335881852,387420489⟩⟩,
  ⟨49,64,true,20,0,⟨2720550353,3486784401⟩⟩,
  ⟨60,64,true,20,0,⟨3319841422,3486784401⟩⟩,
  ⟨34,128,true,21,1,⟨1903335259,6973568802⟩⟩,
  ⟨145,256,true,22,0,⟨5963045216,10460353203⟩⟩,
  ⟨298,512,true,23,1,⟨12214740685,20920706406⟩⟩,
  ⟨17,1024,true,24,0,⟨549651461,31381059609⟩⟩,
  ⟨1378,2048,false,22,0,⟨63387400259,94143178827⟩⟩,
  ⟨3921,8192,true,27,0,⟨135213683873,282429536481⟩⟩]

private theorem check4864 :
    ∀ p∈book4864, Check ⟨37721170,40310784⟩ ⟨33529906,35831808⟩ p := by decide +kernel

def Fits (g : Form) : Prop :=
  Covers ⟨409906,746496⟩ 1024 book1958 g ∧
  Covers ⟨34525234,53747712⟩ 8192 book3185 g ∧
  Covers ⟨33529906,35831808⟩ 16384 book4864 g
instance (g : Form) : Decidable (Fits g) := by unfold Fits; infer_instance

def Sites (o : ℕ) : Prop :=
  ∃ u, o=409906+746496*u ∨ o=34525234+53747712*u ∨ o=33529906+35831808*u

theorem capture (site : Sites o) (keep : Keep o) :
    ∃ g : Form, Fits g ∧ o%g.slope=g.constant%g.slope := by
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with
    ((call|inside|direct|virt)|⟨k,eq,_⟩|⟨k,eq,_⟩)|foot|⟨k,eq,_⟩
  · obtain ⟨_,gs,book,g,mem,t,_,rfl⟩ := call
    have ok : ∀ g∈gs, Fits g.form := by
      cases book <;> decide +kernel
    exact ⟨_,ok g mem,by rw [value,Nat.add_mul_mod_self_left]⟩
  · obtain ⟨gs,book,g,mem,hit⟩:=inside
    have ok : ∀ w∈gs, Fits w.gate.form := by
      cases book <;> decide +kernel
    exact ⟨_,ok g mem,hit⟩
  · obtain ⟨j,l⟩:=site
    cases direct <;> omega
  · obtain ⟨gs,r,t,tag,g,mem,v,eq⟩:=virt
    have ok : ∀ w∈gs, Fits (sub w.form ⟨r,t⟩) := by
      cases tag <;> decide +kernel
    have a : o=value (sub g.form ⟨r,t⟩) v := by rw [subst_value];exact eq
    exact ⟨_,ok g mem,by rw [a,value,Nat.add_mul_mod_self_left]⟩
  · obtain ⟨j,l⟩:=site
    change o=82+288*(127+288*k) at eq
    omega
  · obtain ⟨j,l⟩:=site
    change o=82+288*(1007+1728*k) at eq
    omega
  · obtain ⟨gs,book,g,mem,hit⟩:=foot
    have ok : ∀ w∈gs, Fits w.form := by
      cases book <;> decide +kernel
    exact ⟨_,ok g mem,hit⟩
  obtain ⟨j,l⟩:=site
  change o=82+288*(1007+1728*k) at eq
  omega

theorem selected_case {l : WalletRawOwnerShapes.Line}
    (member : l∈WalletRawOwnerShapes.remaining) (used : ¬Unused l.index)
    (hard : Hard n (l.b+l.m*u) (l.a+l.s*u)) :
    Narrow n (l.b+l.m*u) (l.a+l.s*u) := by
  change l∈([⟨196,942130,1119744,992530,1179648⟩,
⟨398,11317042,80621568,2514898,17915904⟩,
⟨409,132249394,161243136,29388754,35831808⟩,
⟨1106,297010,995328,352018,1179648⟩,
⟨1958,409906,746496,161938,294912⟩,
⟨1958,409906,746496,91090,165888⟩,
⟨1972,1343026,4478976,530578,1769472⟩,
⟨1972,1343026,4478976,298450,995328⟩,
⟨1974,2836018,4478976,1120402,1769472⟩,
⟨1974,2836018,4478976,630226,995328⟩,
⟨3183,7651378,35831808,4030354,18874368⟩,
⟨3185,34525234,53747712,18186130,28311552⟩,
⟨4273,1502002,2239488,1582354,2359296⟩,
⟨4864,33529906,35831808,37721170,40310784⟩] : List WalletRawOwnerShapes.Line) at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked (x:=⟨992530,1179648⟩) (a:=⟨942130,1119744⟩) (u:=u)
      (p:=⟨0,1,false,15,1,⟨1192381,1417176⟩⟩) (by decide +kernel) hard (Nat.mod_one u)
  · exact checked (x:=⟨2514898,17915904⟩) (a:=⟨11317042,80621568⟩) (u:=u)
      (p:=⟨0,1,false,11,0,⟨2685587,19131876⟩⟩) (by decide +kernel) hard (Nat.mod_one u)
  · exact checked (x:=⟨29388754,35831808⟩) (a:=⟨132249394,161243136⟩) (u:=u)
      (p:=⟨0,1,false,11,0,⟨31383401,38263752⟩⟩) (by decide +kernel) hard (Nat.mod_one u)
  · exact checked (x:=⟨352018,1179648⟩) (a:=⟨297010,995328⟩) (u:=u)
      (p:=⟨0,1,false,11,0,⟨375910,1259712⟩⟩) (by decide +kernel) hard (Nat.mod_one u)
  · exact checked (x:=⟨161938,294912⟩) (a:=⟨409906,746496⟩) (u:=u)
      (p:=⟨0,1,false,9,0,⟨230572,419904⟩⟩) (by decide +kernel) hard (Nat.mod_one u)
  · have address : Sites (409906+746496*u) := ⟨u,.inl rfl⟩
    obtain ⟨g,fit,hit⟩:=capture address hard.keeps
    exact classify (x:=⟨91090,165888⟩) (a:=⟨409906,746496⟩) (u:=u)
      (e:=1024) (q:=729) (xs:=book1958) (by decide) rfl (by decide +kernel)
      check1958 hard (g:=g) fit.1 hit
  · exact (used (by decide +kernel)).elim
  · exact (used (by decide +kernel)).elim
  · exact (used (by decide +kernel)).elim
  · exact (used (by decide +kernel)).elim
  · exact checked (x:=⟨4030354,18874368⟩) (a:=⟨7651378,35831808⟩) (u:=u)
      (p:=⟨0,1,true,14,7,⟨4841887,22674816⟩⟩) (by decide +kernel) hard (Nat.mod_one u)
  · have address : Sites (34525234+53747712*u) := ⟨u,.inr (.inl rfl)⟩
    obtain ⟨g,fit,hit⟩:=capture address hard.keeps
    exact classify (x:=⟨18186130,28311552⟩) (a:=⟨34525234,53747712⟩) (u:=u)
      (e:=8192) (q:=6561) (xs:=book3185) (by decide) rfl (by decide +kernel)
      check3185 hard (g:=g) fit.2.1 hit
  · exact checked (x:=⟨1582354,2359296⟩) (a:=⟨1502002,2239488⟩) (u:=u)
      (p:=⟨0,1,false,15,1,⟨1900969,2834352⟩⟩) (by decide +kernel) hard (Nat.mod_one u)
  · have address : Sites (33529906+35831808*u) := ⟨u,.inr (.inr rfl)⟩
    obtain ⟨g,fit,hit⟩:=capture address hard.keeps
    exact classify (x:=⟨37721170,40310784⟩) (a:=⟨33529906,35831808⟩) (u:=u)
      (e:=16384) (q:=2187) (xs:=book4864) (by decide) rfl (by decide +kernel)
      check4864 hard (g:=g) fit.2.2 hit

theorem all_smaller (f : Genuine n) (large : 3*c<2*n) :
    ∀ k, 0<k → k<c → ReachesOne k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro pos sm
    apply (reachesOne_shortcut_invariant k).mpr
    rw [shortcutStep]
    split
    · rename_i ev
      have even:=Nat.even_iff.mp ev
      exact ih _ (by omega) (by omega) (by omega)
    rename_i odd
    have mod2 : k%2≠0 := mt Nat.even_iff.mpr odd
    have eq : 2*((3*k+1)/2)=3*k+1 := by omega
    exact early f (by omega) (by omega) (by omega)

def Exception (n c : ℕ) : Prop :=
  Discounted c ∧ old c=c ∧ Row314CommonSparse.cost c=1729*c ∧
  ∃ h, Guard h ∧ Residual h ∧ h%8=7 ∧ Row314CostedPointed.terminal h c ∧
    Hard n c (parent h) ∧ Narrow n c (parent h)

theorem marked (f : Genuine n) (v : Valid c) (fail : ¬Orbit c (9*c-1))
    (mark : Discounted c) (large : 3*c<2*n) : Exception n c := by
  classical
  have price : old c=c := Row314CostlyTerminalLift.at_discount mark
  have row:=mark.1.1
  have cheap:=Row314CommonSparse.protected_at (b:=c) (by omega)
  rw [price] at cheap
  have all:=all_smaller f large
  obtain ⟨h,z,w,g,r,no,t,five,pick,member,idx,eo,ec⟩:=
    WalletNativeOwnerBound.fourteen (extra:=Extra) mark all
  have own : ReachesOne (parent h) := by
    have rad:=WalletMonotoneBatches.actual t five
    have e : parent h=2098+2304*(h/8) := by unfold parent;omega
    rw [e] at rad ⊢
    exact (WalletNinefoldOwner.physical reachesOne_shortcut_invariant _).1.mpr
      (all _ (by omega) (WalletNinefoldOwner.bound rad).2)
  have left : ¬ReachesOne (9*c-1) := by
    intro hi
    have lo:=early f v.1 (by have := v.2; omega) (by have := v.1;omega)
    exact fail (((Row314FirstCut.label (invariant c) lo).trans
      (Row314FirstCut.label (invariant c) hi).symm).mp (self _))
  have keep : Keep (parent h) := by
    rcases r.1 with ⟨ev,_⟩|⟨_,k⟩
    · omega
    exact k
  have hard : Hard n c (parent h) := ⟨f,large,left,no.resolve_left (not_not_intro own),keep⟩
  refine ⟨mark,price,cheap,h,g,r,five,t,hard,?_⟩
  have usable : ¬Unused w.index := by
    intro ban
    rw [idx] at ban
    exact pick_safe _ pick (0,1) (by simp [bad,ban]) (by change z.parameter%1=0%1;omega)
  rw [eo,ec] at hard ⊢
  exact selected_case member usable hard

def Window (n c : ℕ) : Prop :=
  3*old c<2*n ∨ 3*Row314CommonSparse.cost c<1729*(2*n)

theorem cheap_old (f : Genuine n) (v : Valid c) (fail : ¬Orbit c (9*c-1))
    (small : Window n c) : 3*old c<2*n := by
  rcases small with sm|sm
  · exact sm
  have lt : n<6*c := by
    by_contra! le
    have u := (Row314FirstCut.earlier f (invariant c)).mono le
    exact fail ((Row314OrbitRank.cheap (invariant c) v u).mp (self c))
  have t := Nat.mul_le_mul_right c (show 6 ≤ L by decide +kernel)
  unfold Row314CommonSparse.cost at sm
  split at sm <;> omega

/-- The exception is at the actual candidate c. -/
theorem support (f : Genuine n) (v : Valid c) (small : Window n c)
    (fail : ¬Orbit c (9*c-1)) : Exception n c := by
  classical
  have less:=cheap_old f v fail small
  by_cases md : Discounted c
  · have price : old c=c := Row314CostlyTerminalLift.at_discount md
    exact marked f v fail md (by omega)
  have price : old c=Row314CostedPointed.K*base c := Row314CostlyTerminalLift.at_retained md
  have big:=Nat.mul_le_mul_right (base c) (show 2≤Row314CostedPointed.K by decide +kernel)
  have cut:=Row314RelayStock.first f v fail
  omega

theorem higher (x : Exception n c) (l : 6561*c+1774<4096*n) :
    ∃ u, c=91090+165888*u ∧ Address three u ∧ 1024*n≤2187*c+250 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,u,a,_,s⟩:=x
  rcases s with ⟨_,low⟩|high
  · omega
  exact ⟨_,a,high⟩

def PaidThrough (n : ℕ) : Prop :=
  ∀ c, Valid c → Window n c → ¬Exception n c → Orbit c (9*c-1)

theorem through (f : Genuine n) : PaidThrough n := by
  intro c v sm off
  exact Classical.byContradiction (fun fail => off (support f v sm fail))

theorem active (f : Genuine n) (a : Active old b) (l : 3*old b<2*n) :
    Exception n b := by
  obtain ⟨v,P,i,_,no⟩:=a
  exact support f v (.inl l) (fun m => no (m.labels i))

def Remaining : Prop :=
  ∀ n b, Row314JointUnit.Source b n → Row314OrbitRank.Agree ReachesOne n →
    Row314RelayInterval.Bound n (old b) → Row314RelayInterval.PaidThrough n →
    (3*old b<2*n → Exception n b) → PaidThrough n →
    ∀ d, Row314UpperCriterion.Moved b n d →
      Below Row314UpperRank.cost ReachesOne d → Q ReachesOne d

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  rw [Row314RelayInterval.open_steps_iff]
  refine ⟨fun solve n b src agr bnd paid _ _ => solve n b src agr bnd paid,?_⟩
  intro solve n b src agr bnd paid
  have f:=Row314FirstCut.genuine_of_prior src.paired agr
  exact solve n b src agr bnd paid (active f (Row314FirstCut.active src.paired)) (through f)

#print axioms slice_eq
#print axioms arm_eq
#print axioms rate
#print axioms checked
#print axioms residue
#print axioms classify
#print axioms capture
#print axioms selected_case
#print axioms all_smaller
#print axioms marked
#print axioms cheap_old
#print axioms support
#print axioms higher
#print axioms through
#print axioms active
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayBand
