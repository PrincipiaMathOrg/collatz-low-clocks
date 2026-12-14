import Collatz.Community.Ledger.Row314RelayPositive
import Collatz.Community.Ledger.Row314RelayLimit
import Collatz.Community.Ledger.Row314RelayAway

/-!
A pair of physical progressions in 532 generates every valid comparison.
The first gives adjacency at 3^14. Rotating powers of four then identifies
all units with their positive trit extension. The second lowers that result
to 3^11. A walk of 42 exact affine contacts proves the full row.
-/
namespace CollatzConjecture.Row314RelayTwin
open Row314CriticalTransfer (Inv Active Valid)
open Row314RelayLimit (All Need Prior Remaining Cover)
open Row314RelayAway (Single Off Pivot)
open Row314RelayPositive (B buy Service points pair_pow double_pow twice)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 75000
set_option maxHeartbeats 125000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {x y t d : ℕ}

def Gate (t : ℕ) : Prop := t%67108864=12 ∨ t%16777216=20
def Ask (d : ℕ) : Prop := ∃ t, Gate t ∧ d=B t

theorem service (h : Gate t) : Service t := by
  rcases h with a|a
  · exact ⟨(12,131072),by decide +kernel,by change t%131072=12;omega⟩
  exact ⟨(20,16777216),by decide +kernel,a⟩

theorem strict : Service 980 ∧ ¬Gate 980 :=
  ⟨⟨(980,1024),by decide +kernel,by decide⟩,by unfold Gate;decide⟩

theorem subset (h : Ask d) : Off d := by
  obtain ⟨t,p,rfl⟩:=h
  have a:=(Row314RelayPositive.different (service p)).2.2
  unfold Off Single Pivot B
  constructor <;> omega

theorem check_gate (i : Inv P) (H : All Ask P)
    (r m h : ℕ) (f g : Form) (z : ℕ) (hit : Gate (r+m*z))
    (l : Contact (buy r m) f h 0) (u : Contact (upper (buy r m)) g h 0) :
    P (value f z) ↔ P (value g z) := by
  have a:=contact i l z
  have b:=contact i u z
  rw [upper_value (buy r m) z (by simp [buy])] at b
  have e : value (buy r m) z=B (r+m*z) := by
    simp only [value,buy,B,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [e] at a b
  exact a.symm.trans ((H _ ⟨r+m*z,hit,rfl⟩).trans b)

abbrev M : ℕ := 4782969
def Adj (P : ℕ → Prop) := ∀ u : ℕ, P (1+M*u) ↔ P (2+M*u)

theorem near (i : Inv P) (H : All Ask P) : Adj P :=
  fun u => (check_gate i H 12 67108864 32 ⟨2,4782969⟩ ⟨1,4782969⟩ u
    (by unfold Gate;omega) (by decide +kernel) (by decide +kernel)).symm

theorem lower (i : Inv P) (H : All Ask P) (u : ℕ) :
    P (1+177147*u) ↔ P (1+M*u) := by
  have p:=check_gate i H 20 16777216 30 ⟨1,177147⟩ ⟨2,1594323⟩ u
    (by unfold Gate;omega) (by decide +kernel) (by decide +kernel)
  have q:=check_gate i H 20 134217728 33 ⟨2,1594323⟩ ⟨1,4782969⟩ u
    (by unfold Gate;omega) (by decide +kernel) (by decide +kernel)
  exact p.trans q

/-- A single-trit lift, with no large exponent evaluation. -/
theorem binomial (n : ℕ) :
    ∃ u : ℕ, 4^(3^n)=1+3^(n+1)*u ∧ u%3=1 := by
  induction n with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,w,v⟩:=ih
    refine ⟨u*(1+3*(3^n*u)+3*(3^n*u)^2),?_,?_⟩
    · rw [pow_succ 3 n,pow_mul,w,pow_succ 3 (n+1),pow_succ 3 n]
      ring
    rw [Nat.mul_mod,v,show (1+3*(3^n*u)+3*(3^n*u)^2)%3=1 by omega]

theorem rotate (x : ℕ) (hx : x%3=1) (n : ℕ) :
    ∃ k z : ℕ, 4^k*x=1+3^(n+1)*z := by
  induction n with
  | zero => exact ⟨0,x/3,by simp only [pow_zero,one_mul];omega⟩
  | succ n ih =>
    obtain ⟨k,z,r⟩:=ih
    obtain ⟨u,w,v⟩:=binomial n
    let m:=3^(n+1)
    have mv : m%3=0 := by unfold m;rw [pow_succ];omega
    have shift (j y : ℕ) (eq : 4^j*x=1+m*y) :
        ∃ b : ℕ, 4^(3^n+j)*x=1+m*b ∧ b%3=(y+1)%3 := by
      refine ⟨u+y+m*u*y,?_,?_⟩
      · rw [pow_add,w,Nat.mul_assoc,eq]
        unfold m
        ring
      have d : (m*u*y)%3=0 := by
        rw [Nat.mul_assoc,Nat.mul_mod,mv,Nat.zero_mul]
      omega
    have finish (j y : ℕ) (eq : 4^j*x=1+m*y) (e : y%3=0) :
        ∃ l b : ℕ, 4^l*x=1+3^(n+1+1)*b := by
      refine ⟨j,y/3,?_⟩
      rw [pow_succ 3 (n+1),Nat.mul_assoc,show 3*(y/3)=y by omega]
      exact eq
    obtain ⟨a,h,s⟩:=shift k z r
    obtain ⟨b,g,t⟩:=shift _ _ h
    by_cases z0 : z%3=0
    · exact finish _ _ r z0
    by_cases a0 : a%3=0
    · exact finish _ _ h a0
    exact finish _ _ g (by omega)

theorem scales (i : Inv P) (h : Adj P) (x : ℕ) :
    (P (1+M*(2*x)) ↔ P (1+M*x)) ∧ (P (1+M*(3*x)) ↔ P (1+M*x)) := by
  have l : P (1+M*(2*x)) ↔ P (2+M*(3*x)) := by
    rw [Nat.mul_left_comm M 2,Nat.mul_left_comm M 3]
    exact contact (x:=⟨1,2⟩) (y:=⟨2,3⟩) (i:=1) (j:=0) i (by decide +kernel) (M*x)
  have r : P (2+M*(2*x)) ↔ P (1+M*x) := by
    rw [show 2+M*(2*x)=2*(1+M*x) by ring]
    exact twice i _
  have s:=(h (2*x)).trans r
  exact ⟨s,(h (3*x)).trans (l.symm.trans s)⟩

theorem scale3 (i : Inv P) (h : Adj P) (x k : ℕ) :
    P (1+M*(3^k*x)) ↔ P (1+M*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (scales i h _).2.trans ih

theorem rotate_one (i : Inv P) (h : Adj P) (u : x%3=1) :
    P x ↔ P (1+M*x) := by
  have v : (4^14*x)%3=1 := by
    rw [Nat.mul_mod,show 4^14%3=1 by decide,u]
  obtain ⟨k,z,c⟩:=rotate _ v 13
  have e : 2^(2*(14+k))*x=1+M*z := by
    rw [pow_mul,show (2:ℕ)^2=4 by decide,Nat.add_comm 14 k,pow_add,Nat.mul_assoc]
    exact c
  apply (double_pow i (2*(14+k)) x).symm.trans
  have s : P (2^(2*(14+k))*x) ↔ P (1+2^(2*(14+k))*x) := by
    rw [e,show 1+(1+M*z)=2+M*z by omega]
    exact h z
  apply s.trans
  apply (pair_pow i (14+k) x).trans
  rw [pow_add,Nat.mul_assoc]
  exact scale3 i h x k

theorem rotate_unit (i : Inv P) (h : Adj P) (u : x%3≠0) :
    P x ↔ P (1+M*x) := by
  by_cases e : x%3=1
  · exact rotate_one i h e
  exact (twice i x).symm.trans ((rotate_one i h (x:=2*x) (by omega)).trans (scales i h x).1)

def Jump (P : ℕ → Prop) := ∀ x : ℕ, x%3≠0 → (P x ↔ P (1+177147*x))

theorem jump (i : Inv P) (H : All Ask P) : Jump P :=
  fun x u => (rotate_unit i (near i H) u).trans (lower i H x).symm

def ext (f : Form) : Form := ⟨1+177147*f.constant,177147*f.slope⟩

theorem arm (i : Inv P) (H : Jump P) (z : ℕ) (f g y : Form) (h : ℕ)
    (unit : f.constant%3≠0) (m : f.slope%3=0)
    (l : Contact f g h 0) (r : Contact (ext f) y h 0) :
    P (value g z) ↔ P (value y z) := by
  have v : value f z%3≠0 := by
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,m]
    simpa using unit
  have e : value (ext f) z=1+177147*value f z := by
    simp only [value,ext,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have b:=contact i r z
  rw [e] at b
  exact (contact i l z).symm.trans ((H _ v).trans b)

theorem normal (i : Inv P) (t : ℕ) :
    Q P (B t) ↔ (P (25+27*t) ↔ P (2020+2187*t)) := by
  let f : Form := ⟨532,576⟩
  have l:=contact (x:=f) (y:=⟨25,27⟩) (i:=6) (j:=0) i (by decide +kernel) t
  have r:=contact (x:=upper f) (y:=⟨2020,2187⟩) (i:=6) (j:=0) i (by decide +kernel) t
  rw [upper_value f t (by decide)] at r
  exact iff_congr l r

theorem row (i : Inv P) (H : Jump P) (t : ℕ) : Q P (B t) := by
  have p0 := arm i H t ⟨133,144⟩ ⟨25,27⟩ ⟨4417604,4782969⟩ 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨34865047,37748736⟩ ⟨4417604,4782969⟩ ⟨260854272409,282429536481⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨584938424369380,633318697598976⟩ ⟨357824791,387420489⟩ ⟨260854272409,282429536481⟩ 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨1084442421931,1174136684544⟩ ⟨357824791,387420489⟩ ⟨2347688451766,2541865828329⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨99283669,107495424⟩ ⟨490844,531441⟩ ⟨2347688451766,2541865828329⟩ 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨557840453,603979776⟩ ⟨490844,531441⟩ ⟨1073473802,1162261467⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨33888807595,36691771392⟩ ⟨1073473802,1162261467⟩ ⟨28983792575,31381059609⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨3102613,3359232⟩ ⟨163615,177147⟩ ⟨28983792575,31381059609⟩ 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨13388222677,14495514624⟩ ⟨163615,177147⟩ ⟨2347696277605,2541865828329⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨146235093559979,158329674399744⟩ ⟨1073477954,1162261467⟩ ⟨2347696277605,2541865828329⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨557842603,603979776⟩ ⟨1073477954,1162261467⟩ ⟨13252814,14348907⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨686250996757,743008370688⟩ ⟨13252814,14348907⟩ ⟨46209705096174194,50031545098999707⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨7495690887244459,8115632763568128⟩ ⟨7043088720649,7625597484987⟩ ⟨46209705096174194,50031545098999707⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨123385858226245,133590662774784⟩ ⟨28983904201,31381059609⟩ ⟨7043088720649,7625597484987⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨26148872,28311552⟩ ⟨1472539,1594323⟩ ⟨28983904201,31381059609⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p15 := arm i H t ⟨397136725,429981696⟩ ⟨1472539,1594323⟩ ⟨2347700564566,2541865828329⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p16 := arm i H t ⟨4337792068267,4696546738176⟩ ⟨28983957590,31381059609⟩ ⟨2347700564566,2541865828329⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p17 := arm i H t ⟨36558840146603,39582418599936⟩ ⟨28983957590,31381059609⟩ ⟨190163745725836,205891132094649⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p18 := arm i H t ⟨3347061781,3623878656⟩ ⟨4417613,4782969⟩ ⟨190163745725836,205891132094649⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p19 := arm i H t ⟨305000979541,330225942528⟩ ⟨4417613,4782969⟩ ⟨5134420709491715,5559060566555523⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p20 := arm i H t ⟨3331424032533163,3606947894919168⟩ ⟨2347700370140,2541865828329⟩ ⟨5134420709491715,5559060566555523⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p21 := arm i H t ⟨54838255679557,59373627899904⟩ ⟨28983955193,31381059609⟩ ⟨2347700370140,2541865828329⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p22 := arm i H t ⟨4358153,4718592⟩ ⟨54539,59049⟩ ⟨28983955193,31381059609⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p23 := arm i H t ⟨40165139797,43486543872⟩ ⟨54539,59049⟩ ⟨190165632106466,205891132094649⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p24 := arm i H t ⟨438710433622699,474989023199232⟩ ⟨28984245101,31381059609⟩ ⟨190165632106466,205891132094649⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p25 := arm i H t ⟨123387309455429,133590662774784⟩ ⟨28984245101,31381059609⟩ ⟨190165632104996,205891132094649⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p26 := arm i H t ⟨7495779049417387,8115632763568128⟩ ⟨190165632104996,205891132094649⟩ ⟨190165632104990,205891132094649⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p27 := arm i H t ⟨686259068245,743008370688⟩ ⟨13252970,14348907⟩ ⟨190165632104990,205891132094649⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p28 := arm i H t ⟨78447527,84934656⟩ ⟨13252970,14348907⟩ ⟨260858167115,282429536481⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p29 := arm i H t ⟨1316131105145060,1424967069597696⟩ ⟨1073490400,1162261467⟩ ⟨260858167115,282429536481⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p30 := arm i H t ⟨6694188971,7247757312⟩ ⟨1472552,1594323⟩ ⟨1073490400,1162261467⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p31 := arm i H t ⟨1115697109,1207959552⟩ ⟨1472552,1594323⟩ ⟨7043163866135,7625597484987⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p32 := arm i H t ⟨12186387622571,13194139533312⟩ ⟨119276599,129140163⟩ ⟨7043163866135,7625597484987⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p33 := arm i H t ⟨446782759,483729408⟩ ⟨119276599,129140163⟩ ⟨7043163857770,7625597484987⟩ 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p34 := arm i H t ⟨7495770852819172,8115632763568128⟩ ⟨86952640220,94143178827⟩ ⟨7043163857770,7625597484987⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p35 := arm i H t ⟨722971725773,782757789696⟩ ⟨1073489386,1162261467⟩ ⟨86952640220,94143178827⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p36 := arm i H t ⟨82258116356779,89060441849856⟩ ⟨1073489386,1162261467⟩ ⟨21129491573855,22876792454961⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p37 := arm i H t ⟨7530955477,8153726976⟩ ⟨39758870,43046721⟩ ⟨21129491573855,22876792454961⟩ 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p38 := arm i H t ⟨19062731797,20639121408⟩ ⟨39758870,43046721⟩ ⟨190165431605035,205891132094649⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p39 := arm i H t ⟨208215865174699,225434243432448⟩ ⟨782573792615,847288609443⟩ ⟨190165431605035,205891132094649⟩ 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p40 := arm i H t ⟨3427421648965,3710851743744⟩ ⟨9661404856,10460353203⟩ ⟨782573792615,847288609443⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p41 := arm i H t ⟨544774,589824⟩ ⟨2020,2187⟩ ⟨9661404856,10460353203⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (normal i t).mpr (p0.trans (p1.trans (p2.symm.trans (p3.trans (p4.symm.trans (p5.trans (p6.trans (p7.symm.trans (p8.trans (p9.symm.trans (p10.trans (p11.trans (p12.symm.trans (p13.symm.trans (p14.symm.trans (p15.trans (p16.symm.trans (p17.trans (p18.symm.trans (p19.trans (p20.symm.trans (p21.symm.trans (p22.symm.trans (p23.trans (p24.symm.trans (p25.trans (p26.trans (p27.symm.trans (p28.trans (p29.symm.trans (p30.symm.trans (p31.trans (p32.symm.trans (p33.trans (p34.symm.trans (p35.symm.trans (p36.trans (p37.symm.trans (p38.trans (p39.symm.trans (p40.symm.trans p41.symm)))))))))))))))))))))))))))))))))))))))))

theorem every (i : Inv P) (H : Jump P) (v : Valid d) : Q P d := by
  obtain ⟨ys,_,gates,solve⟩:=WalletSinglePaths.cover d v.2
  apply solve P i
  intro b h
  have e : b%576=532 := (gates b h).1
  rw [show b=B (b/576) by unfold B;omega]
  exact row i H _

theorem cover : Cover Ask where
  sound _ h := Row314RelayAway.narrow (subset h).1
  total := fun _ v _ i H => every i (jump i H) v

noncomputable abbrev rank := Row314RelayLimit.rank Ask

theorem paid (i : Inv P) (v : Valid d) (a : ¬Ask d) (b : Below rank P d) :
    Q P d := Row314RelayLimit.paid cover i v a b

theorem active (a : Active rank d) : Need Ask d := Row314RelayLimit.necessary cover a

theorem sparse : PairedWalk.Sparse (Need Ask) := Row314RelayLimit.sparse _

theorem earlier (i : Inv P) (h : Gate t) :
    Below rank P (B t) ↔ ∀ s, Gate s → s<t → Q P (B s) := by
  rw [Row314RelayLimit.budget cover i (show Ask (B t) from ⟨t,h,rfl⟩)]
  constructor
  · intro l s a v
    exact l _ ⟨s,a,rfl⟩ (by unfold B;omega)
  rintro l d ⟨s,a,rfl⟩ v
  exact l s a (by unfold B at v;omega)

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Ask ReachesOne :=
  Row314RelayLimit.open_steps_iff cover

theorem on_parameter :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ t, Gate t → Need Ask (B t) →
      (∀ s, Gate s → s<t → Q ReachesOne (B s)) → Q ReachesOne (B t) := by
  rw [open_steps_iff]
  constructor
  · intro h t m a b
    apply h _ a
    rintro _ ⟨s,f,rfl⟩ v
    exact b s f (by unfold B at v;omega)
  intro h d a b
  obtain ⟨t,m,rfl⟩:=a.1
  exact h t m a (fun s f v => b _ ⟨s,f,rfl⟩ (by unfold B;omega))

theorem jump_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Jump ReachesOne := by
  constructor
  · intro done u m
    have ok:=collatz_of_open_steps done.1 done.2
    exact iff_of_true (ok _ (by omega)) (ok _ (by omega))
  intro H
  exact open_steps_iff.mpr (fun d a _ => every
    OneFamilyChainEndToEnd.reachesOne_shortcut_invariant H
    (Row314RelayBridge.unit (cover.sound d a.1).1))

#print axioms service
#print axioms strict
#print axioms subset
#print axioms check_gate
#print axioms near
#print axioms lower
#print axioms binomial
#print axioms rotate
#print axioms scales
#print axioms scale3
#print axioms rotate_one
#print axioms rotate_unit
#print axioms jump
#print axioms arm
#print axioms normal
#print axioms row
#print axioms every
#print axioms cover
#print axioms paid
#print axioms active
#print axioms sparse
#print axioms earlier
#print axioms open_steps_iff
#print axioms on_parameter
#print axioms jump_iff
end CollatzConjecture.Row314RelayTwin
