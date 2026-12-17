import Collatz.Community.Ledger.Row314RelayLattice

/-!
A thinner support. The 42 coefficient pairs are the physical unit sources
in the level-eleven walk. Scale each by an arbitrary prescribed power of
eight. In the final positive rotation the only adjacent inputs needed are
zero or minus the inverse of 3^14 modulo this power.
-/
namespace CollatzConjecture.Row314RelayThin

open Row314CriticalTransfer (Inv Valid Active)
open Row314RelayPositive (B double_pow twice pair_pow)
open Row314RelayTwin (M rotate Gate normal)
open Row314RelayLattice (A E F left right exchange a_gate e_gate)
open Row314RelayLimit (All Need Cover Prior Remaining)
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
set_option maxRecDepth 102400
set_option maxHeartbeats 136000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {u x p j t d : ℕ}

def addresses : List (ℕ × ℕ) :=
  [(133,144),
   (34865047,37748736),
   (584938424369380,633318697598976),
   (1084442421931,1174136684544),
   (99283669,107495424),
   (557840453,603979776),
   (33888807595,36691771392),
   (3102613,3359232),
   (13388222677,14495514624),
   (146235093559979,158329674399744),
   (557842603,603979776),
   (686250996757,743008370688),
   (7495690887244459,8115632763568128),
   (123385858226245,133590662774784),
   (26148872,28311552),
   (397136725,429981696),
   (4337792068267,4696546738176),
   (36558840146603,39582418599936),
   (3347061781,3623878656),
   (305000979541,330225942528),
   (3331424032533163,3606947894919168),
   (54838255679557,59373627899904),
   (4358153,4718592),
   (40165139797,43486543872),
   (438710433622699,474989023199232),
   (123387309455429,133590662774784),
   (7495779049417387,8115632763568128),
   (686259068245,743008370688),
   (78447527,84934656),
   (1316131105145060,1424967069597696),
   (6694188971,7247757312),
   (1115697109,1207959552),
   (12186387622571,13194139533312),
   (446782759,483729408),
   (7495770852819172,8115632763568128),
   (722971725773,782757789696),
   (82258116356779,89060441849856),
   (7530955477,8153726976),
   (19062731797,20639121408),
   (208215865174699,225434243432448),
   (3427421648965,3710851743744),
   (544774,589824)]

def Call (x : ℕ) : Prop := ∃ a∈addresses, ∃ n : ℕ, x=a.1+a.2*n
def Near (p u : ℕ) : Prop := 8^p ∣ u ∨ 8^p ∣ 1+M*u
def Power (p t : ℕ) : Prop :=
  (∃ u, Near p u ∧ t=A u) ∨
  (∃ x, Call x ∧ ∃ j, j≤p+1 ∧ t=E (8^j*x))
def Ask (p d : ℕ) : Prop := ∃ t, Power p t ∧ d=B t

theorem sub (w : Power p t) : Gate t := by
  rcases w with ⟨u,_,rfl⟩|⟨x,_,j,_,rfl⟩
  · exact a_gate _
  exact e_gate _

theorem subset (h : Ask p d) : Row314RelayTwin.Ask d := by
  obtain ⟨t,a,rfl⟩:=h
  exact ⟨t,sub a,rfl⟩

theorem even_near (w : 8^p ∣ x) (k : ℕ) : 8^p ∣ k*x :=
  dvd_mul_of_dvd_right w k

theorem adjacent (i : Inv P) (H : All (Ask p) P) (n : Near p u) :
    P (1+M*u) ↔ P (2+M*u) := by
  have q : Q P (B (A u)) := H _ ⟨A u,.inl ⟨u,n,rfl⟩,rfl⟩
  have w:=(left i _).mp q
  have a:=Row314RelayLattice.to_two i (9*u)
  unfold Row314RelayLattice.AtA F at w
  unfold F at a
  rw [show 177147*(2*(9*u))=177147*(18*u) by omega,
      show 531441*(9*u)=M*u by unfold M;omega] at a
  rw [show 177147*(27*u)=M*u by unfold M;omega] at w
  exact w.symm.trans a

theorem scales (i : Inv P) (H : All (Ask p) P) (w : 8^p ∣ x) :
    (P (1+M*(2*x)) ↔ P (1+M*x)) ∧ (P (1+M*(3*x)) ↔ P (1+M*x)) := by
  have l : P (1+M*(2*x)) ↔ P (2+M*(3*x)) := by
    rw [Nat.mul_left_comm M 2,Nat.mul_left_comm M 3]
    exact contact (x:=⟨1,2⟩) (y:=⟨2,3⟩) (i:=1) (j:=0) i (by decide +kernel) (M*x)
  have r : P (2+M*(2*x)) ↔ P (1+M*x) := by
    rw [show 2+M*(2*x)=2*(1+M*x) by ring]
    exact twice i _
  have s:=(adjacent i H (.inl (even_near w 2))).trans r
  exact ⟨s,(adjacent i H (.inl (even_near w 3))).trans (l.symm.trans s)⟩

theorem scale3 (i : Inv P) (H : All (Ask p) P) (w : 8^p ∣ x) (k : ℕ) :
    P (1+M*(3^k*x)) ↔ P (1+M*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (scales i H (even_near w _)).2.trans ih

theorem one (i : Inv P) (H : All (Ask p) P) (w : 8^p ∣ x) (u : x%3=1) :
    P x ↔ P (1+M*x) := by
  have v : (4^14*x)%3=1 := by
    rw [Nat.mul_mod,show 4^14%3=1 by decide,u]
  obtain ⟨k,z,c⟩:=rotate _ v 13
  have e : 2^(2*(14+k))*x=1+M*z := by
    rw [pow_mul,show (2:ℕ)^2=4 by decide,Nat.add_comm 14 k,pow_add,Nat.mul_assoc]
    exact c
  have hit : Near p z := .inr (by rw [←e];exact even_near w _)
  apply (double_pow i (2*(14+k)) x).symm.trans
  have s : P (2^(2*(14+k))*x) ↔ P (1+2^(2*(14+k))*x) := by
    rw [e,show 1+(1+M*z)=2+M*z by omega]
    exact adjacent i H hit
  apply s.trans
  apply (pair_pow i (14+k) x).trans
  rw [pow_add,Nat.mul_assoc]
  exact scale3 i H w k

theorem high (i : Inv P) (H : All (Ask p) P) (w : 8^p ∣ x) (u : x%3≠0) :
    P x ↔ P (1+M*x) := by
  by_cases e : x%3=1
  · exact one i H w e
  exact (twice i x).symm.trans ((one i H (even_near w 2) (by omega)).trans (scales i H w).1)

theorem shift (i : Inv P) (H : All (Ask p) P) (c : Call x) (b : j≤p+2) :
    F P x ↔ F P (8^j*x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have q : Q P (B (E (8^j*x))) := H _ ⟨_,.inr ⟨x,c,j,by omega,rfl⟩,rfl⟩
    have e:=(right i _).mp q
    unfold Row314RelayLattice.AtE at e
    apply (ih (by omega)).trans
    rw [pow_succ',Nat.mul_assoc]
    apply e.trans
    have w:=exchange i (2*(8^j*x))
    rw [show 4*(2*(8^j*x))=8*(8^j*x) by omega,
      show 3*(2*(8^j*x))=6*(8^j*x) by omega] at w
    exact w.symm

theorem pay (i : Inv P) (H : All (Ask p) P) (c : Call x) (u : x%3≠0) :
    P x ↔ F P x := by
  have lift8 (j : ℕ) : P (8^j*x) ↔ P x := by
    rw [show (8:ℕ)=2^3 by decide,←pow_mul]
    exact double_pow i _ _
  have unit : 8^p*x%3≠0 := by
    rw [show (8:ℕ)=2^3 by decide,←pow_mul]
    exact Row314RelayPositive.unit_pow u _
  have e:=high i H (x:=8^p*x) (dvd_mul_right _ _) unit
  apply (lift8 p).symm.trans
  apply e.trans
  refine Iff.trans ?_ (shift i H c (le_refl (p+2))).symm
  have r:=pair_pow i 3 (177147*(8^p*x))
  unfold F
  rw [show 177147*(8^(p+2)*x)=2^(2*3)*(177147*(8^p*x)) by rw [pow_add];ring,
    show M*(8^p*x)=3^3*(177147*(8^p*x)) by unfold M;ring]
  exact r.symm

theorem arm (i : Inv P) (H : All (Ask p) P) (z : ℕ) (f g y : Form) (h : ℕ)
    (unit : f.constant%3≠0) (m : f.slope%3=0)
    (hit : (f.constant,f.slope) ∈ addresses)
    (l : Contact f g h 0) (r : Contact (Row314RelayTwin.ext f) y h 0) :
    P (value g z) ↔ P (value y z) := by
  have v : value f z%3≠0 := by
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,m]
    simpa using unit
  have e : value (Row314RelayTwin.ext f) z=1+177147*value f z := by
    simp only [value,Row314RelayTwin.ext,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have b:=contact i r z
  rw [e] at b
  have call : Call (value f z) := ⟨(f.constant,f.slope),hit,z,rfl⟩
  exact (contact i l z).symm.trans ((pay i H call v).trans b)

theorem row (i : Inv P) (H : All (Ask p) P) (t : ℕ) : Q P (B t) := by
  have p0 := arm i H t ⟨133,144⟩ ⟨25,27⟩ ⟨4417604,4782969⟩ 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨34865047,37748736⟩ ⟨4417604,4782969⟩ ⟨260854272409,282429536481⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨584938424369380,633318697598976⟩ ⟨357824791,387420489⟩ ⟨260854272409,282429536481⟩ 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨1084442421931,1174136684544⟩ ⟨357824791,387420489⟩ ⟨2347688451766,2541865828329⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨99283669,107495424⟩ ⟨490844,531441⟩ ⟨2347688451766,2541865828329⟩ 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨557840453,603979776⟩ ⟨490844,531441⟩ ⟨1073473802,1162261467⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨33888807595,36691771392⟩ ⟨1073473802,1162261467⟩ ⟨28983792575,31381059609⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨3102613,3359232⟩ ⟨163615,177147⟩ ⟨28983792575,31381059609⟩ 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨13388222677,14495514624⟩ ⟨163615,177147⟩ ⟨2347696277605,2541865828329⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨146235093559979,158329674399744⟩ ⟨1073477954,1162261467⟩ ⟨2347696277605,2541865828329⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨557842603,603979776⟩ ⟨1073477954,1162261467⟩ ⟨13252814,14348907⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨686250996757,743008370688⟩ ⟨13252814,14348907⟩ ⟨46209705096174194,50031545098999707⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨7495690887244459,8115632763568128⟩ ⟨7043088720649,7625597484987⟩ ⟨46209705096174194,50031545098999707⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨123385858226245,133590662774784⟩ ⟨28983904201,31381059609⟩ ⟨7043088720649,7625597484987⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨26148872,28311552⟩ ⟨1472539,1594323⟩ ⟨28983904201,31381059609⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p15 := arm i H t ⟨397136725,429981696⟩ ⟨1472539,1594323⟩ ⟨2347700564566,2541865828329⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p16 := arm i H t ⟨4337792068267,4696546738176⟩ ⟨28983957590,31381059609⟩ ⟨2347700564566,2541865828329⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p17 := arm i H t ⟨36558840146603,39582418599936⟩ ⟨28983957590,31381059609⟩ ⟨190163745725836,205891132094649⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p18 := arm i H t ⟨3347061781,3623878656⟩ ⟨4417613,4782969⟩ ⟨190163745725836,205891132094649⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p19 := arm i H t ⟨305000979541,330225942528⟩ ⟨4417613,4782969⟩ ⟨5134420709491715,5559060566555523⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p20 := arm i H t ⟨3331424032533163,3606947894919168⟩ ⟨2347700370140,2541865828329⟩ ⟨5134420709491715,5559060566555523⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p21 := arm i H t ⟨54838255679557,59373627899904⟩ ⟨28983955193,31381059609⟩ ⟨2347700370140,2541865828329⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p22 := arm i H t ⟨4358153,4718592⟩ ⟨54539,59049⟩ ⟨28983955193,31381059609⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p23 := arm i H t ⟨40165139797,43486543872⟩ ⟨54539,59049⟩ ⟨190165632106466,205891132094649⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p24 := arm i H t ⟨438710433622699,474989023199232⟩ ⟨28984245101,31381059609⟩ ⟨190165632106466,205891132094649⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p25 := arm i H t ⟨123387309455429,133590662774784⟩ ⟨28984245101,31381059609⟩ ⟨190165632104996,205891132094649⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p26 := arm i H t ⟨7495779049417387,8115632763568128⟩ ⟨190165632104996,205891132094649⟩ ⟨190165632104990,205891132094649⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p27 := arm i H t ⟨686259068245,743008370688⟩ ⟨13252970,14348907⟩ ⟨190165632104990,205891132094649⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p28 := arm i H t ⟨78447527,84934656⟩ ⟨13252970,14348907⟩ ⟨260858167115,282429536481⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p29 := arm i H t ⟨1316131105145060,1424967069597696⟩ ⟨1073490400,1162261467⟩ ⟨260858167115,282429536481⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p30 := arm i H t ⟨6694188971,7247757312⟩ ⟨1472552,1594323⟩ ⟨1073490400,1162261467⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p31 := arm i H t ⟨1115697109,1207959552⟩ ⟨1472552,1594323⟩ ⟨7043163866135,7625597484987⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p32 := arm i H t ⟨12186387622571,13194139533312⟩ ⟨119276599,129140163⟩ ⟨7043163866135,7625597484987⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p33 := arm i H t ⟨446782759,483729408⟩ ⟨119276599,129140163⟩ ⟨7043163857770,7625597484987⟩ 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p34 := arm i H t ⟨7495770852819172,8115632763568128⟩ ⟨86952640220,94143178827⟩ ⟨7043163857770,7625597484987⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p35 := arm i H t ⟨722971725773,782757789696⟩ ⟨1073489386,1162261467⟩ ⟨86952640220,94143178827⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p36 := arm i H t ⟨82258116356779,89060441849856⟩ ⟨1073489386,1162261467⟩ ⟨21129491573855,22876792454961⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p37 := arm i H t ⟨7530955477,8153726976⟩ ⟨39758870,43046721⟩ ⟨21129491573855,22876792454961⟩ 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p38 := arm i H t ⟨19062731797,20639121408⟩ ⟨39758870,43046721⟩ ⟨190165431605035,205891132094649⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p39 := arm i H t ⟨208215865174699,225434243432448⟩ ⟨782573792615,847288609443⟩ ⟨190165431605035,205891132094649⟩ 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p40 := arm i H t ⟨3427421648965,3710851743744⟩ ⟨9661404856,10460353203⟩ ⟨782573792615,847288609443⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p41 := arm i H t ⟨544774,589824⟩ ⟨2020,2187⟩ ⟨9661404856,10460353203⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (normal i t).mpr (p0.trans (p1.trans (p2.symm.trans (p3.trans (p4.symm.trans (p5.trans (p6.trans (p7.symm.trans (p8.trans (p9.symm.trans (p10.trans (p11.trans (p12.symm.trans (p13.symm.trans (p14.symm.trans (p15.trans (p16.symm.trans (p17.trans (p18.symm.trans (p19.trans (p20.symm.trans (p21.symm.trans (p22.symm.trans (p23.trans (p24.symm.trans (p25.trans (p26.trans (p27.symm.trans (p28.trans (p29.symm.trans (p30.symm.trans (p31.trans (p32.symm.trans (p33.trans (p34.symm.trans (p35.symm.trans (p36.trans (p37.symm.trans (p38.trans (p39.symm.trans (p40.symm.trans p41.symm)))))))))))))))))))))))))))))))))))))))))

theorem cover (p : ℕ) : Cover (Ask p) where
  sound _ h := Row314RelayTwin.cover.sound _ (subset h)
  total := by
    intro b v P i H
    obtain ⟨ys,_,gates,solve⟩:=WalletSinglePaths.cover b v.2
    apply solve P i
    intro d h
    have e : d%576=532 := (gates d h).1
    rw [show d=B (d/576) by unfold B;omega]
    exact row i H _

noncomputable abbrev rank (p : ℕ) := Row314RelayLimit.rank (Ask p)

theorem paid (i : Inv P) (v : Valid d) (no : ¬Ask p d)
    (h : Row314CommonRank.Below (rank p) P d) : Q P d :=
  Row314RelayLimit.paid (cover p) i v no h

theorem active (a : Active (rank p) d) : Need (Ask p) d :=
  Row314RelayLimit.necessary (cover p) a

theorem sparse (p : ℕ) : PairedWalk.Sparse (Need (Ask p)) :=
  Row314RelayLimit.sparse _

theorem budget (i : Inv P) (g : Power p t) :
    Row314CommonRank.Below (rank p) P (B t) ↔
      ∀ s, Power p s → s<t → Q P (B s) := by
  rw [Row314RelayLimit.budget (cover p) i (show Ask p (B t) from ⟨t,g,rfl⟩)]
  constructor
  · intro l s a v
    exact l _ ⟨s,a,rfl⟩ (by unfold B;omega)
  rintro l d ⟨s,a,rfl⟩ v
  exact l s a (by unfold B at v;omega)

theorem open_steps_iff (p : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining (Ask p) ReachesOne :=
  Row314RelayLimit.open_steps_iff (cover p)

theorem on_parameter (p : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ t, Power p t → Need (Ask p) (B t) →
      (∀ s, Power p s → s<t → Q ReachesOne (B s)) → Q ReachesOne (B t) := by
  rw [open_steps_iff p]
  constructor
  · intro h t m a b
    apply h _ a
    rintro _ ⟨s,f,rfl⟩ v
    exact b s f (by unfold B at v;omega)
  intro h d a b
  obtain ⟨t,m,rfl⟩:=a.1
  exact h t m a (fun s f v => b _ ⟨s,f,rfl⟩ (by unfold B;omega))

/-- The concrete two adjacent classes at the fourth shift. -/
theorem near4 (u : ℕ) : Near 4 u ↔ u%4096=0 ∨ u%4096=311 := by
  unfold Near M
  change 4096 ∣ u ∨ 4096 ∣ 1+4782969*u ↔ _
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  apply or_congr Iff.rfl
  constructor
  · intro e
    have v : 1+4782969*u ≡ 1+4782969*311 [MOD 4096] := e
    have hit : u ≡ 311 [MOD 4096] := Nat.ModEq.cancel_left_of_coprime
      (show Nat.gcd 4096 4782969=1 by decide +kernel) (Nat.ModEq.add_left_cancel' 1 v)
    exact hit
  intro e
  have hit : u ≡ 311 [MOD 4096] := e
  exact (hit.mul_left 4782969).add_left 1

#print axioms sub
#print axioms subset
#print axioms even_near
#print axioms adjacent
#print axioms scales
#print axioms scale3
#print axioms one
#print axioms high
#print axioms shift
#print axioms pay
#print axioms arm
#print axioms row
#print axioms cover
#print axioms paid
#print axioms active
#print axioms sparse
#print axioms budget
#print axioms open_steps_iff
#print axioms on_parameter
#print axioms near4
end CollatzConjecture.Row314RelayThin
