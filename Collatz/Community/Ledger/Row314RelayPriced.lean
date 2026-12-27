import Collatz.Community.Ledger.Row314RelayQuantified

/-!
Reprice the 42 contacts using the uniformly bounded 20-gate jumps.
Then replace the inputs to a bounded proof by their individual lists.
-/
namespace CollatzConjecture.Row314RelayPriced
open Row314CriticalTransfer (Inv)
open Row314RelayPositive (B)
open Row314RelayCenters (Ask)
open Row314RelayBounded (Pack Holds Serves D Adj)
open Row314RelayQuantified (Regular)
open Row314RelayLattice (F)
open Row314RelayInterval (Contact contact)
open Row314RelayTwin (ext normal)
open Row314RelayAway (Single)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)

set_option maxRecDepth 102400
set_option maxHeartbeats 124000000

variable {S : ℕ → Prop} {f g y : Form} {n t k : ℕ} {xs : List ℕ}

def Eqn (f g : Form) : Prop := Serves Ask (fun t P => P (value f t) ↔ P (value g t))
theorem Eqn.symm (a : Eqn f g) : Eqn g f :=
  Serves.map a (fun _ _ _ p => p.symm)
theorem Eqn.trans (a : Eqn f g) (b : Eqn g y) : Eqn f y :=
  (Serves.pair a b).map (fun _ _ _ p => p.1.trans p.2)

theorem arm (f g y : Form) (h : ℕ)
    (unit : f.constant%3≠0) (m : f.slope%3=0)
    (odd : f.constant%16≠0) (multiple : f.slope%16=0) (pos : 0< f.slope)
    (l : Contact f g h 0) (r : Contact (ext f) y h 0) : Eqn g y := by
  have p : 0< f.constant+f.slope+1 := by omega
  have lo (t : ℕ) : t+1≤(f.constant+f.slope+1)*(value f t+1) := by
    have a:=Nat.le_mul_of_pos_left t pos
    exact (show t+1≤ value f t+1 by unfold value;omega).trans
      (Nat.le_mul_of_pos_left _ p)
  have hi (t : ℕ) : value f t+1≤(f.constant+f.slope+1)*(t+1) := by
    unfold value
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.add_mul]
    omega
  unfold Eqn
  apply (Row314RelayQuantified.jump.pull (value f) p lo hi).map
  intro z P i a
  have v : Regular (value f z) := by
    constructor
    · unfold value
      rw [Nat.add_mod,Nat.mul_mod,m]
      simpa using unit
    unfold value
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,multiple]
    simpa using odd
  have e : value (ext f) z=1+177147*value f z := by
    simp only [value,ext,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have b:=contact i r z
  rw [e] at b
  exact (contact i l z).symm.trans ((a v).trans b)

theorem row : Serves Ask (fun t P => Q P (B t)) := by
  have p0 := arm ⟨133,144⟩ ⟨25,27⟩ ⟨4417604,4782969⟩ 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm ⟨34865047,37748736⟩ ⟨4417604,4782969⟩ ⟨260854272409,282429536481⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm ⟨584938424369380,633318697598976⟩ ⟨357824791,387420489⟩ ⟨260854272409,282429536481⟩ 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm ⟨1084442421931,1174136684544⟩ ⟨357824791,387420489⟩ ⟨2347688451766,2541865828329⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm ⟨99283669,107495424⟩ ⟨490844,531441⟩ ⟨2347688451766,2541865828329⟩ 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm ⟨557840453,603979776⟩ ⟨490844,531441⟩ ⟨1073473802,1162261467⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm ⟨33888807595,36691771392⟩ ⟨1073473802,1162261467⟩ ⟨28983792575,31381059609⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm ⟨3102613,3359232⟩ ⟨163615,177147⟩ ⟨28983792575,31381059609⟩ 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm ⟨13388222677,14495514624⟩ ⟨163615,177147⟩ ⟨2347696277605,2541865828329⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm ⟨146235093559979,158329674399744⟩ ⟨1073477954,1162261467⟩ ⟨2347696277605,2541865828329⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm ⟨557842603,603979776⟩ ⟨1073477954,1162261467⟩ ⟨13252814,14348907⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm ⟨686250996757,743008370688⟩ ⟨13252814,14348907⟩ ⟨46209705096174194,50031545098999707⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm ⟨7495690887244459,8115632763568128⟩ ⟨7043088720649,7625597484987⟩ ⟨46209705096174194,50031545098999707⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm ⟨123385858226245,133590662774784⟩ ⟨28983904201,31381059609⟩ ⟨7043088720649,7625597484987⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm ⟨26148872,28311552⟩ ⟨1472539,1594323⟩ ⟨28983904201,31381059609⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p15 := arm ⟨397136725,429981696⟩ ⟨1472539,1594323⟩ ⟨2347700564566,2541865828329⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p16 := arm ⟨4337792068267,4696546738176⟩ ⟨28983957590,31381059609⟩ ⟨2347700564566,2541865828329⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p17 := arm ⟨36558840146603,39582418599936⟩ ⟨28983957590,31381059609⟩ ⟨190163745725836,205891132094649⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p18 := arm ⟨3347061781,3623878656⟩ ⟨4417613,4782969⟩ ⟨190163745725836,205891132094649⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p19 := arm ⟨305000979541,330225942528⟩ ⟨4417613,4782969⟩ ⟨5134420709491715,5559060566555523⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p20 := arm ⟨3331424032533163,3606947894919168⟩ ⟨2347700370140,2541865828329⟩ ⟨5134420709491715,5559060566555523⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p21 := arm ⟨54838255679557,59373627899904⟩ ⟨28983955193,31381059609⟩ ⟨2347700370140,2541865828329⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p22 := arm ⟨4358153,4718592⟩ ⟨54539,59049⟩ ⟨28983955193,31381059609⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p23 := arm ⟨40165139797,43486543872⟩ ⟨54539,59049⟩ ⟨190165632106466,205891132094649⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p24 := arm ⟨438710433622699,474989023199232⟩ ⟨28984245101,31381059609⟩ ⟨190165632106466,205891132094649⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p25 := arm ⟨123387309455429,133590662774784⟩ ⟨28984245101,31381059609⟩ ⟨190165632104996,205891132094649⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p26 := arm ⟨7495779049417387,8115632763568128⟩ ⟨190165632104996,205891132094649⟩ ⟨190165632104990,205891132094649⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p27 := arm ⟨686259068245,743008370688⟩ ⟨13252970,14348907⟩ ⟨190165632104990,205891132094649⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p28 := arm ⟨78447527,84934656⟩ ⟨13252970,14348907⟩ ⟨260858167115,282429536481⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p29 := arm ⟨1316131105145060,1424967069597696⟩ ⟨1073490400,1162261467⟩ ⟨260858167115,282429536481⟩ 44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p30 := arm ⟨6694188971,7247757312⟩ ⟨1472552,1594323⟩ ⟨1073490400,1162261467⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p31 := arm ⟨1115697109,1207959552⟩ ⟨1472552,1594323⟩ ⟨7043163866135,7625597484987⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p32 := arm ⟨12186387622571,13194139533312⟩ ⟨119276599,129140163⟩ ⟨7043163866135,7625597484987⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p33 := arm ⟨446782759,483729408⟩ ⟨119276599,129140163⟩ ⟨7043163857770,7625597484987⟩ 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p34 := arm ⟨7495770852819172,8115632763568128⟩ ⟨86952640220,94143178827⟩ ⟨7043163857770,7625597484987⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p35 := arm ⟨722971725773,782757789696⟩ ⟨1073489386,1162261467⟩ ⟨86952640220,94143178827⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p36 := arm ⟨82258116356779,89060441849856⟩ ⟨1073489386,1162261467⟩ ⟨21129491573855,22876792454961⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p37 := arm ⟨7530955477,8153726976⟩ ⟨39758870,43046721⟩ ⟨21129491573855,22876792454961⟩ 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p38 := arm ⟨19062731797,20639121408⟩ ⟨39758870,43046721⟩ ⟨190165431605035,205891132094649⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p39 := arm ⟨208215865174699,225434243432448⟩ ⟨782573792615,847288609443⟩ ⟨190165431605035,205891132094649⟩ 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p40 := arm ⟨3427421648965,3710851743744⟩ ⟨9661404856,10460353203⟩ ⟨782573792615,847288609443⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p41 := arm ⟨544774,589824⟩ ⟨2020,2187⟩ ⟨9661404856,10460353203⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have route := (p0.trans (p1.trans (p2.symm.trans (p3.trans (p4.symm.trans (p5.trans (p6.trans (p7.symm.trans (p8.trans (p9.symm.trans (p10.trans (p11.trans (p12.symm.trans (p13.symm.trans (p14.symm.trans (p15.trans (p16.symm.trans (p17.trans (p18.symm.trans (p19.trans (p20.symm.trans (p21.symm.trans (p22.symm.trans (p23.trans (p24.symm.trans (p25.trans (p26.trans (p27.symm.trans (p28.trans (p29.symm.trans (p30.symm.trans (p31.trans (p32.symm.trans (p33.trans (p34.symm.trans (p35.symm.trans (p36.trans (p37.symm.trans (p38.trans (p39.symm.trans (p40.symm.trans p41.symm)))))))))))))))))))))))))))))))))))))))))
  exact Serves.map route (fun t P i h => (normal i t).mpr h)

theorem buy_list (n k : ℕ) (b : ∀ t, ∃ ys, Pack Ask t k ys ∧
      ∀ P : ℕ → Prop, Inv P → Holds ys P → Q P (B t))
    (a : Pack Single t n xs) :
    ∃ ys, Pack Ask t (xs.length*(577*n*k)) ys ∧
      ∀ P : ℕ → Prop, Inv P → Holds ys P → Holds xs P := by
  induction xs with
  | nil =>
    exact ⟨[],⟨by simp,by simp⟩,fun P i h d m => by simp at m⟩
  | cons x xs ih =>
    have m : Pack Single t n xs :=
      ⟨by have:=a.1;rw [List.length_cons] at this;omega,
       fun d e => a.2 d (List.mem_cons_of_mem _ e)⟩
    obtain ⟨ys,l,c⟩:=ih m
    obtain ⟨s,h,g⟩:=a.2 x (by simp)
    obtain ⟨z,rfl⟩ : ∃ z, x=B z := ⟨x/576,by unfold Single at s;unfold B;omega⟩
    obtain ⟨zs,v,q⟩:=b z
    have p : 0<577*n := by have:=a.1;rw [List.length_cons] at this;omega
    have lo : t+1 ≤ 577*n*(z+1) := by
      apply h.trans
      rw [show 577*n*(z+1)=n*(577*(z+1)) by ring]
      exact Nat.mul_le_mul_left n (by unfold B;omega)
    have hi : z+1 ≤ 577*n*(t+1) := by
      apply (show z+1≤ B z by unfold B;omega).trans
      apply g.trans
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)
    have w:=v.reindex p lo hi
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ (577*n*k)]
    refine ⟨_,w.both l,?_⟩
    intro P i f d e
    rcases List.mem_cons.mp e with rfl|e
    · exact q P i (fun d h => f _ (List.mem_append.mpr (.inl h)))
    exact c P i (fun d h => f _ (List.mem_append.mpr (.inr h))) _ e

theorem substitute {R : Row314RelayBounded.Formula}
    (a : Serves Single R) : Serves Ask R := by
  obtain ⟨n,b⟩:=a
  obtain ⟨k,m⟩:=row
  refine ⟨n*(577*n*k),fun t => ?_⟩
  obtain ⟨xs,w,z⟩:=b t
  obtain ⟨ys,h,v⟩:=buy_list n k m w
  exact ⟨ys,h.up (Nat.mul_le_mul_right _ w.1),fun P i f => z P i (v P i f)⟩

theorem first : D Ask ⟨1,9⟩ ⟨8,81⟩ :=
  substitute Row314RelayBounded.first

theorem adj : Serves Ask Adj := substitute Row314RelayBounded.single_adj

#print axioms Eqn.symm
#print axioms Eqn.trans
#print axioms arm
#print axioms row
#print axioms buy_list
#print axioms substitute
#print axioms first
#print axioms adj
end CollatzConjecture.Row314RelayPriced
