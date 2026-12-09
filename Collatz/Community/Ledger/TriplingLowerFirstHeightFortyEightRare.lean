import Collatz.Community.Ledger.TriplingLowerFirstHeightFortyEightTwoBranches

/-! Finite heights and the remaining odd-part phase on the second height-forty-eight branch. -/

namespace CollatzConjecture.TriplingLowerFirstHeightFortyEightRare
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
open private physicalResidue from Collatz.Community.Ledger.TriplingLowerFirstHeightFortyEightTwoBranches

private theorem half {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (phase : (3^48*u)%4=3) (below : TriplingAgreementBelowWith W P B) : P (2^47*u-1)↔P 1 := by
  have up : 0<u := by
    by_contra! zero
    have uu : u=0 := Nat.eq_zero_of_le_zero zero
    simp [uu] at phase
  have sign : (3^46*u)%4=3 := by rw [Nat.mul_mod] at phase ⊢;norm_num at phase ⊢;exact phase
  have prior:=TriplingInitialInterval38.initial_interval hp hw below (n:=2^46*u-1)
    (by clear * -up;omega) ((show 38*(2^46*u-1)<B by
      have lo:=Nat.sub_le (2^46*u) 1
      linarith only [par,axis,fac,lo,up]).trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have lo:=label hp (adaptive_odd_shift 46 u up)
  have hi:=label hp (adaptive_odd_shift 47 u up)
  have free:=adaptive_free_phase hp sign
  rw [show 3*(3^46*u)=3^47*u by ring] at free
  exact hi.trans (free.symm.trans (lo.symm.trans prior))

private theorem lower81 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (480467360245952359,1641562064176545792) n) ↔ P (value (810788670415044607,2770135983297921024) n) :=
  join hp (480467360245952359,1641562064176545792) (810788670415044607,2770135983297921024) 4 0 (by decide) n

private theorem upper81 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (4324206242213571230,14774058577588912128) n) ↔ P (value (2052308821988081659,7011906707722862592) n) :=
  join hp (4324206242213571230,14774058577588912128) (2052308821988081659,7011906707722862592) 9 0 (by decide) n

private theorem donor81 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (phase : (3^48*u)%4=3) (below : TriplingAgreementBelowWith W P B) : P (81*2^42*u-5)↔P 1 := by
  have crt : 2^64*u+938=19683*(3^27*v+1) := by linarith only [axis,fac]
  have ur : u%19683=5761 := residue (r:=5761) (by decide) crt (by decide)
  let n:=u/19683
  have ue : u=5761+19683*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have raw:=light_sound hw (c:=(480467360245952359,1641562064176545792)) (by decide) n
  let g:=value (480467360245952359,1641562064176545792) n
  have small : g<B := by dsimp only [g,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have edge:=below g (by dsimp [g,value];positivity) (by dsimp [g,value];rw [Nat.add_mod,Nat.mul_mod];norm_num)
    (raw.trans_lt (small.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have qq : 9*g-1=value (4324206242213571230,14774058577588912128) n := by apply Nat.sub_eq_of_eq_add;dsimp only [g,value];ring
  have ll : 2^47*u-1=value (810788670415044607,2770135983297921024) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ue]
  have hh : 81*2^42*u-5=value (2052308821988081659,7011906707722862592) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ue]
  rw [qq] at edge
  rw [hh]
  have paid:=half hp hw par axis fac phase below
  rw [ll] at paid
  exact (upper81 hp n).symm.trans (edge.symm.trans ((lower81 hp n).trans paid))

private theorem lower243 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (5124985175956825162,17509995351216488448) n) ↔ P (value (810788670415044607,2770135983297921024) n) :=
  join hp (5124985175956825162,17509995351216488448) (810788670415044607,2770135983297921024) 9 0 (by decide) n

private theorem upper243 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (46124866583611426457,157589958160948396032) n) ↔ P (value (6156926465964244975,21035720123168587776) n) :=
  join hp (46124866583611426457,157589958160948396032) (6156926465964244975,21035720123168587776) 14 0 (by decide) n

private theorem donor243 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (phase : (3^48*u)%4=3) (below : TriplingAgreementBelowWith W P B) : P (243*2^42*u-17)↔P 1 := by
  have crt : 2^64*u+938=19683*(3^27*v+1) := by linarith only [axis,fac]
  have ur : u%19683=5761 := residue (r:=5761) (by decide) crt (by decide)
  let n:=u/19683
  have ue : u=5761+19683*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have raw:=light_sound hw (c:=(5124985175956825162,17509995351216488448)) (by decide) n
  let g:=value (5124985175956825162,17509995351216488448) n
  have small : g<B := by dsimp only [g,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have edge:=below g (by dsimp [g,value];positivity) (by dsimp [g,value];rw [Nat.add_mod,Nat.mul_mod];norm_num)
    (raw.trans_lt (small.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have qq : 9*g-1=value (46124866583611426457,157589958160948396032) n := by apply Nat.sub_eq_of_eq_add;dsimp only [g,value];ring
  have ll : 2^47*u-1=value (810788670415044607,2770135983297921024) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ue]
  have hh : 243*2^42*u-17=value (6156926465964244975,21035720123168587776) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ue]
  rw [qq] at edge
  rw [hh]
  have paid:=half hp hw par axis fac phase below
  rw [ll] at paid
  exact (upper243 hp n).symm.trans (edge.symm.trans ((lower243 hp n).trans paid))

private theorem nativeTracebig17 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (19327482320846801216897578477459341295,26916866914644546426302092970676977664) n) ↔ P (value (2620572213661021632307681608015528149,3649600726280146254718103955713167842) n) :=
  join hp (19327482320846801216897578477459341295,26916866914644546426302092970676977664) (2620572213661021632307681608015528149,3649600726280146254718103955713167842) 117 0 (by decide) n

private theorem nativeTraced81 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (629043564233356090019906985098477563,876052122097662955869886609920884736) n) ↔ P (value (1310286106830510816153840804007764074,1824800363140073127359051977856583921) n) :=
  join hp (629043564233356090019906985098477563,876052122097662955869886609920884736) (1310286106830510816153840804007764074,1824800363140073127359051977856583921) 56 0 (by decide) n

private theorem native {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {v u D : ℕ}
    (uv : 2^64*u=3^36*v+18745) (dv : 1024*D=3^39*u+2431)
    (res : D%16=0) : (P (81*(2^40*v)-17)↔P (3*(D/8)-1)) ∧ (P (81*2^42*u-5)↔P (3*(D/16)-1)) := by
  have line : 2^74*D=3^75*v+120809181186528630103411 := by linarith only [uv,dv]
  have vr : v%302231454903657293676544=217015342832346967816727 := physicalResidue line res (by decide) (by decide) (by decide) (by decide)
  let n:=v/302231454903657293676544
  have ve : v=217015342832346967816727+302231454903657293676544*n := by rw [←vr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have ebig17 : 81*(2^40*v)-17=value (19327482320846801216897578477459341295,26916866914644546426302092970676977664) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv]
  have facupper : D=6988192569762724352820484288041408400+9732268603413723345914943881901780912*n := by linarith only [ve,line]
  have eupper : 3*(D/8)-1=value (2620572213661021632307681608015528149,3649600726280146254718103955713167842) n := by dsimp only [value];rw [facupper];clear * -n;omega
  have ed81 : 81*2^42*u-5=value (629043564233356090019906985098477563,876052122097662955869886609920884736) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv]
  have faclower : D=6988192569762724352820484288041408400+9732268603413723345914943881901780912*n := by linarith only [ve,line]
  have elower : 3*(D/16)-1=value (1310286106830510816153840804007764074,1824800363140073127359051977856583921) n := by dsimp only [value];rw [faclower];clear * -n;omega
  rw [ebig17,eupper,ed81,elower]
  exact ⟨nativeTracebig17 hp n,nativeTraced81 hp n⟩

set_option maxRecDepth 4096 in
private theorem highTracehi {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (7533690822074261301904542079582943128721143593096666474212615,7934156367229056327964260831322911337880610526896781736804352) n) ↔ P (value (3016878996803541772570538365731426383516810492816603316486127,3177246089196157139146332721820655596181316263853136289988608) n) :=
  join hp (7533690822074261301904542079582943128721143593096666474212615,7934156367229056327964260831322911337880610526896781736804352) (3016878996803541772570538365731426383516810492816603316486127,3177246089196157139146332721820655596181316263853136289988608) 150 136 (by decide) n

private theorem high {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {v c u D : ℕ}
    (cv : 512*c=3^31*v+35) (uv : 2^64*u=3^36*v+18745) (dv : 1024*D=3^39*u+2431)
    (res : D%19342813113834066795298816=0) : (P (18*c-1)↔P (243*2^42*u-17)) := by
  have line : 2^74*D=3^75*v+120809181186528630103411 := by linarith only [uv,dv]
  have vr : v%365375409332725729550921208179070754913983135744=346933591991068316679302127949975906941298522647 := physicalResidue line res (by decide) (by decide) (by decide) (by decide)
  let n:=v/365375409332725729550921208179070754913983135744
  have ve : v=346933591991068316679302127949975906941298522647+365375409332725729550921208179070754913983135744*n := by rw [←vr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have ehi : 18*c-1=value (7533690822074261301904542079582943128721143593096666474212615,7934156367229056327964260831322911337880610526896781736804352) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv,cv]
  have ed243 : 243*2^42*u-17=value (3016878996803541772570538365731426383516810492816603316486127,3177246089196157139146332721820655596181316263853136289988608) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv,cv]
  rw [ehi,ed243]
  exact highTracehi hp n

set_option maxRecDepth 4096 in
private theorem sixtyTwoTracehi {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (6278948614590866396722792926150616556609461575634775303,7566601149777466133083592253992949808006868864914685952) n) ↔ P (value (6278948614590866396722792926150616556609461575634775299,7566601149777466133083592253992949808006868864914685952) n) :=
  join hp (6278948614590866396722792926150616556609461575634775303,7566601149777466133083592253992949808006868864914685952) (6278948614590866396722792926150616556609461575634775299,7566601149777466133083592253992949808006868864914685952) 130 130 (by decide) n

private theorem sixtyTwo {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {v c u D : ℕ}
    (cv : 512*c=3^31*v+35) (uv : 2^64*u=3^36*v+18745) (dv : 1024*D=3^39*u+2431)
    (res : D%18446744073709551616=13835058055282163712) : (P (18*c-1)↔P (18*c-5)) := by
  have line : 2^74*D=3^75*v+120809181186528630103411 := by linarith only [uv,dv]
  have vr : v%348449143727040986586495598010130648530944=289151525890144704432415088829264126261783 := physicalResidue line res (by decide) (by decide) (by decide) (by decide)
  let n:=v/348449143727040986586495598010130648530944
  have ve : v=289151525890144704432415088829264126261783+348449143727040986586495598010130648530944*n := by rw [←vr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have ehi : 18*c-1=value (6278948614590866396722792926150616556609461575634775303,7566601149777466133083592253992949808006868864914685952) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv,cv]
  have elo : 18*c-5=value (6278948614590866396722792926150616556609461575634775299,7566601149777466133083592253992949808006868864914685952) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv,cv]
  rw [ehi,elo]
  exact sixtyTwoTracehi hp n

set_option maxRecDepth 4096 in
private theorem sixtyFourTracehi {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (27087101776478898262702671624631228528628350954150161671,30266404599109864532334369015971799232027475459658743808) n) ↔ P (value (27087101776478898262702671624631228528628350954150161667,30266404599109864532334369015971799232027475459658743808) n) :=
  join hp (27087101776478898262702671624631228528628350954150161671,30266404599109864532334369015971799232027475459658743808) (27087101776478898262702671624631228528628350954150161667,30266404599109864532334369015971799232027475459658743808) 131 131 (by decide) n

private theorem sixtyFour {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {v c u D : ℕ}
    (cv : 512*c=3^31*v+35) (uv : 2^64*u=3^36*v+18745) (dv : 1024*D=3^39*u+2431)
    (res : D%73786976294838206464=55340232221128654848) : (P (18*c-1)↔P (18*c-5)) := by
  have line : 2^74*D=3^75*v+120809181186528630103411 := by linarith only [uv,dv]
  have vr : v%1393796574908163946345982392040522594123776=1247386671139507417545277983357123409721879 := physicalResidue line res (by decide) (by decide) (by decide) (by decide)
  let n:=v/1393796574908163946345982392040522594123776
  have ve : v=1247386671139507417545277983357123409721879+1393796574908163946345982392040522594123776*n := by rw [←vr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have ehi : 18*c-1=value (27087101776478898262702671624631228528628350954150161671,30266404599109864532334369015971799232027475459658743808) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv,cv]
  have elo : 18*c-5=value (27087101776478898262702671624631228528628350954150161667,30266404599109864532334369015971799232027475459658743808) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv,cv]
  rw [ehi,elo]
  exact sixtyFourTracehi hp n

set_option maxRecDepth 4096 in
private theorem eightyOneTracehi {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (2574843092556101096926879060006123542545762013786177888709895,3967078183614528163982130415661455668940305263448390868402176) n) ↔ P (value (1031100191055943560604080414593516635903487827908393135243247,1588623044598078569573166360910327798090658131926568144994304) n) :=
  join hp (2574843092556101096926879060006123542545762013786177888709895,3967078183614528163982130415661455668940305263448390868402176) (1031100191055943560604080414593516635903487827908393135243247,1588623044598078569573166360910327798090658131926568144994304) 149 135 (by decide) n

private theorem eightyOne {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {v c u D : ℕ}
    (cv : 512*c=3^31*v+35) (uv : 2^64*u=3^36*v+18745) (dv : 1024*D=3^39*u+2431)
    (res : D%9671406556917033397649408=2417851639229258349412352) : (P (18*c-1)↔P (243*2^42*u-17)) := by
  have line : 2^74*D=3^75*v+120809181186528630103411 := by linarith only [uv,dv]
  have vr : v%182687704666362864775460604089535377456991567872=118573961158114735709976372838056685120059062807 := physicalResidue line res (by decide) (by decide) (by decide) (by decide)
  let n:=v/182687704666362864775460604089535377456991567872
  have ve : v=118573961158114735709976372838056685120059062807+182687704666362864775460604089535377456991567872*n := by rw [←vr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have ehi : 18*c-1=value (2574843092556101096926879060006123542545762013786177888709895,3967078183614528163982130415661455668940305263448390868402176) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv,cv]
  have ed243 : 243*2^42*u-17=value (1031100191055943560604080414593516635903487827908393135243247,1588623044598078569573166360910327798090658131926568144994304) n := by apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ve,uv,cv]
  rw [ehi,ed243]
  exact eightyOneTracehi hp n

private theorem soft {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {D H n : ℕ} (fac : D=2^(H+4)*n) (op : 0<n)
    (phase : (3^(H+1)*n)%4=3) : P (3*(D/8)-1)↔P (3*(D/16)-1) := by
  have a : D/8=2^(H+1)*n := by
    rw [show D=2^(H+1)*n*8 by rw [fac,show H+4=H+1+3 by rfl,pow_add];ring];simp
  have b : D/16=2^H*n := by
    rw [show D=2^H*n*16 by rw [fac,pow_add];ring];simp
  have l:=label hp (adaptive_odd_shift (H+1) (3*n) (by positivity))
  have r:=label hp (adaptive_odd_shift H (3*n) (by positivity))
  rw [a,b,show 3*(2^(H+1)*n)=2^(H+1)*(3*n) by ring,show 3*(2^H*n)=2^H*(3*n) by ring]
  have free:=adaptive_free_phase hp phase
  rw [show 3^(H+1)*n=3^H*(3*n) by rw [pow_succ];ring] at free
  rw [show 3*(3^H*(3*n))=3^(H+1)*(3*n) by rw [pow_succ];ring] at free
  exact l.trans (free.symm.trans r.symm)

/-- On the second height-forty-eight branch, only a finite range of dyadic
heights and one odd-part phase can still require the original comparison. -/
theorem reduced {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c Y u b D : ℕ}
    (phy : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (phase : (3^48*u)%4=3) (coord : 1024*b=3^34*u+69) (shape : D+14=243*b)
    (div : 2^41∣D) (below : TriplingAgreementBelowWith W P B) :
    (P B↔P (9*B-1)) ↔ ∀ H n : ℕ, D=2^H*n → Odd n →
      41≤H → H<84 → H≠62 → H≠64 → H≠81 → (3^(H-3)*n)%4=1 → (P (D-2)↔P 1) := by
  have uv : 2^64*u=3^36*v+18745 := by linarith only [axis,fac]
  have dv : 1024*D=3^39*u+2431 := by linarith only [shape,coord]
  have old:=TriplingLowerFirstHeightFortyEightTwoBranches.reduced hp hw phy par cv axis fac phase below
  have eq : (P B↔P (9*B-1))↔(P (D-2)↔P 1) := by
    have sub : 243*b-14=D := by rw [←shape];clear * -D;omega
    have sub' : 243*b-16=D-2 := by rw [←shape];clear * -D;omega
    constructor
    · intro h;have ht:=old.mp h b coord (Or.inr (by rwa [sub]));rwa [sub'] at ht
    · intro h;apply old.mpr;intro bp cp _
      have same : bp=b := by linarith only [cp,coord]
      rwa [same,sub']
  constructor
  · intro ok _ _ _ _ _ _ _ _ _ _;exact eq.mp ok
  · intro needed
    obtain ⟨t,dt⟩:=div
    have tp : 0<t := by
      apply Nat.pos_of_ne_zero
      intro ht
      have dz : D=0 := by simpa [ht] using dt
      simp [dz] at dv
    obtain ⟨j,n,tm,odd⟩:=adaptive_exists_odd_part t tp
    let H:=j+41
    have direct : D=2^H*n := by rw [dt,tm];dsimp only [H];rw [pow_add];ring
    have hmin : 41≤H := by dsimp only [H];clear * -j;omega
    have funding:=TriplingLowerFirstSmallGap.transfer hp hw phy par cv below
    obtain ⟨_,_,lo,_,_,base⟩:=funding
    have fromHigh (hi : P (18*c-1)↔P 1) : P B↔P (9*B-1) := base.mpr (lo.trans hi.symm)
    have d243:=donor243 hp hw par axis fac phase below
    by_cases tail : 84≤H
    · have res : D%2^84=0 := by
        apply Nat.mod_eq_zero_of_dvd;rw [direct];exact dvd_trans (Nat.pow_dvd_pow 2 tail) (dvd_mul_right _ _)
      exact fromHigh ((high hp cv uv dv res).trans d243)
    by_cases one : (3^(H-3)*n)%4=1
    · have om:=Nat.odd_iff.mp odd
      have n62 (he : H=62) : n%4=3 := by rw [he,Nat.mul_mod] at one;norm_num at one;clear * -one om;omega
      have n64 (he : H=64) : n%4=3 := by rw [he,Nat.mul_mod] at one;norm_num at one;clear * -one om;omega
      have n81 (he : H=81) : n%4=1 := by rw [he,Nat.mul_mod] at one;norm_num at one;clear * -one om;omega
      have modulo (k r : ℕ) (e : H=k) (nr : n%4=r) : D%(2^k*4)=2^k*r := by
        rw [direct,e,Nat.mul_mod_mul_left,nr]
      by_cases e : H=62
      · exact fromHigh ((sixtyTwo hp cv uv dv (modulo 62 3 e (n62 e))).trans lo)
      by_cases f : H=64
      · exact fromHigh ((sixtyFour hp cv uv dv (modulo 64 3 f (n64 f))).trans lo)
      by_cases g : H=81
      · exact fromHigh ((eightyOne hp cv uv dv (modulo 81 1 g (n81 g))).trans d243)
      exact eq.mpr (needed H n direct odd hmin (Nat.lt_of_not_ge tail) e f g one)
    · have softPhase : (3^(H-3)*n)%4=3 := by
        have oo : Odd (3^(H-3)) := (by decide : Odd (3:ℕ)).pow
        have o:=Nat.odd_iff.mp (oo.mul odd)
        clear * -o one;omega
      have df : D=2^((j+37)+4)*n := direct
      have f' : (3^((j+37)+1)*n)%4=3 := softPhase
      have res : D%16=0 := by
        apply Nat.mod_eq_zero_of_dvd;rw [dt];exact dvd_trans (by decide : 16∣2^41) (dvd_mul_right _ _)
      obtain ⟨a,back⟩:=native hp uv dv res
      have paid:=(a.trans (soft hp df odd.pos f')).trans (back.symm.trans (donor81 hp hw par axis fac phase below))
      have tr : (2^40*v)%729=1 := by
        rw [phy,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
      exact (geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) par (le_refl B) below).mpr paid

#print axioms reduced
end CollatzConjecture.TriplingLowerFirstHeightFortyEightRare
