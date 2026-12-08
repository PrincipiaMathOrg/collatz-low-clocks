import Collatz.Community.Ledger.TriplingLowerFirstFourthClock
import Collatz.Community.Ledger.TriplingLowerFirstSignedGrade
import Collatz.Community.Ledger.TriplingLowerFirstMiddleGate

namespace CollatzConjecture.TriplingLowerFirstShortCofactor
open Function TriplingAffineRoute
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private affine from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate

private def reached (f : Form) (h : ℕ) : Form :=
  (shortcutStep^[h] f.1,shortcutSlope h f.1*(f.2/2^h))

private theorem link {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    (f l : Form) (i j : ℕ) (ok : 2^i∣f.2 ∧ 2^j∣l.2 ∧ reached f i=reached l j) (n : ℕ) :
    P (value f n) ↔ P (value l n) := by
  obtain ⟨df,dl,same⟩:=ok
  have fst := affine (a:=f.1) (m:=f.2) (d:=i) rfl df rfl n
  have snd := affine (a:=l.1) (m:=l.2) (d:=j) rfl dl rfl n
  change shortcutStep^[i] (value f n)=value (reached f i) n at fst
  change shortcutStep^[j] (value l n)=value (reached l j) n at snd
  rw [same] at fst
  exact (label hp fst).trans (label hp snd).symm

private def upper (f : Form) : Form := (9*f.1-1,9*f.2)

private theorem buy {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    (B f : Form) (ok : light f=true ∧ 0<f.1 ∧ f.1%9=1 ∧ f.2%9=0 ∧ f.1<B.1 ∧ f.2≤B.2)
    (n : ℕ) (below : TriplingAgreementBelowWith W P (value B n)) : P (value f n)↔P (value (upper f) n) := by
  obtain ⟨fl,p,a,s,lo,hi⟩:=ok
  have pw : 0<value f n := p.trans_le (Nat.le_add_right _ _)
  have ad : value f n%9=1 := by unfold value;rw [Nat.add_mod,Nat.mul_mod,a,s];simp
  have sm : value f n<value B n := Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right _ hi)
  have eq : value (upper f) n=9*value f n-1 := by
    dsimp only [value,upper];rw [Nat.mul_add,Nat.mul_assoc];clear * -p;omega
  rw [eq]
  exact below _ pw ad ((light_sound hw fl n).trans_lt (sm.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

private theorem terminal {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (B f : Form)
    (ok : 0<f.1 ∧ 38*f.1<B.1 ∧ 38*f.2≤B.2) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value B n)) : P (value f n)↔P 1 := by
  obtain ⟨pos,lo,hi⟩:=ok
  have lim := Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right n hi)
  have fee : 38*value f n<value B n := by dsimp only [value];linarith only [lim]
  exact TriplingInitialInterval38.initial_interval hp hw below (pos.trans_le (Nat.le_add_right _ _))
    (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))

private theorem both {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    (f : Form) (ok : f.1%2=1 ∧ f.2%2=0) (n : ℕ)
    (left : P (value ((f.1-1)/2,f.2/2) n)↔P 1)
    (right : P (value (2*f.1+1,2*f.2) n)↔P 1) : P (value f n)↔P 1 := by
  obtain ⟨od,ev⟩:=ok
  have ea : f.1=2*((f.1-1)/2)+1 := by omega
  have eb : f.2=2*(f.2/2) := by omega
  have eq : value f n=2*value ((f.1-1)/2,f.2/2) n+1 := by
    dsimp only [value];linarith only [ea,congrArg (·*n) eb]
  apply TriplingLowerFirstFourthClock.of_neighbours hp (Nat.odd_iff.mpr (by rw [eq];omega))
  · rw [eq,show (2*value ((f.1-1)/2,f.2/2) n+1-1)/2=value ((f.1-1)/2,f.2/2) n by omega]
    exact left
  · simpa only [value,Nat.mul_add,Nat.mul_assoc,Nat.add_right_comm] using right

private theorem leaf4r13 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (given : P (value (120227704135230417727112536,122521256566076175150122496) n)↔P 1)
    (below : TriplingAgreementBelowWith W P (value (5411160523541970746505235,5514387815967906273951744) n)) :
    P (value (7514231508451901107944533,7657578535379760946882656) n)↔P 1 := by
  have h0 := (link hp (41651615621410336467320678,42446192586380804716756992) (120227704135230417727112536,122521256566076175150122496) 34 7 (by decide +kernel) n).trans given
  have h1 := (buy hw (5411160523541970746505235,5514387815967906273951744) (4627957291267815163035631,4716243620708978301861888) (by decide) n below).trans h0
  have h2 := (link hp (234819734639121909623266,239299329230617529590083) (4627957291267815163035631,4716243620708978301861888) 0 36 (by decide +kernel) n).trans h1
  have h3 := terminal hp hw (5411160523541970746505235,5514387815967906273951744) (104499817468380839935,106493333123540975616) (by decide) n below
  have h4 := (link hp (939278938556487638493067,957197316922470118360332) (104499817468380839935,106493333123540975616) 0 36 (by decide +kernel) n).trans h3
  have h5 := both hp (469639469278243819246533,478598658461235059180166) (by decide) n h2 h4
  have h6 := (link hp (7514231508451901107944533,7657578535379760946882656) (469639469278243819246533,478598658461235059180166) 5 1 (by decide +kernel) n).trans h5
  exact h6

private theorem leaf5r5 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (_given : P (value (58967075852192330152051288,245042513132152350300244992) n)↔P 1)
    (below : TriplingAgreementBelowWith W P (value (2653966615558017609529363,11028775631935812547903488) n)) :
    P (value (3685442240762020634503205,15315157070759521893765312) n)↔P 1 := by
  have h0 := terminal hp hw (2653966615558017609529363,11028775631935812547903488) (3280201658023062536191,13631146639813244878848) (by decide) n below
  have h1 := (link hp (22672753860255408250158977,94218485574389148602597376) (3280201658023062536191,13631146639813244878848) 18 10 (by decide +kernel) n).trans h0
  have h2 := (buy hw (2653966615558017609529363,11028775631935812547903488) (2519194873361712027795442,10468720619376572066955264) (by decide) n below).trans h1
  have h3 := (link hp (345510210071439434484675,1435795975383705177540498) (2519194873361712027795442,10468720619376572066955264) 1 53 (by decide +kernel) n).trans h2
  have h4 := terminal hp hw (2653966615558017609529363,11028775631935812547903488) (51253150906610352127,212986666247081951232) (by decide) n below
  have h5 := (link hp (2456961493841347089668806,10210104713839681262510208) (51253150906610352127,212986666247081951232) 5 37 (by decide +kernel) n).trans h4
  have h6 := (buy hw (2653966615558017609529363,11028775631935812547903488) (2456961493841347089668806,10210104713839681262510208) (by decide) n below).symm.trans h5
  have h7 := (link hp (1382040840285757737938703,5743183901534820710161992) (22112653444572123807019253,91890942424557131362591872) 1 5 (by decide +kernel) n).trans h6
  have h8 := both hp (691020420142878868969351,2871591950767410355080996) (by decide) n h3 h7
  have h9 := (link hp (3685442240762020634503205,15315157070759521893765312) (691020420142878868969351,2871591950767410355080996) 4 0 (by decide +kernel) n).trans h8
  exact h9

private theorem leaf5r9 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (_given : P (value (150858018276749461514643160,245042513132152350300244992) n)↔P 1)
    (below : TriplingAgreementBelowWith W P (value (6789757477533947314993171,11028775631935812547903488) n)) :
    P (value (9428626142296841344665197,15315157070759521893765312) n)↔P 1 := by
  have h0 := terminal hp hw (6789757477533947314993171,11028775631935812547903488) (8391881647953029365759,13631146639813244878848) (by decide) n below
  have h1 := (link hp (6532895471000692205813752,10611548146595201179189248) (8391881647953029365759,13631146639813244878848) 26 37 (by decide +kernel) n).trans h0
  have h2 := (buy hw (6789757477533947314993171,11028775631935812547903488) (6532895471000692205813752,10611548146595201179189248) (by decide) n below).symm.trans h1
  have h3 := (link hp (58004685950651338976133074,94218485574389148602597376) (58796059239006229852323767,95503933319356810612703232) 53 34 (by decide +kernel) n).trans h2
  have h4 := (buy hw (6789757477533947314993171,11028775631935812547903488) (6444965105627926552903675,10468720619376572066955264) (by decide) n below).trans h3
  have h5 := (link hp (9428626142296841344665197,15315157070759521893765312) (6444965105627926552903675,10468720619376572066955264) 0 47 (by decide +kernel) n).trans h4
  exact h5

private theorem leaf5r25 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (_given : P (value (28336761710673286364520664,245042513132152350300244992) n)↔P 1)
    (below : TriplingAgreementBelowWith W P (value (1275369661566041041041427,11028775631935812547903488) n)) :
    P (value (1771047606917080397782541,15315157070759521893765312) n)↔P 1 := by
  have h0 := terminal hp hw (1275369661566041041041427,11028775631935812547903488) (1576308328046406926335,13631146639813244878848) (by decide) n below
  have h1 := (link hp (10895443163456764674834305,94218485574389148602597376) (1576308328046406926335,13631146639813244878848) 18 10 (by decide +kernel) n).trans h0
  have h2 := (buy hw (1275369661566041041041427,11028775631935812547903488) (1210604795939640519426034,10468720619376572066955264) (by decide) n below).trans h1
  have h3 := (link hp (1771047606917080397782541,15315157070759521893765312) (1210604795939640519426034,10468720619376572066955264) 6 53 (by decide +kernel) n).trans h2
  exact h3

private theorem leaf6r21 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (_given : P (value (181488332418268505302173784,490085026264304700600489984) n)↔P 1)
    (below : TriplingAgreementBelowWith W P (value (8168354431525923883481107,22057551263871625095806976) n)) :
    P (value (11343020776141781581385861,30630314141519043787530624) n)↔P 1 := by
  have h0 := terminal hp hw (8168354431525923883481107,22057551263871625095806976) (157746484030151327743,425973332494163902464) (by decide) n below
  have h1 := (link hp (7562013850761187720923910,20420209427679362525020416) (157746484030151327743,425973332494163902464) 5 37 (by decide +kernel) n).trans h0
  have h2 := (buy hw (8168354431525923883481107,22057551263871625095806976) (7562013850761187720923910,20420209427679362525020416) (by decide) n below).symm.trans h1
  have h3 := (link hp (11343020776141781581385861,30630314141519043787530624) (68058124656850689488315189,183781884849114262725183744) 7 8 (by decide +kernel) n).trans h2
  exact h3

private theorem leaf6r53 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (_given : P (value (426530845550420855602418776,490085026264304700600489984) n)↔P 1)
    (below : TriplingAgreementBelowWith W P (value (19197130063461736431384595,22057551263871625095806976) n)) :
    P (value (26658177846901303475151173,30630314141519043787530624) n)↔P 1 := by
  have h0 := terminal hp hw (19197130063461736431384595,22057551263871625095806976) (374521055955357759978236,430325645751496420098048) (by decide) n below
  have h1 := (link hp (749042111910715519956472,860651291502992840196096) (374521055955357759978236,430325645751496420098048) 1 0 (by decide +kernel) n).trans h0
  have h2 := (buy hw (19197130063461736431384595,22057551263871625095806976) (749042111910715519956472,860651291502992840196096) (by decide) n below).symm.trans h1
  have h3 := (link hp (624801043286749300198855,717897987691852588770249) (6741379007196439679608247,7745861623526935561764864) 0 70 (by decide +kernel) n).trans h2
  have h4 := terminal hp hw (19197130063461736431384595,22057551263871625095806976) (370733150277233278975,425973332494163902464) (by decide) n below
  have h5 := (link hp (2499204173146997200795423,2871591950767410355080996) (370733150277233278975,425973332494163902464) 0 38 (by decide +kernel) n).trans h4
  have h6 := both hp (1249602086573498600397711,1435795975383705177540498) (by decide) n h3 h5
  have h7 := (link hp (26658177846901303475151173,30630314141519043787530624) (1249602086573498600397711,1435795975383705177540498) 7 1 (by decide +kernel) n).trans h6
  exact h7

private theorem position {k z : ℕ}
    (eq : 32*z=48169959993471077672579+79766443076872509863361*k) :
    k%128=(32*(z%4)+61)%128 := by
  have L : 32*(z%4) ≡ 32*z [MOD 128] := by
    have h:=Nat.mod_add_div z 4
    have e : 32*z=32*(z%4)+128*(z/4) := by linarith only [h]
    rw [e];exact (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)).symm
  have R : 48169959993471077672579+79766443076872509863361*k ≡ 3+65*(k%128) [MOD 128] :=
    (show (48169959993471077672579:ℕ)≡3 [MOD 128] by decide).add
      ((show (79766443076872509863361:ℕ)≡65 [MOD 128] by decide).mul (Nat.mod_modEq _ _).symm)
  have hit := L.trans (eq ▸ R)
  have tab : ∀ a : Fin 4, ∀ b : Fin 128, 32*a.val ≡ 3+65*b.val [MOD 128] →
      b.val=(32*a.val+61)%128 := by decide +kernel
  exact tab ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ hit

private theorem useRow {P : ℕ→Prop} {W : ℕ→ℕ} {v k B w : ℕ}
    (phys : v=935833603+1549681956*k) (par : 2^51*v=81*B+509)
    (shape : 3^31*v=16*w+13) (pr : P (9*(3^29*v)-5)↔P 1)
    (below : TriplingAgreementBelowWith W P B) (a p : ℕ) (res : k%p=a)
    {bf wf sf : Form}
    (row : ∀ n, (P (value sf n)↔P 1) → TriplingAgreementBelowWith W P (value bf n) →
      (P (value wf n)↔P 1))
    (ok : let v₀:=935833603+1549681956*a; let dv:=1549681956*p
          2^51*v₀=81*bf.1+509 ∧ 2^51*dv=81*bf.2 ∧ 3^31*v₀=16*wf.1+13 ∧
          3^31*dv=16*wf.2 ∧ 9*3^29*v₀=sf.1+5 ∧ 9*3^29*dv=sf.2) : P w↔P 1 := by
  let n:=k/p
  have kn : k=a+p*n := by dsimp [n];rw [←res];exact (Nat.mod_add_div k p).symm
  have vk : v=(935833603+1549681956*a)+(1549681956*p)*n := by rw [phys,kn];ring
  obtain ⟨b0,bd,w0,wd,s0,sd⟩:=ok
  have be : B=value bf n := by unfold value;linarith only [par,vk,b0,congrArg (·*n) bd]
  have we : w=value wf n := by unfold value;linarith only [shape,vk,w0,congrArg (·*n) wd]
  have se : 9*(3^29*v)-5=value sf n := by
    change 9*(3^29*v)-5=sf.1+sf.2*n
    have e : 9*(3^29*v)=sf.1+sf.2*n+5 := by linarith only [vk,s0,congrArg (·*n) sd]
    rw [e,Nat.add_sub_cancel]
  rw [be] at below;rw [se] at pr; rw [we]
  exact row n pr below

private theorem gradeTwin {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {x h b : ℕ} (fac : x=2^h*b) (pos : 0<b) (phase : (3^h*b)%4=3) :
    P (x-1)↔P (2*x-1) := by
  have f : 2*x=2^(h+1)*b := by rw [fac,pow_succ'];ring
  have l := label hp (adaptive_odd_shift h b pos)
  have r := label hp (adaptive_odd_shift (h+1) b pos)
  rw [←fac] at l;rw [←f,pow_succ',Nat.mul_assoc] at r
  exact l.trans ((adaptive_free_phase hp phase).trans r.symm)

private theorem adjacent {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {c : ℕ} (cp : 0<c) (fund : P (4*c-1)↔P 1) :
    (P (8*c-1)↔P 1) ↔ (∀ h b : ℕ, c=2^h*b → Odd b → (3^h*b)%4=1 → (P (16*c-1)↔P 1)) := by
  have next {h b} (fac : c=2^h*b) (bp : 0<b) (p : (3^h*b)%4=1) : P (8*c-1)↔P (16*c-1) := by
    have e : 8*c=2^(h+3)*b := by rw [fac,pow_add];ring
    have t : (3^(h+3)*b)%4=3 := by
      rw [pow_add,show 3^h*3^3*b=27*(3^h*b) by ring,Nat.mul_mod,p]
    simpa only [←Nat.mul_assoc,Nat.reduceMul] using gradeTwin hp e bp t
  refine ⟨fun paid h b f o p=>(next f o.pos p).symm.trans paid,?_⟩
  intro rest
  obtain ⟨h,b,fac,odd⟩:=adaptive_exists_odd_part c cp
  by_cases p : (3^h*b)%4=1
  · exact (next fac odd.pos p).trans (rest h b fac odd p)
  · have o:=Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul odd : Odd (3^h*b))
    have q : (3^h*b)%4=3 := by clear * -p o;omega
    have e : 4*c=2^(h+2)*b := by rw [fac,pow_add];ring
    have t : (3^(h+2)*b)%4=3 := by
      rw [pow_add,show 3^h*3^2*b=9*(3^h*b) by ring,Nat.mul_mod,q]
    have g := gradeTwin hp e odd.pos t
    change P (4*c-1)↔P (2*(4*c)-1) at g
    rw [←Nat.mul_assoc] at g
    exact g.symm.trans fund

/-- On the hard first-valuation row the remaining original comparison reduces to
tripling the paid scalar 1+4z, with z=1 modulo four and the stated odd-part phase. -/
theorem residual {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w z : ℕ}
    (phys : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*z))
    (below : TriplingAgreementBelowWith W P B) :
    let c:=(3*z+1)/4
    ((P w↔P 1) ↔ (∀ h b : ℕ, z%4=1 → c=2^h*b → Odd b → (3^h*b)%4=1 →
      (P (3*(1+4*z))↔P (1+4*z)))) ∧
    (z%4=1 → (P (1+4*z)↔P 1) ∧ (P c↔P 1) ∧ (P (4*c-1)↔P 1) ∧ 512*c=3^31*v+35 ∧ c%2187=235) := by
  let c:=(3*z+1)/4
  have dv : 2^51*v=81*B+509 := by linarith only [par]
  have dw : 3^31*v=16*w+13 := by linarith only [inner,second]
  have p := position (k:=k) (z:=z) (by linarith only [phys,inner,second,hard])
  by_cases last : z%4=1
  · rw [last] at p
    change k%128=93 at p
    let n:=k/128
    have kk : k=93+128*n := by dsimp only [n];rw [←p];exact (Nat.mod_add_div _ _).symm
    have cv : 4*c=3*z+1 := by dsimp only [c];clear * -last;omega
    have cc : c=value (174994902331467527225746,239299329230617529590083) n := by
      unfold value;linarith only [cv,phys,kk,hard,inner,second]
    have wb : w=value (5599836874606960871223869,7657578535379760946882656) n := by
      unfold value;linarith only [phys,kk,hard,inner,second]
    have L : 8*c-1=value (1399959218651740217805967,1914394633844940236720664) n := by
      rw [cc];unfold value;clear * -n;omega
    have bc : B=value (4032563569549994178017299,5514387815967906273951744) n := by
      unfold value;linarith only [phys,kk,par]
    have gate := link hp (5599836874606960871223869,7657578535379760946882656)
      (1399959218651740217805967,1914394633844940236720664) 3 1 (by decide +kernel) n
    rw [←wb,←L] at gate
    have hit := link hp (174994902331467527225746,239299329230617529590083)
      (84011741032291545375359,114883079499331380707328) 0 56 (by decide +kernel) n
    rw [←cc] at hit;rw [bc] at below
    have paid := hit.trans (terminal hp hw _ _ (by decide) n below)
    have cform : 512*c=3^31*v+35 := by linarith only [cv,dw,hard]
    have tr : c%2187=235 := by rw [cc];unfold value; rw [Nat.add_mod,Nat.mul_mod];norm_num
    have e4 : 4*c-1=value (699979609325870108902983,957197316922470118360332) n := by
      rw [cc];dsimp only [value];clear * -n;omega
    have eT : 1+4*z=value (933306145767826811870645,1276263089229960157813776) n := by
      dsimp only [value];linarith only [phys,kk,hard,inner,second]
    have ll := link hp (699979609325870108902983,957197316922470118360332)
      (3827784950783783536164850,5234360309688286033477632) 1 51 (by decide +kernel) n
    have ask := buy hw (4032563569549994178017299,5514387815967906273951744)
      (3827784950783783536164850,5234360309688286033477632) (by decide) n below
    have rr := link hp (34450064557054051825483649,47109242787194574301298688)
      (19936379951998872584191,27262293279626489757696) 52 46 (by decide +kernel) n
    have lowerFee := terminal hp hw _ (19936379951998872584191,27262293279626489757696) (by decide) n below
    rw [←e4] at ll
    have lower := ll.trans (ask.trans (rr.trans lowerFee))
    have tl := link hp (933306145767826811870645,1276263089229960157813776)
      (77876484187495596031,106493333123540975616) 0 34 (by decide +kernel) n
    rw [←eT] at tl
    have tPaid := tl.trans (terminal hp hw _ _ (by decide) n below)
    have cp : 0<c := by rw [cc];exact (show 0<174994902331467527225746 by decide).trans_le (Nat.le_add_right _ _)
    have route:=adjacent hp cp lower
    have top : 16*c-1=3*(1+4*z) := by clear * -cv;omega
    rw [top] at route
    refine ⟨⟨?_,?_⟩,fun _=>⟨tPaid,paid,lower,cform,tr⟩⟩
    · intro wh h b _ fb od ph
      exact (route.mp (gate.symm.trans wh) h b fb od ph).trans tPaid.symm
    · intro wh
      exact gate.trans (route.mpr (fun h b f o p=>(wh h b last f o p).trans tPaid))
  · have funded := TriplingLowerFirstSignedGrade.paid hp hw (u:=v)
      (by rw [phys,Nat.add_mod,Nat.mul_mod];norm_num) par below
    have split : k%128=125 ∨ k%256=61 ∨ k%256=157 ∨ k%256=29 ∨ k%512=189 ∨ k%512=445 := by
      clear * -last p
      omega
    have ans : P w↔P 1 := by
      rcases split with h|h|h|h|h|h
      · exact useRow phys dv dw funded below 125 128 h (leaf4r13 hp hw) (by decide)
      · exact useRow phys dv dw funded below 61 256 h (leaf5r5 hp hw) (by decide)
      · exact useRow phys dv dw funded below 157 256 h (leaf5r9 hp hw) (by decide)
      · exact useRow phys dv dw funded below 29 256 h (leaf5r25 hp hw) (by decide)
      · exact useRow phys dv dw funded below 189 512 h (leaf6r21 hp hw) (by decide)
      · exact useRow phys dv dw funded below 445 512 h (leaf6r53 hp hw) (by decide)
    exact ⟨⟨fun _ _ _ h=>False.elim (last h),fun _=>ans⟩,fun h=>False.elim (last h)⟩

end CollatzConjecture.TriplingLowerFirstShortCofactor
#print axioms CollatzConjecture.TriplingLowerFirstShortCofactor.residual
