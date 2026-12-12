import Collatz.Community.Ledger.CommonRankParentTail
namespace CollatzConjecture.SeparatePilotLifts
open Function CommonRankParentTail
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000

def centre (m : ℕ) := 4*(2^m+1)/3
def parent (m J z : ℕ) := 2^J*z-centre m
def Location (B : ℕ) : Prop := ∃ i, B=244+288*i ∧ i%4=3 ∧ (56+72*i)%32=16

private theorem locate {D d r z : ℕ} (cof : z%9=r) (base : D*r=d+244+288*((D*r-d-244)/288))
    (inc : D*9=288*(D/32)) (phase : ((D*r-d-244)/288)%4=3) (stride : (D/32)%4=0) :
    Location (D*z-d) := by
  let i:=(D*r-d-244)/288
  let q:=z/9
  let t:=D/32
  have form : z=r+9*q := by dsimp [q];omega
  have out : D*z-d=244+288*(i+t*q) := by
    have full : D*z=d+244+288*(i+t*q) := by
      calc D*z = D*r+(D*9)*q := by rw [form];ring
           _ = _ := by rw [base,inc];change (d+244+288*i)+288*t*q=d+244+288*(i+t*q);ring
    omega
  have phase' : i%4=3 := phase
  have stride' : t%4=0 := stride
  have md : (i+t*q)%4=3 := by rw [Nat.add_mod,Nat.mul_mod,stride',zero_mul,Nat.zero_mod,phase']
  exact ⟨i+t*q,out,md,by omega⟩

private theorem lift {m J j p y z : ℕ} (fits : centre m < 2^J) (lo : j ≤ J) (positive : 0<z)
    (step : shortcutStep^[j] (2^J-centre m)=y)
    (slope : shortcutSlope j (2^J-centre m)=p) :
    shortcutStep^[j] (parent m J z)=y+p*2^(J-j)*(z-1) := by
  have room:=Nat.two_pow_pos J
  have add : parent m J z=(2^J-centre m)+2^J*(z-1) := by
    have eq : 2^J*z=2^J*(z-1)+2^J := by
      calc _ = 2^J*((z-1)+1) := congrArg (fun u : ℕ => 2^J*u) (by omega)
           _ = _ := by ring
    unfold parent;omega
  have pw : (2:ℕ)^j*2^(J-j)=2^J := by rw [←pow_add,Nat.add_sub_of_le lo]
  have resh : parent m J z=(2^J-centre m)+2^j*(2^(J-j)*(z-1)) := by rw [←Nat.mul_assoc,pw,add]
  rw [resh,shortcutIterate_add_pow,step,slope];ring

private theorem lift_upper {m J p y z : ℕ} (fits : centre m < 2^J) (positive : 0<z)
    (step : shortcutStep^[J] (9*(2^J-centre m)-1)=y)
    (slope : shortcutSlope J (9*(2^J-centre m)-1)=p) :
    shortcutStep^[J] (9*parent m J z-1)=y+9*p*(z-1) := by
  let D:=2^J
  have ds : 0<D := Nat.two_pow_pos _
  have bound : centre m <D := fits
  have f : D*z=D*(z-1)+D := by
    calc _ = D*((z-1)+1) := congrArg (fun u : ℕ => D*u) (by omega)
         _ = _ := by ring
  have g : D*(9*(z-1))=9*(D*(z-1)) := by ring
  have actual : 9*parent m J z-1=(9*(2^J-centre m)-1)+2^J*(9*(z-1)) := by
    change 9*(D*z-centre m)-1=9*(D-centre m)-1+D*(9*(z-1))
    rw [f,g];omega
  rw [actual,shortcutIterate_add_pow,step,slope];ring

private theorem cycle (n : ℕ) : 2^n%9=2^(n%6)%9 := by
  have periodic (q r : ℕ) : 2^(r+6*q)%9=2^r%9 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r+6*(q+1)=(r+6*q)+6 by omega,pow_add,Nat.mul_mod,ih]
      change ((2^r%9)*1)%9=2^r%9
      simp
  exact (show 2^n%9=2^(n%6+6*(n/6))%9 from congrArg (fun e : ℕ => 2^e%9) (by omega)).trans (periodic _ _)

def Receipt (m J L z : ℕ) : Prop :=
    let B:=parent m J z
    (0<shortcutStep^[L] B ∧ budget*shortcutStep^[L] B ≤ 81000*B) ∧
    (0<shortcutStep^[J] (9*B-1) ∧ budget*shortcutStep^[J] (9*B-1) ≤ 81000*B)

theorem location105 {z : ℕ} (res : z%9=4) : Location (parent 105 740 z) :=
  locate res (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row105_iff {z : ℕ} (positive : 0<z) :
    (parent 105 740 z)%288=244 ↔ z%9=4 := by
  constructor
  · intro place
    have big : centre 105 ≤ 2^740 := by decide +kernel
    have sz:=Nat.le_mul_of_pos_right (2^740) positive
    have f : parent 105 740 z+centre 105=2^740*z := Nat.sub_add_cancel (big.trans sz)
    have md := congrArg (fun x : ℕ => x%9) f
    change (parent 105 740 z+centre 105)%9=(2^740*z)%9 at md
    rw [Nat.add_mod,Nat.mul_mod,show centre 105%9=6 by decide +kernel,
      show (2:ℕ)^740%9=4 by decide +kernel] at md
    clear f big sz
    generalize parent 105 740 z=B at md place
    omega
  · intro res
    obtain ⟨i,eq,_⟩:=location105 res
    omega

theorem power105_iff {a : ℕ} (large : 740≤a) :
    (2^a-centre 105)%288=244 ↔ a%6=4 := by
  have f : 2^a=2^740*2^(a-740) := by rw [←pow_add,Nat.add_sub_of_le large]
  rw [f];change (parent 105 740 (2^(a-740)))%288=244 ↔ _
  rw [row105_iff (Nat.two_pow_pos _),cycle]
  have small : (a-740)%6<6 := Nat.mod_lt _ (by decide)
  interval_cases h : (a-740)%6 <;> norm_num <;> omega

theorem values105 {z : ℕ} (positive : 0<z) :
    shortcutStep^[107] (parent 105 740 z)=3*2^(740-107)*z-1 ∧
    shortcutStep^[740] (9*parent 105 740 z-1)=9*3^401*z-17 := by
  have low:=lift (m:=105) (J:=740) (j:=107) (p:=3) (y:=3*2^(740-107)-1)
    (by decide +kernel) (by decide) positive (by decide +kernel) (by decide +kernel)
  have hi:=lift_upper (m:=105) (J:=740) (p:=3^401) (y:=9*3^401-17)
    (by decide +kernel) positive (by decide +kernel) (by decide +kernel)
  have compact (u c : ℕ) (le : c≤u) : u-c+u*(z-1)=u*z-c := by
    have f : u*z=u*(z-1)+u := by
      calc _ = u*((z-1)+1) := congrArg (fun g : ℕ => u*g) (by omega)
           _ = _ := by ring
    omega
  exact ⟨low.trans (compact _ _ (by decide +kernel)),hi.trans (compact _ _ (by decide +kernel))⟩

theorem receipt105 {z : ℕ} (positive : 0<z) : Receipt 105 740 107 z := by
  obtain ⟨lo,hi⟩:=values105 positive
  unfold Receipt
  dsimp only
  rw [lo,hi]
  change (0<106932201975520200436902459508600577927185043138638123372949824638264261731453376246232331515250892182311929130631118921344266516907236828084046749680989395037156125180318709767567363880779776*z-1 ∧ 144861005349740271207513956810752000*(106932201975520200436902459508600577927185043138638123372949824638264261731453376246232331515250892182311929130631118921344266516907236828084046749680989395037156125180318709767567363880779776*z-1) ≤ 81000*(5783580587434429433751774908835077864143572811472030770551607154406796964579734527807229790198231033796398828540485624991996511981318944660739180725221265625970270395356602614932750484465056824778255072212653118189025099776*z-54086425609737787797192670096044)) ∧
    (0<1904871359336939794236535332550239497845714639545257525597523026650076309892739222227641060295072622270183713040284609620407104412939263300741917280272451939754927703741528456195968650020376027*z-17 ∧ 144861005349740271207513956810752000*(1904871359336939794236535332550239497845714639545257525597523026650076309892739222227641060295072622270183713040284609620407104412939263300741917280272451939754927703741528456195968650020376027*z-17) ≤ 81000*(5783580587434429433751774908835077864143572811472030770551607154406796964579734527807229790198231033796398828540485624991996511981318944660739180725221265625970270395356602614932750484465056824778255072212653118189025099776*z-54086425609737787797192670096044))
  omega

theorem location111 {z : ℕ} (res : z%9=7) : Location (parent 111 670 z) :=
  locate res (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row111_iff {z : ℕ} (positive : 0<z) :
    (parent 111 670 z)%288=244 ↔ z%9=7 := by
  constructor
  · intro place
    have big : centre 111 ≤ 2^670 := by decide +kernel
    have sz:=Nat.le_mul_of_pos_right (2^670) positive
    have f : parent 111 670 z+centre 111=2^670*z := Nat.sub_add_cancel (big.trans sz)
    have md := congrArg (fun x : ℕ => x%9) f
    change (parent 111 670 z+centre 111)%9=(2^670*z)%9 at md
    rw [Nat.add_mod,Nat.mul_mod,show centre 111%9=3 by decide +kernel,
      show (2:ℕ)^670%9=7 by decide +kernel] at md
    clear f big sz
    generalize parent 111 670 z=B at md place
    omega
  · intro res
    obtain ⟨i,eq,_⟩:=location111 res
    omega

theorem power111_iff {a : ℕ} (large : 670≤a) :
    (2^a-centre 111)%288=244 ↔ a%6=2 := by
  have f : 2^a=2^670*2^(a-670) := by rw [←pow_add,Nat.add_sub_of_le large]
  rw [f];change (parent 111 670 (2^(a-670)))%288=244 ↔ _
  rw [row111_iff (Nat.two_pow_pos _),cycle]
  have small : (a-670)%6<6 := Nat.mod_lt _ (by decide)
  interval_cases h : (a-670)%6 <;> norm_num <;> omega

theorem values111 {z : ℕ} (positive : 0<z) :
    shortcutStep^[113] (parent 111 670 z)=3*2^(670-113)*z-1 ∧
    shortcutStep^[670] (9*parent 111 670 z-1)=9*3^352*z-5 := by
  have low:=lift (m:=111) (J:=670) (j:=113) (p:=3) (y:=3*2^(670-113)-1)
    (by decide +kernel) (by decide) positive (by decide +kernel) (by decide +kernel)
  have hi:=lift_upper (m:=111) (J:=670) (p:=3^352) (y:=9*3^352-5)
    (by decide +kernel) positive (by decide +kernel) (by decide +kernel)
  have compact (u c : ℕ) (le : c≤u) : u-c+u*(z-1)=u*z-c := by
    have f : u*z=u*(z-1)+u := by
      calc _ = u*((z-1)+1) := congrArg (fun g : ℕ => u*g) (by omega)
           _ = _ := by ring
    omega
  exact ⟨low.trans (compact _ _ (by decide +kernel)),hi.trans (compact _ _ (by decide +kernel))⟩

theorem receipt111 {z : ℕ} (positive : 0<z) : Receipt 111 670 113 z := by
  obtain ⟨lo,hi⟩:=values111 positive
  unfold Receipt
  dsimp only
  rw [lo,hi]
  change (0<1415235909308078007090582967870600834093845457656165160641077362592109060897055819532297521941622037828050640636536441837413969236221797237210537844287261016368523247616*z-1 ∧ 144861005349740271207513956810752000*(1415235909308078007090582967870600834093845457656165160641077362592109060897055819532297521941622037828050640636536441837413969236221797237210537844287261016368523247616*z-1) ≤ 81000*(4898883310657342436947850401401639604522231782621865961233415550616320366316550245614411808808882209683752589725123921141977824503727074585042721378292777435812376133285876920625254286345394996247527424*z-3461531239023218419020330886146732)) ∧
    (0<7960203505214079922596627255169838497787047322828694156142117910690491617566742105220063689523875143398306807872117412260518969904597664896897486680228885639266332044169*z-5 ∧ 144861005349740271207513956810752000*(7960203505214079922596627255169838497787047322828694156142117910690491617566742105220063689523875143398306807872117412260518969904597664896897486680228885639266332044169*z-5) ≤ 81000*(4898883310657342436947850401401639604522231782621865961233415550616320366316550245614411808808882209683752589725123921141977824503727074585042721378292777435812376133285876920625254286345394996247527424*z-3461531239023218419020330886146732))
  omega

theorem location115 {z : ℕ} (res : z%9=5) : Location (parent 115 674 z) :=
  locate res (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row115_iff {z : ℕ} (positive : 0<z) :
    (parent 115 674 z)%288=244 ↔ z%9=5 := by
  constructor
  · intro place
    have big : centre 115 ≤ 2^674 := by decide +kernel
    have sz:=Nat.le_mul_of_pos_right (2^674) positive
    have f : parent 115 674 z+centre 115=2^674*z := Nat.sub_add_cancel (big.trans sz)
    have md := congrArg (fun x : ℕ => x%9) f
    change (parent 115 674 z+centre 115)%9=(2^674*z)%9 at md
    rw [Nat.add_mod,Nat.mul_mod,show centre 115%9=1 by decide +kernel,
      show (2:ℕ)^674%9=4 by decide +kernel] at md
    clear f big sz
    generalize parent 115 674 z=B at md place
    omega
  · intro res
    obtain ⟨i,eq,_⟩:=location115 res
    omega

theorem power115_iff {a : ℕ} (large : 674≤a) :
    (2^a-centre 115)%288=244 ↔ a%6=1 := by
  have f : 2^a=2^674*2^(a-674) := by rw [←pow_add,Nat.add_sub_of_le large]
  rw [f];change (parent 115 674 (2^(a-674)))%288=244 ↔ _
  rw [row115_iff (Nat.two_pow_pos _),cycle]
  have small : (a-674)%6<6 := Nat.mod_lt _ (by decide)
  interval_cases h : (a-674)%6 <;> norm_num <;> omega

theorem values115 {z : ℕ} (positive : 0<z) :
    shortcutStep^[117] (parent 115 674 z)=3*2^(674-117)*z-1 ∧
    shortcutStep^[674] (9*parent 115 674 z-1)=9*3^352*z-5 := by
  have low:=lift (m:=115) (J:=674) (j:=117) (p:=3) (y:=3*2^(674-117)-1)
    (by decide +kernel) (by decide) positive (by decide +kernel) (by decide +kernel)
  have hi:=lift_upper (m:=115) (J:=674) (p:=3^352) (y:=9*3^352-5)
    (by decide +kernel) positive (by decide +kernel) (by decide +kernel)
  have compact (u c : ℕ) (le : c≤u) : u-c+u*(z-1)=u*z-c := by
    have f : u*z=u*(z-1)+u := by
      calc _ = u*((z-1)+1) := congrArg (fun g : ℕ => u*g) (by omega)
           _ = _ := by ring
    omega
  exact ⟨low.trans (compact _ _ (by decide +kernel)),hi.trans (compact _ _ (by decide +kernel))⟩

theorem receipt115 {z : ℕ} (positive : 0<z) : Receipt 115 674 117 z := by
  obtain ⟨lo,hi⟩:=values115 positive
  unfold Receipt
  dsimp only
  rw [lo,hi]
  change (0<1415235909308078007090582967870600834093845457656165160641077362592109060897055819532297521941622037828050640636536441837413969236221797237210537844287261016368523247616*z-1 ∧ 144861005349740271207513956810752000*(1415235909308078007090582967870600834093845457656165160641077362592109060897055819532297521941622037828050640636536441837413969236221797237210537844287261016368523247616*z-1) ≤ 81000*(78382132970517478991165606422426233672355708521949855379734648809861125861064803929830588940942115354940041435601982738271645192059633193360683542052684438972998018132574030730004068581526319939960438784*z-55384499824371494704325294178347692)) ∧
    (0<7960203505214079922596627255169838497787047322828694156142117910690491617566742105220063689523875143398306807872117412260518969904597664896897486680228885639266332044169*z-5 ∧ 144861005349740271207513956810752000*(7960203505214079922596627255169838497787047322828694156142117910690491617566742105220063689523875143398306807872117412260518969904597664896897486680228885639266332044169*z-5) ≤ 81000*(78382132970517478991165606422426233672355708521949855379734648809861125861064803929830588940942115354940041435601982738271645192059633193360683542052684438972998018132574030730004068581526319939960438784*z-55384499824371494704325294178347692))
  omega

end CollatzConjecture.SeparatePilotLifts
