import Collatz.Community.Ledger.Row314RunFiveExact25Paths0
import Collatz.Community.Ledger.Row314RunFiveExact25Paths1
import Collatz.Community.Ledger.Row314RunFiveExact25Paths2
import Collatz.Community.Ledger.Row314RunFiveExact25Paths3
import Collatz.Community.Ledger.Row314RunFiveExact25Paths4
import Collatz.Community.Ledger.Row314RunFiveExact25Paths5
import Collatz.Community.Ledger.Row314RunFiveExact25Paths6
import Collatz.Community.Ledger.Row314RunFiveExact25Paths7
import Collatz.Community.Ledger.Row314RunFiveExact25Paths8
import Collatz.Community.Ledger.Row314RunFiveExact25Paths9
import Collatz.Community.Ledger.Row314RunFiveExact25Paths10
import Collatz.Community.Ledger.Row314RunFiveExact25Paths11
import Collatz.Community.Ledger.Row314RunFiveExact25Paths12
import Collatz.Community.Ledger.Row314RunFiveExact25Paths13
import Collatz.Community.Ledger.Row314RunFiveExact25Paths14
import Collatz.Community.Ledger.Row314RunFiveExact25Paths15
import Collatz.Community.Ledger.Row314RunFiveExact25Paths16
import Collatz.Community.Ledger.Row314RunFiveExact25Paths17
import Collatz.Community.Ledger.Row314RunFiveExact25Paths18
import Collatz.Community.Ledger.Row314RunFiveExact25Paths19
import Collatz.Community.Ledger.Row314RunFiveExact25Paths20
import Collatz.Community.Ledger.Row314RunFiveExact25Paths21
import Collatz.Community.Ledger.Row314RunFiveExact25Paths22
import Collatz.Community.Ledger.Row314RunFiveExact25Paths23
import Collatz.Community.Ledger.Row314RunFiveExact25Paths24
import Collatz.Community.Ledger.Row314RunFiveExact25Paths25
import Collatz.Community.Ledger.Row314RunFiveExact25Paths26
import Collatz.Community.Ledger.Row314RunFiveExact25Paths27
import Collatz.Community.Ledger.Row314RunFiveExact25Paths28
import Collatz.Community.Ledger.Row314RunFiveExact25Paths29
import Collatz.Community.Ledger.Row314RunFiveExact25Paths30
import Collatz.Community.Ledger.Row314RunFiveExact25Paths31
import Collatz.Community.Ledger.Row314RunFiveExact25Paths32
import Collatz.Community.Ledger.Row314RunFiveExact25Paths33
import Collatz.Community.Ledger.Row314RunFiveExact25Paths34
import Collatz.Community.Ledger.Row314RunFiveExact25Paths35

namespace CollatzConjecture.Row314RunFiveExact25Branch
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxRecDepth 40000

private theorem branch7r112 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (8198300518404192658+9349208943630483456*n)) : Q P (8198300518404192658+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (8198300518404192658+9349208943630483456*n)=(8198300518404192658+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths7.pay60 inv (n/2) low
  · have site : (8198300518404192658+9349208943630483456*n)=(17547509462034676114+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths9.pay77 inv (n/2) low

private theorem branch6r48 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3523696046588950930+4674604471815241728*n)) : Q P (3523696046588950930+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (3523696046588950930+4674604471815241728*n)=(3523696046588950930+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths3.pay29 inv (n/2) low
  · have site : (3523696046588950930+4674604471815241728*n)=(8198300518404192658+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r112 inv (n/2) low

private theorem branch5r16 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1186393810681330066+2337302235907620864*n)) : Q P (1186393810681330066+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1186393810681330066+2337302235907620864*n)=(1186393810681330066+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths1.pay8 inv (n/2) low
  · have site : (1186393810681330066+2337302235907620864*n)=(3523696046588950930+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r48 inv (n/2) low

private theorem branch4r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17742692727519634+1168651117953810432*n)) : Q P (17742692727519634+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (17742692727519634+1168651117953810432*n)=(17742692727519634+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths0.pay2 inv (n/2) low
  · have site : (17742692727519634+1168651117953810432*n)=(1186393810681330066+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r16 inv (n/2) low

private theorem branch11r600 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (43842159615995410834+149587343098087735296*n)) : Q P (43842159615995410834+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (43842159615995410834+149587343098087735296*n)=(43842159615995410834+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths24.pay195 inv (n/2) low
  · have site : (43842159615995410834+149587343098087735296*n)=(193429502714083146130+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths26.pay211 inv (n/2) low

private theorem branch10r600 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (43842159615995410834+74793671549043867648*n)) : Q P (43842159615995410834+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (43842159615995410834+74793671549043867648*n)=(43842159615995410834+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r600 inv (n/2) low
  · have site : (43842159615995410834+74793671549043867648*n)=(118635831165039278482+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths23.pay188 inv (n/2) low

private theorem branch9r88 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6445323841473477010+37396835774521933824*n)) : Q P (6445323841473477010+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (6445323841473477010+37396835774521933824*n)=(6445323841473477010+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths14.pay119 inv (n/2) low
  · have site : (6445323841473477010+37396835774521933824*n)=(43842159615995410834+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r600 inv (n/2) low

private theorem branch9r344 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (25143741728734443922+37396835774521933824*n)) : Q P (25143741728734443922+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (25143741728734443922+37396835774521933824*n)=(25143741728734443922+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths16.pay132 inv (n/2) low
  · have site : (25143741728734443922+37396835774521933824*n)=(62540577503256377746+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths19.pay153 inv (n/2) low

private theorem branch8r88 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6445323841473477010+18698417887260966912*n)) : Q P (6445323841473477010+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (6445323841473477010+18698417887260966912*n)=(6445323841473477010+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r88 inv (n/2) low
  · have site : (6445323841473477010+18698417887260966912*n)=(25143741728734443922+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r344 inv (n/2) low

private theorem branch10r728 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (53191368559625894290+74793671549043867648*n)) : Q P (53191368559625894290+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (53191368559625894290+74793671549043867648*n)=(53191368559625894290+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths21.pay175 inv (n/2) low
  · have site : (53191368559625894290+74793671549043867648*n)=(127985040108669761938+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths23.pay191 inv (n/2) low

private theorem branch9r216 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15794532785103960466+37396835774521933824*n)) : Q P (15794532785103960466+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (15794532785103960466+37396835774521933824*n)=(15794532785103960466+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths15.pay125 inv (n/2) low
  · have site : (15794532785103960466+37396835774521933824*n)=(53191368559625894290+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r728 inv (n/2) low

private theorem branch10r472 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34492950672364927378+74793671549043867648*n)) : Q P (34492950672364927378+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (34492950672364927378+74793671549043867648*n)=(34492950672364927378+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths21.pay170 inv (n/2) low
  · have site : (34492950672364927378+74793671549043867648*n)=(109286622221408795026+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths23.pay186 inv (n/2) low

private theorem branch9r472 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34492950672364927378+37396835774521933824*n)) : Q P (34492950672364927378+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (34492950672364927378+37396835774521933824*n)=(34492950672364927378+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r472 inv (n/2) low
  · have site : (34492950672364927378+37396835774521933824*n)=(71889786446886861202+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths20.pay161 inv (n/2) low

private theorem branch8r216 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15794532785103960466+18698417887260966912*n)) : Q P (15794532785103960466+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (15794532785103960466+18698417887260966912*n)=(15794532785103960466+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r216 inv (n/2) low
  · have site : (15794532785103960466+18698417887260966912*n)=(34492950672364927378+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r472 inv (n/2) low

private theorem branch7r88 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6445323841473477010+9349208943630483456*n)) : Q P (6445323841473477010+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (6445323841473477010+9349208943630483456*n)=(6445323841473477010+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r88 inv (n/2) low
  · have site : (6445323841473477010+9349208943630483456*n)=(15794532785103960466+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r216 inv (n/2) low

private theorem branch6r24 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1770719369658235282+4674604471815241728*n)) : Q P (1770719369658235282+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1770719369658235282+4674604471815241728*n)=(1770719369658235282+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths2.pay23 inv (n/2) low
  · have site : (1770719369658235282+4674604471815241728*n)=(6445323841473477010+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r88 inv (n/2) low

private theorem branch9r56 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4108021605565856146+37396835774521933824*n)) : Q P (4108021605565856146+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (4108021605565856146+37396835774521933824*n)=(4108021605565856146+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths14.pay117 inv (n/2) low
  · have site : (4108021605565856146+37396835774521933824*n)=(41504857380087789970+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths17.pay141 inv (n/2) low

private theorem branch8r56 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4108021605565856146+18698417887260966912*n)) : Q P (4108021605565856146+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (4108021605565856146+18698417887260966912*n)=(4108021605565856146+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r56 inv (n/2) low
  · have site : (4108021605565856146+18698417887260966912*n)=(22806439492826823058+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths12.pay99 inv (n/2) low

private theorem branch10r440 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (32155648436457306514+74793671549043867648*n)) : Q P (32155648436457306514+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (32155648436457306514+74793671549043867648*n)=(32155648436457306514+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths20.pay167 inv (n/2) low
  · have site : (32155648436457306514+74793671549043867648*n)=(106949319985501174162+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths23.pay184 inv (n/2) low

private theorem branch9r440 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (32155648436457306514+37396835774521933824*n)) : Q P (32155648436457306514+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (32155648436457306514+37396835774521933824*n)=(32155648436457306514+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r440 inv (n/2) low
  · have site : (32155648436457306514+37396835774521933824*n)=(69552484210979240338+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths19.pay157 inv (n/2) low

private theorem branch8r184 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (13457230549196339602+18698417887260966912*n)) : Q P (13457230549196339602+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (13457230549196339602+18698417887260966912*n)=(13457230549196339602+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths11.pay91 inv (n/2) low
  · have site : (13457230549196339602+18698417887260966912*n)=(32155648436457306514+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r440 inv (n/2) low

private theorem branch7r56 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4108021605565856146+9349208943630483456*n)) : Q P (4108021605565856146+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (4108021605565856146+9349208943630483456*n)=(4108021605565856146+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r56 inv (n/2) low
  · have site : (4108021605565856146+9349208943630483456*n)=(13457230549196339602+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r184 inv (n/2) low

private theorem branch9r248 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (18131835021011581330+37396835774521933824*n)) : Q P (18131835021011581330+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (18131835021011581330+37396835774521933824*n)=(18131835021011581330+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths15.pay126 inv (n/2) low
  · have site : (18131835021011581330+37396835774521933824*n)=(55528670795533515154+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths18.pay149 inv (n/2) low

private theorem branch9r504 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (36830252908272548242+37396835774521933824*n)) : Q P (36830252908272548242+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (36830252908272548242+37396835774521933824*n)=(36830252908272548242+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths17.pay136 inv (n/2) low
  · have site : (36830252908272548242+37396835774521933824*n)=(74227088682794482066+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths20.pay162 inv (n/2) low

private theorem branch8r248 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (18131835021011581330+18698417887260966912*n)) : Q P (18131835021011581330+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (18131835021011581330+18698417887260966912*n)=(18131835021011581330+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r248 inv (n/2) low
  · have site : (18131835021011581330+18698417887260966912*n)=(36830252908272548242+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r504 inv (n/2) low

private theorem branch7r120 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (8782626077381097874+9349208943630483456*n)) : Q P (8782626077381097874+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (8782626077381097874+9349208943630483456*n)=(8782626077381097874+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths7.pay61 inv (n/2) low
  · have site : (8782626077381097874+9349208943630483456*n)=(18131835021011581330+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r248 inv (n/2) low

private theorem branch6r56 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4108021605565856146+4674604471815241728*n)) : Q P (4108021605565856146+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (4108021605565856146+4674604471815241728*n)=(4108021605565856146+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r56 inv (n/2) low
  · have site : (4108021605565856146+4674604471815241728*n)=(8782626077381097874+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r120 inv (n/2) low

private theorem branch5r24 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1770719369658235282+2337302235907620864*n)) : Q P (1770719369658235282+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1770719369658235282+2337302235907620864*n)=(1770719369658235282+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r24 inv (n/2) low
  · have site : (1770719369658235282+2337302235907620864*n)=(4108021605565856146+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r56 inv (n/2) low

private theorem branch4r8 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (602068251704424850+1168651117953810432*n)) : Q P (602068251704424850+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (602068251704424850+1168651117953810432*n)=(602068251704424850+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths0.pay3 inv (n/2) low
  · have site : (602068251704424850+1168651117953810432*n)=(1770719369658235282+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r24 inv (n/2) low

private theorem branch3r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17742692727519634+584325558976905216*n)) : Q P (17742692727519634+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (17742692727519634+584325558976905216*n)=(17742692727519634+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r0 inv (n/2) low
  · have site : (17742692727519634+584325558976905216*n)=(602068251704424850+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r8 inv (n/2) low

private theorem branch7r12 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (894231031192877458+9349208943630483456*n)) : Q P (894231031192877458+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (894231031192877458+9349208943630483456*n)=(894231031192877458+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths6.pay51 inv (n/2) low
  · have site : (894231031192877458+9349208943630483456*n)=(10243439974823360914+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths8.pay65 inv (n/2) low

private theorem branch12r332 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (24267253390269086098+299174686196175470592*n)) : Q P (24267253390269086098+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (24267253390269086098+299174686196175470592*n)=(24267253390269086098+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths27.pay220 inv (n/2) low
  · have site : (24267253390269086098+299174686196175470592*n)=(323441939586444556690+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths28.pay231 inv (n/2) low

private theorem branch11r332 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (24267253390269086098+149587343098087735296*n)) : Q P (24267253390269086098+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (24267253390269086098+149587343098087735296*n)=(24267253390269086098+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r332 inv (n/2) low
  · have site : (24267253390269086098+149587343098087735296*n)=(173854596488356821394+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths26.pay208 inv (n/2) low

private theorem branch12r1356 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (99060924939312953746+299174686196175470592*n)) : Q P (99060924939312953746+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (99060924939312953746+299174686196175470592*n)=(99060924939312953746+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths28.pay224 inv (n/2) low
  · have site : (99060924939312953746+299174686196175470592*n)=(398235611135488424338+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths29.pay233 inv (n/2) low

private theorem branch11r1356 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (99060924939312953746+149587343098087735296*n)) : Q P (99060924939312953746+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (99060924939312953746+149587343098087735296*n)=(99060924939312953746+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1356 inv (n/2) low
  · have site : (99060924939312953746+149587343098087735296*n)=(248648268037400689042+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths26.pay215 inv (n/2) low

private theorem branch10r332 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (24267253390269086098+74793671549043867648*n)) : Q P (24267253390269086098+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (24267253390269086098+74793671549043867648*n)=(24267253390269086098+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r332 inv (n/2) low
  · have site : (24267253390269086098+74793671549043867648*n)=(99060924939312953746+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1356 inv (n/2) low

private theorem branch11r844 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (61664089164791019922+149587343098087735296*n)) : Q P (61664089164791019922+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (61664089164791019922+149587343098087735296*n)=(61664089164791019922+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths24.pay196 inv (n/2) low
  · have site : (61664089164791019922+149587343098087735296*n)=(211251432262878755218+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths26.pay212 inv (n/2) low

private theorem branch10r844 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (61664089164791019922+74793671549043867648*n)) : Q P (61664089164791019922+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (61664089164791019922+74793671549043867648*n)=(61664089164791019922+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r844 inv (n/2) low
  · have site : (61664089164791019922+74793671549043867648*n)=(136457760713834887570+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths24.pay192 inv (n/2) low

private theorem branch9r332 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (24267253390269086098+37396835774521933824*n)) : Q P (24267253390269086098+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (24267253390269086098+37396835774521933824*n)=(24267253390269086098+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r332 inv (n/2) low
  · have site : (24267253390269086098+37396835774521933824*n)=(61664089164791019922+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r844 inv (n/2) low

private theorem branch8r76 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5568835503008119186+18698417887260966912*n)) : Q P (5568835503008119186+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (5568835503008119186+18698417887260966912*n)=(5568835503008119186+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths10.pay84 inv (n/2) low
  · have site : (5568835503008119186+18698417887260966912*n)=(24267253390269086098+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r332 inv (n/2) low

private theorem branch11r204 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14918044446638602642+149587343098087735296*n)) : Q P (14918044446638602642+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (14918044446638602642+149587343098087735296*n)=(14918044446638602642+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths24.pay193 inv (n/2) low
  · have site : (14918044446638602642+149587343098087735296*n)=(164505387544726337938+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths25.pay206 inv (n/2) low

private theorem branch10r204 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14918044446638602642+74793671549043867648*n)) : Q P (14918044446638602642+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (14918044446638602642+74793671549043867648*n)=(14918044446638602642+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r204 inv (n/2) low
  · have site : (14918044446638602642+74793671549043867648*n)=(89711715995682470290+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths22.pay181 inv (n/2) low

private theorem branch9r204 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14918044446638602642+37396835774521933824*n)) : Q P (14918044446638602642+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (14918044446638602642+37396835774521933824*n)=(14918044446638602642+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r204 inv (n/2) low
  · have site : (14918044446638602642+37396835774521933824*n)=(52314880221160536466+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths18.pay148 inv (n/2) low

private theorem branch12r1484 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (108410133882943437202+299174686196175470592*n)) : Q P (108410133882943437202+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (108410133882943437202+299174686196175470592*n)=(108410133882943437202+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths28.pay225 inv (n/2) low
  · have site : (108410133882943437202+299174686196175470592*n)=(407584820079118907794+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths29.pay234 inv (n/2) low

private theorem branch14r11724 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (856346849373382113682+1196698744784701882368*n)) : Q P (856346849373382113682+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (856346849373382113682+1196698744784701882368*n)=(856346849373382113682+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths32.pay263 inv (n/2) low
  · have site : (856346849373382113682+1196698744784701882368*n)=(2053045594158083996050+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths33.pay271 inv (n/2) low

private theorem branch13r3532 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (257997476981031172498+598349372392350941184*n)) : Q P (257997476981031172498+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (257997476981031172498+598349372392350941184*n)=(257997476981031172498+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths30.pay243 inv (n/2) low
  · have site : (257997476981031172498+598349372392350941184*n)=(856346849373382113682+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r11724 inv (n/2) low

private theorem branch15r32204 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2352220280354259466642+2393397489569403764736*n)) : Q P (2352220280354259466642+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (2352220280354259466642+2393397489569403764736*n)=(2352220280354259466642+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths34.pay275 inv (n/2) low
  · have site : (2352220280354259466642+2393397489569403764736*n)=(4745617769923663231378+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths34.pay278 inv (n/2) low

private theorem branch14r15820 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1155521535569557584274+1196698744784701882368*n)) : Q P (1155521535569557584274+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (1155521535569557584274+1196698744784701882368*n)=(1155521535569557584274+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths33.pay265 inv (n/2) low
  · have site : (1155521535569557584274+1196698744784701882368*n)=(2352220280354259466642+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r32204 inv (n/2) low

private theorem branch13r7628 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (557172163177206643090+598349372392350941184*n)) : Q P (557172163177206643090+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (557172163177206643090+598349372392350941184*n)=(557172163177206643090+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths31.pay249 inv (n/2) low
  · have site : (557172163177206643090+598349372392350941184*n)=(1155521535569557584274+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r15820 inv (n/2) low

private theorem branch12r3532 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (257997476981031172498+299174686196175470592*n)) : Q P (257997476981031172498+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (257997476981031172498+299174686196175470592*n)=(257997476981031172498+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r3532 inv (n/2) low
  · have site : (257997476981031172498+299174686196175470592*n)=(557172163177206643090+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r7628 inv (n/2) low

private theorem branch11r1484 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (108410133882943437202+149587343098087735296*n)) : Q P (108410133882943437202+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (108410133882943437202+149587343098087735296*n)=(108410133882943437202+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1484 inv (n/2) low
  · have site : (108410133882943437202+149587343098087735296*n)=(257997476981031172498+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3532 inv (n/2) low

private theorem branch10r460 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (33616462333899569554+74793671549043867648*n)) : Q P (33616462333899569554+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (33616462333899569554+74793671549043867648*n)=(33616462333899569554+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths21.pay169 inv (n/2) low
  · have site : (33616462333899569554+74793671549043867648*n)=(108410133882943437202+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1484 inv (n/2) low

private theorem branch9r460 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (33616462333899569554+37396835774521933824*n)) : Q P (33616462333899569554+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (33616462333899569554+37396835774521933824*n)=(33616462333899569554+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r460 inv (n/2) low
  · have site : (33616462333899569554+37396835774521933824*n)=(71013298108421503378+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths19.pay159 inv (n/2) low

private theorem branch8r204 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14918044446638602642+18698417887260966912*n)) : Q P (14918044446638602642+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (14918044446638602642+18698417887260966912*n)=(14918044446638602642+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r204 inv (n/2) low
  · have site : (14918044446638602642+18698417887260966912*n)=(33616462333899569554+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r460 inv (n/2) low

private theorem branch7r76 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5568835503008119186+9349208943630483456*n)) : Q P (5568835503008119186+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (5568835503008119186+9349208943630483456*n)=(5568835503008119186+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r76 inv (n/2) low
  · have site : (5568835503008119186+9349208943630483456*n)=(14918044446638602642+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r204 inv (n/2) low

private theorem branch6r12 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (894231031192877458+4674604471815241728*n)) : Q P (894231031192877458+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (894231031192877458+4674604471815241728*n)=(894231031192877458+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r12 inv (n/2) low
  · have site : (894231031192877458+4674604471815241728*n)=(5568835503008119186+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r76 inv (n/2) low

private theorem branch5r12 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (894231031192877458+2337302235907620864*n)) : Q P (894231031192877458+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (894231031192877458+2337302235907620864*n)=(894231031192877458+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r12 inv (n/2) low
  · have site : (894231031192877458+2337302235907620864*n)=(3231533267100498322+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths1.pay14 inv (n/2) low

private theorem branch6r28 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2062882149146687890+4674604471815241728*n)) : Q P (2062882149146687890+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (2062882149146687890+4674604471815241728*n)=(2062882149146687890+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths3.pay25 inv (n/2) low
  · have site : (2062882149146687890+4674604471815241728*n)=(6737486620961929618+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths4.pay38 inv (n/2) low

private theorem branch6r60 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4400184385054308754+4674604471815241728*n)) : Q P (4400184385054308754+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (4400184385054308754+4674604471815241728*n)=(4400184385054308754+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths4.pay32 inv (n/2) low
  · have site : (4400184385054308754+4674604471815241728*n)=(9074788856869550482+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths5.pay47 inv (n/2) low

private theorem branch5r28 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2062882149146687890+2337302235907620864*n)) : Q P (2062882149146687890+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (2062882149146687890+2337302235907620864*n)=(2062882149146687890+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r28 inv (n/2) low
  · have site : (2062882149146687890+2337302235907620864*n)=(4400184385054308754+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r60 inv (n/2) low

private theorem branch4r12 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (894231031192877458+1168651117953810432*n)) : Q P (894231031192877458+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (894231031192877458+1168651117953810432*n)=(894231031192877458+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r12 inv (n/2) low
  · have site : (894231031192877458+1168651117953810432*n)=(2062882149146687890+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r28 inv (n/2) low

private theorem branch3r4 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (309905472215972242+584325558976905216*n)) : Q P (309905472215972242+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (309905472215972242+584325558976905216*n)=(309905472215972242+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths0.pay1 inv (n/2) low
  · have site : (309905472215972242+584325558976905216*n)=(894231031192877458+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r12 inv (n/2) low

private theorem branch2r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17742692727519634+292162779488452608*n)) : Q P (17742692727519634+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (17742692727519634+292162779488452608*n)=(17742692727519634+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r0 inv (n/2) low
  · have site : (17742692727519634+292162779488452608*n)=(309905472215972242+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r4 inv (n/2) low

private theorem branch7r98 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7175730790194608530+9349208943630483456*n)) : Q P (7175730790194608530+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (7175730790194608530+9349208943630483456*n)=(7175730790194608530+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths7.pay59 inv (n/2) low
  · have site : (7175730790194608530+9349208943630483456*n)=(16524939733825091986+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths9.pay75 inv (n/2) low

private theorem branch6r34 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2501126318379366802+4674604471815241728*n)) : Q P (2501126318379366802+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (2501126318379366802+4674604471815241728*n)=(2501126318379366802+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths3.pay26 inv (n/2) low
  · have site : (2501126318379366802+4674604471815241728*n)=(7175730790194608530+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r98 inv (n/2) low

private theorem branch5r2 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (163824082471745938+2337302235907620864*n)) : Q P (163824082471745938+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (163824082471745938+2337302235907620864*n)=(163824082471745938+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths0.pay6 inv (n/2) low
  · have site : (163824082471745938+2337302235907620864*n)=(2501126318379366802+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r34 inv (n/2) low

private theorem branch11r850 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (62102333334023698834+149587343098087735296*n)) : Q P (62102333334023698834+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (62102333334023698834+149587343098087735296*n)=(62102333334023698834+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths24.pay197 inv (n/2) low
  · have site : (62102333334023698834+149587343098087735296*n)=(211689676432111434130+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths26.pay213 inv (n/2) low

private theorem branch12r3922 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (286483347981155301778+299174686196175470592*n)) : Q P (286483347981155301778+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (286483347981155301778+299174686196175470592*n)=(286483347981155301778+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths28.pay229 inv (n/2) low
  · have site : (286483347981155301778+299174686196175470592*n)=(585658034177330772370+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths29.pay238 inv (n/2) low

private theorem branch11r1874 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (136896004883067566482+149587343098087735296*n)) : Q P (136896004883067566482+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (136896004883067566482+149587343098087735296*n)=(136896004883067566482+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths25.pay203 inv (n/2) low
  · have site : (136896004883067566482+149587343098087735296*n)=(286483347981155301778+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3922 inv (n/2) low

private theorem branch10r850 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (62102333334023698834+74793671549043867648*n)) : Q P (62102333334023698834+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (62102333334023698834+74793671549043867648*n)=(62102333334023698834+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r850 inv (n/2) low
  · have site : (62102333334023698834+74793671549043867648*n)=(136896004883067566482+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1874 inv (n/2) low

private theorem branch9r338 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (24705497559501765010+37396835774521933824*n)) : Q P (24705497559501765010+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (24705497559501765010+37396835774521933824*n)=(24705497559501765010+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths16.pay131 inv (n/2) low
  · have site : (24705497559501765010+37396835774521933824*n)=(62102333334023698834+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r850 inv (n/2) low

private theorem branch8r82 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6007079672240798098+18698417887260966912*n)) : Q P (6007079672240798098+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (6007079672240798098+18698417887260966912*n)=(6007079672240798098+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths10.pay86 inv (n/2) low
  · have site : (6007079672240798098+18698417887260966912*n)=(24705497559501765010+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r338 inv (n/2) low

private theorem branch11r210 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15356288615871281554+149587343098087735296*n)) : Q P (15356288615871281554+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (15356288615871281554+149587343098087735296*n)=(15356288615871281554+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths24.pay194 inv (n/2) low
  · have site : (15356288615871281554+149587343098087735296*n)=(164943631713959016850+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths25.pay207 inv (n/2) low

private theorem branch10r210 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15356288615871281554+74793671549043867648*n)) : Q P (15356288615871281554+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (15356288615871281554+74793671549043867648*n)=(15356288615871281554+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r210 inv (n/2) low
  · have site : (15356288615871281554+74793671549043867648*n)=(90149960164915149202+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths22.pay182 inv (n/2) low

private theorem branch10r722 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (52753124390393215378+74793671549043867648*n)) : Q P (52753124390393215378+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (52753124390393215378+74793671549043867648*n)=(52753124390393215378+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths21.pay174 inv (n/2) low
  · have site : (52753124390393215378+74793671549043867648*n)=(127546795939437083026+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths23.pay190 inv (n/2) low

private theorem branch9r210 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15356288615871281554+37396835774521933824*n)) : Q P (15356288615871281554+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (15356288615871281554+37396835774521933824*n)=(15356288615871281554+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r210 inv (n/2) low
  · have site : (15356288615871281554+37396835774521933824*n)=(52753124390393215378+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r722 inv (n/2) low

private theorem branch13r466 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34054706503132248466+598349372392350941184*n)) : Q P (34054706503132248466+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (34054706503132248466+598349372392350941184*n)=(34054706503132248466+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths30.pay240 inv (n/2) low
  · have site : (34054706503132248466+598349372392350941184*n)=(632404078895483189650+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths31.pay251 inv (n/2) low

private theorem branch14r4562 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (333229392699307719058+1196698744784701882368*n)) : Q P (333229392699307719058+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (333229392699307719058+1196698744784701882368*n)=(333229392699307719058+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths32.pay261 inv (n/2) low
  · have site : (333229392699307719058+1196698744784701882368*n)=(1529928137484009601426+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths33.pay269 inv (n/2) low

private theorem branch13r4562 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (333229392699307719058+598349372392350941184*n)) : Q P (333229392699307719058+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (333229392699307719058+598349372392350941184*n)=(333229392699307719058+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r4562 inv (n/2) low
  · have site : (333229392699307719058+598349372392350941184*n)=(931578765091658660242+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths31.pay255 inv (n/2) low

private theorem branch12r466 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34054706503132248466+299174686196175470592*n)) : Q P (34054706503132248466+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (34054706503132248466+299174686196175470592*n)=(34054706503132248466+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r466 inv (n/2) low
  · have site : (34054706503132248466+299174686196175470592*n)=(333229392699307719058+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r4562 inv (n/2) low

private theorem branch11r466 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34054706503132248466+149587343098087735296*n)) : Q P (34054706503132248466+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (34054706503132248466+149587343098087735296*n)=(34054706503132248466+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r466 inv (n/2) low
  · have site : (34054706503132248466+149587343098087735296*n)=(183642049601219983762+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths26.pay210 inv (n/2) low

private theorem branch11r1490 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (108848378052176116114+149587343098087735296*n)) : Q P (108848378052176116114+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (108848378052176116114+149587343098087735296*n)=(108848378052176116114+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths24.pay199 inv (n/2) low
  · have site : (108848378052176116114+149587343098087735296*n)=(258435721150263851410+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths27.pay216 inv (n/2) low

private theorem branch10r466 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34054706503132248466+74793671549043867648*n)) : Q P (34054706503132248466+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (34054706503132248466+74793671549043867648*n)=(34054706503132248466+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r466 inv (n/2) low
  · have site : (34054706503132248466+74793671549043867648*n)=(108848378052176116114+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1490 inv (n/2) low

private theorem branch9r466 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34054706503132248466+37396835774521933824*n)) : Q P (34054706503132248466+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (34054706503132248466+37396835774521933824*n)=(34054706503132248466+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r466 inv (n/2) low
  · have site : (34054706503132248466+37396835774521933824*n)=(71451542277654182290+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths20.pay160 inv (n/2) low

private theorem branch8r210 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15356288615871281554+18698417887260966912*n)) : Q P (15356288615871281554+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (15356288615871281554+18698417887260966912*n)=(15356288615871281554+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r210 inv (n/2) low
  · have site : (15356288615871281554+18698417887260966912*n)=(34054706503132248466+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r466 inv (n/2) low

private theorem branch7r82 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6007079672240798098+9349208943630483456*n)) : Q P (6007079672240798098+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (6007079672240798098+9349208943630483456*n)=(6007079672240798098+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r82 inv (n/2) low
  · have site : (6007079672240798098+9349208943630483456*n)=(15356288615871281554+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r210 inv (n/2) low

private theorem branch6r18 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1332475200425556370+4674604471815241728*n)) : Q P (1332475200425556370+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1332475200425556370+4674604471815241728*n)=(1332475200425556370+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths2.pay21 inv (n/2) low
  · have site : (1332475200425556370+4674604471815241728*n)=(6007079672240798098+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r82 inv (n/2) low

private theorem branch5r18 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1332475200425556370+2337302235907620864*n)) : Q P (1332475200425556370+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1332475200425556370+2337302235907620864*n)=(1332475200425556370+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r18 inv (n/2) low
  · have site : (1332475200425556370+2337302235907620864*n)=(3669777436333177234+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths1.pay15 inv (n/2) low

private theorem branch4r2 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (163824082471745938+1168651117953810432*n)) : Q P (163824082471745938+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (163824082471745938+1168651117953810432*n)=(163824082471745938+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r2 inv (n/2) low
  · have site : (163824082471745938+1168651117953810432*n)=(1332475200425556370+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r18 inv (n/2) low

private theorem branch14r138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10097358585079134610+1196698744784701882368*n)) : Q P (10097358585079134610+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (10097358585079134610+1196698744784701882368*n)=(10097358585079134610+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths32.pay259 inv (n/2) low
  · have site : (10097358585079134610+1196698744784701882368*n)=(1206796103369781016978+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths33.pay266 inv (n/2) low

private theorem branch13r138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10097358585079134610+598349372392350941184*n)) : Q P (10097358585079134610+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (10097358585079134610+598349372392350941184*n)=(10097358585079134610+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r138 inv (n/2) low
  · have site : (10097358585079134610+598349372392350941184*n)=(608446730977430075794+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths31.pay250 inv (n/2) low

private theorem branch14r4234 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (309272044781254605202+1196698744784701882368*n)) : Q P (309272044781254605202+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (309272044781254605202+1196698744784701882368*n)=(309272044781254605202+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths32.pay260 inv (n/2) low
  · have site : (309272044781254605202+1196698744784701882368*n)=(1505970789565956487570+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths33.pay268 inv (n/2) low

private theorem branch13r4234 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (309272044781254605202+598349372392350941184*n)) : Q P (309272044781254605202+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (309272044781254605202+598349372392350941184*n)=(309272044781254605202+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r4234 inv (n/2) low
  · have site : (309272044781254605202+598349372392350941184*n)=(907621417173605546386+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths31.pay254 inv (n/2) low

private theorem branch12r138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10097358585079134610+299174686196175470592*n)) : Q P (10097358585079134610+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (10097358585079134610+299174686196175470592*n)=(10097358585079134610+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r138 inv (n/2) low
  · have site : (10097358585079134610+299174686196175470592*n)=(309272044781254605202+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r4234 inv (n/2) low

private theorem branch13r2186 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (159684701683166869906+598349372392350941184*n)) : Q P (159684701683166869906+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (159684701683166869906+598349372392350941184*n)=(159684701683166869906+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths30.pay241 inv (n/2) low
  · have site : (159684701683166869906+598349372392350941184*n)=(758034074075517811090+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths31.pay252 inv (n/2) low

private theorem branch12r2186 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (159684701683166869906+299174686196175470592*n)) : Q P (159684701683166869906+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (159684701683166869906+299174686196175470592*n)=(159684701683166869906+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r2186 inv (n/2) low
  · have site : (159684701683166869906+299174686196175470592*n)=(458859387879342340498+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths29.pay235 inv (n/2) low

private theorem branch11r138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10097358585079134610+149587343098087735296*n)) : Q P (10097358585079134610+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (10097358585079134610+149587343098087735296*n)=(10097358585079134610+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r138 inv (n/2) low
  · have site : (10097358585079134610+149587343098087735296*n)=(159684701683166869906+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r2186 inv (n/2) low

private theorem branch15r29834 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2179113833507351296402+2393397489569403764736*n)) : Q P (2179113833507351296402+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (2179113833507351296402+2393397489569403764736*n)=(2179113833507351296402+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths34.pay274 inv (n/2) low
  · have site : (2179113833507351296402+2393397489569403764736*n)=(4572511323076755061138+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths34.pay277 inv (n/2) low

private theorem branch14r13450 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (982415088722649414034+1196698744784701882368*n)) : Q P (982415088722649414034+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (982415088722649414034+1196698744784701882368*n)=(982415088722649414034+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths33.pay264 inv (n/2) low
  · have site : (982415088722649414034+1196698744784701882368*n)=(2179113833507351296402+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r29834 inv (n/2) low

private theorem branch13r5258 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (384065716330298472850+598349372392350941184*n)) : Q P (384065716330298472850+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (384065716330298472850+598349372392350941184*n)=(384065716330298472850+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths30.pay245 inv (n/2) low
  · have site : (384065716330298472850+598349372392350941184*n)=(982415088722649414034+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r13450 inv (n/2) low

private theorem branch12r1162 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (84891030134123002258+299174686196175470592*n)) : Q P (84891030134123002258+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (84891030134123002258+299174686196175470592*n)=(84891030134123002258+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths27.pay223 inv (n/2) low
  · have site : (84891030134123002258+299174686196175470592*n)=(384065716330298472850+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r5258 inv (n/2) low

private theorem branch11r1162 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (84891030134123002258+149587343098087735296*n)) : Q P (84891030134123002258+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (84891030134123002258+149587343098087735296*n)=(84891030134123002258+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1162 inv (n/2) low
  · have site : (84891030134123002258+149587343098087735296*n)=(234478373232210737554+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths26.pay214 inv (n/2) low

private theorem branch10r138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10097358585079134610+74793671549043867648*n)) : Q P (10097358585079134610+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (10097358585079134610+74793671549043867648*n)=(10097358585079134610+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r138 inv (n/2) low
  · have site : (10097358585079134610+74793671549043867648*n)=(84891030134123002258+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1162 inv (n/2) low

private theorem branch9r138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10097358585079134610+37396835774521933824*n)) : Q P (10097358585079134610+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (10097358585079134610+37396835774521933824*n)=(10097358585079134610+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r138 inv (n/2) low
  · have site : (10097358585079134610+37396835774521933824*n)=(47494194359601068434+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths18.pay145 inv (n/2) low

private theorem branch9r394 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (28795776472340101522+37396835774521933824*n)) : Q P (28795776472340101522+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (28795776472340101522+37396835774521933824*n)=(28795776472340101522+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths16.pay133 inv (n/2) low
  · have site : (28795776472340101522+37396835774521933824*n)=(66192612246862035346+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths19.pay155 inv (n/2) low

private theorem branch8r138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10097358585079134610+18698417887260966912*n)) : Q P (10097358585079134610+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (10097358585079134610+18698417887260966912*n)=(10097358585079134610+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r138 inv (n/2) low
  · have site : (10097358585079134610+18698417887260966912*n)=(28795776472340101522+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r394 inv (n/2) low

private theorem branch7r10 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (748149641448651154+9349208943630483456*n)) : Q P (748149641448651154+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (748149641448651154+9349208943630483456*n)=(748149641448651154+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths6.pay50 inv (n/2) low
  · have site : (748149641448651154+9349208943630483456*n)=(10097358585079134610+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r138 inv (n/2) low

private theorem branch11r1738 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (126962470380460177810+149587343098087735296*n)) : Q P (126962470380460177810+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (126962470380460177810+149587343098087735296*n)=(126962470380460177810+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths25.pay200 inv (n/2) low
  · have site : (126962470380460177810+149587343098087735296*n)=(276549813478547913106+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths27.pay217 inv (n/2) low

private theorem branch10r714 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (52168798831416310162+74793671549043867648*n)) : Q P (52168798831416310162+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (52168798831416310162+74793671549043867648*n)=(52168798831416310162+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths21.pay173 inv (n/2) low
  · have site : (52168798831416310162+74793671549043867648*n)=(126962470380460177810+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1738 inv (n/2) low

private theorem branch9r202 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14771963056894376338+37396835774521933824*n)) : Q P (14771963056894376338+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (14771963056894376338+37396835774521933824*n)=(14771963056894376338+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths15.pay124 inv (n/2) low
  · have site : (14771963056894376338+37396835774521933824*n)=(52168798831416310162+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r714 inv (n/2) low

private theorem branch12r4042 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (295248231365808880018+299174686196175470592*n)) : Q P (295248231365808880018+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (295248231365808880018+299174686196175470592*n)=(295248231365808880018+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths28.pay230 inv (n/2) low
  · have site : (295248231365808880018+299174686196175470592*n)=(594422917561984350610+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths29.pay239 inv (n/2) low

private theorem branch11r1994 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145660888267721144722+149587343098087735296*n)) : Q P (145660888267721144722+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (145660888267721144722+149587343098087735296*n)=(145660888267721144722+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths25.pay205 inv (n/2) low
  · have site : (145660888267721144722+149587343098087735296*n)=(295248231365808880018+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r4042 inv (n/2) low

private theorem branch10r970 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (70867216718677277074+74793671549043867648*n)) : Q P (70867216718677277074+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (70867216718677277074+74793671549043867648*n)=(70867216718677277074+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths22.pay178 inv (n/2) low
  · have site : (70867216718677277074+74793671549043867648*n)=(145660888267721144722+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1994 inv (n/2) low

private theorem branch9r458 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (33470380944155343250+37396835774521933824*n)) : Q P (33470380944155343250+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (33470380944155343250+37396835774521933824*n)=(33470380944155343250+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths16.pay135 inv (n/2) low
  · have site : (33470380944155343250+37396835774521933824*n)=(70867216718677277074+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r970 inv (n/2) low

private theorem branch8r202 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14771963056894376338+18698417887260966912*n)) : Q P (14771963056894376338+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (14771963056894376338+18698417887260966912*n)=(14771963056894376338+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r202 inv (n/2) low
  · have site : (14771963056894376338+18698417887260966912*n)=(33470380944155343250+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r458 inv (n/2) low

private theorem branch7r74 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5422754113263892882+9349208943630483456*n)) : Q P (5422754113263892882+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (5422754113263892882+9349208943630483456*n)=(5422754113263892882+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths7.pay57 inv (n/2) low
  · have site : (5422754113263892882+9349208943630483456*n)=(14771963056894376338+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r202 inv (n/2) low

private theorem branch6r10 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (748149641448651154+4674604471815241728*n)) : Q P (748149641448651154+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (748149641448651154+4674604471815241728*n)=(748149641448651154+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r10 inv (n/2) low
  · have site : (748149641448651154+4674604471815241728*n)=(5422754113263892882+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r74 inv (n/2) low

private theorem branch5r10 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (748149641448651154+2337302235907620864*n)) : Q P (748149641448651154+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (748149641448651154+2337302235907620864*n)=(748149641448651154+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r10 inv (n/2) low
  · have site : (748149641448651154+2337302235907620864*n)=(3085451877356272018+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths1.pay13 inv (n/2) low

private theorem branch12r346 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (25289823118478670226+299174686196175470592*n)) : Q P (25289823118478670226+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (25289823118478670226+299174686196175470592*n)=(25289823118478670226+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths27.pay221 inv (n/2) low
  · have site : (25289823118478670226+299174686196175470592*n)=(324464509314654140818+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths29.pay232 inv (n/2) low

private theorem branch11r346 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (25289823118478670226+149587343098087735296*n)) : Q P (25289823118478670226+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (25289823118478670226+149587343098087735296*n)=(25289823118478670226+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r346 inv (n/2) low
  · have site : (25289823118478670226+149587343098087735296*n)=(174877166216566405522+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths26.pay209 inv (n/2) low

private theorem branch16r15706 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1147194896354136684946+4786794979138807529472*n)) : Q P (1147194896354136684946+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1147194896354136684946+4786794979138807529472*n)=(1147194896354136684946+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths34.pay279 inv (n/2) low
  · have site : (1147194896354136684946+4786794979138807529472*n)=(5933989875492944214418+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths35.pay280 inv (n/2) low

private theorem branch17r48474 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3540592385923540449682+9573589958277615058944*n)) : Q P (3540592385923540449682+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (3540592385923540449682+9573589958277615058944*n)=(3540592385923540449682+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths35.pay282 inv (n/2) low
  · have site : (3540592385923540449682+9573589958277615058944*n)=(13114182344201155508626+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths35.pay283 inv (n/2) low

private theorem branch16r48474 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3540592385923540449682+4786794979138807529472*n)) : Q P (3540592385923540449682+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (3540592385923540449682+4786794979138807529472*n)=(3540592385923540449682+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r48474 inv (n/2) low
  · have site : (3540592385923540449682+4786794979138807529472*n)=(8327387365062347979154+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths35.pay281 inv (n/2) low

private theorem branch15r15706 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1147194896354136684946+2393397489569403764736*n)) : Q P (1147194896354136684946+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1147194896354136684946+2393397489569403764736*n)=(1147194896354136684946+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r15706 inv (n/2) low
  · have site : (1147194896354136684946+2393397489569403764736*n)=(3540592385923540449682+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r48474 inv (n/2) low

private theorem branch14r15706 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1147194896354136684946+1196698744784701882368*n)) : Q P (1147194896354136684946+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (1147194896354136684946+1196698744784701882368*n)=(1147194896354136684946+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r15706 inv (n/2) low
  · have site : (1147194896354136684946+1196698744784701882368*n)=(2343893641138838567314+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths34.pay272 inv (n/2) low

private theorem branch13r7514 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (548845523961785743762+598349372392350941184*n)) : Q P (548845523961785743762+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (548845523961785743762+598349372392350941184*n)=(548845523961785743762+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths31.pay248 inv (n/2) low
  · have site : (548845523961785743762+598349372392350941184*n)=(1147194896354136684946+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r15706 inv (n/2) low

private theorem branch12r3418 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (249670837765610273170+299174686196175470592*n)) : Q P (249670837765610273170+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (249670837765610273170+299174686196175470592*n)=(249670837765610273170+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths28.pay227 inv (n/2) low
  · have site : (249670837765610273170+299174686196175470592*n)=(548845523961785743762+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r7514 inv (n/2) low

private theorem branch11r1370 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (100083494667522537874+149587343098087735296*n)) : Q P (100083494667522537874+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (100083494667522537874+149587343098087735296*n)=(100083494667522537874+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths24.pay198 inv (n/2) low
  · have site : (100083494667522537874+149587343098087735296*n)=(249670837765610273170+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3418 inv (n/2) low

private theorem branch10r346 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (25289823118478670226+74793671549043867648*n)) : Q P (25289823118478670226+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (25289823118478670226+74793671549043867648*n)=(25289823118478670226+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r346 inv (n/2) low
  · have site : (25289823118478670226+74793671549043867648*n)=(100083494667522537874+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1370 inv (n/2) low

private theorem branch9r346 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (25289823118478670226+37396835774521933824*n)) : Q P (25289823118478670226+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (25289823118478670226+37396835774521933824*n)=(25289823118478670226+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r346 inv (n/2) low
  · have site : (25289823118478670226+37396835774521933824*n)=(62686658893000604050+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths19.pay154 inv (n/2) low

private theorem branch8r90 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6591405231217703314+18698417887260966912*n)) : Q P (6591405231217703314+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (6591405231217703314+18698417887260966912*n)=(6591405231217703314+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths10.pay87 inv (n/2) low
  · have site : (6591405231217703314+18698417887260966912*n)=(25289823118478670226+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r346 inv (n/2) low

private theorem branch15r1242 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90734285723892054418+2393397489569403764736*n)) : Q P (90734285723892054418+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (90734285723892054418+2393397489569403764736*n)=(90734285723892054418+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths34.pay273 inv (n/2) low
  · have site : (90734285723892054418+2393397489569403764736*n)=(2484131775293295819154+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths34.pay276 inv (n/2) low

private theorem branch14r1242 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90734285723892054418+1196698744784701882368*n)) : Q P (90734285723892054418+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (90734285723892054418+1196698744784701882368*n)=(90734285723892054418+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r1242 inv (n/2) low
  · have site : (90734285723892054418+1196698744784701882368*n)=(1287433030508593936786+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths33.pay267 inv (n/2) low

private theorem branch14r9434 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (689083658116242995602+1196698744784701882368*n)) : Q P (689083658116242995602+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (689083658116242995602+1196698744784701882368*n)=(689083658116242995602+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths32.pay262 inv (n/2) low
  · have site : (689083658116242995602+1196698744784701882368*n)=(1885782402900944877970+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths33.pay270 inv (n/2) low

private theorem branch13r1242 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90734285723892054418+598349372392350941184*n)) : Q P (90734285723892054418+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (90734285723892054418+598349372392350941184*n)=(90734285723892054418+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r1242 inv (n/2) low
  · have site : (90734285723892054418+598349372392350941184*n)=(689083658116242995602+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r9434 inv (n/2) low

private theorem branch13r5338 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (389908971920067525010+598349372392350941184*n)) : Q P (389908971920067525010+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (389908971920067525010+598349372392350941184*n)=(389908971920067525010+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths30.pay246 inv (n/2) low
  · have site : (389908971920067525010+598349372392350941184*n)=(988258344312418466194+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths32.pay257 inv (n/2) low

private theorem branch12r1242 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90734285723892054418+299174686196175470592*n)) : Q P (90734285723892054418+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (90734285723892054418+299174686196175470592*n)=(90734285723892054418+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r1242 inv (n/2) low
  · have site : (90734285723892054418+299174686196175470592*n)=(389908971920067525010+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r5338 inv (n/2) low

private theorem branch13r3290 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (240321628821979789714+598349372392350941184*n)) : Q P (240321628821979789714+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (240321628821979789714+598349372392350941184*n)=(240321628821979789714+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths30.pay242 inv (n/2) low
  · have site : (240321628821979789714+598349372392350941184*n)=(838671001214330730898+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths31.pay253 inv (n/2) low

private theorem branch13r7386 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (539496315018155260306+598349372392350941184*n)) : Q P (539496315018155260306+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (539496315018155260306+598349372392350941184*n)=(539496315018155260306+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths30.pay247 inv (n/2) low
  · have site : (539496315018155260306+598349372392350941184*n)=(1137845687410506201490+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths32.pay258 inv (n/2) low

private theorem branch12r3290 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (240321628821979789714+299174686196175470592*n)) : Q P (240321628821979789714+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (240321628821979789714+299174686196175470592*n)=(240321628821979789714+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r3290 inv (n/2) low
  · have site : (240321628821979789714+299174686196175470592*n)=(539496315018155260306+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r7386 inv (n/2) low

private theorem branch11r1242 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90734285723892054418+149587343098087735296*n)) : Q P (90734285723892054418+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (90734285723892054418+149587343098087735296*n)=(90734285723892054418+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1242 inv (n/2) low
  · have site : (90734285723892054418+149587343098087735296*n)=(240321628821979789714+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3290 inv (n/2) low

private theorem branch10r218 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15940614174848186770+74793671549043867648*n)) : Q P (15940614174848186770+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (15940614174848186770+74793671549043867648*n)=(15940614174848186770+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths20.pay165 inv (n/2) low
  · have site : (15940614174848186770+74793671549043867648*n)=(90734285723892054418+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1242 inv (n/2) low

private theorem branch13r4826 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (352512136145545591186+598349372392350941184*n)) : Q P (352512136145545591186+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (352512136145545591186+598349372392350941184*n)=(352512136145545591186+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths30.pay244 inv (n/2) low
  · have site : (352512136145545591186+598349372392350941184*n)=(950861508537896532370+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths32.pay256 inv (n/2) low

private theorem branch12r730 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (53337449949370120594+299174686196175470592*n)) : Q P (53337449949370120594+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (53337449949370120594+299174686196175470592*n)=(53337449949370120594+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths27.pay222 inv (n/2) low
  · have site : (53337449949370120594+299174686196175470592*n)=(352512136145545591186+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r4826 inv (n/2) low

private theorem branch12r2778 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (202924793047457855890+299174686196175470592*n)) : Q P (202924793047457855890+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (202924793047457855890+299174686196175470592*n)=(202924793047457855890+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths28.pay226 inv (n/2) low
  · have site : (202924793047457855890+299174686196175470592*n)=(502099479243633326482+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths29.pay236 inv (n/2) low

private theorem branch11r730 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (53337449949370120594+149587343098087735296*n)) : Q P (53337449949370120594+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (53337449949370120594+149587343098087735296*n)=(53337449949370120594+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r730 inv (n/2) low
  · have site : (53337449949370120594+149587343098087735296*n)=(202924793047457855890+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r2778 inv (n/2) low

private theorem branch12r3802 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (277718464596501723538+299174686196175470592*n)) : Q P (277718464596501723538+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (277718464596501723538+299174686196175470592*n)=(277718464596501723538+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths28.pay228 inv (n/2) low
  · have site : (277718464596501723538+299174686196175470592*n)=(576893150792677194130+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths29.pay237 inv (n/2) low

private theorem branch11r1754 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (128131121498413988242+149587343098087735296*n)) : Q P (128131121498413988242+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (128131121498413988242+149587343098087735296*n)=(128131121498413988242+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths25.pay201 inv (n/2) low
  · have site : (128131121498413988242+149587343098087735296*n)=(277718464596501723538+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3802 inv (n/2) low

private theorem branch10r730 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (53337449949370120594+74793671549043867648*n)) : Q P (53337449949370120594+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (53337449949370120594+74793671549043867648*n)=(53337449949370120594+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r730 inv (n/2) low
  · have site : (53337449949370120594+74793671549043867648*n)=(128131121498413988242+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1754 inv (n/2) low

private theorem branch9r218 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15940614174848186770+37396835774521933824*n)) : Q P (15940614174848186770+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (15940614174848186770+37396835774521933824*n)=(15940614174848186770+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r218 inv (n/2) low
  · have site : (15940614174848186770+37396835774521933824*n)=(53337449949370120594+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r730 inv (n/2) low

private theorem branch8r218 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15940614174848186770+18698417887260966912*n)) : Q P (15940614174848186770+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (15940614174848186770+18698417887260966912*n)=(15940614174848186770+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r218 inv (n/2) low
  · have site : (15940614174848186770+18698417887260966912*n)=(34639032062109153682+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths14.pay112 inv (n/2) low

private theorem branch7r90 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6591405231217703314+9349208943630483456*n)) : Q P (6591405231217703314+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (6591405231217703314+9349208943630483456*n)=(6591405231217703314+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r90 inv (n/2) low
  · have site : (6591405231217703314+9349208943630483456*n)=(15940614174848186770+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r218 inv (n/2) low

private theorem branch6r26 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1916800759402461586+4674604471815241728*n)) : Q P (1916800759402461586+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1916800759402461586+4674604471815241728*n)=(1916800759402461586+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths3.pay24 inv (n/2) low
  · have site : (1916800759402461586+4674604471815241728*n)=(6591405231217703314+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r90 inv (n/2) low

private theorem branch5r26 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1916800759402461586+2337302235907620864*n)) : Q P (1916800759402461586+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1916800759402461586+2337302235907620864*n)=(1916800759402461586+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r26 inv (n/2) low
  · have site : (1916800759402461586+2337302235907620864*n)=(4254102995310082450+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths2.pay17 inv (n/2) low

private theorem branch4r10 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (748149641448651154+1168651117953810432*n)) : Q P (748149641448651154+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (748149641448651154+1168651117953810432*n)=(748149641448651154+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r10 inv (n/2) low
  · have site : (748149641448651154+1168651117953810432*n)=(1916800759402461586+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r26 inv (n/2) low

private theorem branch3r2 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (163824082471745938+584325558976905216*n)) : Q P (163824082471745938+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (163824082471745938+584325558976905216*n)=(163824082471745938+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r2 inv (n/2) low
  · have site : (163824082471745938+584325558976905216*n)=(748149641448651154+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r10 inv (n/2) low

private theorem branch2r2 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (163824082471745938+292162779488452608*n)) : Q P (163824082471745938+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (163824082471745938+292162779488452608*n)=(163824082471745938+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r2 inv (n/2) low
  · have site : (163824082471745938+292162779488452608*n)=(455986861960198546+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths0.pay0 inv (n/2) low

private theorem branch1r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17742692727519634+146081389744226304*n)) : Q P (17742692727519634+146081389744226304*n) := by
  by_cases even : n%2=0
  · have site : (17742692727519634+146081389744226304*n)=(17742692727519634+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r0 inv (n/2) low
  · have site : (17742692727519634+146081389744226304*n)=(163824082471745938+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r2 inv (n/2) low

private theorem branch8r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90783387599632786+18698417887260966912*n)) : Q P (90783387599632786+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (90783387599632786+18698417887260966912*n)=(90783387599632786+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths9.pay79 inv (n/2) low
  · have site : (90783387599632786+18698417887260966912*n)=(18789201274860599698+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths11.pay95 inv (n/2) low

private theorem branch7r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90783387599632786+9349208943630483456*n)) : Q P (90783387599632786+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (90783387599632786+9349208943630483456*n)=(90783387599632786+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r1 inv (n/2) low
  · have site : (90783387599632786+9349208943630483456*n)=(9439992331230116242+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths7.pay62 inv (n/2) low

private theorem branch8r193 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14114596803045357970+18698417887260966912*n)) : Q P (14114596803045357970+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (14114596803045357970+18698417887260966912*n)=(14114596803045357970+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths11.pay92 inv (n/2) low
  · have site : (14114596803045357970+18698417887260966912*n)=(32813014690306324882+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths13.pay110 inv (n/2) low

private theorem branch7r65 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4765387859414874514+9349208943630483456*n)) : Q P (4765387859414874514+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (4765387859414874514+9349208943630483456*n)=(4765387859414874514+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths7.pay56 inv (n/2) low
  · have site : (4765387859414874514+9349208943630483456*n)=(14114596803045357970+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r193 inv (n/2) low

private theorem branch6r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90783387599632786+4674604471815241728*n)) : Q P (90783387599632786+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (90783387599632786+4674604471815241728*n)=(90783387599632786+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r1 inv (n/2) low
  · have site : (90783387599632786+4674604471815241728*n)=(4765387859414874514+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r65 inv (n/2) low

private theorem branch9r33 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2428085623507253650+37396835774521933824*n)) : Q P (2428085623507253650+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (2428085623507253650+37396835774521933824*n)=(2428085623507253650+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths14.pay114 inv (n/2) low
  · have site : (2428085623507253650+37396835774521933824*n)=(39824921398029187474+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths17.pay139 inv (n/2) low

private theorem branch8r33 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2428085623507253650+18698417887260966912*n)) : Q P (2428085623507253650+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (2428085623507253650+18698417887260966912*n)=(2428085623507253650+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r33 inv (n/2) low
  · have site : (2428085623507253650+18698417887260966912*n)=(21126503510768220562+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths12.pay98 inv (n/2) low

private theorem branch7r33 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2428085623507253650+9349208943630483456*n)) : Q P (2428085623507253650+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (2428085623507253650+9349208943630483456*n)=(2428085623507253650+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r33 inv (n/2) low
  · have site : (2428085623507253650+9349208943630483456*n)=(11777294567137737106+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths8.pay68 inv (n/2) low

private theorem branch9r97 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7102690095322495378+37396835774521933824*n)) : Q P (7102690095322495378+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (7102690095322495378+37396835774521933824*n)=(7102690095322495378+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths15.pay120 inv (n/2) low
  · have site : (7102690095322495378+37396835774521933824*n)=(44499525869844429202+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths17.pay143 inv (n/2) low

private theorem branch8r97 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7102690095322495378+18698417887260966912*n)) : Q P (7102690095322495378+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (7102690095322495378+18698417887260966912*n)=(7102690095322495378+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r97 inv (n/2) low
  · have site : (7102690095322495378+18698417887260966912*n)=(25801107982583462290+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths13.pay104 inv (n/2) low

private theorem branch7r97 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7102690095322495378+9349208943630483456*n)) : Q P (7102690095322495378+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (7102690095322495378+9349208943630483456*n)=(7102690095322495378+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r97 inv (n/2) low
  · have site : (7102690095322495378+9349208943630483456*n)=(16451899038952978834+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths9.pay74 inv (n/2) low

private theorem branch6r33 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2428085623507253650+4674604471815241728*n)) : Q P (2428085623507253650+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (2428085623507253650+4674604471815241728*n)=(2428085623507253650+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r33 inv (n/2) low
  · have site : (2428085623507253650+4674604471815241728*n)=(7102690095322495378+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r97 inv (n/2) low

private theorem branch5r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90783387599632786+2337302235907620864*n)) : Q P (90783387599632786+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (90783387599632786+2337302235907620864*n)=(90783387599632786+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r1 inv (n/2) low
  · have site : (90783387599632786+2337302235907620864*n)=(2428085623507253650+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r33 inv (n/2) low

private theorem branch9r337 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (24632456864629651858+37396835774521933824*n)) : Q P (24632456864629651858+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (24632456864629651858+37396835774521933824*n)=(24632456864629651858+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths16.pay130 inv (n/2) low
  · have site : (24632456864629651858+37396835774521933824*n)=(62029292639151585682+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths19.pay152 inv (n/2) low

private theorem branch8r81 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5934038977368684946+18698417887260966912*n)) : Q P (5934038977368684946+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (5934038977368684946+18698417887260966912*n)=(5934038977368684946+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths10.pay85 inv (n/2) low
  · have site : (5934038977368684946+18698417887260966912*n)=(24632456864629651858+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r337 inv (n/2) low

private theorem branch7r81 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5934038977368684946+9349208943630483456*n)) : Q P (5934038977368684946+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (5934038977368684946+9349208943630483456*n)=(5934038977368684946+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r81 inv (n/2) low
  · have site : (5934038977368684946+9349208943630483456*n)=(15283247920999168402+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths9.pay72 inv (n/2) low

private theorem branch6r17 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1259434505553443218+4674604471815241728*n)) : Q P (1259434505553443218+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1259434505553443218+4674604471815241728*n)=(1259434505553443218+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths2.pay20 inv (n/2) low
  · have site : (1259434505553443218+4674604471815241728*n)=(5934038977368684946+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r81 inv (n/2) low

private theorem branch9r49 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3596736741461064082+37396835774521933824*n)) : Q P (3596736741461064082+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (3596736741461064082+37396835774521933824*n)=(3596736741461064082+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths14.pay115 inv (n/2) low
  · have site : (3596736741461064082+37396835774521933824*n)=(40993572515982997906+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths17.pay140 inv (n/2) low

private theorem branch11r1841 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (134485661952287832466+149587343098087735296*n)) : Q P (134485661952287832466+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (134485661952287832466+149587343098087735296*n)=(134485661952287832466+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths25.pay202 inv (n/2) low
  · have site : (134485661952287832466+149587343098087735296*n)=(284073005050375567762+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths27.pay218 inv (n/2) low

private theorem branch10r817 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (59691990403243964818+74793671549043867648*n)) : Q P (59691990403243964818+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (59691990403243964818+74793671549043867648*n)=(59691990403243964818+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths22.pay176 inv (n/2) low
  · have site : (59691990403243964818+74793671549043867648*n)=(134485661952287832466+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1841 inv (n/2) low

private theorem branch9r305 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (22295154628722030994+37396835774521933824*n)) : Q P (22295154628722030994+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (22295154628722030994+37396835774521933824*n)=(22295154628722030994+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths16.pay128 inv (n/2) low
  · have site : (22295154628722030994+37396835774521933824*n)=(59691990403243964818+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r817 inv (n/2) low

private theorem branch8r49 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3596736741461064082+18698417887260966912*n)) : Q P (3596736741461064082+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (3596736741461064082+18698417887260966912*n)=(3596736741461064082+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r49 inv (n/2) low
  · have site : (3596736741461064082+18698417887260966912*n)=(22295154628722030994+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r305 inv (n/2) low

private theorem branch10r433 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (31644363572352514450+74793671549043867648*n)) : Q P (31644363572352514450+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (31644363572352514450+74793671549043867648*n)=(31644363572352514450+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths20.pay166 inv (n/2) low
  · have site : (31644363572352514450+74793671549043867648*n)=(106438035121396382098+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths22.pay183 inv (n/2) low

private theorem branch9r433 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (31644363572352514450+37396835774521933824*n)) : Q P (31644363572352514450+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (31644363572352514450+37396835774521933824*n)=(31644363572352514450+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r433 inv (n/2) low
  · have site : (31644363572352514450+37396835774521933824*n)=(69041199346874448274+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths19.pay156 inv (n/2) low

private theorem branch8r177 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (12945945685091547538+18698417887260966912*n)) : Q P (12945945685091547538+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (12945945685091547538+18698417887260966912*n)=(12945945685091547538+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths11.pay90 inv (n/2) low
  · have site : (12945945685091547538+18698417887260966912*n)=(31644363572352514450+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r433 inv (n/2) low

private theorem branch7r49 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3596736741461064082+9349208943630483456*n)) : Q P (3596736741461064082+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (3596736741461064082+9349208943630483456*n)=(3596736741461064082+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r49 inv (n/2) low
  · have site : (3596736741461064082+9349208943630483456*n)=(12945945685091547538+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r177 inv (n/2) low

private theorem branch6r49 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3596736741461064082+4674604471815241728*n)) : Q P (3596736741461064082+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (3596736741461064082+4674604471815241728*n)=(3596736741461064082+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r49 inv (n/2) low
  · have site : (3596736741461064082+4674604471815241728*n)=(8271341213276305810+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths5.pay43 inv (n/2) low

private theorem branch5r17 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1259434505553443218+2337302235907620864*n)) : Q P (1259434505553443218+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1259434505553443218+2337302235907620864*n)=(1259434505553443218+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r17 inv (n/2) low
  · have site : (1259434505553443218+2337302235907620864*n)=(3596736741461064082+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r49 inv (n/2) low

private theorem branch4r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90783387599632786+1168651117953810432*n)) : Q P (90783387599632786+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (90783387599632786+1168651117953810432*n)=(90783387599632786+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r1 inv (n/2) low
  · have site : (90783387599632786+1168651117953810432*n)=(1259434505553443218+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r17 inv (n/2) low

private theorem branch6r57 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4181062300437969298+4674604471815241728*n)) : Q P (4181062300437969298+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (4181062300437969298+4674604471815241728*n)=(4181062300437969298+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths3.pay30 inv (n/2) low
  · have site : (4181062300437969298+4674604471815241728*n)=(8855666772253211026+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths5.pay45 inv (n/2) low

private theorem branch5r25 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1843760064530348434+2337302235907620864*n)) : Q P (1843760064530348434+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1843760064530348434+2337302235907620864*n)=(1843760064530348434+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths1.pay9 inv (n/2) low
  · have site : (1843760064530348434+2337302235907620864*n)=(4181062300437969298+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r57 inv (n/2) low

private theorem branch4r9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (675108946576538002+1168651117953810432*n)) : Q P (675108946576538002+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (675108946576538002+1168651117953810432*n)=(675108946576538002+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths0.pay4 inv (n/2) low
  · have site : (675108946576538002+1168651117953810432*n)=(1843760064530348434+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r25 inv (n/2) low

private theorem branch3r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90783387599632786+584325558976905216*n)) : Q P (90783387599632786+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (90783387599632786+584325558976905216*n)=(90783387599632786+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r1 inv (n/2) low
  · have site : (90783387599632786+584325558976905216*n)=(675108946576538002+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r9 inv (n/2) low

private theorem branch9r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (382946167088085394+37396835774521933824*n)) : Q P (382946167088085394+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (382946167088085394+37396835774521933824*n)=(382946167088085394+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths14.pay113 inv (n/2) low
  · have site : (382946167088085394+37396835774521933824*n)=(37779781941610019218+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths17.pay137 inv (n/2) low

private theorem branch8r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (382946167088085394+18698417887260966912*n)) : Q P (382946167088085394+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (382946167088085394+18698417887260966912*n)=(382946167088085394+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r5 inv (n/2) low
  · have site : (382946167088085394+18698417887260966912*n)=(19081364054349052306+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths12.pay96 inv (n/2) low

private theorem branch7r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (382946167088085394+9349208943630483456*n)) : Q P (382946167088085394+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (382946167088085394+9349208943630483456*n)=(382946167088085394+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r5 inv (n/2) low
  · have site : (382946167088085394+9349208943630483456*n)=(9732155110718568850+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths7.pay63 inv (n/2) low

private theorem branch6r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (382946167088085394+4674604471815241728*n)) : Q P (382946167088085394+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (382946167088085394+4674604471815241728*n)=(382946167088085394+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r5 inv (n/2) low
  · have site : (382946167088085394+4674604471815241728*n)=(5057550638903327122+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths4.pay34 inv (n/2) low

private theorem branch8r101 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7394852874810947986+18698417887260966912*n)) : Q P (7394852874810947986+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (7394852874810947986+18698417887260966912*n)=(7394852874810947986+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths11.pay88 inv (n/2) low
  · have site : (7394852874810947986+18698417887260966912*n)=(26093270762071914898+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths13.pay105 inv (n/2) low

private theorem branch7r101 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7394852874810947986+9349208943630483456*n)) : Q P (7394852874810947986+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (7394852874810947986+9349208943630483456*n)=(7394852874810947986+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r101 inv (n/2) low
  · have site : (7394852874810947986+9349208943630483456*n)=(16744061818441431442+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths9.pay76 inv (n/2) low

private theorem branch6r37 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2720248402995706258+4674604471815241728*n)) : Q P (2720248402995706258+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (2720248402995706258+4674604471815241728*n)=(2720248402995706258+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths3.pay27 inv (n/2) low
  · have site : (2720248402995706258+4674604471815241728*n)=(7394852874810947986+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r101 inv (n/2) low

private theorem branch5r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (382946167088085394+2337302235907620864*n)) : Q P (382946167088085394+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (382946167088085394+2337302235907620864*n)=(382946167088085394+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r5 inv (n/2) low
  · have site : (382946167088085394+2337302235907620864*n)=(2720248402995706258+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r37 inv (n/2) low

private theorem branch10r149 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10900806228672379282+74793671549043867648*n)) : Q P (10900806228672379282+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (10900806228672379282+74793671549043867648*n)=(10900806228672379282+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths20.pay164 inv (n/2) low
  · have site : (10900806228672379282+74793671549043867648*n)=(85694477777716246930+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths22.pay180 inv (n/2) low

private theorem branch9r149 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10900806228672379282+37396835774521933824*n)) : Q P (10900806228672379282+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (10900806228672379282+37396835774521933824*n)=(10900806228672379282+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r149 inv (n/2) low
  · have site : (10900806228672379282+37396835774521933824*n)=(48297642003194313106+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths18.pay146 inv (n/2) low

private theorem branch8r149 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10900806228672379282+18698417887260966912*n)) : Q P (10900806228672379282+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (10900806228672379282+18698417887260966912*n)=(10900806228672379282+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r149 inv (n/2) low
  · have site : (10900806228672379282+18698417887260966912*n)=(29599224115933346194+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths13.pay108 inv (n/2) low

private theorem branch7r21 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1551597285041895826+9349208943630483456*n)) : Q P (1551597285041895826+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (1551597285041895826+9349208943630483456*n)=(1551597285041895826+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths6.pay52 inv (n/2) low
  · have site : (1551597285041895826+9349208943630483456*n)=(10900806228672379282+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r149 inv (n/2) low

private theorem branch7r85 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6226201756857137554+9349208943630483456*n)) : Q P (6226201756857137554+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (6226201756857137554+9349208943630483456*n)=(6226201756857137554+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths7.pay58 inv (n/2) low
  · have site : (6226201756857137554+9349208943630483456*n)=(15575410700487621010+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths9.pay73 inv (n/2) low

private theorem branch6r21 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1551597285041895826+4674604471815241728*n)) : Q P (1551597285041895826+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1551597285041895826+4674604471815241728*n)=(1551597285041895826+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r21 inv (n/2) low
  · have site : (1551597285041895826+4674604471815241728*n)=(6226201756857137554+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r85 inv (n/2) low

private theorem branch10r565 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (41285735295471450514+74793671549043867648*n)) : Q P (41285735295471450514+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (41285735295471450514+74793671549043867648*n)=(41285735295471450514+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths21.pay171 inv (n/2) low
  · have site : (41285735295471450514+74793671549043867648*n)=(116079406844515318162+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths23.pay187 inv (n/2) low

private theorem branch9r53 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3888899520949516690+37396835774521933824*n)) : Q P (3888899520949516690+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (3888899520949516690+37396835774521933824*n)=(3888899520949516690+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths14.pay116 inv (n/2) low
  · have site : (3888899520949516690+37396835774521933824*n)=(41285735295471450514+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r565 inv (n/2) low

private theorem branch9r309 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (22587317408210483602+37396835774521933824*n)) : Q P (22587317408210483602+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (22587317408210483602+37396835774521933824*n)=(22587317408210483602+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths16.pay129 inv (n/2) low
  · have site : (22587317408210483602+37396835774521933824*n)=(59984153182732417426+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths18.pay151 inv (n/2) low

private theorem branch8r53 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3888899520949516690+18698417887260966912*n)) : Q P (3888899520949516690+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (3888899520949516690+18698417887260966912*n)=(3888899520949516690+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r53 inv (n/2) low
  · have site : (3888899520949516690+18698417887260966912*n)=(22587317408210483602+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r309 inv (n/2) low

private theorem branch9r181 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (13238108464580000146+37396835774521933824*n)) : Q P (13238108464580000146+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (13238108464580000146+37396835774521933824*n)=(13238108464580000146+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths15.pay122 inv (n/2) low
  · have site : (13238108464580000146+37396835774521933824*n)=(50634944239101933970+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths18.pay147 inv (n/2) low

private theorem branch8r181 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (13238108464580000146+18698417887260966912*n)) : Q P (13238108464580000146+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (13238108464580000146+18698417887260966912*n)=(13238108464580000146+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r181 inv (n/2) low
  · have site : (13238108464580000146+18698417887260966912*n)=(31936526351840967058+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths13.pay109 inv (n/2) low

private theorem branch7r53 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3888899520949516690+9349208943630483456*n)) : Q P (3888899520949516690+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (3888899520949516690+9349208943630483456*n)=(3888899520949516690+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r53 inv (n/2) low
  · have site : (3888899520949516690+9349208943630483456*n)=(13238108464580000146+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r181 inv (n/2) low

private theorem branch6r53 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3888899520949516690+4674604471815241728*n)) : Q P (3888899520949516690+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (3888899520949516690+4674604471815241728*n)=(3888899520949516690+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r53 inv (n/2) low
  · have site : (3888899520949516690+4674604471815241728*n)=(8563503992764758418+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths5.pay44 inv (n/2) low

private theorem branch5r21 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1551597285041895826+2337302235907620864*n)) : Q P (1551597285041895826+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1551597285041895826+2337302235907620864*n)=(1551597285041895826+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r21 inv (n/2) low
  · have site : (1551597285041895826+2337302235907620864*n)=(3888899520949516690+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r53 inv (n/2) low

private theorem branch4r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (382946167088085394+1168651117953810432*n)) : Q P (382946167088085394+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (382946167088085394+1168651117953810432*n)=(382946167088085394+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r5 inv (n/2) low
  · have site : (382946167088085394+1168651117953810432*n)=(1551597285041895826+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r21 inv (n/2) low

private theorem branch6r13 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (967271726064990610+4674604471815241728*n)) : Q P (967271726064990610+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (967271726064990610+4674604471815241728*n)=(967271726064990610+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths2.pay18 inv (n/2) low
  · have site : (967271726064990610+4674604471815241728*n)=(5641876197880232338+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths4.pay35 inv (n/2) low

private theorem branch7r45 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3304573961972611474+9349208943630483456*n)) : Q P (3304573961972611474+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (3304573961972611474+9349208943630483456*n)=(3304573961972611474+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths6.pay55 inv (n/2) low
  · have site : (3304573961972611474+9349208943630483456*n)=(12653782905603094930+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths8.pay70 inv (n/2) low

private theorem branch6r45 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3304573961972611474+4674604471815241728*n)) : Q P (3304573961972611474+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (3304573961972611474+4674604471815241728*n)=(3304573961972611474+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r45 inv (n/2) low
  · have site : (3304573961972611474+4674604471815241728*n)=(7979178433787853202+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths5.pay41 inv (n/2) low

private theorem branch5r13 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (967271726064990610+2337302235907620864*n)) : Q P (967271726064990610+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (967271726064990610+2337302235907620864*n)=(967271726064990610+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r13 inv (n/2) low
  · have site : (967271726064990610+2337302235907620864*n)=(3304573961972611474+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r45 inv (n/2) low

private theorem branch8r29 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2135922844018801042+18698417887260966912*n)) : Q P (2135922844018801042+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (2135922844018801042+18698417887260966912*n)=(2135922844018801042+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths10.pay80 inv (n/2) low
  · have site : (2135922844018801042+18698417887260966912*n)=(20834340731279767954+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths12.pay97 inv (n/2) low

private theorem branch7r29 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2135922844018801042+9349208943630483456*n)) : Q P (2135922844018801042+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (2135922844018801042+9349208943630483456*n)=(2135922844018801042+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r29 inv (n/2) low
  · have site : (2135922844018801042+9349208943630483456*n)=(11485131787649284498+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths8.pay67 inv (n/2) low

private theorem branch6r29 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2135922844018801042+4674604471815241728*n)) : Q P (2135922844018801042+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (2135922844018801042+4674604471815241728*n)=(2135922844018801042+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r29 inv (n/2) low
  · have site : (2135922844018801042+4674604471815241728*n)=(6810527315834042770+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths4.pay39 inv (n/2) low

private theorem branch8r61 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4473225079926421906+18698417887260966912*n)) : Q P (4473225079926421906+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (4473225079926421906+18698417887260966912*n)=(4473225079926421906+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths10.pay81 inv (n/2) low
  · have site : (4473225079926421906+18698417887260966912*n)=(23171642967187388818+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths12.pay100 inv (n/2) low

private theorem branch7r61 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4473225079926421906+9349208943630483456*n)) : Q P (4473225079926421906+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (4473225079926421906+9349208943630483456*n)=(4473225079926421906+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r61 inv (n/2) low
  · have site : (4473225079926421906+9349208943630483456*n)=(13822434023556905362+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths8.pay71 inv (n/2) low

private theorem branch6r61 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4473225079926421906+4674604471815241728*n)) : Q P (4473225079926421906+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (4473225079926421906+4674604471815241728*n)=(4473225079926421906+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r61 inv (n/2) low
  · have site : (4473225079926421906+4674604471815241728*n)=(9147829551741663634+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths6.pay48 inv (n/2) low

private theorem branch5r29 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2135922844018801042+2337302235907620864*n)) : Q P (2135922844018801042+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (2135922844018801042+2337302235907620864*n)=(2135922844018801042+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r29 inv (n/2) low
  · have site : (2135922844018801042+2337302235907620864*n)=(4473225079926421906+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r61 inv (n/2) low

private theorem branch4r13 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (967271726064990610+1168651117953810432*n)) : Q P (967271726064990610+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (967271726064990610+1168651117953810432*n)=(967271726064990610+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r13 inv (n/2) low
  · have site : (967271726064990610+1168651117953810432*n)=(2135922844018801042+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r29 inv (n/2) low

private theorem branch3r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (382946167088085394+584325558976905216*n)) : Q P (382946167088085394+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (382946167088085394+584325558976905216*n)=(382946167088085394+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r5 inv (n/2) low
  · have site : (382946167088085394+584325558976905216*n)=(967271726064990610+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r13 inv (n/2) low

private theorem branch2r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90783387599632786+292162779488452608*n)) : Q P (90783387599632786+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (90783387599632786+292162779488452608*n)=(90783387599632786+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r1 inv (n/2) low
  · have site : (90783387599632786+292162779488452608*n)=(382946167088085394+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r5 inv (n/2) low

private theorem branch9r131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (9586073720974342546+37396835774521933824*n)) : Q P (9586073720974342546+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (9586073720974342546+37396835774521933824*n)=(9586073720974342546+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths15.pay121 inv (n/2) low
  · have site : (9586073720974342546+37396835774521933824*n)=(46982909495496276370+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths18.pay144 inv (n/2) low

private theorem branch8r131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (9586073720974342546+18698417887260966912*n)) : Q P (9586073720974342546+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (9586073720974342546+18698417887260966912*n)=(9586073720974342546+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r131 inv (n/2) low
  · have site : (9586073720974342546+18698417887260966912*n)=(28284491608235309458+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths13.pay107 inv (n/2) low

private theorem branch7r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (236864777343859090+9349208943630483456*n)) : Q P (236864777343859090+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (236864777343859090+9349208943630483456*n)=(236864777343859090+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths6.pay49 inv (n/2) low
  · have site : (236864777343859090+9349208943630483456*n)=(9586073720974342546+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r131 inv (n/2) low

private theorem branch8r67 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4911469249159100818+18698417887260966912*n)) : Q P (4911469249159100818+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (4911469249159100818+18698417887260966912*n)=(4911469249159100818+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths10.pay82 inv (n/2) low
  · have site : (4911469249159100818+18698417887260966912*n)=(23609887136420067730+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths12.pay101 inv (n/2) low

private theorem branch10r451 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (32959096080050551186+74793671549043867648*n)) : Q P (32959096080050551186+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (32959096080050551186+74793671549043867648*n)=(32959096080050551186+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths21.pay168 inv (n/2) low
  · have site : (32959096080050551186+74793671549043867648*n)=(107752767629094418834+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths23.pay185 inv (n/2) low

private theorem branch11r1987 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145149603403616352658+149587343098087735296*n)) : Q P (145149603403616352658+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (145149603403616352658+149587343098087735296*n)=(145149603403616352658+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths25.pay204 inv (n/2) low
  · have site : (145149603403616352658+149587343098087735296*n)=(294736946501704087954+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths27.pay219 inv (n/2) low

private theorem branch10r963 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (70355931854572485010+74793671549043867648*n)) : Q P (70355931854572485010+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (70355931854572485010+74793671549043867648*n)=(70355931854572485010+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths22.pay177 inv (n/2) low
  · have site : (70355931854572485010+74793671549043867648*n)=(145149603403616352658+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1987 inv (n/2) low

private theorem branch9r451 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (32959096080050551186+37396835774521933824*n)) : Q P (32959096080050551186+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (32959096080050551186+37396835774521933824*n)=(32959096080050551186+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r451 inv (n/2) low
  · have site : (32959096080050551186+37396835774521933824*n)=(70355931854572485010+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r963 inv (n/2) low

private theorem branch8r195 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14260678192789584274+18698417887260966912*n)) : Q P (14260678192789584274+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (14260678192789584274+18698417887260966912*n)=(14260678192789584274+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths11.pay93 inv (n/2) low
  · have site : (14260678192789584274+18698417887260966912*n)=(32959096080050551186+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r451 inv (n/2) low

private theorem branch7r67 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4911469249159100818+9349208943630483456*n)) : Q P (4911469249159100818+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (4911469249159100818+9349208943630483456*n)=(4911469249159100818+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r67 inv (n/2) low
  · have site : (4911469249159100818+9349208943630483456*n)=(14260678192789584274+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r195 inv (n/2) low

private theorem branch6r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (236864777343859090+4674604471815241728*n)) : Q P (236864777343859090+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (236864777343859090+4674604471815241728*n)=(236864777343859090+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r3 inv (n/2) low
  · have site : (236864777343859090+4674604471815241728*n)=(4911469249159100818+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r67 inv (n/2) low

private theorem branch5r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (236864777343859090+2337302235907620864*n)) : Q P (236864777343859090+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (236864777343859090+2337302235907620864*n)=(236864777343859090+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r3 inv (n/2) low
  · have site : (236864777343859090+2337302235907620864*n)=(2574167013251479954+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths1.pay11 inv (n/2) low

private theorem branch9r83 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6080120367112911250+37396835774521933824*n)) : Q P (6080120367112911250+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (6080120367112911250+37396835774521933824*n)=(6080120367112911250+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths14.pay118 inv (n/2) low
  · have site : (6080120367112911250+37396835774521933824*n)=(43476956141634845074+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths17.pay142 inv (n/2) low

private theorem branch8r83 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6080120367112911250+18698417887260966912*n)) : Q P (6080120367112911250+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (6080120367112911250+18698417887260966912*n)=(6080120367112911250+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r83 inv (n/2) low
  · have site : (6080120367112911250+18698417887260966912*n)=(24778538254373878162+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths12.pay103 inv (n/2) low

private theorem branch8r211 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15429329310743394706+18698417887260966912*n)) : Q P (15429329310743394706+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (15429329310743394706+18698417887260966912*n)=(15429329310743394706+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths11.pay94 inv (n/2) low
  · have site : (15429329310743394706+18698417887260966912*n)=(34127747198004361618+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths13.pay111 inv (n/2) low

private theorem branch7r83 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6080120367112911250+9349208943630483456*n)) : Q P (6080120367112911250+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (6080120367112911250+9349208943630483456*n)=(6080120367112911250+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r83 inv (n/2) low
  · have site : (6080120367112911250+9349208943630483456*n)=(15429329310743394706+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r211 inv (n/2) low

private theorem branch6r19 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1405515895297669522+4674604471815241728*n)) : Q P (1405515895297669522+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1405515895297669522+4674604471815241728*n)=(1405515895297669522+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths2.pay22 inv (n/2) low
  · have site : (1405515895297669522+4674604471815241728*n)=(6080120367112911250+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r83 inv (n/2) low

private theorem branch5r19 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1405515895297669522+2337302235907620864*n)) : Q P (1405515895297669522+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1405515895297669522+2337302235907620864*n)=(1405515895297669522+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r19 inv (n/2) low
  · have site : (1405515895297669522+2337302235907620864*n)=(3742818131205290386+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths2.pay16 inv (n/2) low

private theorem branch4r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (236864777343859090+1168651117953810432*n)) : Q P (236864777343859090+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (236864777343859090+1168651117953810432*n)=(236864777343859090+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r3 inv (n/2) low
  · have site : (236864777343859090+1168651117953810432*n)=(1405515895297669522+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r19 inv (n/2) low

private theorem branch7r43 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3158492572228385170+9349208943630483456*n)) : Q P (3158492572228385170+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (3158492572228385170+9349208943630483456*n)=(3158492572228385170+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths6.pay54 inv (n/2) low
  · have site : (3158492572228385170+9349208943630483456*n)=(12507701515858868626+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths8.pay69 inv (n/2) low

private theorem branch6r43 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3158492572228385170+4674604471815241728*n)) : Q P (3158492572228385170+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (3158492572228385170+4674604471815241728*n)=(3158492572228385170+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r43 inv (n/2) low
  · have site : (3158492572228385170+4674604471815241728*n)=(7833097044043626898+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths5.pay40 inv (n/2) low

private theorem branch5r11 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (821190336320764306+2337302235907620864*n)) : Q P (821190336320764306+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (821190336320764306+2337302235907620864*n)=(821190336320764306+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths0.pay7 inv (n/2) low
  · have site : (821190336320764306+2337302235907620864*n)=(3158492572228385170+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r43 inv (n/2) low

private theorem branch7r27 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1989841454274574738+9349208943630483456*n)) : Q P (1989841454274574738+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (1989841454274574738+9349208943630483456*n)=(1989841454274574738+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths6.pay53 inv (n/2) low
  · have site : (1989841454274574738+9349208943630483456*n)=(11339050397905058194+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths8.pay66 inv (n/2) low

private theorem branch6r27 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1989841454274574738+4674604471815241728*n)) : Q P (1989841454274574738+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1989841454274574738+4674604471815241728*n)=(1989841454274574738+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r27 inv (n/2) low
  · have site : (1989841454274574738+4674604471815241728*n)=(6664445926089816466+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths4.pay37 inv (n/2) low

private theorem branch6r59 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4327143690182195602+4674604471815241728*n)) : Q P (4327143690182195602+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (4327143690182195602+4674604471815241728*n)=(4327143690182195602+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths3.pay31 inv (n/2) low
  · have site : (4327143690182195602+4674604471815241728*n)=(9001748161997437330+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths5.pay46 inv (n/2) low

private theorem branch5r27 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1989841454274574738+2337302235907620864*n)) : Q P (1989841454274574738+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1989841454274574738+2337302235907620864*n)=(1989841454274574738+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r27 inv (n/2) low
  · have site : (1989841454274574738+2337302235907620864*n)=(4327143690182195602+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r59 inv (n/2) low

private theorem branch4r11 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (821190336320764306+1168651117953810432*n)) : Q P (821190336320764306+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (821190336320764306+1168651117953810432*n)=(821190336320764306+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r11 inv (n/2) low
  · have site : (821190336320764306+1168651117953810432*n)=(1989841454274574738+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r27 inv (n/2) low

private theorem branch3r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (236864777343859090+584325558976905216*n)) : Q P (236864777343859090+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (236864777343859090+584325558976905216*n)=(236864777343859090+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r3 inv (n/2) low
  · have site : (236864777343859090+584325558976905216*n)=(821190336320764306+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r11 inv (n/2) low

private theorem branch10r7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (529027556832311698+74793671549043867648*n)) : Q P (529027556832311698+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (529027556832311698+74793671549043867648*n)=(529027556832311698+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths20.pay163 inv (n/2) low
  · have site : (529027556832311698+74793671549043867648*n)=(75322699105876179346+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths22.pay179 inv (n/2) low

private theorem branch9r7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (529027556832311698+37396835774521933824*n)) : Q P (529027556832311698+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (529027556832311698+37396835774521933824*n)=(529027556832311698+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r7 inv (n/2) low
  · have site : (529027556832311698+37396835774521933824*n)=(37925863331354245522+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths17.pay138 inv (n/2) low

private theorem branch9r263 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (19227445444093278610+37396835774521933824*n)) : Q P (19227445444093278610+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (19227445444093278610+37396835774521933824*n)=(19227445444093278610+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths15.pay127 inv (n/2) low
  · have site : (19227445444093278610+37396835774521933824*n)=(56624281218615212434+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths18.pay150 inv (n/2) low

private theorem branch8r7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (529027556832311698+18698417887260966912*n)) : Q P (529027556832311698+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (529027556832311698+18698417887260966912*n)=(529027556832311698+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r7 inv (n/2) low
  · have site : (529027556832311698+18698417887260966912*n)=(19227445444093278610+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r263 inv (n/2) low

private theorem branch7r7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (529027556832311698+9349208943630483456*n)) : Q P (529027556832311698+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (529027556832311698+9349208943630483456*n)=(529027556832311698+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r7 inv (n/2) low
  · have site : (529027556832311698+9349208943630483456*n)=(9878236500462795154+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths8.pay64 inv (n/2) low

private theorem branch8r71 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5203632028647553426+18698417887260966912*n)) : Q P (5203632028647553426+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (5203632028647553426+18698417887260966912*n)=(5203632028647553426+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths10.pay83 inv (n/2) low
  · have site : (5203632028647553426+18698417887260966912*n)=(23902049915908520338+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths12.pay102 inv (n/2) low

private theorem branch10r711 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (51949676746799970706+74793671549043867648*n)) : Q P (51949676746799970706+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (51949676746799970706+74793671549043867648*n)=(51949676746799970706+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths21.pay172 inv (n/2) low
  · have site : (51949676746799970706+74793671549043867648*n)=(126743348295843838354+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths23.pay189 inv (n/2) low

private theorem branch9r199 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14552840972278036882+37396835774521933824*n)) : Q P (14552840972278036882+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (14552840972278036882+37396835774521933824*n)=(14552840972278036882+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths15.pay123 inv (n/2) low
  · have site : (14552840972278036882+37396835774521933824*n)=(51949676746799970706+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r711 inv (n/2) low

private theorem branch9r455 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (33251258859539003794+37396835774521933824*n)) : Q P (33251258859539003794+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (33251258859539003794+37396835774521933824*n)=(33251258859539003794+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths16.pay134 inv (n/2) low
  · have site : (33251258859539003794+37396835774521933824*n)=(70648094634060937618+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths19.pay158 inv (n/2) low

private theorem branch8r199 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14552840972278036882+18698417887260966912*n)) : Q P (14552840972278036882+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (14552840972278036882+18698417887260966912*n)=(14552840972278036882+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r199 inv (n/2) low
  · have site : (14552840972278036882+18698417887260966912*n)=(33251258859539003794+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r455 inv (n/2) low

private theorem branch7r71 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5203632028647553426+9349208943630483456*n)) : Q P (5203632028647553426+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (5203632028647553426+9349208943630483456*n)=(5203632028647553426+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r71 inv (n/2) low
  · have site : (5203632028647553426+9349208943630483456*n)=(14552840972278036882+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r199 inv (n/2) low

private theorem branch6r7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (529027556832311698+4674604471815241728*n)) : Q P (529027556832311698+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (529027556832311698+4674604471815241728*n)=(529027556832311698+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r7 inv (n/2) low
  · have site : (529027556832311698+4674604471815241728*n)=(5203632028647553426+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r71 inv (n/2) low

private theorem branch5r7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (529027556832311698+2337302235907620864*n)) : Q P (529027556832311698+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (529027556832311698+2337302235907620864*n)=(529027556832311698+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r7 inv (n/2) low
  · have site : (529027556832311698+2337302235907620864*n)=(2866329792739932562+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths1.pay12 inv (n/2) low

private theorem branch4r7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (529027556832311698+1168651117953810432*n)) : Q P (529027556832311698+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (529027556832311698+1168651117953810432*n)=(529027556832311698+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r7 inv (n/2) low
  · have site : (529027556832311698+1168651117953810432*n)=(1697678674786122130+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths0.pay5 inv (n/2) low

private theorem branch6r15 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1113353115809216914+4674604471815241728*n)) : Q P (1113353115809216914+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1113353115809216914+4674604471815241728*n)=(1113353115809216914+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths2.pay19 inv (n/2) low
  · have site : (1113353115809216914+4674604471815241728*n)=(5787957587624458642+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths4.pay36 inv (n/2) low

private theorem branch6r47 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3450655351716837778+4674604471815241728*n)) : Q P (3450655351716837778+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (3450655351716837778+4674604471815241728*n)=(3450655351716837778+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths3.pay28 inv (n/2) low
  · have site : (3450655351716837778+4674604471815241728*n)=(8125259823532079506+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths5.pay42 inv (n/2) low

private theorem branch5r15 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1113353115809216914+2337302235907620864*n)) : Q P (1113353115809216914+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1113353115809216914+2337302235907620864*n)=(1113353115809216914+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r15 inv (n/2) low
  · have site : (1113353115809216914+2337302235907620864*n)=(3450655351716837778+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r47 inv (n/2) low

private theorem branch8r127 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (9293910941485889938+18698417887260966912*n)) : Q P (9293910941485889938+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (9293910941485889938+18698417887260966912*n)=(9293910941485889938+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths11.pay89 inv (n/2) low
  · have site : (9293910941485889938+18698417887260966912*n)=(27992328828746856850+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths13.pay106 inv (n/2) low

private theorem branch7r127 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (9293910941485889938+9349208943630483456*n)) : Q P (9293910941485889938+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (9293910941485889938+9349208943630483456*n)=(9293910941485889938+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r127 inv (n/2) low
  · have site : (9293910941485889938+9349208943630483456*n)=(18643119885116373394+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths9.pay78 inv (n/2) low

private theorem branch6r63 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4619306469670648210+4674604471815241728*n)) : Q P (4619306469670648210+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (4619306469670648210+4674604471815241728*n)=(4619306469670648210+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths4.pay33 inv (n/2) low
  · have site : (4619306469670648210+4674604471815241728*n)=(9293910941485889938+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r127 inv (n/2) low

private theorem branch5r31 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2282004233763027346+2337302235907620864*n)) : Q P (2282004233763027346+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (2282004233763027346+2337302235907620864*n)=(2282004233763027346+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact25Paths1.pay10 inv (n/2) low
  · have site : (2282004233763027346+2337302235907620864*n)=(4619306469670648210+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r63 inv (n/2) low

private theorem branch4r15 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1113353115809216914+1168651117953810432*n)) : Q P (1113353115809216914+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (1113353115809216914+1168651117953810432*n)=(1113353115809216914+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r15 inv (n/2) low
  · have site : (1113353115809216914+1168651117953810432*n)=(2282004233763027346+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r31 inv (n/2) low

private theorem branch3r7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (529027556832311698+584325558976905216*n)) : Q P (529027556832311698+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (529027556832311698+584325558976905216*n)=(529027556832311698+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r7 inv (n/2) low
  · have site : (529027556832311698+584325558976905216*n)=(1113353115809216914+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r15 inv (n/2) low

private theorem branch2r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (236864777343859090+292162779488452608*n)) : Q P (236864777343859090+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (236864777343859090+292162779488452608*n)=(236864777343859090+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r3 inv (n/2) low
  · have site : (236864777343859090+292162779488452608*n)=(529027556832311698+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r7 inv (n/2) low

private theorem branch1r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (90783387599632786+146081389744226304*n)) : Q P (90783387599632786+146081389744226304*n) := by
  by_cases even : n%2=0
  · have site : (90783387599632786+146081389744226304*n)=(90783387599632786+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r1 inv (n/2) low
  · have site : (90783387599632786+146081389744226304*n)=(236864777343859090+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r3 inv (n/2) low

private theorem branch0r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17742692727519634+73040694872113152*n)) : Q P (17742692727519634+73040694872113152*n) := by
  by_cases even : n%2=0
  · have site : (17742692727519634+73040694872113152*n)=(17742692727519634+146081389744226304*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch1r0 inv (n/2) low
  · have site : (17742692727519634+73040694872113152*n)=(90783387599632786+146081389744226304*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch1r1 inv (n/2) low

abbrev buyer (n : ℕ) := 17742692727519634+73040694872113152*n
theorem pay {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (buyer n)) : Q P (buyer n) := branch0r0 inv n low
end CollatzConjecture.Row314RunFiveExact25Branch
