import Collatz.Community.Ledger.Row314RunFiveExact26Paths0
import Collatz.Community.Ledger.Row314RunFiveExact26Paths1
import Collatz.Community.Ledger.Row314RunFiveExact26Paths2
import Collatz.Community.Ledger.Row314RunFiveExact26Paths3
import Collatz.Community.Ledger.Row314RunFiveExact26Paths4
import Collatz.Community.Ledger.Row314RunFiveExact26Paths5
import Collatz.Community.Ledger.Row314RunFiveExact26Paths6
import Collatz.Community.Ledger.Row314RunFiveExact26Paths7
import Collatz.Community.Ledger.Row314RunFiveExact26Paths8
import Collatz.Community.Ledger.Row314RunFiveExact26Paths9
import Collatz.Community.Ledger.Row314RunFiveExact26Paths10
import Collatz.Community.Ledger.Row314RunFiveExact26Paths11
import Collatz.Community.Ledger.Row314RunFiveExact26Paths12
import Collatz.Community.Ledger.Row314RunFiveExact26Paths13
import Collatz.Community.Ledger.Row314RunFiveExact26Paths14
import Collatz.Community.Ledger.Row314RunFiveExact26Paths15
import Collatz.Community.Ledger.Row314RunFiveExact26Paths16
import Collatz.Community.Ledger.Row314RunFiveExact26Paths17
import Collatz.Community.Ledger.Row314RunFiveExact26Paths18
import Collatz.Community.Ledger.Row314RunFiveExact26Paths19
import Collatz.Community.Ledger.Row314RunFiveExact26Paths20
import Collatz.Community.Ledger.Row314RunFiveExact26Paths21
import Collatz.Community.Ledger.Row314RunFiveExact26Paths22
import Collatz.Community.Ledger.Row314RunFiveExact26Paths23
import Collatz.Community.Ledger.Row314RunFiveExact26Paths24
import Collatz.Community.Ledger.Row314RunFiveExact26Paths25
import Collatz.Community.Ledger.Row314RunFiveExact26Paths26
import Collatz.Community.Ledger.Row314RunFiveExact26Paths27
import Collatz.Community.Ledger.Row314RunFiveExact26Paths28
import Collatz.Community.Ledger.Row314RunFiveExact26Paths29
import Collatz.Community.Ledger.Row314RunFiveExact26Paths30
import Collatz.Community.Ledger.Row314RunFiveExact26Paths31
import Collatz.Community.Ledger.Row314RunFiveExact26Paths32

namespace CollatzConjecture.Row314RunFiveExact26Branch
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxRecDepth 40000

private theorem branch2r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (127303735035689362+584325558976905216*n)) : Q P (127303735035689362+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (127303735035689362+584325558976905216*n)=(127303735035689362+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths0.pay1 inv (n/2) low
  · have site : (127303735035689362+584325558976905216*n)=(711629294012594578+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths0.pay2 inv (n/2) low

private theorem branch1r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (127303735035689362+292162779488452608*n)) : Q P (127303735035689362+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (127303735035689362+292162779488452608*n)=(127303735035689362+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r0 inv (n/2) low
  · have site : (127303735035689362+292162779488452608*n)=(419466514524141970+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths0.pay0 inv (n/2) low

private theorem branch5r17 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2610687360687536530+4674604471815241728*n)) : Q P (2610687360687536530+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (2610687360687536530+4674604471815241728*n)=(2610687360687536530+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths1.pay8 inv (n/2) low
  · have site : (2610687360687536530+4674604471815241728*n)=(7285291832502778258+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths1.pay10 inv (n/2) low

private theorem branch4r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (273385124779915666+2337302235907620864*n)) : Q P (273385124779915666+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (273385124779915666+2337302235907620864*n)=(273385124779915666+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths0.pay6 inv (n/2) low
  · have site : (273385124779915666+2337302235907620864*n)=(2610687360687536530+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r17 inv (n/2) low

private theorem branch9r73 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10791245186364209554+74793671549043867648*n)) : Q P (10791245186364209554+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (10791245186364209554+74793671549043867648*n)=(10791245186364209554+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths4.pay33 inv (n/2) low
  · have site : (10791245186364209554+74793671549043867648*n)=(85584916735408077202+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths4.pay39 inv (n/2) low

private theorem branch8r73 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10791245186364209554+37396835774521933824*n)) : Q P (10791245186364209554+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (10791245186364209554+37396835774521933824*n)=(10791245186364209554+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r73 inv (n/2) low
  · have site : (10791245186364209554+37396835774521933824*n)=(48188080960886143378+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths4.pay32 inv (n/2) low

private theorem branch11r713 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (104283334622669044114+299174686196175470592*n)) : Q P (104283334622669044114+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (104283334622669044114+299174686196175470592*n)=(104283334622669044114+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths8.pay66 inv (n/2) low
  · have site : (104283334622669044114+299174686196175470592*n)=(403458020818844514706+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths10.pay81 inv (n/2) low

private theorem branch12r1737 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (253870677720756779410+598349372392350941184*n)) : Q P (253870677720756779410+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (253870677720756779410+598349372392350941184*n)=(253870677720756779410+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths11.pay92 inv (n/2) low
  · have site : (253870677720756779410+598349372392350941184*n)=(852220050113107720594+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths12.pay103 inv (n/2) low

private theorem branch12r3785 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (553045363916932250002+598349372392350941184*n)) : Q P (553045363916932250002+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (553045363916932250002+598349372392350941184*n)=(553045363916932250002+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths12.pay98 inv (n/2) low
  · have site : (553045363916932250002+598349372392350941184*n)=(1151394736309283191186+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths13.pay108 inv (n/2) low

private theorem branch11r1737 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (253870677720756779410+299174686196175470592*n)) : Q P (253870677720756779410+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (253870677720756779410+299174686196175470592*n)=(253870677720756779410+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1737 inv (n/2) low
  · have site : (253870677720756779410+299174686196175470592*n)=(553045363916932250002+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3785 inv (n/2) low

private theorem branch10r713 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (104283334622669044114+149587343098087735296*n)) : Q P (104283334622669044114+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (104283334622669044114+149587343098087735296*n)=(104283334622669044114+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r713 inv (n/2) low
  · have site : (104283334622669044114+149587343098087735296*n)=(253870677720756779410+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1737 inv (n/2) low

private theorem branch9r201 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (29489663073625176466+74793671549043867648*n)) : Q P (29489663073625176466+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (29489663073625176466+74793671549043867648*n)=(29489663073625176466+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths4.pay35 inv (n/2) low
  · have site : (29489663073625176466+74793671549043867648*n)=(104283334622669044114+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r713 inv (n/2) low

private theorem branch12r2505 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (366061185044322580882+598349372392350941184*n)) : Q P (366061185044322580882+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (366061185044322580882+598349372392350941184*n)=(366061185044322580882+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths11.pay93 inv (n/2) low
  · have site : (366061185044322580882+598349372392350941184*n)=(964410557436673522066+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths13.pay104 inv (n/2) low

private theorem branch11r457 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (66886498848147110290+299174686196175470592*n)) : Q P (66886498848147110290+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (66886498848147110290+299174686196175470592*n)=(66886498848147110290+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths8.pay64 inv (n/2) low
  · have site : (66886498848147110290+299174686196175470592*n)=(366061185044322580882+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r2505 inv (n/2) low

private theorem branch10r457 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (66886498848147110290+149587343098087735296*n)) : Q P (66886498848147110290+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (66886498848147110290+149587343098087735296*n)=(66886498848147110290+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r457 inv (n/2) low
  · have site : (66886498848147110290+149587343098087735296*n)=(216473841946234845586+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths6.pay54 inv (n/2) low

private theorem branch9r457 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (66886498848147110290+74793671549043867648*n)) : Q P (66886498848147110290+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (66886498848147110290+74793671549043867648*n)=(66886498848147110290+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r457 inv (n/2) low
  · have site : (66886498848147110290+74793671549043867648*n)=(141680170397190977938+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths5.pay45 inv (n/2) low

private theorem branch8r201 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (29489663073625176466+37396835774521933824*n)) : Q P (29489663073625176466+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (29489663073625176466+37396835774521933824*n)=(29489663073625176466+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r201 inv (n/2) low
  · have site : (29489663073625176466+37396835774521933824*n)=(66886498848147110290+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r457 inv (n/2) low

private theorem branch7r73 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10791245186364209554+18698417887260966912*n)) : Q P (10791245186364209554+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (10791245186364209554+18698417887260966912*n)=(10791245186364209554+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r73 inv (n/2) low
  · have site : (10791245186364209554+18698417887260966912*n)=(29489663073625176466+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r201 inv (n/2) low

private theorem branch6r9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1442036242733726098+9349208943630483456*n)) : Q P (1442036242733726098+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (1442036242733726098+9349208943630483456*n)=(1442036242733726098+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths1.pay13 inv (n/2) low
  · have site : (1442036242733726098+9349208943630483456*n)=(10791245186364209554+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r73 inv (n/2) low

private theorem branch5r9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1442036242733726098+4674604471815241728*n)) : Q P (1442036242733726098+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (1442036242733726098+4674604471815241728*n)=(1442036242733726098+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r9 inv (n/2) low
  · have site : (1442036242733726098+4674604471815241728*n)=(6116640714548967826+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths1.pay9 inv (n/2) low

private theorem branch7r89 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (13128547422271830418+18698417887260966912*n)) : Q P (13128547422271830418+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (13128547422271830418+18698417887260966912*n)=(13128547422271830418+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths2.pay20 inv (n/2) low
  · have site : (13128547422271830418+18698417887260966912*n)=(31826965309532797330+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths3.pay25 inv (n/2) low

private theorem branch6r25 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3779338478641346962+9349208943630483456*n)) : Q P (3779338478641346962+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (3779338478641346962+9349208943630483456*n)=(3779338478641346962+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths1.pay15 inv (n/2) low
  · have site : (3779338478641346962+9349208943630483456*n)=(13128547422271830418+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r89 inv (n/2) low

private theorem branch5r25 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3779338478641346962+4674604471815241728*n)) : Q P (3779338478641346962+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (3779338478641346962+4674604471815241728*n)=(3779338478641346962+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r25 inv (n/2) low
  · have site : (3779338478641346962+4674604471815241728*n)=(8453942950456588690+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths1.pay11 inv (n/2) low

private theorem branch4r9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1442036242733726098+2337302235907620864*n)) : Q P (1442036242733726098+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (1442036242733726098+2337302235907620864*n)=(1442036242733726098+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r9 inv (n/2) low
  · have site : (1442036242733726098+2337302235907620864*n)=(3779338478641346962+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r25 inv (n/2) low

private theorem branch3r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (273385124779915666+1168651117953810432*n)) : Q P (273385124779915666+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (273385124779915666+1168651117953810432*n)=(273385124779915666+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r1 inv (n/2) low
  · have site : (273385124779915666+1168651117953810432*n)=(1442036242733726098+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r9 inv (n/2) low

private theorem branch11r197 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (28905337514648271250+299174686196175470592*n)) : Q P (28905337514648271250+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (28905337514648271250+299174686196175470592*n)=(28905337514648271250+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths7.pay61 inv (n/2) low
  · have site : (28905337514648271250+299174686196175470592*n)=(328080023710823741842+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths9.pay77 inv (n/2) low

private theorem branch12r3269 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (477667366808911477138+598349372392350941184*n)) : Q P (477667366808911477138+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (477667366808911477138+598349372392350941184*n)=(477667366808911477138+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths12.pay96 inv (n/2) low
  · have site : (477667366808911477138+598349372392350941184*n)=(1076016739201262418322+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths13.pay106 inv (n/2) low

private theorem branch11r1221 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (178492680612736006546+299174686196175470592*n)) : Q P (178492680612736006546+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (178492680612736006546+299174686196175470592*n)=(178492680612736006546+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths8.pay70 inv (n/2) low
  · have site : (178492680612736006546+299174686196175470592*n)=(477667366808911477138+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3269 inv (n/2) low

private theorem branch10r197 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (28905337514648271250+149587343098087735296*n)) : Q P (28905337514648271250+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (28905337514648271250+149587343098087735296*n)=(28905337514648271250+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r197 inv (n/2) low
  · have site : (28905337514648271250+149587343098087735296*n)=(178492680612736006546+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1221 inv (n/2) low

private theorem branch9r197 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (28905337514648271250+74793671549043867648*n)) : Q P (28905337514648271250+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (28905337514648271250+74793671549043867648*n)=(28905337514648271250+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r197 inv (n/2) low
  · have site : (28905337514648271250+74793671549043867648*n)=(103699009063692138898+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths5.pay41 inv (n/2) low

private theorem branch9r453 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (66302173289170205074+74793671549043867648*n)) : Q P (66302173289170205074+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (66302173289170205074+74793671549043867648*n)=(66302173289170205074+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths4.pay38 inv (n/2) low
  · have site : (66302173289170205074+74793671549043867648*n)=(141095844838214072722+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths5.pay44 inv (n/2) low

private theorem branch8r197 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (28905337514648271250+37396835774521933824*n)) : Q P (28905337514648271250+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (28905337514648271250+37396835774521933824*n)=(28905337514648271250+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r197 inv (n/2) low
  · have site : (28905337514648271250+37396835774521933824*n)=(66302173289170205074+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r453 inv (n/2) low

private theorem branch7r69 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10206919627387304338+18698417887260966912*n)) : Q P (10206919627387304338+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (10206919627387304338+18698417887260966912*n)=(10206919627387304338+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths2.pay19 inv (n/2) low
  · have site : (10206919627387304338+18698417887260966912*n)=(28905337514648271250+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r197 inv (n/2) low

private theorem branch6r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (857710683756820882+9349208943630483456*n)) : Q P (857710683756820882+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (857710683756820882+9349208943630483456*n)=(857710683756820882+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths1.pay12 inv (n/2) low
  · have site : (857710683756820882+9349208943630483456*n)=(10206919627387304338+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r69 inv (n/2) low

private theorem branch7r37 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5532315155572062610+18698417887260966912*n)) : Q P (5532315155572062610+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (5532315155572062610+18698417887260966912*n)=(5532315155572062610+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths2.pay18 inv (n/2) low
  · have site : (5532315155572062610+18698417887260966912*n)=(24230733042833029522+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths2.pay23 inv (n/2) low

private theorem branch6r37 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5532315155572062610+9349208943630483456*n)) : Q P (5532315155572062610+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (5532315155572062610+9349208943630483456*n)=(5532315155572062610+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r37 inv (n/2) low
  · have site : (5532315155572062610+9349208943630483456*n)=(14881524099202546066+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths2.pay17 inv (n/2) low

private theorem branch5r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (857710683756820882+4674604471815241728*n)) : Q P (857710683756820882+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (857710683756820882+4674604471815241728*n)=(857710683756820882+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r5 inv (n/2) low
  · have site : (857710683756820882+4674604471815241728*n)=(5532315155572062610+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r37 inv (n/2) low

private theorem branch6r21 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3195012919664441746+9349208943630483456*n)) : Q P (3195012919664441746+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (3195012919664441746+9349208943630483456*n)=(3195012919664441746+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths1.pay14 inv (n/2) low
  · have site : (3195012919664441746+9349208943630483456*n)=(12544221863294925202+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths2.pay16 inv (n/2) low

private theorem branch8r53 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7869617391479683474+37396835774521933824*n)) : Q P (7869617391479683474+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (7869617391479683474+37396835774521933824*n)=(7869617391479683474+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths3.pay28 inv (n/2) low
  · have site : (7869617391479683474+37396835774521933824*n)=(45266453166001617298+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths3.pay30 inv (n/2) low

private theorem branch9r181 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (26568035278740650386+74793671549043867648*n)) : Q P (26568035278740650386+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (26568035278740650386+74793671549043867648*n)=(26568035278740650386+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths4.pay34 inv (n/2) low
  · have site : (26568035278740650386+74793671549043867648*n)=(101361706827784518034+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths5.pay40 inv (n/2) low

private theorem branch12r949 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (138758542602306451858+598349372392350941184*n)) : Q P (138758542602306451858+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (138758542602306451858+598349372392350941184*n)=(138758542602306451858+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths11.pay89 inv (n/2) low
  · have site : (138758542602306451858+598349372392350941184*n)=(737107914994657393042+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths12.pay100 inv (n/2) low

private theorem branch13r2997 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (437933228798481922450+1196698744784701882368*n)) : Q P (437933228798481922450+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (437933228798481922450+1196698744784701882368*n)=(437933228798481922450+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths14.pay112 inv (n/2) low
  · have site : (437933228798481922450+1196698744784701882368*n)=(1634631973583183804818+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths15.pay122 inv (n/2) low

private theorem branch15r7093 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1036282601190832863634+4786794979138807529472*n)) : Q P (1036282601190832863634+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1036282601190832863634+4786794979138807529472*n)=(1036282601190832863634+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths19.pay159 inv (n/2) low
  · have site : (1036282601190832863634+4786794979138807529472*n)=(5823077580329640393106+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths21.pay170 inv (n/2) low

private theorem branch14r7093 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1036282601190832863634+2393397489569403764736*n)) : Q P (1036282601190832863634+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1036282601190832863634+2393397489569403764736*n)=(1036282601190832863634+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r7093 inv (n/2) low
  · have site : (1036282601190832863634+2393397489569403764736*n)=(3429680090760236628370+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths18.pay147 inv (n/2) low

private theorem branch14r15285 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2232981345975534746002+2393397489569403764736*n)) : Q P (2232981345975534746002+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (2232981345975534746002+2393397489569403764736*n)=(2232981345975534746002+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths17.pay138 inv (n/2) low
  · have site : (2232981345975534746002+2393397489569403764736*n)=(4626378835544938510738+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths19.pay154 inv (n/2) low

private theorem branch13r7093 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1036282601190832863634+1196698744784701882368*n)) : Q P (1036282601190832863634+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (1036282601190832863634+1196698744784701882368*n)=(1036282601190832863634+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r7093 inv (n/2) low
  · have site : (1036282601190832863634+1196698744784701882368*n)=(2232981345975534746002+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r15285 inv (n/2) low

private theorem branch12r2997 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (437933228798481922450+598349372392350941184*n)) : Q P (437933228798481922450+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (437933228798481922450+598349372392350941184*n)=(437933228798481922450+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r2997 inv (n/2) low
  · have site : (437933228798481922450+598349372392350941184*n)=(1036282601190832863634+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r7093 inv (n/2) low

private theorem branch11r949 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (138758542602306451858+299174686196175470592*n)) : Q P (138758542602306451858+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (138758542602306451858+299174686196175470592*n)=(138758542602306451858+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r949 inv (n/2) low
  · have site : (138758542602306451858+299174686196175470592*n)=(437933228798481922450+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r2997 inv (n/2) low

private theorem branch11r1973 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (288345885700394187154+299174686196175470592*n)) : Q P (288345885700394187154+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (288345885700394187154+299174686196175470592*n)=(288345885700394187154+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths9.pay72 inv (n/2) low
  · have site : (288345885700394187154+299174686196175470592*n)=(587520571896569657746+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths10.pay85 inv (n/2) low

private theorem branch10r949 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (138758542602306451858+149587343098087735296*n)) : Q P (138758542602306451858+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (138758542602306451858+149587343098087735296*n)=(138758542602306451858+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r949 inv (n/2) low
  · have site : (138758542602306451858+149587343098087735296*n)=(288345885700394187154+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1973 inv (n/2) low

private theorem branch9r437 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (63964871053262584210+74793671549043867648*n)) : Q P (63964871053262584210+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (63964871053262584210+74793671549043867648*n)=(63964871053262584210+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths4.pay37 inv (n/2) low
  · have site : (63964871053262584210+74793671549043867648*n)=(138758542602306451858+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r949 inv (n/2) low

private theorem branch8r181 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (26568035278740650386+37396835774521933824*n)) : Q P (26568035278740650386+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (26568035278740650386+37396835774521933824*n)=(26568035278740650386+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r181 inv (n/2) low
  · have site : (26568035278740650386+37396835774521933824*n)=(63964871053262584210+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r437 inv (n/2) low

private theorem branch7r53 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7869617391479683474+18698417887260966912*n)) : Q P (7869617391479683474+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (7869617391479683474+18698417887260966912*n)=(7869617391479683474+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r53 inv (n/2) low
  · have site : (7869617391479683474+18698417887260966912*n)=(26568035278740650386+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r181 inv (n/2) low

private theorem branch7r117 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17218826335110166930+18698417887260966912*n)) : Q P (17218826335110166930+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (17218826335110166930+18698417887260966912*n)=(17218826335110166930+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths2.pay21 inv (n/2) low
  · have site : (17218826335110166930+18698417887260966912*n)=(35917244222371133842+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths3.pay26 inv (n/2) low

private theorem branch6r53 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (7869617391479683474+9349208943630483456*n)) : Q P (7869617391479683474+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (7869617391479683474+9349208943630483456*n)=(7869617391479683474+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r53 inv (n/2) low
  · have site : (7869617391479683474+9349208943630483456*n)=(17218826335110166930+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r117 inv (n/2) low

private theorem branch5r21 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3195012919664441746+4674604471815241728*n)) : Q P (3195012919664441746+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (3195012919664441746+4674604471815241728*n)=(3195012919664441746+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r21 inv (n/2) low
  · have site : (3195012919664441746+4674604471815241728*n)=(7869617391479683474+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r53 inv (n/2) low

private theorem branch4r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (857710683756820882+2337302235907620864*n)) : Q P (857710683756820882+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (857710683756820882+2337302235907620864*n)=(857710683756820882+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r5 inv (n/2) low
  · have site : (857710683756820882+2337302235907620864*n)=(3195012919664441746+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r21 inv (n/2) low

private theorem branch3r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (857710683756820882+1168651117953810432*n)) : Q P (857710683756820882+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (857710683756820882+1168651117953810432*n)=(857710683756820882+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r5 inv (n/2) low
  · have site : (857710683756820882+1168651117953810432*n)=(2026361801710631314+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths0.pay5 inv (n/2) low

private theorem branch2r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (273385124779915666+584325558976905216*n)) : Q P (273385124779915666+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (273385124779915666+584325558976905216*n)=(273385124779915666+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r1 inv (n/2) low
  · have site : (273385124779915666+584325558976905216*n)=(857710683756820882+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r5 inv (n/2) low

private theorem branch14r1283 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (187549726776878037394+2393397489569403764736*n)) : Q P (187549726776878037394+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (187549726776878037394+2393397489569403764736*n)=(187549726776878037394+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths16.pay130 inv (n/2) low
  · have site : (187549726776878037394+2393397489569403764736*n)=(2580947216346281802130+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths17.pay140 inv (n/2) low

private theorem branch13r1283 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (187549726776878037394+1196698744784701882368*n)) : Q P (187549726776878037394+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (187549726776878037394+1196698744784701882368*n)=(187549726776878037394+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r1283 inv (n/2) low
  · have site : (187549726776878037394+1196698744784701882368*n)=(1384248471561579919762+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths15.pay120 inv (n/2) low

private theorem branch13r5379 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (785899099169228978578+1196698744784701882368*n)) : Q P (785899099169228978578+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (785899099169228978578+1196698744784701882368*n)=(785899099169228978578+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths14.pay115 inv (n/2) low
  · have site : (785899099169228978578+1196698744784701882368*n)=(1982597843953930860946+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths15.pay125 inv (n/2) low

private theorem branch12r1283 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (187549726776878037394+598349372392350941184*n)) : Q P (187549726776878037394+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (187549726776878037394+598349372392350941184*n)=(187549726776878037394+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r1283 inv (n/2) low
  · have site : (187549726776878037394+598349372392350941184*n)=(785899099169228978578+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r5379 inv (n/2) low

private theorem branch14r3331 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (486724412973053507986+2393397489569403764736*n)) : Q P (486724412973053507986+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (486724412973053507986+2393397489569403764736*n)=(486724412973053507986+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths16.pay132 inv (n/2) low
  · have site : (486724412973053507986+2393397489569403764736*n)=(2880121902542457272722+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths17.pay143 inv (n/2) low

private theorem branch15r11523 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1683423157757755390354+4786794979138807529472*n)) : Q P (1683423157757755390354+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1683423157757755390354+4786794979138807529472*n)=(1683423157757755390354+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths20.pay164 inv (n/2) low
  · have site : (1683423157757755390354+4786794979138807529472*n)=(6470218136896562919826+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths21.pay174 inv (n/2) low

private theorem branch14r11523 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1683423157757755390354+2393397489569403764736*n)) : Q P (1683423157757755390354+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1683423157757755390354+2393397489569403764736*n)=(1683423157757755390354+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r11523 inv (n/2) low
  · have site : (1683423157757755390354+2393397489569403764736*n)=(4076820647327159155090+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths18.pay150 inv (n/2) low

private theorem branch13r3331 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (486724412973053507986+1196698744784701882368*n)) : Q P (486724412973053507986+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (486724412973053507986+1196698744784701882368*n)=(486724412973053507986+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r3331 inv (n/2) low
  · have site : (486724412973053507986+1196698744784701882368*n)=(1683423157757755390354+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r11523 inv (n/2) low

private theorem branch15r7427 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1085073785365404449170+4786794979138807529472*n)) : Q P (1085073785365404449170+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1085073785365404449170+4786794979138807529472*n)=(1085073785365404449170+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths20.pay160 inv (n/2) low
  · have site : (1085073785365404449170+4786794979138807529472*n)=(5871868764504211978642+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths21.pay171 inv (n/2) low

private theorem branch17r56579 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (8265266254073615743378+19147179916555230117888*n)) : Q P (8265266254073615743378+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (8265266254073615743378+19147179916555230117888*n)=(8265266254073615743378+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths25.pay201 inv (n/2) low
  · have site : (8265266254073615743378+19147179916555230117888*n)=(27412446170628845861266+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths26.pay210 inv (n/2) low

private theorem branch20r122115 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17838856212351230802322+153177439332441840943104*n)) : Q P (17838856212351230802322+153177439332441840943104*n) := by
  by_cases even : n%2=0
  · have site : (17838856212351230802322+153177439332441840943104*n)=(17838856212351230802322+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths29.pay239 inv (n/2) low
  · have site : (17838856212351230802322+153177439332441840943104*n)=(171016295544793071745426+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths30.pay243 inv (n/2) low

private theorem branch19r122115 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17838856212351230802322+76588719666220920471552*n)) : Q P (17838856212351230802322+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (17838856212351230802322+76588719666220920471552*n)=(17838856212351230802322+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch20r122115 inv (n/2) low
  · have site : (17838856212351230802322+76588719666220920471552*n)=(94427575878572151273874+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths29.pay232 inv (n/2) low

private theorem branch18r122115 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17838856212351230802322+38294359833110460235776*n)) : Q P (17838856212351230802322+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (17838856212351230802322+38294359833110460235776*n)=(17838856212351230802322+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r122115 inv (n/2) low
  · have site : (17838856212351230802322+38294359833110460235776*n)=(56133216045461691038098+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths27.pay223 inv (n/2) low

private theorem branch17r122115 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (17838856212351230802322+19147179916555230117888*n)) : Q P (17838856212351230802322+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (17838856212351230802322+19147179916555230117888*n)=(17838856212351230802322+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r122115 inv (n/2) low
  · have site : (17838856212351230802322+19147179916555230117888*n)=(36986036128906460920210+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths26.pay215 inv (n/2) low

private theorem branch16r56579 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (8265266254073615743378+9573589958277615058944*n)) : Q P (8265266254073615743378+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (8265266254073615743378+9573589958277615058944*n)=(8265266254073615743378+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r56579 inv (n/2) low
  · have site : (8265266254073615743378+9573589958277615058944*n)=(17838856212351230802322+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r122115 inv (n/2) low

private theorem branch15r23811 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3478471274934808213906+4786794979138807529472*n)) : Q P (3478471274934808213906+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (3478471274934808213906+4786794979138807529472*n)=(3478471274934808213906+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths20.pay167 inv (n/2) low
  · have site : (3478471274934808213906+4786794979138807529472*n)=(8265266254073615743378+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r56579 inv (n/2) low

private theorem branch14r7427 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1085073785365404449170+2393397489569403764736*n)) : Q P (1085073785365404449170+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1085073785365404449170+2393397489569403764736*n)=(1085073785365404449170+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r7427 inv (n/2) low
  · have site : (1085073785365404449170+2393397489569403764736*n)=(3478471274934808213906+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r23811 inv (n/2) low

private theorem branch15r32003 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4675170019719510096274+4786794979138807529472*n)) : Q P (4675170019719510096274+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (4675170019719510096274+4786794979138807529472*n)=(4675170019719510096274+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths21.pay168 inv (n/2) low
  · have site : (4675170019719510096274+4786794979138807529472*n)=(9461964998858317625746+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths22.pay180 inv (n/2) low

private theorem branch14r15619 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2281772530150106331538+2393397489569403764736*n)) : Q P (2281772530150106331538+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (2281772530150106331538+2393397489569403764736*n)=(2281772530150106331538+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths17.pay139 inv (n/2) low
  · have site : (2281772530150106331538+2393397489569403764736*n)=(4675170019719510096274+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r32003 inv (n/2) low

private theorem branch13r7427 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1085073785365404449170+1196698744784701882368*n)) : Q P (1085073785365404449170+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (1085073785365404449170+1196698744784701882368*n)=(1085073785365404449170+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r7427 inv (n/2) low
  · have site : (1085073785365404449170+1196698744784701882368*n)=(2281772530150106331538+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r15619 inv (n/2) low

private theorem branch12r3331 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (486724412973053507986+598349372392350941184*n)) : Q P (486724412973053507986+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (486724412973053507986+598349372392350941184*n)=(486724412973053507986+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r3331 inv (n/2) low
  · have site : (486724412973053507986+598349372392350941184*n)=(1085073785365404449170+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r7427 inv (n/2) low

private theorem branch11r1283 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (187549726776878037394+299174686196175470592*n)) : Q P (187549726776878037394+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (187549726776878037394+299174686196175470592*n)=(187549726776878037394+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1283 inv (n/2) low
  · have site : (187549726776878037394+299174686196175470592*n)=(486724412973053507986+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3331 inv (n/2) low

private theorem branch10r259 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (37962383678790302098+149587343098087735296*n)) : Q P (37962383678790302098+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (37962383678790302098+149587343098087735296*n)=(37962383678790302098+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths5.pay46 inv (n/2) low
  · have site : (37962383678790302098+149587343098087735296*n)=(187549726776878037394+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1283 inv (n/2) low

private theorem branch9r259 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (37962383678790302098+74793671549043867648*n)) : Q P (37962383678790302098+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (37962383678790302098+74793671549043867648*n)=(37962383678790302098+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r259 inv (n/2) low
  · have site : (37962383678790302098+74793671549043867648*n)=(112756055227834169746+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths5.pay42 inv (n/2) low

private theorem branch8r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (565547904268368274+37396835774521933824*n)) : Q P (565547904268368274+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (565547904268368274+37396835774521933824*n)=(565547904268368274+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths3.pay27 inv (n/2) low
  · have site : (565547904268368274+37396835774521933824*n)=(37962383678790302098+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r259 inv (n/2) low

private theorem branch7r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (565547904268368274+18698417887260966912*n)) : Q P (565547904268368274+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (565547904268368274+18698417887260966912*n)=(565547904268368274+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r3 inv (n/2) low
  · have site : (565547904268368274+18698417887260966912*n)=(19263965791529335186+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths2.pay22 inv (n/2) low

private theorem branch8r67 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (9914756847898851730+37396835774521933824*n)) : Q P (9914756847898851730+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (9914756847898851730+37396835774521933824*n)=(9914756847898851730+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths3.pay29 inv (n/2) low
  · have site : (9914756847898851730+37396835774521933824*n)=(47311592622420785554+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths3.pay31 inv (n/2) low

private theorem branch7r67 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (9914756847898851730+18698417887260966912*n)) : Q P (9914756847898851730+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (9914756847898851730+18698417887260966912*n)=(9914756847898851730+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r67 inv (n/2) low
  · have site : (9914756847898851730+18698417887260966912*n)=(28613174735159818642+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths3.pay24 inv (n/2) low

private theorem branch6r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (565547904268368274+9349208943630483456*n)) : Q P (565547904268368274+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (565547904268368274+9349208943630483456*n)=(565547904268368274+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r3 inv (n/2) low
  · have site : (565547904268368274+9349208943630483456*n)=(9914756847898851730+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r67 inv (n/2) low

private theorem branch13r35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5240152376083610002+1196698744784701882368*n)) : Q P (5240152376083610002+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (5240152376083610002+1196698744784701882368*n)=(5240152376083610002+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths13.pay109 inv (n/2) low
  · have site : (5240152376083610002+1196698744784701882368*n)=(1201938897160785492370+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths14.pay119 inv (n/2) low

private theorem branch15r4131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (603589524768434551186+4786794979138807529472*n)) : Q P (603589524768434551186+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (603589524768434551186+4786794979138807529472*n)=(603589524768434551186+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths19.pay158 inv (n/2) low
  · have site : (603589524768434551186+4786794979138807529472*n)=(5390384503907242080658+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths21.pay169 inv (n/2) low

private theorem branch14r4131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (603589524768434551186+2393397489569403764736*n)) : Q P (603589524768434551186+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (603589524768434551186+2393397489569403764736*n)=(603589524768434551186+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r4131 inv (n/2) low
  · have site : (603589524768434551186+2393397489569403764736*n)=(2996987014337838315922+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths18.pay145 inv (n/2) low

private theorem branch14r12323 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1800288269553136433554+2393397489569403764736*n)) : Q P (1800288269553136433554+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1800288269553136433554+2393397489569403764736*n)=(1800288269553136433554+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths17.pay137 inv (n/2) low
  · have site : (1800288269553136433554+2393397489569403764736*n)=(4193685759122540198290+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths19.pay153 inv (n/2) low

private theorem branch13r4131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (603589524768434551186+1196698744784701882368*n)) : Q P (603589524768434551186+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (603589524768434551186+1196698744784701882368*n)=(603589524768434551186+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r4131 inv (n/2) low
  · have site : (603589524768434551186+1196698744784701882368*n)=(1800288269553136433554+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r12323 inv (n/2) low

private theorem branch12r35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5240152376083610002+598349372392350941184*n)) : Q P (5240152376083610002+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (5240152376083610002+598349372392350941184*n)=(5240152376083610002+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r35 inv (n/2) low
  · have site : (5240152376083610002+598349372392350941184*n)=(603589524768434551186+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r4131 inv (n/2) low

private theorem branch11r35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5240152376083610002+299174686196175470592*n)) : Q P (5240152376083610002+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (5240152376083610002+299174686196175470592*n)=(5240152376083610002+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r35 inv (n/2) low
  · have site : (5240152376083610002+299174686196175470592*n)=(304414838572259080594+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths9.pay74 inv (n/2) low

private theorem branch10r35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5240152376083610002+149587343098087735296*n)) : Q P (5240152376083610002+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (5240152376083610002+149587343098087735296*n)=(5240152376083610002+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r35 inv (n/2) low
  · have site : (5240152376083610002+149587343098087735296*n)=(154827495474171345298+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths6.pay51 inv (n/2) low

private theorem branch10r547 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (80033823925127477650+149587343098087735296*n)) : Q P (80033823925127477650+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (80033823925127477650+149587343098087735296*n)=(80033823925127477650+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths6.pay48 inv (n/2) low
  · have site : (80033823925127477650+149587343098087735296*n)=(229621167023215212946+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths6.pay55 inv (n/2) low

private theorem branch9r35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5240152376083610002+74793671549043867648*n)) : Q P (5240152376083610002+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (5240152376083610002+74793671549043867648*n)=(5240152376083610002+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r35 inv (n/2) low
  · have site : (5240152376083610002+74793671549043867648*n)=(80033823925127477650+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r547 inv (n/2) low

private theorem branch13r4387 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (640986360542956485010+1196698744784701882368*n)) : Q P (640986360542956485010+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (640986360542956485010+1196698744784701882368*n)=(640986360542956485010+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths14.pay113 inv (n/2) low
  · have site : (640986360542956485010+1196698744784701882368*n)=(1837685105327658367378+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths15.pay123 inv (n/2) low

private theorem branch12r291 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (42636988150605543826+598349372392350941184*n)) : Q P (42636988150605543826+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (42636988150605543826+598349372392350941184*n)=(42636988150605543826+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths10.pay87 inv (n/2) low
  · have site : (42636988150605543826+598349372392350941184*n)=(640986360542956485010+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r4387 inv (n/2) low

private theorem branch11r291 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (42636988150605543826+299174686196175470592*n)) : Q P (42636988150605543826+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (42636988150605543826+299174686196175470592*n)=(42636988150605543826+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r291 inv (n/2) low
  · have site : (42636988150605543826+299174686196175470592*n)=(341811674346781014418+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths9.pay78 inv (n/2) low

private theorem branch10r291 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (42636988150605543826+149587343098087735296*n)) : Q P (42636988150605543826+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (42636988150605543826+149587343098087735296*n)=(42636988150605543826+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r291 inv (n/2) low
  · have site : (42636988150605543826+149587343098087735296*n)=(192224331248693279122+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths6.pay53 inv (n/2) low

private theorem branch9r291 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (42636988150605543826+74793671549043867648*n)) : Q P (42636988150605543826+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (42636988150605543826+74793671549043867648*n)=(42636988150605543826+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r291 inv (n/2) low
  · have site : (42636988150605543826+74793671549043867648*n)=(117430659699649411474+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths5.pay43 inv (n/2) low

private theorem branch8r35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5240152376083610002+37396835774521933824*n)) : Q P (5240152376083610002+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (5240152376083610002+37396835774521933824*n)=(5240152376083610002+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r35 inv (n/2) low
  · have site : (5240152376083610002+37396835774521933824*n)=(42636988150605543826+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r291 inv (n/2) low

private theorem branch11r163 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (23938570263344576914+299174686196175470592*n)) : Q P (23938570263344576914+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (23938570263344576914+299174686196175470592*n)=(23938570263344576914+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths7.pay60 inv (n/2) low
  · have site : (23938570263344576914+299174686196175470592*n)=(323113256459520047506+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths9.pay76 inv (n/2) low

private theorem branch12r3235 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (472700599557607782802+598349372392350941184*n)) : Q P (472700599557607782802+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (472700599557607782802+598349372392350941184*n)=(472700599557607782802+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths11.pay95 inv (n/2) low
  · have site : (472700599557607782802+598349372392350941184*n)=(1071049971949958723986+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths13.pay105 inv (n/2) low

private theorem branch11r1187 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (173525913361432312210+299174686196175470592*n)) : Q P (173525913361432312210+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (173525913361432312210+299174686196175470592*n)=(173525913361432312210+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths8.pay69 inv (n/2) low
  · have site : (173525913361432312210+299174686196175470592*n)=(472700599557607782802+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3235 inv (n/2) low

private theorem branch10r163 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (23938570263344576914+149587343098087735296*n)) : Q P (23938570263344576914+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (23938570263344576914+149587343098087735296*n)=(23938570263344576914+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r163 inv (n/2) low
  · have site : (23938570263344576914+149587343098087735296*n)=(173525913361432312210+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1187 inv (n/2) low

private theorem branch11r675 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (98732241812388444562+299174686196175470592*n)) : Q P (98732241812388444562+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (98732241812388444562+299174686196175470592*n)=(98732241812388444562+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths8.pay65 inv (n/2) low
  · have site : (98732241812388444562+299174686196175470592*n)=(397906928008563915154+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths10.pay80 inv (n/2) low

private theorem branch10r675 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (98732241812388444562+149587343098087735296*n)) : Q P (98732241812388444562+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (98732241812388444562+149587343098087735296*n)=(98732241812388444562+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r675 inv (n/2) low
  · have site : (98732241812388444562+149587343098087735296*n)=(248319584910476179858+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths7.pay56 inv (n/2) low

private theorem branch9r163 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (23938570263344576914+74793671549043867648*n)) : Q P (23938570263344576914+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (23938570263344576914+74793671549043867648*n)=(23938570263344576914+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r163 inv (n/2) low
  · have site : (23938570263344576914+74793671549043867648*n)=(98732241812388444562+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r675 inv (n/2) low

private theorem branch11r419 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (61335406037866510738+299174686196175470592*n)) : Q P (61335406037866510738+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (61335406037866510738+299174686196175470592*n)=(61335406037866510738+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths7.pay63 inv (n/2) low
  · have site : (61335406037866510738+299174686196175470592*n)=(360510092234041981330+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths9.pay79 inv (n/2) low

private theorem branch12r1443 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (210922749135954246034+598349372392350941184*n)) : Q P (210922749135954246034+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (210922749135954246034+598349372392350941184*n)=(210922749135954246034+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths11.pay90 inv (n/2) low
  · have site : (210922749135954246034+598349372392350941184*n)=(809272121528305187218+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths12.pay101 inv (n/2) low

private theorem branch11r1443 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (210922749135954246034+299174686196175470592*n)) : Q P (210922749135954246034+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (210922749135954246034+299174686196175470592*n)=(210922749135954246034+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1443 inv (n/2) low
  · have site : (210922749135954246034+299174686196175470592*n)=(510097435332129716626+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths10.pay84 inv (n/2) low

private theorem branch10r419 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (61335406037866510738+149587343098087735296*n)) : Q P (61335406037866510738+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (61335406037866510738+149587343098087735296*n)=(61335406037866510738+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r419 inv (n/2) low
  · have site : (61335406037866510738+149587343098087735296*n)=(210922749135954246034+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1443 inv (n/2) low

private theorem branch10r931 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (136129077586910378386+149587343098087735296*n)) : Q P (136129077586910378386+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (136129077586910378386+149587343098087735296*n)=(136129077586910378386+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths6.pay50 inv (n/2) low
  · have site : (136129077586910378386+149587343098087735296*n)=(285716420684998113682+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths7.pay58 inv (n/2) low

private theorem branch9r419 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (61335406037866510738+74793671549043867648*n)) : Q P (61335406037866510738+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (61335406037866510738+74793671549043867648*n)=(61335406037866510738+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r419 inv (n/2) low
  · have site : (61335406037866510738+74793671549043867648*n)=(136129077586910378386+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r931 inv (n/2) low

private theorem branch8r163 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (23938570263344576914+37396835774521933824*n)) : Q P (23938570263344576914+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (23938570263344576914+37396835774521933824*n)=(23938570263344576914+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r163 inv (n/2) low
  · have site : (23938570263344576914+37396835774521933824*n)=(61335406037866510738+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r419 inv (n/2) low

private theorem branch7r35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5240152376083610002+18698417887260966912*n)) : Q P (5240152376083610002+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (5240152376083610002+18698417887260966912*n)=(5240152376083610002+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r35 inv (n/2) low
  · have site : (5240152376083610002+18698417887260966912*n)=(23938570263344576914+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r163 inv (n/2) low

private theorem branch11r99 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14589361319714093458+299174686196175470592*n)) : Q P (14589361319714093458+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (14589361319714093458+299174686196175470592*n)=(14589361319714093458+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths7.pay59 inv (n/2) low
  · have site : (14589361319714093458+299174686196175470592*n)=(313764047515889564050+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths9.pay75 inv (n/2) low

private theorem branch11r1123 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (164176704417801828754+299174686196175470592*n)) : Q P (164176704417801828754+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (164176704417801828754+299174686196175470592*n)=(164176704417801828754+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths8.pay68 inv (n/2) low
  · have site : (164176704417801828754+299174686196175470592*n)=(463351390613977299346+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths10.pay83 inv (n/2) low

private theorem branch10r99 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14589361319714093458+149587343098087735296*n)) : Q P (14589361319714093458+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (14589361319714093458+149587343098087735296*n)=(14589361319714093458+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r99 inv (n/2) low
  · have site : (14589361319714093458+149587343098087735296*n)=(164176704417801828754+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1123 inv (n/2) low

private theorem branch15r9827 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1435669120751547578770+4786794979138807529472*n)) : Q P (1435669120751547578770+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1435669120751547578770+4786794979138807529472*n)=(1435669120751547578770+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths20.pay163 inv (n/2) low
  · have site : (1435669120751547578770+4786794979138807529472*n)=(6222464099890355108242+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths21.pay173 inv (n/2) low

private theorem branch14r9827 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1435669120751547578770+2393397489569403764736*n)) : Q P (1435669120751547578770+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1435669120751547578770+2393397489569403764736*n)=(1435669120751547578770+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r9827 inv (n/2) low
  · have site : (1435669120751547578770+2393397489569403764736*n)=(3829066610320951343506+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths18.pay149 inv (n/2) low

private theorem branch13r1635 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (238970375966845696402+1196698744784701882368*n)) : Q P (238970375966845696402+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (238970375966845696402+1196698744784701882368*n)=(238970375966845696402+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths13.pay111 inv (n/2) low
  · have site : (238970375966845696402+1196698744784701882368*n)=(1435669120751547578770+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r9827 inv (n/2) low

private theorem branch12r1635 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (238970375966845696402+598349372392350941184*n)) : Q P (238970375966845696402+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (238970375966845696402+598349372392350941184*n)=(238970375966845696402+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r1635 inv (n/2) low
  · have site : (238970375966845696402+598349372392350941184*n)=(837319748359196637586+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths12.pay102 inv (n/2) low

private theorem branch12r3683 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (538145062163021166994+598349372392350941184*n)) : Q P (538145062163021166994+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (538145062163021166994+598349372392350941184*n)=(538145062163021166994+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths12.pay97 inv (n/2) low
  · have site : (538145062163021166994+598349372392350941184*n)=(1136494434555372108178+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths13.pay107 inv (n/2) low

private theorem branch11r1635 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (238970375966845696402+299174686196175470592*n)) : Q P (238970375966845696402+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (238970375966845696402+299174686196175470592*n)=(238970375966845696402+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1635 inv (n/2) low
  · have site : (238970375966845696402+299174686196175470592*n)=(538145062163021166994+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3683 inv (n/2) low

private theorem branch10r611 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (89383032868757961106+149587343098087735296*n)) : Q P (89383032868757961106+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (89383032868757961106+149587343098087735296*n)=(89383032868757961106+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths6.pay49 inv (n/2) low
  · have site : (89383032868757961106+149587343098087735296*n)=(238970375966845696402+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1635 inv (n/2) low

private theorem branch9r99 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14589361319714093458+74793671549043867648*n)) : Q P (14589361319714093458+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (14589361319714093458+74793671549043867648*n)=(14589361319714093458+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r99 inv (n/2) low
  · have site : (14589361319714093458+74793671549043867648*n)=(89383032868757961106+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r611 inv (n/2) low

private theorem branch20r41827 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6110273592566789306770+153177439332441840943104*n)) : Q P (6110273592566789306770+153177439332441840943104*n) := by
  by_cases even : n%2=0
  · have site : (6110273592566789306770+153177439332441840943104*n)=(6110273592566789306770+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths29.pay238 inv (n/2) low
  · have site : (6110273592566789306770+153177439332441840943104*n)=(159287712925008630249874+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths30.pay242 inv (n/2) low

private theorem branch19r41827 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6110273592566789306770+76588719666220920471552*n)) : Q P (6110273592566789306770+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (6110273592566789306770+76588719666220920471552*n)=(6110273592566789306770+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch20r41827 inv (n/2) low
  · have site : (6110273592566789306770+76588719666220920471552*n)=(82698993258787709778322+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths28.pay231 inv (n/2) low

private theorem branch19r303971 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (44404633425677249542546+76588719666220920471552*n)) : Q P (44404633425677249542546+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (44404633425677249542546+76588719666220920471552*n)=(44404633425677249542546+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths28.pay227 inv (n/2) low
  · have site : (44404633425677249542546+76588719666220920471552*n)=(120993353091898170014098+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths29.pay234 inv (n/2) low

private theorem branch18r41827 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6110273592566789306770+38294359833110460235776*n)) : Q P (6110273592566789306770+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (6110273592566789306770+38294359833110460235776*n)=(6110273592566789306770+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r41827 inv (n/2) low
  · have site : (6110273592566789306770+38294359833110460235776*n)=(44404633425677249542546+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r303971 inv (n/2) low

private theorem branch19r435043 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (63551813342232479660434+76588719666220920471552*n)) : Q P (63551813342232479660434+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (63551813342232479660434+76588719666220920471552*n)=(63551813342232479660434+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths28.pay229 inv (n/2) low
  · have site : (63551813342232479660434+76588719666220920471552*n)=(140140533008453400131986+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths29.pay236 inv (n/2) low

private theorem branch18r172899 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (25257453509122019424658+38294359833110460235776*n)) : Q P (25257453509122019424658+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (25257453509122019424658+38294359833110460235776*n)=(25257453509122019424658+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths27.pay219 inv (n/2) low
  · have site : (25257453509122019424658+38294359833110460235776*n)=(63551813342232479660434+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r435043 inv (n/2) low

private theorem branch17r41827 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6110273592566789306770+19147179916555230117888*n)) : Q P (6110273592566789306770+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (6110273592566789306770+19147179916555230117888*n)=(6110273592566789306770+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r41827 inv (n/2) low
  · have site : (6110273592566789306770+19147179916555230117888*n)=(25257453509122019424658+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r172899 inv (n/2) low

private theorem branch18r107363 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15683863550844404365714+38294359833110460235776*n)) : Q P (15683863550844404365714+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (15683863550844404365714+38294359833110460235776*n)=(15683863550844404365714+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths27.pay217 inv (n/2) low
  · have site : (15683863550844404365714+38294359833110460235776*n)=(53978223383954864601490+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths27.pay222 inv (n/2) low

private theorem branch19r238435 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34831043467399634483602+76588719666220920471552*n)) : Q P (34831043467399634483602+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (34831043467399634483602+76588719666220920471552*n)=(34831043467399634483602+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths28.pay226 inv (n/2) low
  · have site : (34831043467399634483602+76588719666220920471552*n)=(111419763133620554955154+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths29.pay233 inv (n/2) low

private theorem branch18r238435 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (34831043467399634483602+38294359833110460235776*n)) : Q P (34831043467399634483602+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (34831043467399634483602+38294359833110460235776*n)=(34831043467399634483602+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r238435 inv (n/2) low
  · have site : (34831043467399634483602+38294359833110460235776*n)=(73125403300510094719378+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths28.pay224 inv (n/2) low

private theorem branch17r107363 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (15683863550844404365714+19147179916555230117888*n)) : Q P (15683863550844404365714+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (15683863550844404365714+19147179916555230117888*n)=(15683863550844404365714+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r107363 inv (n/2) low
  · have site : (15683863550844404365714+19147179916555230117888*n)=(34831043467399634483602+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r238435 inv (n/2) low

private theorem branch16r41827 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6110273592566789306770+9573589958277615058944*n)) : Q P (6110273592566789306770+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (6110273592566789306770+9573589958277615058944*n)=(6110273592566789306770+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r41827 inv (n/2) low
  · have site : (6110273592566789306770+9573589958277615058944*n)=(15683863550844404365714+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r107363 inv (n/2) low

private theorem branch15r9059 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1323478613427981777298+4786794979138807529472*n)) : Q P (1323478613427981777298+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1323478613427981777298+4786794979138807529472*n)=(1323478613427981777298+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths20.pay162 inv (n/2) low
  · have site : (1323478613427981777298+4786794979138807529472*n)=(6110273592566789306770+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r41827 inv (n/2) low

private theorem branch17r25443 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3716876102997385542034+19147179916555230117888*n)) : Q P (3716876102997385542034+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (3716876102997385542034+19147179916555230117888*n)=(3716876102997385542034+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths24.pay197 inv (n/2) low
  · have site : (3716876102997385542034+19147179916555230117888*n)=(22864056019552615659922+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths25.pay206 inv (n/2) low

private theorem branch17r90979 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (13290466061275000600978+19147179916555230117888*n)) : Q P (13290466061275000600978+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (13290466061275000600978+19147179916555230117888*n)=(13290466061275000600978+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths25.pay204 inv (n/2) low
  · have site : (13290466061275000600978+19147179916555230117888*n)=(32437645977830230718866+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths26.pay213 inv (n/2) low

private theorem branch16r25443 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3716876102997385542034+9573589958277615058944*n)) : Q P (3716876102997385542034+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (3716876102997385542034+9573589958277615058944*n)=(3716876102997385542034+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r25443 inv (n/2) low
  · have site : (3716876102997385542034+9573589958277615058944*n)=(13290466061275000600978+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r90979 inv (n/2) low

private theorem branch16r58211 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (8503671082136193071506+9573589958277615058944*n)) : Q P (8503671082136193071506+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (8503671082136193071506+9573589958277615058944*n)=(8503671082136193071506+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths23.pay187 inv (n/2) low
  · have site : (8503671082136193071506+9573589958277615058944*n)=(18077261040413808130450+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths24.pay194 inv (n/2) low

private theorem branch15r25443 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3716876102997385542034+4786794979138807529472*n)) : Q P (3716876102997385542034+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (3716876102997385542034+4786794979138807529472*n)=(3716876102997385542034+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r25443 inv (n/2) low
  · have site : (3716876102997385542034+4786794979138807529472*n)=(8503671082136193071506+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r58211 inv (n/2) low

private theorem branch14r9059 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1323478613427981777298+2393397489569403764736*n)) : Q P (1323478613427981777298+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1323478613427981777298+2393397489569403764736*n)=(1323478613427981777298+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r9059 inv (n/2) low
  · have site : (1323478613427981777298+2393397489569403764736*n)=(3716876102997385542034+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r25443 inv (n/2) low

private theorem branch13r867 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (126779868643279894930+1196698744784701882368*n)) : Q P (126779868643279894930+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (126779868643279894930+1196698744784701882368*n)=(126779868643279894930+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths13.pay110 inv (n/2) low
  · have site : (126779868643279894930+1196698744784701882368*n)=(1323478613427981777298+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r9059 inv (n/2) low

private theorem branch12r867 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (126779868643279894930+598349372392350941184*n)) : Q P (126779868643279894930+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (126779868643279894930+598349372392350941184*n)=(126779868643279894930+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r867 inv (n/2) low
  · have site : (126779868643279894930+598349372392350941184*n)=(725129241035630836114+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths12.pay99 inv (n/2) low

private theorem branch17r35683 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5212749533978262894994+19147179916555230117888*n)) : Q P (5212749533978262894994+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (5212749533978262894994+19147179916555230117888*n)=(5212749533978262894994+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths24.pay199 inv (n/2) low
  · have site : (5212749533978262894994+19147179916555230117888*n)=(24359929450533493012882+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths26.pay208 inv (n/2) low

private theorem branch16r35683 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5212749533978262894994+9573589958277615058944*n)) : Q P (5212749533978262894994+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (5212749533978262894994+9573589958277615058944*n)=(5212749533978262894994+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r35683 inv (n/2) low
  · have site : (5212749533978262894994+9573589958277615058944*n)=(14786339492255877953938+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths23.pay190 inv (n/2) low

private theorem branch15r2915 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (425954554839455365522+4786794979138807529472*n)) : Q P (425954554839455365522+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (425954554839455365522+4786794979138807529472*n)=(425954554839455365522+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths19.pay156 inv (n/2) low
  · have site : (425954554839455365522+4786794979138807529472*n)=(5212749533978262894994+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r35683 inv (n/2) low

private theorem branch14r2915 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (425954554839455365522+2393397489569403764736*n)) : Q P (425954554839455365522+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (425954554839455365522+2393397489569403764736*n)=(425954554839455365522+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r2915 inv (n/2) low
  · have site : (425954554839455365522+2393397489569403764736*n)=(2819352044408859130258+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths17.pay142 inv (n/2) low

private theorem branch17r93027 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (13589640747471176071570+19147179916555230117888*n)) : Q P (13589640747471176071570+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (13589640747471176071570+19147179916555230117888*n)=(13589640747471176071570+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths25.pay205 inv (n/2) low
  · have site : (13589640747471176071570+19147179916555230117888*n)=(32736820664026406189458+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths26.pay214 inv (n/2) low

private theorem branch16r27491 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4016050789193561012626+9573589958277615058944*n)) : Q P (4016050789193561012626+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (4016050789193561012626+9573589958277615058944*n)=(4016050789193561012626+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths23.pay184 inv (n/2) low
  · have site : (4016050789193561012626+9573589958277615058944*n)=(13589640747471176071570+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r93027 inv (n/2) low

private theorem branch15r27491 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4016050789193561012626+4786794979138807529472*n)) : Q P (4016050789193561012626+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (4016050789193561012626+4786794979138807529472*n)=(4016050789193561012626+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r27491 inv (n/2) low
  · have site : (4016050789193561012626+4786794979138807529472*n)=(8802845768332368542098+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths22.pay179 inv (n/2) low

private theorem branch14r11107 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1622653299624157247890+2393397489569403764736*n)) : Q P (1622653299624157247890+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1622653299624157247890+2393397489569403764736*n)=(1622653299624157247890+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths16.pay135 inv (n/2) low
  · have site : (1622653299624157247890+2393397489569403764736*n)=(4016050789193561012626+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r27491 inv (n/2) low

private theorem branch13r2915 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (425954554839455365522+1196698744784701882368*n)) : Q P (425954554839455365522+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (425954554839455365522+1196698744784701882368*n)=(425954554839455365522+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r2915 inv (n/2) low
  · have site : (425954554839455365522+1196698744784701882368*n)=(1622653299624157247890+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r11107 inv (n/2) low

private theorem branch17r72547 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (10597893885509421365650+19147179916555230117888*n)) : Q P (10597893885509421365650+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (10597893885509421365650+19147179916555230117888*n)=(10597893885509421365650+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths25.pay202 inv (n/2) low
  · have site : (10597893885509421365650+19147179916555230117888*n)=(29745073802064651483538+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths26.pay211 inv (n/2) low

private theorem branch16r7011 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1024303927231806306706+9573589958277615058944*n)) : Q P (1024303927231806306706+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (1024303927231806306706+9573589958277615058944*n)=(1024303927231806306706+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths22.pay182 inv (n/2) low
  · have site : (1024303927231806306706+9573589958277615058944*n)=(10597893885509421365650+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r72547 inv (n/2) low

private theorem branch16r39779 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5811098906370613836178+9573589958277615058944*n)) : Q P (5811098906370613836178+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (5811098906370613836178+9573589958277615058944*n)=(5811098906370613836178+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths23.pay186 inv (n/2) low
  · have site : (5811098906370613836178+9573589958277615058944*n)=(15384688864648228895122+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths24.pay192 inv (n/2) low

private theorem branch15r7011 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1024303927231806306706+4786794979138807529472*n)) : Q P (1024303927231806306706+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1024303927231806306706+4786794979138807529472*n)=(1024303927231806306706+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r7011 inv (n/2) low
  · have site : (1024303927231806306706+4786794979138807529472*n)=(5811098906370613836178+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r39779 inv (n/2) low

private theorem branch20r678755 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (99153600999577360660882+153177439332441840943104*n)) : Q P (99153600999577360660882+153177439332441840943104*n) := by
  by_cases even : n%2=0
  · have site : (99153600999577360660882+153177439332441840943104*n)=(99153600999577360660882+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths30.pay241 inv (n/2) low
  · have site : (99153600999577360660882+153177439332441840943104*n)=(252331040332019201603986+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths30.pay244 inv (n/2) low

private theorem branch19r154467 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (22564881333356440189330+76588719666220920471552*n)) : Q P (22564881333356440189330+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (22564881333356440189330+76588719666220920471552*n)=(22564881333356440189330+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths28.pay225 inv (n/2) low
  · have site : (22564881333356440189330+76588719666220920471552*n)=(99153600999577360660882+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch20r678755 inv (n/2) low

private theorem branch22r3562339 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (520391559163792423254418+612709757329767363772416*n)) : Q P (520391559163792423254418+612709757329767363772416*n) := by
  by_cases even : n%2=0
  · have site : (520391559163792423254418+612709757329767363772416*n)=(520391559163792423254418+1225419514659534727544832*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths31.pay249 inv (n/2) low
  · have site : (520391559163792423254418+612709757329767363772416*n)=(1133101316493559787026834+1225419514659534727544832*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths31.pay252 inv (n/2) low

private theorem branch21r1465187 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (214036680498908741368210+306354878664883681886208*n)) : Q P (214036680498908741368210+306354878664883681886208*n) := by
  by_cases even : n%2=0
  · have site : (214036680498908741368210+306354878664883681886208*n)=(214036680498908741368210+612709757329767363772416*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths30.pay245 inv (n/2) low
  · have site : (214036680498908741368210+306354878664883681886208*n)=(520391559163792423254418+612709757329767363772416*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch22r3562339 inv (n/2) low

private theorem branch20r416611 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (60859241166466900425106+153177439332441840943104*n)) : Q P (60859241166466900425106+153177439332441840943104*n) := by
  by_cases even : n%2=0
  · have site : (60859241166466900425106+153177439332441840943104*n)=(60859241166466900425106+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths30.pay240 inv (n/2) low
  · have site : (60859241166466900425106+153177439332441840943104*n)=(214036680498908741368210+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch21r1465187 inv (n/2) low

private theorem branch23r940899 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (137447960832687820896658+1225419514659534727544832*n)) : Q P (137447960832687820896658+1225419514659534727544832*n) := by
  by_cases even : n%2=0
  · have site : (137447960832687820896658+1225419514659534727544832*n)=(137447960832687820896658+2450839029319069455089664*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths31.pay253 inv (n/2) low
  · have site : (137447960832687820896658+1225419514659534727544832*n)=(1362867475492222548441490+2450839029319069455089664*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths31.pay255 inv (n/2) low

private theorem branch22r940899 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (137447960832687820896658+612709757329767363772416*n)) : Q P (137447960832687820896658+612709757329767363772416*n) := by
  by_cases even : n%2=0
  · have site : (137447960832687820896658+612709757329767363772416*n)=(137447960832687820896658+1225419514659534727544832*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch23r940899 inv (n/2) low
  · have site : (137447960832687820896658+612709757329767363772416*n)=(750157718162455184669074+1225419514659534727544832*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths31.pay250 inv (n/2) low

private theorem branch25r32398179 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4732771140805943049189778+4901678058638138910179328*n)) : Q P (4732771140805943049189778+4901678058638138910179328*n) := by
  by_cases even : n%2=0
  · have site : (4732771140805943049189778+4901678058638138910179328*n)=(4732771140805943049189778+9803356117276277820358656*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths32.pay257 inv (n/2) low
  · have site : (4732771140805943049189778+4901678058638138910179328*n)=(9634449199444081959369106+9803356117276277820358656*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths32.pay258 inv (n/2) low

private theorem branch24r15620963 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2281932111486873594100114+2450839029319069455089664*n)) : Q P (2281932111486873594100114+2450839029319069455089664*n) := by
  by_cases even : n%2=0
  · have site : (2281932111486873594100114+2450839029319069455089664*n)=(2281932111486873594100114+4901678058638138910179328*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths32.pay256 inv (n/2) low
  · have site : (2281932111486873594100114+2450839029319069455089664*n)=(4732771140805943049189778+4901678058638138910179328*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch25r32398179 inv (n/2) low

private theorem branch23r7232355 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1056512596827338866555282+1225419514659534727544832*n)) : Q P (1056512596827338866555282+1225419514659534727544832*n) := by
  by_cases even : n%2=0
  · have site : (1056512596827338866555282+1225419514659534727544832*n)=(1056512596827338866555282+2450839029319069455089664*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths31.pay254 inv (n/2) low
  · have site : (1056512596827338866555282+1225419514659534727544832*n)=(2281932111486873594100114+2450839029319069455089664*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch24r15620963 inv (n/2) low

private theorem branch22r3038051 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (443802839497571502782866+612709757329767363772416*n)) : Q P (443802839497571502782866+612709757329767363772416*n) := by
  by_cases even : n%2=0
  · have site : (443802839497571502782866+612709757329767363772416*n)=(443802839497571502782866+1225419514659534727544832*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths31.pay248 inv (n/2) low
  · have site : (443802839497571502782866+612709757329767363772416*n)=(1056512596827338866555282+1225419514659534727544832*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch23r7232355 inv (n/2) low

private theorem branch21r940899 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (137447960832687820896658+306354878664883681886208*n)) : Q P (137447960832687820896658+306354878664883681886208*n) := by
  by_cases even : n%2=0
  · have site : (137447960832687820896658+306354878664883681886208*n)=(137447960832687820896658+612709757329767363772416*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch22r940899 inv (n/2) low
  · have site : (137447960832687820896658+306354878664883681886208*n)=(443802839497571502782866+612709757329767363772416*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch22r3038051 inv (n/2) low

private theorem branch22r1989475 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (290625400165129661839762+612709757329767363772416*n)) : Q P (290625400165129661839762+612709757329767363772416*n) := by
  by_cases even : n%2=0
  · have site : (290625400165129661839762+612709757329767363772416*n)=(290625400165129661839762+1225419514659534727544832*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths30.pay247 inv (n/2) low
  · have site : (290625400165129661839762+612709757329767363772416*n)=(903335157494897025612178+1225419514659534727544832*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths31.pay251 inv (n/2) low

private theorem branch21r1989475 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (290625400165129661839762+306354878664883681886208*n)) : Q P (290625400165129661839762+306354878664883681886208*n) := by
  by_cases even : n%2=0
  · have site : (290625400165129661839762+306354878664883681886208*n)=(290625400165129661839762+612709757329767363772416*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch22r1989475 inv (n/2) low
  · have site : (290625400165129661839762+306354878664883681886208*n)=(596980278830013343725970+612709757329767363772416*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths30.pay246 inv (n/2) low

private theorem branch20r940899 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (137447960832687820896658+153177439332441840943104*n)) : Q P (137447960832687820896658+153177439332441840943104*n) := by
  by_cases even : n%2=0
  · have site : (137447960832687820896658+153177439332441840943104*n)=(137447960832687820896658+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch21r940899 inv (n/2) low
  · have site : (137447960832687820896658+153177439332441840943104*n)=(290625400165129661839762+306354878664883681886208*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch21r1989475 inv (n/2) low

private theorem branch19r416611 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (60859241166466900425106+76588719666220920471552*n)) : Q P (60859241166466900425106+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (60859241166466900425106+76588719666220920471552*n)=(60859241166466900425106+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch20r416611 inv (n/2) low
  · have site : (60859241166466900425106+76588719666220920471552*n)=(137447960832687820896658+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch20r940899 inv (n/2) low

private theorem branch18r154467 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (22564881333356440189330+38294359833110460235776*n)) : Q P (22564881333356440189330+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (22564881333356440189330+38294359833110460235776*n)=(22564881333356440189330+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r154467 inv (n/2) low
  · have site : (22564881333356440189330+38294359833110460235776*n)=(60859241166466900425106+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r416611 inv (n/2) low

private theorem branch17r23395 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3417701416801210071442+19147179916555230117888*n)) : Q P (3417701416801210071442+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (3417701416801210071442+19147179916555230117888*n)=(3417701416801210071442+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths24.pay196 inv (n/2) low
  · have site : (3417701416801210071442+19147179916555230117888*n)=(22564881333356440189330+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r154467 inv (n/2) low

private theorem branch18r88931 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (12991291375078825130386+38294359833110460235776*n)) : Q P (12991291375078825130386+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (12991291375078825130386+38294359833110460235776*n)=(12991291375078825130386+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths27.pay216 inv (n/2) low
  · have site : (12991291375078825130386+38294359833110460235776*n)=(51285651208189285366162+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths27.pay221 inv (n/2) low

private theorem branch19r482147 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (70432831124744515484050+76588719666220920471552*n)) : Q P (70432831124744515484050+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (70432831124744515484050+76588719666220920471552*n)=(70432831124744515484050+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths28.pay230 inv (n/2) low
  · have site : (70432831124744515484050+76588719666220920471552*n)=(147021550790965435955602+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths29.pay237 inv (n/2) low

private theorem branch18r220003 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (32138471291634055248274+38294359833110460235776*n)) : Q P (32138471291634055248274+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (32138471291634055248274+38294359833110460235776*n)=(32138471291634055248274+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths27.pay220 inv (n/2) low
  · have site : (32138471291634055248274+38294359833110460235776*n)=(70432831124744515484050+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r482147 inv (n/2) low

private theorem branch17r88931 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (12991291375078825130386+19147179916555230117888*n)) : Q P (12991291375078825130386+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (12991291375078825130386+19147179916555230117888*n)=(12991291375078825130386+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r88931 inv (n/2) low
  · have site : (12991291375078825130386+19147179916555230117888*n)=(32138471291634055248274+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r220003 inv (n/2) low

private theorem branch16r23395 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3417701416801210071442+9573589958277615058944*n)) : Q P (3417701416801210071442+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (3417701416801210071442+9573589958277615058944*n)=(3417701416801210071442+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r23395 inv (n/2) low
  · have site : (3417701416801210071442+9573589958277615058944*n)=(12991291375078825130386+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r88931 inv (n/2) low

private theorem branch15r23395 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (3417701416801210071442+4786794979138807529472*n)) : Q P (3417701416801210071442+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (3417701416801210071442+4786794979138807529472*n)=(3417701416801210071442+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r23395 inv (n/2) low
  · have site : (3417701416801210071442+4786794979138807529472*n)=(8204496395940017600914+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths22.pay178 inv (n/2) low

private theorem branch14r7011 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1024303927231806306706+2393397489569403764736*n)) : Q P (1024303927231806306706+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1024303927231806306706+2393397489569403764736*n)=(1024303927231806306706+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r7011 inv (n/2) low
  · have site : (1024303927231806306706+2393397489569403764736*n)=(3417701416801210071442+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r23395 inv (n/2) low

private theorem branch13r7011 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1024303927231806306706+1196698744784701882368*n)) : Q P (1024303927231806306706+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (1024303927231806306706+1196698744784701882368*n)=(1024303927231806306706+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r7011 inv (n/2) low
  · have site : (1024303927231806306706+1196698744784701882368*n)=(2221002672016508189074+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths16.pay128 inv (n/2) low

private theorem branch12r2915 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (425954554839455365522+598349372392350941184*n)) : Q P (425954554839455365522+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (425954554839455365522+598349372392350941184*n)=(425954554839455365522+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r2915 inv (n/2) low
  · have site : (425954554839455365522+598349372392350941184*n)=(1024303927231806306706+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r7011 inv (n/2) low

private theorem branch11r867 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (126779868643279894930+299174686196175470592*n)) : Q P (126779868643279894930+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (126779868643279894930+299174686196175470592*n)=(126779868643279894930+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r867 inv (n/2) low
  · have site : (126779868643279894930+299174686196175470592*n)=(425954554839455365522+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r2915 inv (n/2) low

private theorem branch16r36707 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5362336877076350630290+9573589958277615058944*n)) : Q P (5362336877076350630290+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (5362336877076350630290+9573589958277615058944*n)=(5362336877076350630290+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths23.pay185 inv (n/2) low
  · have site : (5362336877076350630290+9573589958277615058944*n)=(14935926835353965689234+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths23.pay191 inv (n/2) low

private theorem branch15r3939 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (575541897937543100818+4786794979138807529472*n)) : Q P (575541897937543100818+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (575541897937543100818+4786794979138807529472*n)=(575541897937543100818+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths19.pay157 inv (n/2) low
  · have site : (575541897937543100818+4786794979138807529472*n)=(5362336877076350630290+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r36707 inv (n/2) low

private theorem branch15r20323 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2968939387506946865554+4786794979138807529472*n)) : Q P (2968939387506946865554+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (2968939387506946865554+4786794979138807529472*n)=(2968939387506946865554+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths20.pay166 inv (n/2) low
  · have site : (2968939387506946865554+4786794979138807529472*n)=(7755734366645754395026+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths22.pay177 inv (n/2) low

private theorem branch14r3939 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (575541897937543100818+2393397489569403764736*n)) : Q P (575541897937543100818+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (575541897937543100818+2393397489569403764736*n)=(575541897937543100818+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r3939 inv (n/2) low
  · have site : (575541897937543100818+2393397489569403764736*n)=(2968939387506946865554+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r20323 inv (n/2) low

private theorem branch19r405347 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (59213780392387935336850+76588719666220920471552*n)) : Q P (59213780392387935336850+76588719666220920471552*n) := by
  by_cases even : n%2=0
  · have site : (59213780392387935336850+76588719666220920471552*n)=(59213780392387935336850+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths28.pay228 inv (n/2) low
  · have site : (59213780392387935336850+76588719666220920471552*n)=(135802500058608855808402+153177439332441840943104*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths29.pay235 inv (n/2) low

private theorem branch18r143203 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (20919420559277475101074+38294359833110460235776*n)) : Q P (20919420559277475101074+38294359833110460235776*n) := by
  by_cases even : n%2=0
  · have site : (20919420559277475101074+38294359833110460235776*n)=(20919420559277475101074+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths27.pay218 inv (n/2) low
  · have site : (20919420559277475101074+38294359833110460235776*n)=(59213780392387935336850+76588719666220920471552*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch19r405347 inv (n/2) low

private theorem branch17r12131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1772240642722244983186+19147179916555230117888*n)) : Q P (1772240642722244983186+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (1772240642722244983186+19147179916555230117888*n)=(1772240642722244983186+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths24.pay195 inv (n/2) low
  · have site : (1772240642722244983186+19147179916555230117888*n)=(20919420559277475101074+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch18r143203 inv (n/2) low

private theorem branch16r12131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1772240642722244983186+9573589958277615058944*n)) : Q P (1772240642722244983186+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (1772240642722244983186+9573589958277615058944*n)=(1772240642722244983186+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r12131 inv (n/2) low
  · have site : (1772240642722244983186+9573589958277615058944*n)=(11345830600999860042130+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths23.pay188 inv (n/2) low

private theorem branch17r44899 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6559035621861052512658+19147179916555230117888*n)) : Q P (6559035621861052512658+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (6559035621861052512658+19147179916555230117888*n)=(6559035621861052512658+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths25.pay200 inv (n/2) low
  · have site : (6559035621861052512658+19147179916555230117888*n)=(25706215538416282630546+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths26.pay209 inv (n/2) low

private theorem branch16r44899 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (6559035621861052512658+9573589958277615058944*n)) : Q P (6559035621861052512658+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (6559035621861052512658+9573589958277615058944*n)=(6559035621861052512658+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r44899 inv (n/2) low
  · have site : (6559035621861052512658+9573589958277615058944*n)=(16132625580138667571602+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths24.pay193 inv (n/2) low

private theorem branch15r12131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1772240642722244983186+4786794979138807529472*n)) : Q P (1772240642722244983186+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1772240642722244983186+4786794979138807529472*n)=(1772240642722244983186+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r12131 inv (n/2) low
  · have site : (1772240642722244983186+4786794979138807529472*n)=(6559035621861052512658+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r44899 inv (n/2) low

private theorem branch14r12131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1772240642722244983186+2393397489569403764736*n)) : Q P (1772240642722244983186+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1772240642722244983186+2393397489569403764736*n)=(1772240642722244983186+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r12131 inv (n/2) low
  · have site : (1772240642722244983186+2393397489569403764736*n)=(4165638132291648747922+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths19.pay152 inv (n/2) low

private theorem branch13r3939 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (575541897937543100818+1196698744784701882368*n)) : Q P (575541897937543100818+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (575541897937543100818+1196698744784701882368*n)=(575541897937543100818+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r3939 inv (n/2) low
  · have site : (575541897937543100818+1196698744784701882368*n)=(1772240642722244983186+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r12131 inv (n/2) low

private theorem branch15r8035 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1173891270329894042002+4786794979138807529472*n)) : Q P (1173891270329894042002+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (1173891270329894042002+4786794979138807529472*n)=(1173891270329894042002+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths20.pay161 inv (n/2) low
  · have site : (1173891270329894042002+4786794979138807529472*n)=(5960686249468701571474+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths21.pay172 inv (n/2) low

private theorem branch14r8035 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1173891270329894042002+2393397489569403764736*n)) : Q P (1173891270329894042002+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1173891270329894042002+2393397489569403764736*n)=(1173891270329894042002+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r8035 inv (n/2) low
  · have site : (1173891270329894042002+2393397489569403764736*n)=(3567288759899297806738+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths18.pay148 inv (n/2) low

private theorem branch17r81763 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (11944179973392210983314+19147179916555230117888*n)) : Q P (11944179973392210983314+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (11944179973392210983314+19147179916555230117888*n)=(11944179973392210983314+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths25.pay203 inv (n/2) low
  · have site : (11944179973392210983314+19147179916555230117888*n)=(31091359889947441101202+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths26.pay212 inv (n/2) low

private theorem branch16r16227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2370590015114595924370+9573589958277615058944*n)) : Q P (2370590015114595924370+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (2370590015114595924370+9573589958277615058944*n)=(2370590015114595924370+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths22.pay183 inv (n/2) low
  · have site : (2370590015114595924370+9573589958277615058944*n)=(11944179973392210983314+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r81763 inv (n/2) low

private theorem branch15r16227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2370590015114595924370+4786794979138807529472*n)) : Q P (2370590015114595924370+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (2370590015114595924370+4786794979138807529472*n)=(2370590015114595924370+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r16227 inv (n/2) low
  · have site : (2370590015114595924370+4786794979138807529472*n)=(7157384994253403453842+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths22.pay176 inv (n/2) low

private theorem branch17r32611 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4763987504683999689106+19147179916555230117888*n)) : Q P (4763987504683999689106+19147179916555230117888*n) := by
  by_cases even : n%2=0
  · have site : (4763987504683999689106+19147179916555230117888*n)=(4763987504683999689106+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths24.pay198 inv (n/2) low
  · have site : (4763987504683999689106+19147179916555230117888*n)=(23911167421239229806994+38294359833110460235776*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths25.pay207 inv (n/2) low

private theorem branch16r32611 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4763987504683999689106+9573589958277615058944*n)) : Q P (4763987504683999689106+9573589958277615058944*n) := by
  by_cases even : n%2=0
  · have site : (4763987504683999689106+9573589958277615058944*n)=(4763987504683999689106+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch17r32611 inv (n/2) low
  · have site : (4763987504683999689106+9573589958277615058944*n)=(14337577462961614748050+19147179916555230117888*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths23.pay189 inv (n/2) low

private theorem branch15r32611 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (4763987504683999689106+4786794979138807529472*n)) : Q P (4763987504683999689106+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (4763987504683999689106+4786794979138807529472*n)=(4763987504683999689106+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch16r32611 inv (n/2) low
  · have site : (4763987504683999689106+4786794979138807529472*n)=(9550782483822807218578+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths22.pay181 inv (n/2) low

private theorem branch14r16227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2370590015114595924370+2393397489569403764736*n)) : Q P (2370590015114595924370+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (2370590015114595924370+2393397489569403764736*n)=(2370590015114595924370+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r16227 inv (n/2) low
  · have site : (2370590015114595924370+2393397489569403764736*n)=(4763987504683999689106+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r32611 inv (n/2) low

private theorem branch13r8035 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1173891270329894042002+1196698744784701882368*n)) : Q P (1173891270329894042002+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (1173891270329894042002+1196698744784701882368*n)=(1173891270329894042002+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r8035 inv (n/2) low
  · have site : (1173891270329894042002+1196698744784701882368*n)=(2370590015114595924370+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r16227 inv (n/2) low

private theorem branch12r3939 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (575541897937543100818+598349372392350941184*n)) : Q P (575541897937543100818+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (575541897937543100818+598349372392350941184*n)=(575541897937543100818+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r3939 inv (n/2) low
  · have site : (575541897937543100818+598349372392350941184*n)=(1173891270329894042002+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r8035 inv (n/2) low

private theorem branch11r1891 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (276367211741367630226+299174686196175470592*n)) : Q P (276367211741367630226+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (276367211741367630226+299174686196175470592*n)=(276367211741367630226+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths8.pay71 inv (n/2) low
  · have site : (276367211741367630226+299174686196175470592*n)=(575541897937543100818+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3939 inv (n/2) low

private theorem branch10r867 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (126779868643279894930+149587343098087735296*n)) : Q P (126779868643279894930+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (126779868643279894930+149587343098087735296*n)=(126779868643279894930+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r867 inv (n/2) low
  · have site : (126779868643279894930+149587343098087735296*n)=(276367211741367630226+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1891 inv (n/2) low

private theorem branch9r355 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (51986197094236027282+74793671549043867648*n)) : Q P (51986197094236027282+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (51986197094236027282+74793671549043867648*n)=(51986197094236027282+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths4.pay36 inv (n/2) low
  · have site : (51986197094236027282+74793671549043867648*n)=(126779868643279894930+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r867 inv (n/2) low

private theorem branch8r99 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14589361319714093458+37396835774521933824*n)) : Q P (14589361319714093458+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (14589361319714093458+37396835774521933824*n)=(14589361319714093458+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r99 inv (n/2) low
  · have site : (14589361319714093458+37396835774521933824*n)=(51986197094236027282+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r355 inv (n/2) low

private theorem branch14r2275 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (332462465403150530962+2393397489569403764736*n)) : Q P (332462465403150530962+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (332462465403150530962+2393397489569403764736*n)=(332462465403150530962+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths16.pay131 inv (n/2) low
  · have site : (332462465403150530962+2393397489569403764736*n)=(2725859954972554295698+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths17.pay141 inv (n/2) low

private theorem branch13r2275 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (332462465403150530962+1196698744784701882368*n)) : Q P (332462465403150530962+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (332462465403150530962+1196698744784701882368*n)=(332462465403150530962+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r2275 inv (n/2) low
  · have site : (332462465403150530962+1196698744784701882368*n)=(1529161210187852413330+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths15.pay121 inv (n/2) low

private theorem branch13r6371 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (930811837795501472146+1196698744784701882368*n)) : Q P (930811837795501472146+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (930811837795501472146+1196698744784701882368*n)=(930811837795501472146+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths14.pay116 inv (n/2) low
  · have site : (930811837795501472146+1196698744784701882368*n)=(2127510582580203354514+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths15.pay127 inv (n/2) low

private theorem branch12r2275 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (332462465403150530962+598349372392350941184*n)) : Q P (332462465403150530962+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (332462465403150530962+598349372392350941184*n)=(332462465403150530962+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r2275 inv (n/2) low
  · have site : (332462465403150530962+598349372392350941184*n)=(930811837795501472146+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r6371 inv (n/2) low

private theorem branch11r227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (33287779206975060370+299174686196175470592*n)) : Q P (33287779206975060370+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (33287779206975060370+299174686196175470592*n)=(33287779206975060370+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths7.pay62 inv (n/2) low
  · have site : (33287779206975060370+299174686196175470592*n)=(332462465403150530962+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r2275 inv (n/2) low

private theorem branch10r227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (33287779206975060370+149587343098087735296*n)) : Q P (33287779206975060370+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (33287779206975060370+149587343098087735296*n)=(33287779206975060370+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r227 inv (n/2) low
  · have site : (33287779206975060370+149587343098087735296*n)=(182875122305062795666+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths6.pay52 inv (n/2) low

private theorem branch13r4835 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (706430823148369869202+1196698744784701882368*n)) : Q P (706430823148369869202+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (706430823148369869202+1196698744784701882368*n)=(706430823148369869202+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths14.pay114 inv (n/2) low
  · have site : (706430823148369869202+1196698744784701882368*n)=(1903129567933071751570+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths15.pay124 inv (n/2) low

private theorem branch12r739 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (108081450756018928018+598349372392350941184*n)) : Q P (108081450756018928018+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (108081450756018928018+598349372392350941184*n)=(108081450756018928018+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths11.pay88 inv (n/2) low
  · have site : (108081450756018928018+598349372392350941184*n)=(706430823148369869202+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r4835 inv (n/2) low

private theorem branch11r739 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (108081450756018928018+299174686196175470592*n)) : Q P (108081450756018928018+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (108081450756018928018+299174686196175470592*n)=(108081450756018928018+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r739 inv (n/2) low
  · have site : (108081450756018928018+299174686196175470592*n)=(407256136952194398610+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths10.pay82 inv (n/2) low

private theorem branch10r739 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (108081450756018928018+149587343098087735296*n)) : Q P (108081450756018928018+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (108081450756018928018+149587343098087735296*n)=(108081450756018928018+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r739 inv (n/2) low
  · have site : (108081450756018928018+149587343098087735296*n)=(257668793854106663314+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths7.pay57 inv (n/2) low

private theorem branch9r227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (33287779206975060370+74793671549043867648*n)) : Q P (33287779206975060370+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (33287779206975060370+74793671549043867648*n)=(33287779206975060370+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r227 inv (n/2) low
  · have site : (33287779206975060370+74793671549043867648*n)=(108081450756018928018+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r739 inv (n/2) low

private theorem branch14r5603 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (818621330471935670674+2393397489569403764736*n)) : Q P (818621330471935670674+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (818621330471935670674+2393397489569403764736*n)=(818621330471935670674+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths16.pay134 inv (n/2) low
  · have site : (818621330471935670674+2393397489569403764736*n)=(3212018820041339435410+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths18.pay146 inv (n/2) low

private theorem branch13r5603 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (818621330471935670674+1196698744784701882368*n)) : Q P (818621330471935670674+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (818621330471935670674+1196698744784701882368*n)=(818621330471935670674+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r5603 inv (n/2) low
  · have site : (818621330471935670674+1196698744784701882368*n)=(2015320075256637553042+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths15.pay126 inv (n/2) low

private theorem branch12r1507 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (220271958079584729490+598349372392350941184*n)) : Q P (220271958079584729490+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (220271958079584729490+598349372392350941184*n)=(220271958079584729490+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths11.pay91 inv (n/2) low
  · have site : (220271958079584729490+598349372392350941184*n)=(818621330471935670674+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r5603 inv (n/2) low

private theorem branch14r3555 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (519446644275760200082+2393397489569403764736*n)) : Q P (519446644275760200082+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (519446644275760200082+2393397489569403764736*n)=(519446644275760200082+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths16.pay133 inv (n/2) low
  · have site : (519446644275760200082+2393397489569403764736*n)=(2912844133845163964818+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths18.pay144 inv (n/2) low

private theorem branch14r11747 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1716145389060462082450+2393397489569403764736*n)) : Q P (1716145389060462082450+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (1716145389060462082450+2393397489569403764736*n)=(1716145389060462082450+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths17.pay136 inv (n/2) low
  · have site : (1716145389060462082450+2393397489569403764736*n)=(4109542878629865847186+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths18.pay151 inv (n/2) low

private theorem branch13r3555 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (519446644275760200082+1196698744784701882368*n)) : Q P (519446644275760200082+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (519446644275760200082+1196698744784701882368*n)=(519446644275760200082+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r3555 inv (n/2) low
  · have site : (519446644275760200082+1196698744784701882368*n)=(1716145389060462082450+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r11747 inv (n/2) low

private theorem branch13r7651 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1117796016668111141266+1196698744784701882368*n)) : Q P (1117796016668111141266+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (1117796016668111141266+1196698744784701882368*n)=(1117796016668111141266+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths14.pay118 inv (n/2) low
  · have site : (1117796016668111141266+1196698744784701882368*n)=(2314494761452813023634+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths16.pay129 inv (n/2) low

private theorem branch12r3555 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (519446644275760200082+598349372392350941184*n)) : Q P (519446644275760200082+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (519446644275760200082+598349372392350941184*n)=(519446644275760200082+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r3555 inv (n/2) low
  · have site : (519446644275760200082+598349372392350941184*n)=(1117796016668111141266+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r7651 inv (n/2) low

private theorem branch11r1507 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (220271958079584729490+299174686196175470592*n)) : Q P (220271958079584729490+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (220271958079584729490+299174686196175470592*n)=(220271958079584729490+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r1507 inv (n/2) low
  · have site : (220271958079584729490+299174686196175470592*n)=(519446644275760200082+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3555 inv (n/2) low

private theorem branch10r483 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (70684614981496994194+149587343098087735296*n)) : Q P (70684614981496994194+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (70684614981496994194+149587343098087735296*n)=(70684614981496994194+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths5.pay47 inv (n/2) low
  · have site : (70684614981496994194+149587343098087735296*n)=(220271958079584729490+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r1507 inv (n/2) low

private theorem branch15r15331 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2239701089903769155986+4786794979138807529472*n)) : Q P (2239701089903769155986+4786794979138807529472*n) := by
  by_cases even : n%2=0
  · have site : (2239701089903769155986+4786794979138807529472*n)=(2239701089903769155986+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths20.pay165 inv (n/2) low
  · have site : (2239701089903769155986+4786794979138807529472*n)=(7026496069042576685458+9573589958277615058944*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths21.pay175 inv (n/2) low

private theorem branch14r15331 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (2239701089903769155986+2393397489569403764736*n)) : Q P (2239701089903769155986+2393397489569403764736*n) := by
  by_cases even : n%2=0
  · have site : (2239701089903769155986+2393397489569403764736*n)=(2239701089903769155986+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch15r15331 inv (n/2) low
  · have site : (2239701089903769155986+2393397489569403764736*n)=(4633098579473172920722+4786794979138807529472*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths19.pay155 inv (n/2) low

private theorem branch13r7139 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (1043002345119067273618+1196698744784701882368*n)) : Q P (1043002345119067273618+1196698744784701882368*n) := by
  by_cases even : n%2=0
  · have site : (1043002345119067273618+1196698744784701882368*n)=(1043002345119067273618+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths14.pay117 inv (n/2) low
  · have site : (1043002345119067273618+1196698744784701882368*n)=(2239701089903769155986+2393397489569403764736*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch14r15331 inv (n/2) low

private theorem branch12r3043 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (444652972726716332434+598349372392350941184*n)) : Q P (444652972726716332434+598349372392350941184*n) := by
  by_cases even : n%2=0
  · have site : (444652972726716332434+598349372392350941184*n)=(444652972726716332434+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths11.pay94 inv (n/2) low
  · have site : (444652972726716332434+598349372392350941184*n)=(1043002345119067273618+1196698744784701882368*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch13r7139 inv (n/2) low

private theorem branch11r995 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145478286530540861842+299174686196175470592*n)) : Q P (145478286530540861842+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (145478286530540861842+299174686196175470592*n)=(145478286530540861842+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths8.pay67 inv (n/2) low
  · have site : (145478286530540861842+299174686196175470592*n)=(444652972726716332434+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch12r3043 inv (n/2) low

private theorem branch11r2019 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (295065629628628597138+299174686196175470592*n)) : Q P (295065629628628597138+299174686196175470592*n) := by
  by_cases even : n%2=0
  · have site : (295065629628628597138+299174686196175470592*n)=(295065629628628597138+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths9.pay73 inv (n/2) low
  · have site : (295065629628628597138+299174686196175470592*n)=(594240315824804067730+598349372392350941184*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths10.pay86 inv (n/2) low

private theorem branch10r995 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145478286530540861842+149587343098087735296*n)) : Q P (145478286530540861842+149587343098087735296*n) := by
  by_cases even : n%2=0
  · have site : (145478286530540861842+149587343098087735296*n)=(145478286530540861842+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r995 inv (n/2) low
  · have site : (145478286530540861842+149587343098087735296*n)=(295065629628628597138+299174686196175470592*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch11r2019 inv (n/2) low

private theorem branch9r483 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (70684614981496994194+74793671549043867648*n)) : Q P (70684614981496994194+74793671549043867648*n) := by
  by_cases even : n%2=0
  · have site : (70684614981496994194+74793671549043867648*n)=(70684614981496994194+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r483 inv (n/2) low
  · have site : (70684614981496994194+74793671549043867648*n)=(145478286530540861842+149587343098087735296*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch10r995 inv (n/2) low

private theorem branch8r227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (33287779206975060370+37396835774521933824*n)) : Q P (33287779206975060370+37396835774521933824*n) := by
  by_cases even : n%2=0
  · have site : (33287779206975060370+37396835774521933824*n)=(33287779206975060370+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r227 inv (n/2) low
  · have site : (33287779206975060370+37396835774521933824*n)=(70684614981496994194+74793671549043867648*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch9r483 inv (n/2) low

private theorem branch7r99 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (14589361319714093458+18698417887260966912*n)) : Q P (14589361319714093458+18698417887260966912*n) := by
  by_cases even : n%2=0
  · have site : (14589361319714093458+18698417887260966912*n)=(14589361319714093458+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r99 inv (n/2) low
  · have site : (14589361319714093458+18698417887260966912*n)=(33287779206975060370+37396835774521933824*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch8r227 inv (n/2) low

private theorem branch6r35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (5240152376083610002+9349208943630483456*n)) : Q P (5240152376083610002+9349208943630483456*n) := by
  by_cases even : n%2=0
  · have site : (5240152376083610002+9349208943630483456*n)=(5240152376083610002+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r35 inv (n/2) low
  · have site : (5240152376083610002+9349208943630483456*n)=(14589361319714093458+18698417887260966912*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch7r99 inv (n/2) low

private theorem branch5r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (565547904268368274+4674604471815241728*n)) : Q P (565547904268368274+4674604471815241728*n) := by
  by_cases even : n%2=0
  · have site : (565547904268368274+4674604471815241728*n)=(565547904268368274+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r3 inv (n/2) low
  · have site : (565547904268368274+4674604471815241728*n)=(5240152376083610002+9349208943630483456*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r35 inv (n/2) low

private theorem branch4r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (565547904268368274+2337302235907620864*n)) : Q P (565547904268368274+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (565547904268368274+2337302235907620864*n)=(565547904268368274+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r3 inv (n/2) low
  · have site : (565547904268368274+2337302235907620864*n)=(2902850140175989138+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths0.pay7 inv (n/2) low

private theorem branch3r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (565547904268368274+1168651117953810432*n)) : Q P (565547904268368274+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (565547904268368274+1168651117953810432*n)=(565547904268368274+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r3 inv (n/2) low
  · have site : (565547904268368274+1168651117953810432*n)=(1734199022222178706+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths0.pay4 inv (n/2) low

private theorem branch2r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (565547904268368274+584325558976905216*n)) : Q P (565547904268368274+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (565547904268368274+584325558976905216*n)=(565547904268368274+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r3 inv (n/2) low
  · have site : (565547904268368274+584325558976905216*n)=(1149873463245273490+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact26Paths0.pay3 inv (n/2) low

private theorem branch1r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (273385124779915666+292162779488452608*n)) : Q P (273385124779915666+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (273385124779915666+292162779488452608*n)=(273385124779915666+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r1 inv (n/2) low
  · have site : (273385124779915666+292162779488452608*n)=(565547904268368274+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r3 inv (n/2) low

private theorem branch0r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (127303735035689362+146081389744226304*n)) : Q P (127303735035689362+146081389744226304*n) := by
  by_cases even : n%2=0
  · have site : (127303735035689362+146081389744226304*n)=(127303735035689362+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch1r0 inv (n/2) low
  · have site : (127303735035689362+146081389744226304*n)=(273385124779915666+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch1r1 inv (n/2) low

abbrev buyer (n : ℕ) := 127303735035689362+146081389744226304*n
theorem pay {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (buyer n)) : Q P (buyer n) := branch0r0 inv n low
end CollatzConjecture.Row314RunFiveExact26Branch
