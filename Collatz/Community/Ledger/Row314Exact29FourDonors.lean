import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Carry000

namespace CollatzConjecture.Row314Exact29FourDonors
open Row314RunOneSourceOriginalClient (Witness)
open Row314DirectAffineCoupons (val grant stock)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

abbrev source (t : ℕ) := 39920627478251314 + 129850124217090048*t
abbrev sourceIndex (t : ℕ) := 40296 + 131072*t
abbrev tubeIndex (t : ℕ) := 321148848 + 1162261467*sourceIndex t
abbrev buyer (t : ℕ) := 82+576*(14923+16384*tubeIndex t)

private theorem pay (t : ℕ) (w : Witness (source t)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex t) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex t := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex t=source t := by unfold sourceIndex source; ring
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ w
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _

private theorem lower0 (k : ℕ) : Witness (source (203960+3188646*k)) := by
  have paid (i : ℕ) : stock (val (1120914900725168606467855291402546,17524001897555043246290425111117824) i) ≤ 1*val (1120914900725168606467855291402546,17524001897555043246290425111117824) i := by
    have cut : val (1120914900725168606467855291402546,17524001897555043246290425111117824) i = 454445362+603979776*(1855881513365720057599834+29014219670751100192948224*i) := by unfold val; ring
    rw [cut,Row314Shared54Coupons.wallet0] <;> simp
  have chosen := grant (s:=(26484271255945164441394,414046079184327313195008)) (d:=(1120914900725168606467855291402546,17524001897555043246290425111117824)) (hs:=42) (hd:=109)
    (cross:=false) (fee:=1) paid (by decide +kernel) k
  have addr : source (203960+3188646*k)=val (26484271255945164441394,414046079184327313195008) k := by unfold source val; ring
  rw [addr]
  exact chosen

private theorem lower1 (k : ℕ) : Witness (source (1798283+6377292*k)) := by
  have paid (i : ℕ) : stock (val (28953855027839912781974498289298,102679698618486581521232959635456) i) ≤ 1073741824*val (28953855027839912781974498289298,102679698618486581521232959635456) i := by
    have cut : val (28953855027839912781974498289298,102679698618486581521232959635456) i = 24487570+21233664*(1363582612395105846168352+4835703278458516698824704*i) := by unfold val; ring
    rw [cut,Row314Shared54Coupons.carry3] <;> simp
  have chosen := grant (s:=(233507310848108821038898,828092158368654626390016)) (d:=(28953855027839912781974498289298,102679698618486581521232959635456)) (hs:=43) (hd:=100)
    (cross:=false) (fee:=1073741824) paid (by decide +kernel) k
  have addr : source (1798283+6377292*k)=val (233507310848108821038898,828092158368654626390016) k := by unfold source val; ring
  rw [addr]
  exact chosen

private theorem lower3 (k : ℕ) : Witness (source (4986929+6377292*k)) := by
  have paid (i : ℕ) : stock (val (9755685076955609230436367940227634,12475583382146119654829804595707904) i) ≤ 1*val (9755685076955609230436367940227634,12475583382146119654829804595707904) i := by
    have cut : val (9755685076955609230436367940227634,12475583382146119654829804595707904) i = 372019762+1207959552*(8076168660451645015375786+10327815498035914082353152*i) := by unfold val; ring
    rw [cut,Row314Shared54Coupons.wallet7] <;> simp
  have chosen := grant (s:=(647553390032436134233906,828092158368654626390016)) (d:=(9755685076955609230436367940227634,12475583382146119654829804595707904)) (hs:=43) (hd:=99)
    (cross:=false) (fee:=1) paid (by decide +kernel) k
  have addr : source (4986929+6377292*k)=val (647553390032436134233906,828092158368654626390016) k := by unfold source val; ring
  rw [addr]
  exact chosen

theorem lowerOriginal (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (203960+1594323*n))) :
    ThreeLowPairRank.Q P (buyer (203960+1594323*n)) := by
  apply pay _ _ inv prior
  by_cases even : n%2=0
  · have addr : 203960+1594323*n=203960+3188646*(n/2) := by omega
    rw [addr]
    exact lower0 _
  · by_cases one : n%4=1
    · have addr : 203960+1594323*n=1798283+6377292*(n/4) := by omega
      rw [addr]
      exact lower1 _
    · have addr : 203960+1594323*n=4986929+6377292*(n/4) := by omega
      rw [addr]
      exact lower3 _
#print axioms lowerOriginal

private theorem upper0 (k : ℕ) : Witness (source (1266842+3188646*k)) := by
  have paid (i : ℕ) : stock (val (6962248866576849688564663661775154,17524001897555043246290425111117824) i) ≤ 1*val (6962248866576849688564663661775154,17524001897555043246290425111117824) i := by
    have cut : val (6962248866576849688564663661775154,17524001897555043246290425111117824) i = 454445362+603979776*(11527288070282753455249242+29014219670751100192948224*i) := by unfold val; ring
    rw [cut,Row314Shared54Coupons.wallet0] <;> simp
  have chosen := grant (s:=(164499630984054268839730,414046079184327313195008)) (d:=(6962248866576849688564663661775154,17524001897555043246290425111117824)) (hs:=42) (hd:=109)
    (cross:=false) (fee:=1) paid (by decide +kernel) k
  have addr : source (1266842+3188646*k)=val (164499630984054268839730,414046079184327313195008) k := by unfold source val; ring
  rw [addr]
  exact chosen

private theorem upper1 (k : ℕ) : Witness (source (2861165+6377292*k)) := by
  have paid (i : ℕ) : stock (val (5597157282906902678826433074991666,12475583382146119654829804595707904) i) ≤ 1*val (5597157282906902678826433074991666,12475583382146119654829804595707904) i := by
    have cut : val (5597157282906902678826433074991666,12475583382146119654829804595707904) i = 372019762+1207959552*(4633563494439673654591402+10327815498035914082353152*i) := by unfold val; ring
    rw [cut,Row314Shared54Coupons.wallet7] <;> simp
  have chosen := grant (s:=(371522670576217925437234,828092158368654626390016)) (d:=(5597157282906902678826433074991666,12475583382146119654829804595707904)) (hs:=43) (hd:=99)
    (cross:=false) (fee:=1) paid (by decide +kernel) k
  have addr : source (2861165+6377292*k)=val (371522670576217925437234,828092158368654626390016) k := by unfold source val; ring
  rw [addr]
  exact chosen

private theorem upper3 (k : ℕ) : Witness (source (6049811+6377292*k)) := by
  have paid (i : ℕ) : stock (val (97406987440164300462796471379602,102679698618486581521232959635456) i) ≤ 1073741824*val (97406987440164300462796471379602,102679698618486581521232959635456) i := by
    have cut : val (97406987440164300462796471379602,102679698618486581521232959635456) i = 17409682+21233664*(4587384798034116978718155+4835703278458516698824704*i) := by unfold val; ring
    rw [cut,Row314Shared54Coupons.carry6] <;> simp
  have chosen := grant (s:=(785568749760545238632242,828092158368654626390016)) (d:=(97406987440164300462796471379602,102679698618486581521232959635456)) (hs:=43) (hd:=100)
    (cross:=false) (fee:=1073741824) paid (by decide +kernel) k
  have addr : source (6049811+6377292*k)=val (785568749760545238632242,828092158368654626390016) k := by unfold source val; ring
  rw [addr]
  exact chosen

theorem upperOriginal (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1266842+1594323*n))) :
    ThreeLowPairRank.Q P (buyer (1266842+1594323*n)) := by
  apply pay _ _ inv prior
  by_cases even : n%2=0
  · have addr : 1266842+1594323*n=1266842+3188646*(n/2) := by omega
    rw [addr]
    exact upper0 _
  · by_cases one : n%4=1
    · have addr : 1266842+1594323*n=2861165+6377292*(n/4) := by omega
      rw [addr]
      exact upper1 _
    · have addr : 1266842+1594323*n=6049811+6377292*(n/4) := by omega
      rw [addr]
      exact upper3 _
#print axioms upperOriginal

end CollatzConjecture.Row314Exact29FourDonors
