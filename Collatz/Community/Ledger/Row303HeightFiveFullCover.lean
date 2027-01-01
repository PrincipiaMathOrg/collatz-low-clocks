import Collatz.Community.Ledger.Row303HeightFiveMixedBook

namespace CollatzConjecture.Row303HeightFiveFullCover

open ThreeHeightSixGateCertificates (value)
open Row303HeightFiveMixedBook (Leaf Buy ReportedResidue)
open ThreeHeightSixGateCertificates (Gate Form)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def case_1_2 : Leaf := ⟨1, 2, 7, [
  ⟨⟨18011476, 18874368⟩, 21, false⟩,
  ⟨⟨324206578, 339738624⟩, 22, true⟩,
  ⟨⟨62247664180, 65229815808⟩, 28, false⟩,
  ⟨⟨1846457812, 1934917632⟩, 15, true⟩,
  ⟨⟨13508596, 14155776⟩, 19, false⟩,
  ⟨⟨6916401460, 7247757312⟩, 28, true⟩,
  ⟨⟨216135892, 226492416⟩, 23, false⟩,
  ⟨⟨9221775508, 9663676416⟩, 30, false⟩,
  ⟨⟨13832654770, 14495514624⟩, 29, false⟩,
  ⟨⟨3799252, 3981312⟩, 14, true⟩
]⟩

private def case_0_8 : Leaf := ⟨0, 8, 9, [
  ⟨⟨268210, 2359296⟩, 18, false⟩,
  ⟨⟨2471843476, 21743271936⟩, 28, true⟩,
  ⟨⟨14831067412, 130459631616⟩, 29, true⟩,
  ⟨⟨274649428, 2415919104⟩, 28, true⟩,
  ⟨⟨17165746, 150994944⟩, 24, false⟩,
  ⟨⟨8582932, 75497472⟩, 23, true⟩,
  ⟨⟨1098762292, 9663676416⟩, 30, true⟩,
  ⟨⟨4828564, 42467328⟩, 19, true⟩
]⟩

private def case_4_8 : Leaf := ⟨4, 8, 9, [
  ⟨⟨23163220, 37748736⟩, 22, false⟩,
  ⟨⟨92652850, 150994944⟩, 24, true⟩,
  ⟨⟨26684060500, 43486543872⟩, 29, false⟩,
  ⟨⟨6671013652, 10871635968⟩, 27, true⟩,
  ⟨⟨13913812, 22674816⟩, 7, false⟩,
  ⟨⟨370616500, 603979776⟩, 26, true⟩,
  ⟨⟨39088468, 63700992⟩, 18, true⟩
]⟩

private def case_2_16 : Leaf := ⟨2, 16, 10, []⟩

private def case_6_16 : Leaf := ⟨6, 16, 10, [
  ⟨⟨859924, 1990656⟩, 13, false⟩,
  ⟨⟨764308, 1769472⟩, 16, false⟩,
  ⟨⟨30954484, 71663616⟩, 15, false⟩,
  ⟨⟨1760966164, 4076863488⟩, 24, false⟩,
  ⟨⟨120916, 279936⟩, 7, true⟩
]⟩

private def case_10_32 : Leaf := ⟨10, 32, 11, [
  ⟨⟨231739156, 679477248⟩, 23, false⟩,
  ⟨⟨439942420, 1289945088⟩, 16, false⟩,
  ⟨⟨8342611732, 24461180928⟩, 25, true⟩,
  ⟨⟨1609300, 4718592⟩, 19, true⟩,
  ⟨⟨927080596, 2717908992⟩, 25, false⟩,
  ⟨⟨51504436, 150994944⟩, 24, true⟩,
  ⟨⟨4828564, 14155776⟩, 19, true⟩
]⟩

private def case_30_32 : Leaf := ⟨30, 32, 11, []⟩

private def case_14_64 : Leaf := ⟨14, 64, 12, [
  ⟨⟨13194676, 56623104⟩, 21, false⟩,
  ⟨⟨76951344916, 330225942528⟩, 24, false⟩,
  ⟨⟨1425024820, 6115295232⟩, 23, false⟩,
  ⟨⟨12173942548, 52242776064⟩, 15, true⟩,
  ⟨⟨7422004, 31850496⟩, 17, true⟩,
  ⟨⟨4398292, 18874368⟩, 21, true⟩
]⟩

private def case_26_128 : Leaf := ⟨26, 128, 13, [
  ⟨⟨7937812, 37748736⟩, 22, true⟩,
  ⟨⟨285781780, 1358954496⟩, 24, false⟩,
  ⟨⟨26164, 124416⟩, 9, true⟩
]⟩

private def case_46_128 : Leaf := ⟨46, 128, 13, [
  ⟨⟨41502484, 113246208⟩, 22, false⟩,
  ⟨⟨42498557362, 115964116992⟩, 32, false⟩,
  ⟨⟨166010068, 452984832⟩, 24, true⟩,
  ⟨⟨1770778324, 4831838208⟩, 29, true⟩,
  ⟨⟨13446911764, 36691771392⟩, 24, false⟩,
  ⟨⟨547156, 1492992⟩, 11, true⟩
]⟩

private def case_58_128 : Leaf := ⟨58, 128, 13, [
  ⟨⟨2386, 5184⟩, 6, true⟩,
  ⟨⟨1086292, 2359296⟩, 18, false⟩,
  ⟨⟨6186772, 13436928⟩, 11, false⟩,
  ⟨⟨14664916, 31850496⟩, 17, true⟩,
  ⟨⟨156427156, 339738624⟩, 22, false⟩,
  ⟨⟨527941396, 1146617856⟩, 19, false⟩,
  ⟨⟨52142356, 113246208⟩, 22, true⟩
]⟩

private def case_90_128 : Leaf := ⟨90, 128, 13, [
  ⟨⟨209458, 294912⟩, 15, false⟩,
  ⟨⟨160859476, 226492416⟩, 23, false⟩,
  ⟨⟨3860626708, 5435817984⟩, 26, false⟩,
  ⟨⟨13726672084, 19327352832⟩, 31, true⟩,
  ⟨⟨26809876, 37748736⟩, 22, false⟩,
  ⟨⟨857916370, 1207959552⟩, 27, true⟩,
  ⟨⟨1930311892, 2717908992⟩, 25, true⟩
]⟩

private def case_250_256 : Leaf := ⟨250, 256, 14, [
  ⟨⟨36998578, 37748736⟩, 22, true⟩,
  ⟨⟨7991701426, 8153726976⟩, 25, false⟩,
  ⟨⟨41623444, 42467328⟩, 19, true⟩,
  ⟨⟨124870420, 127401984⟩, 19, true⟩,
  ⟨⟨71925478228, 73383542784⟩, 25, false⟩,
  ⟨⟨80916162994, 82556485632⟩, 22, false⟩,
  ⟨⟨3468628, 3538944⟩, 17, true⟩
]⟩

private def case_238_512 : Leaf := ⟨238, 512, 15, [
  ⟨⟨79265908, 169869312⟩, 21, false⟩,
  ⟨⟨169291540, 362797056⟩, 11, false⟩,
  ⟨⟨77046455764, 165112971264⟩, 23, false⟩,
  ⟨⟨178348276, 382205952⟩, 19, true⟩,
  ⟨⟨105687892, 226492416⟩, 23, true⟩,
  ⟨⟨70459156, 150994944⟩, 24, true⟩,
  ⟨⟨237803284, 509607936⟩, 21, false⟩,
  ⟨⟨1070114932, 2293235712⟩, 20, true⟩,
  ⟨⟨4403764, 9437184⟩, 20, true⟩
]⟩

private def case_366_512 : Leaf := ⟨366, 512, 15, [
  ⟨⟨40577842, 56623104⟩, 21, false⟩,
  ⟨⟨300916, 419904⟩, 6, true⟩,
  ⟨⟨108207892, 150994944⟩, 24, true⟩,
  ⟨⟨324632980, 452984832⟩, 24, false⟩,
  ⟨⟨17530180948, 24461180928⟩, 25, true⟩,
  ⟨⟨48750292, 68024448⟩, 7, false⟩,
  ⟨⟨1460859220, 2038431744⟩, 23, true⟩
]⟩

private def case_110_1024 : Leaf := ⟨110, 1024, 16, [
  ⟨⟨993570580, 9172942848⟩, 22, false⟩,
  ⟨⟨90964, 839808⟩, 7, true⟩,
  ⟨⟨32710420, 301989888⟩, 25, true⟩,
  ⟨⟨511156, 4718592⟩, 19, true⟩,
  ⟨⟨49079764, 452984832⟩, 24, false⟩,
  ⟨⟨93174868, 859963392⟩, 17, true⟩,
  ⟨⟨383410, 3538944⟩, 17, false⟩,
  ⟨⟨323506, 2985984⟩, 12, true⟩
]⟩

private def case_122_1024 : Leaf := ⟨122, 1024, 16, [
  ⟨⟨4978, 41472⟩, 9, true⟩,
  ⟨⟨15300820, 127401984⟩, 19, false⟩,
  ⟨⟨2203318036, 18345885696⟩, 23, false⟩,
  ⟨⟨206561044, 1719926784⟩, 18, true⟩,
  ⟨⟨283348, 2359296⟩, 18, true⟩
]⟩

private def case_890_1024 : Leaf := ⟨890, 1024, 16, [
  ⟨⟨36082, 41472⟩, 9, true⟩,
  ⟨⟨110855602, 127401984⟩, 19, false⟩,
  ⟨⟨7981602580, 9172942848⟩, 22, false⟩,
  ⟨⟨131384404, 150994944⟩, 24, true⟩,
  ⟨⟨65693170, 75497472⟩, 23, false⟩,
  ⟨⟨98539732, 113246208⟩, 22, true⟩
]⟩

private def case_1006_1024 : Leaf := ⟨1006, 1024, 16, [
  ⟨⟨2319922, 2359296⟩, 18, false⟩,
  ⟨⟨4751197012, 4831838208⟩, 29, false⟩,
  ⟨⟨96211739476, 97844723712⟩, 27, true⟩,
  ⟨⟨85521547828, 86973087744⟩, 30, true⟩
]⟩

private def case_494_2048 : Leaf := ⟨494, 2048, 17, [
  ⟨⟨36489106, 150994944⟩, 24, false⟩,
  ⟨⟨13683412, 56623104⟩, 21, true⟩,
  ⟨⟨54734770, 226492416⟩, 23, false⟩,
  ⟨⟨285076, 1179648⟩, 17, true⟩
]⟩

private def case_1402_2048 : Leaf := ⟨1402, 2048, 17, [
  ⟨⟨56818, 82944⟩, 10, true⟩,
  ⟨⟨155160370, 226492416⟩, 23, false⟩,
  ⟨⟨56555968276, 82556485632⟩, 22, false⟩,
  ⟨⟨12567992626, 18345885696⟩, 23, true⟩,
  ⟨⟨38790100, 56623104⟩, 21, true⟩,
  ⟨⟨465483988, 679477248⟩, 23, true⟩,
  ⟨⟨103441906, 150994944⟩, 24, false⟩,
  ⟨⟨155162836, 226492416⟩, 23, true⟩
]⟩

private def case_1646_2048 : Leaf := ⟨1646, 2048, 17, [
  ⟨⟨546406804, 679477248⟩, 23, false⟩,
  ⟨⟨29505967444, 36691771392⟩, 24, true⟩,
  ⟨⟨614709460, 764411904⟩, 20, false⟩,
  ⟨⟨30356020, 37748736⟩, 22, true⟩
]⟩

private def case_378_4096 : Leaf := ⟨378, 4096, 18, [
  ⟨⟨2619028, 28311552⟩, 20, false⟩,
  ⟨⟨41904244, 452984832⟩, 24, false⟩,
  ⟨⟨3394244530, 36691771392⟩, 24, true⟩,
  ⟨⟨13967668, 150994944⟩, 24, false⟩,
  ⟨⟨46036, 497664⟩, 11, true⟩
]⟩

private def case_622_4096 : Leaf := ⟨622, 4096, 18, [
  ⟨⟨103333204, 679477248⟩, 23, false⟩,
  ⟨⟨6277492180, 41278242816⟩, 21, true⟩,
  ⟨⟨309999124, 2038431744⟩, 23, true⟩,
  ⟨⟨697497364, 4586471424⟩, 21, false⟩,
  ⟨⟨413331796, 2717908992⟩, 25, true⟩
]⟩

private def case_17018_32768 : Leaf := ⟨17018, 32768, 21, [
  ⟨⟨117634708, 226492416⟩, 23, false⟩,
  ⟨⟨94213972, 181398528⟩, 10, false⟩,
  ⟨⟨14292608500, 27518828544⟩, 22, true⟩,
  ⟨⟨14292608212, 27518828544⟩, 22, false⟩,
  ⟨⟨2067796, 3981312⟩, 14, true⟩
]⟩

private def case_25210_32768 : Leaf := ⟨25210, 32768, 21, [
  ⟨⟨174257812, 226492416⟩, 23, false⟩,
  ⟨⟨3136640500, 4076863488⟩, 24, false⟩,
  ⟨⟨18819842644, 24461180928⟩, 25, false⟩,
  ⟨⟨381101813524, 495338913792⟩, 23, true⟩,
  ⟨⟨279127252, 362797056⟩, 11, false⟩,
  ⟨⟨42344637940, 55037657088⟩, 23, true⟩,
  ⟨⟨87128884, 113246208⟩, 22, true⟩
]⟩

def book : List Leaf := [
  case_1_2, case_0_8, case_4_8, case_2_16,
  case_6_16, case_10_32, case_30_32, case_14_64,
  case_26_128, case_46_128, case_58_128, case_90_128,
  case_250_256, case_238_512, case_366_512, case_110_1024,
  case_122_1024, case_890_1024, case_1006_1024, case_494_2048,
  case_1402_2048, case_1646_2048, case_378_4096, case_622_4096,
  case_17018_32768, case_25210_32768
]

private theorem book_valid : (book.all fun leaf => decide leaf.Valid) = true := by
  decide +kernel

/-- A binary partition indexed by a seed and period, whose terminal cases
either have a local certificate or belong to the independently checked book. -/
private inductive Cover : ℕ → ℕ → Prop
  | easy (index : ℕ) (bound : index < book.length) :
      Cover (book[index]'bound).seed (book[index]'bound).period
  | hard (r p : ℕ) (hit : ∀ u, ReportedResidue (r+p*u)) : Cover r p
  | split {r p : ℕ} (even : Cover r (2*p)) (odd : Cover (r+p) (2*p)) : Cover r p

private theorem Cover.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r p : ℕ} (cover : Cover r p) (u : ℕ) (buy : Buy P (523+576*(r+p*u))) :
    P (523+576*(r+p*u)) ↔ P (9*(523+576*(r+p*u))-1) := by
  induction cover generalizing u with
  | easy index bound =>
    let l := book[index]'bound
    have valid := of_decide_eq_true
      (List.all_eq_true.mp book_valid l (List.getElem_mem bound))
    have source_eq : value l.source u = 523+576*(l.seed+l.period*u) := by
      unfold value Leaf.source
      ring
    have paid := Leaf.pay inv valid u
    rw [source_eq] at paid
    exact paid buy
  | hard r p hit =>
    exact Row303HeightFiveMixedBook.pay_reported inv (hit u) buy
  | @split r p _ _ even odd =>
    rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with bit | bit
    · have split : r+p*u = r+(2*p)*(u/2) := calc
        _ = r+p*(2*(u/2)) := congrArg (fun x => r+p*x) (by omega)
        _ = _ := by ring
      rw [split] at buy ⊢
      exact even (u/2) buy
    · have split : r+p*u = r+p+(2*p)*(u/2) := calc
        _ = r+p*(1+2*(u/2)) := congrArg (fun x => r+p*x) (by omega)
        _ = _ := by ring
      rw [split] at buy ⊢
      exact odd (u/2) buy

private theorem complete : Cover 0 1 :=
  (.split
    (.split
      (.split
        (.easy 1 (by decide +kernel))
        (.easy 2 (by decide +kernel)))
      (.split
        (.split
          (.easy 3 (by decide +kernel))
          (.split
            (.easy 5 (by decide +kernel))
            (.split
              (.split
                (.easy 8 (by decide +kernel))
                (.easy 11 (by decide +kernel)))
              (.split
                (.easy 10 (by decide +kernel))
                (.split
                  (.split
                    (.split
                      (.easy 16 (by decide +kernel))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split
                                (.hard 634 32768 (by intro u; unfold ReportedResidue; omega))
                                (.easy 24 (by decide +kernel)))
                              (.split
                                (.hard 8826 32768 (by intro u; unfold ReportedResidue; omega))
                                (.easy 25 (by decide +kernel))))
                            (.hard 4730 8192 (by intro u; unfold ReportedResidue; omega)))
                          (.hard 2682 4096 (by intro u; unfold ReportedResidue; omega)))
                        (.hard 1658 2048 (by intro u; unfold ReportedResidue; omega))))
                    (.split
                      (.split
                        (.split
                          (.easy 22 (by decide +kernel))
                          (.hard 2426 4096 (by intro u; unfold ReportedResidue; omega)))
                        (.easy 20 (by decide +kernel)))
                      (.easy 17 (by decide +kernel))))
                  (.easy 12 (by decide +kernel)))))))
        (.split
          (.easy 4 (by decide +kernel))
          (.split
            (.split
              (.easy 7 (by decide +kernel))
              (.split
                (.easy 9 (by decide +kernel))
                (.split
                  (.split
                    (.split
                      (.easy 15 (by decide +kernel))
                      (.split
                        (.split
                          (.easy 23 (by decide +kernel))
                          (.hard 2670 4096 (by intro u; unfold ReportedResidue; omega)))
                        (.easy 21 (by decide +kernel))))
                    (.easy 14 (by decide +kernel)))
                  (.split
                    (.easy 13 (by decide +kernel))
                    (.split
                      (.split
                        (.easy 19 (by decide +kernel))
                        (.hard 1518 2048 (by intro u; unfold ReportedResidue; omega)))
                      (.easy 18 (by decide +kernel)))))))
            (.easy 6 (by decide +kernel))))))
    (.easy 0 (by decide +kernel)))

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (buy : Buy P (523+576*k)) : P (523+576*k) ↔ P (9*(523+576*k)-1) := by
  simpa using Cover.sound inv complete k (by simpa using buy)

#print axioms pay
end CollatzConjecture.Row303HeightFiveFullCover
