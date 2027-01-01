import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact29Native56
open Row314DirectAffineCoupons
open Row314Shared54Coupons (priced carry_price)
open Row314RunOneSourceOriginalClient (Witness)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

abbrev t (n : ℕ) := 3621728 + 4782969*n
abbrev issuer (n : ℕ) := 39920627478251314 + 129850124217090048*t n
abbrev sourceIndex (n : ℕ) := 40296 + 131072*t n
abbrev tubeIndex (n : ℕ) := 321148848 + 1162261467*sourceIndex n
abbrev buyer (n : ℕ) := 82 + 576*(14923 + 16384*tubeIndex n)

private theorem carry0 (k : ℕ) : stock (34555753604144623950128344415122 + 91270843216432516907762630787072 * k) = 2^30 * (34555753604144623950128344415122 + 91270843216432516907762630787072 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (4100121155179269345645111178162 + 10829499463668506644817538711552 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_537,.breplace729_537,Row314IndependentOwnOne.replace729_537[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(18102686295594415601292 + 47813960639055157788672 * k),?_⟩
    change (4100121155179269345645111178162 + 10829499463668506644817538711552 * k) = 393376690 + 226492416 * (18102686295594415601292 + 47813960639055157788672 * k)
    omega
  have edge : Row314CarrySix.Edge (4100121155179269345645111178162 + 10829499463668506644817538711552 * k) (34555753604144623950128344415122 + 91270843216432516907762630787072 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_147,Row314FootRank.b243_147[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(3661659410703937101377734 + 9671406556917033397649408 * k),?_,?_⟩
    · change (4100121155179269345645111178162 + 10829499463668506644817538711552 * k) = 1798066 + 1119744 * (3661659410703937101377734 + 9671406556917033397649408 * k)
      omega
    · change (34555753604144623950128344415122 + 91270843216432516907762630787072 * k) = 15154066 + 9437184 * (3661659410703937101377734 + 9671406556917033397649408 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_147,.of243_147,by decide +kernel,Row314FootRank.b243_147[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (34555753604144623950128344415122 + 91270843216432516907762630787072 * k) % 9437184 = 15154066 % 9437184
    omega
  · exact Or.inr ⟨(4100121155179269345645111178162 + 10829499463668506644817538711552 * k), Or.inl unit, edge⟩


private theorem section0 (k : ℕ) : Witness (issuer (0+2*k)) := by
  have addr : issuer (0+2*k) = val (470281870601140583614258,1242138237552981939585024) k := by dsimp [issuer,t,val]; omega
  rw [addr]
  apply grant (s:=(470281870601140583614258,1242138237552981939585024)) (d:=(34555753604144623950128344415122,91270843216432516907762630787072)) (hs:=42) (hd:=103) (fee:=(2^30)) (cross:=false)
  · intro j
    change stock (34555753604144623950128344415122+91270843216432516907762630787072*j) ≤ (2^30) * (34555753604144623950128344415122+91270843216432516907762630787072*j)
    simpa only [Nat.one_mul] using (carry0 j).le
  · decide +kernel

private theorem wallet1 (k : ℕ) : stock (14614841682452770818130737508552498 + 33268222352389652412879478921887744 * k) = (14614841682452770818130737508552498 + 33268222352389652412879478921887744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(129053695841654767090574348 + 293768974166354889453600768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_73,.of81_73,Row314FootRank.b81_73[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(129053695841654767090574348 + 293768974166354889453600768 * k)) % 663552 = 1263250 % 663552
    omega
  · change (14614841682452770818130737508552498 + 33268222352389652412879478921887744 * k) = 55480114+113246208*(129053695841654767090574348 + 293768974166354889453600768 * k)
    omega


private theorem section1 (k : ℕ) : Witness (issuer (1+4*k)) := by
  have addr : issuer (1+4*k) = val (1091350989377631553406770,2484276475105963879170048) k := by dsimp [issuer,t,val]; omega
  rw [addr]
  apply grant (s:=(1091350989377631553406770,2484276475105963879170048)) (d:=(14614841682452770818130737508552498,33268222352389652412879478921887744)) (hs:=43) (hd:=102) (fee:=1) (cross:=false)
  · intro j
    change stock (14614841682452770818130737508552498+33268222352389652412879478921887744*j) ≤ 1 * (14614841682452770818130737508552498+33268222352389652412879478921887744*j)
    simpa only [Nat.one_mul] using (wallet1 j).le
  · decide +kernel

private theorem carry2 (k : ℕ) : stock (47093449885838030816824279762 + 50136571591057901133414531072 * k) = 2^30 * (47093449885838030816824279762 + 50136571591057901133414531072 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (4190811153170889216975695794 + 4461616295151514883576561664 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_236,.breplace243_236,Row314IndependentOwnOne.replace243_236[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(444074329076437337341 + 472769874482845188096 * k),?_⟩
    change (4190811153170889216975695794 + 4461616295151514883576561664 * k) = 18608050 + 9437184 * (444074329076437337341 + 472769874482845188096 * k)
    omega
  have edge : Row314CarrySix.Edge (4190811153170889216975695794 + 4461616295151514883576561664 * k) (47093449885838030816824279762 + 50136571591057901133414531072 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b729_476,Row314FootRank.b729_476[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(1247550378530238226169 + 1328165573307087716352 * k),?_,?_⟩
    · change (4190811153170889216975695794 + 4461616295151514883576561664 * k) = 5553586 + 3359232 * (1247550378530238226169 + 1328165573307087716352 * k)
      omega
    · change (47093449885838030816824279762 + 50136571591057901133414531072 * k) = 62407378 + 37748736 * (1247550378530238226169 + 1328165573307087716352 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_476,.of729_476,by decide +kernel,Row314FootRank.b729_476[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (47093449885838030816824279762 + 50136571591057901133414531072 * k) % 37748736 = 62407378 % 37748736
    omega
  · exact Or.inr ⟨(4190811153170889216975695794 + 4461616295151514883576561664 * k), Or.inl unit, edge⟩


private theorem section2 (k : ℕ) : Witness (issuer (3+4*k)) := by
  have addr : issuer (3+4*k) = val (2333489226930613492991794,2484276475105963879170048) k := by dsimp [issuer,t,val]; omega
  rw [addr]
  apply grant (s:=(2333489226930613492991794,2484276475105963879170048)) (d:=(47093449885838030816824279762,50136571591057901133414531072)) (hs:=43) (hd:=89) (fee:=(2^30)) (cross:=false)
  · intro j
    change stock (47093449885838030816824279762+50136571591057901133414531072*j) ≤ (2^30) * (47093449885838030816824279762+50136571591057901133414531072*j)
    simpa only [Nat.one_mul] using (carry2 j).le
  · decide +kernel

theorem witness (n : ℕ) : Witness (issuer n) := by
  by_cases even : n%2=0
  · have rep : issuer n=issuer (0+2*(n/2)) := congrArg issuer (by omega)
    rw [rep]; exact section0 _
  · by_cases one : n%4=1
    · have rep : issuer n=issuer (1+4*(n/4)) := congrArg issuer (by omega)
      rw [rep]; exact section1 _
    · have rep : issuer n=issuer (3+4*(n/4)) := congrArg issuer (by omega)
      rw [rep]; exact section2 _

theorem original (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer n)) :
    ThreeLowPairRank.Q P (buyer n) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex n) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex n := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex n=issuer n := by
    dsimp [sourceIndex,t,issuer]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (witness n)
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _

#print axioms witness
#print axioms original
end CollatzConjecture.Row314Exact29Native56
