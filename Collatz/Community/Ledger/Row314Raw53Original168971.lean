import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314Raw53Original6696

namespace CollatzConjecture.Row314Raw53Original168971
open Function
open Row314DirectAffineCoupons (stock val)
open Row314Shared54Coupons (priced)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry source buyer)
open Row314SignedCarryBuyer (Crest)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards same_buyer signedBuyer)
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
private theorem arbitrary (x : ℕ) : Crest x 1 ∨ Crest x 3 := by
  obtain ⟨e,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have whole : Odd (3^e*m) := (Odd.pow (by decide)).mul odd
  have unit : 3^e*m%2=1 := Nat.odd_iff.mp whole
  have choice : 3^e*m % 4=1 ∨ 3^e*m % 4=3 := by omega
  rcases choice with left|right
  · exact Or.inl ⟨e,m,fac,Nat.odd_iff.mp odd,left⟩
  · exact Or.inr ⟨e,m,fac,Nat.odd_iff.mp odd,right⟩


theorem wallet0 (k : ℕ) : stock (110700598463760288069026866 + 348170636049013202315378688 * k) = (110700598463760288069026866 + 348170636049013202315378688 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b13824_11442,.b13824_11442Path,Row314JointInterior.b13824_11442[12]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (110700598463760288069026866 + 348170636049013202315378688 * k) % 4831838208 = 13663044658 % 4831838208
  omega


private theorem chart0 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (168971+531441*k)-1)) 3) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (168971+531441*k))) :
    ThreeLowPairRank.Q P (buyer (168971+531441*k)) := by
  exact Row314SignedFloorBuyer.original 168971 531441 (110700598463760288069026866,348170636049013202315378688) 85 false .plus wallet0 (by decide +kernel) k hi inv below

private def foot_b243_55_0 : FootEntry :=
  ⟨⟨1374130,1119744⟩, Row314FootRank.b243_55[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_55, .b243_55, .of243_55, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_92_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_92[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_92, .breplace729_92, List.getElem_mem (by decide +kernel)⟩⟩

private def c1 : Chart := ⟨foot_b243_55_0,unit_replace729_92_0,(43221107248638152081,295147905179352825856),(12155936413679480272,83010348331692982272),700412,4782969,88,false⟩
private theorem chart1 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (700412+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (700412+4782969*k)) := by
  exact Row314SignedCarryBuyer.original c1 .zero .zero (by decide +kernel) k trivial trivial inv below

private def foot_b81_19_0 : FootEntry :=
  ⟨⟨461746,373248⟩, Row314FootRank.b81_19[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_19, .b81_19, .of81_19, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_2059_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_2059[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_2059, .breplace2187_2059, List.getElem_mem (by decide +kernel)⟩⟩

private def c2 : Chart := ⟨foot_b81_19_0,unit_replace2187_2059_0,(222440438656925731377,18889465931478580854784),(1955042917883136308,166020696663385964544),168971,14348907,87,false⟩
private theorem chart2 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (168971+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (168971+14348907*k)) := by
  exact Row314SignedCarryBuyer.original c2 .zero .zero (by decide +kernel) k trivial trivial inv below

private def foot_b81_73_0 : FootEntry :=
  ⟨⟨710578,373248⟩, Row314FootRank.b81_73[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_73, .b81_73, .of81_73, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def c3 : Chart := ⟨foot_b81_73_0,unit_replace2187_2059_0,(12815417726309312967899,18889465931478580854784),(112635507360140446004,166020696663385964544),9734909,14348907,87,false⟩
private theorem chart3 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (9734909+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (9734909+14348907*k)) := by
  exact Row314SignedCarryBuyer.original c3 .zero .zero (by decide +kernel) k trivial trivial inv below

private def foot_b729_319_10 : FootEntry :=
  ⟨⟨4830130,3359232⟩, Row314FootRank.b729_319[10]'(by decide +kernel),
    ⟨Row314FootRank.b729_319, .b729_319, .of729_319, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_31_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_31[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_31, .breplace243_31, List.getElem_mem (by decide +kernel)⟩⟩

private def c4 : Chart := ⟨foot_b729_319_10,unit_replace243_31_0,(228045956805698731250,295147905179352825856),(9019395752569139272,11673330234144325632),1231853,1594323,87,true⟩
private theorem chart4 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (1231853+1594323*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1231853+1594323*k))) :
    ThreeLowPairRank.Q P (buyer (1231853+1594323*k)) := by
  exact Row314SignedCarryBuyer.original c4 .zero .minus (by decide +kernel) k trivial hi inv below

private def foot_b2187_805_4 : FootEntry :=
  ⟨⟨13788082,10077696⟩, Row314FootRank.b2187_805[4]'(by decide +kernel),
    ⟨Row314FootRank.b2187_805, .b2187_805, .of2187_805, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def c5 : Chart := ⟨foot_b2187_805_4,unit_replace243_31_0,(239986377368206702558,295147905179352825856),(28474946142809681992,35019990702432976896),3889058,4782969,87,true⟩
private theorem chart5 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (3889058+4782969*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (3889058+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (3889058+4782969*k)) := by
  exact Row314SignedCarryBuyer.original c5 .zero .minus (by decide +kernel) k trivial hi inv below

private def foot_b6561_2263_49 : FootEntry :=
  ⟨⟨40661938,30233088⟩, Row314FootRank.b6561_2263[49]'(by decide +kernel),
    ⟨Row314FootRank.b6561_2263, .b6561_2263, .of6561_2263, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def c6 : Chart := ⟨foot_b6561_2263_49,unit_replace243_31_0,(47201247436140809090,295147905179352825856),(16801615908665356360,105059972107298930688),2294735,14348907,87,true⟩
private theorem chart6 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (2294735+14348907*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (2294735+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (2294735+14348907*k)) := by
  exact Row314SignedCarryBuyer.original c6 .zero .minus (by decide +kernel) k trivial hi inv below

private def unit_replace729_354_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_354[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_354, .breplace729_354, List.getElem_mem (by decide +kernel)⟩⟩

private def c7 : Chart := ⟨foot_b81_19_0,unit_replace729_354_0,(52151432659864954780950,151115727451828646838272),(5371432044282355418,15564440312192434176),4951940,14348907,90,false⟩
private theorem chart7 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (4951940+14348907*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (4951940+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (4951940+14348907*k)) := by
  exact Row314SignedCarryBuyer.original c7 .zero .minus (by decide +kernel) k trivial hi inv below

private def foot_b6561_4450_14 : FootEntry :=
  ⟨⟨50739634,30233088⟩, Row314FootRank.b6561_4450[14]'(by decide +kernel),
    ⟨Row314FootRank.b6561_4450, .b6561_4450, .of6561_4450, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def c8 : Chart := ⟨foot_b6561_4450_14,unit_replace243_31_0,(145583882495925084375,295147905179352825856),(51821606611098333256,105059972107298930688),7077704,14348907,87,true⟩
private theorem chart8 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (7077704+14348907*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (7077704+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (7077704+14348907*k)) := by
  exact Row314SignedCarryBuyer.original c8 .zero .minus (by decide +kernel) k trivial hi inv below

private def foot_b6561_76_2 : FootEntry :=
  ⟨⟨30584242,30233088⟩, Row314FootRank.b6561_76[2]'(by decide +kernel),
    ⟨Row314FootRank.b6561_76, .b6561_76, .of6561_76, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def c9 : Chart := ⟨foot_b6561_76_2,unit_replace243_31_0,(243966517555709359661,295147905179352825856),(86841597313531310152,105059972107298930688),11860673,14348907,87,true⟩
private theorem chart9 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (11860673+14348907*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (11860673+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (11860673+14348907*k)) := by
  exact Row314SignedCarryBuyer.original c9 .zero .minus (by decide +kernel) k trivial hi inv below

private def unit_tickets243_68_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets243_68[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets243_68, .btickets243_68, List.getElem_mem (by decide +kernel)⟩⟩

private def c10 : Chart := ⟨foot_b81_19_0,unit_tickets243_68_0,(13927619919593941612293,37778931862957161709568),(137712062193250643382,373546567492618420224),1763294,4782969,88,true⟩
private theorem chart10 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (1763294+4782969*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1763294+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (1763294+4782969*k)) := by
  exact Row314SignedCarryBuyer.original c10 .zero .minus (by decide +kernel) k trivial hi inv below

private def c11 : Chart := ⟨foot_b81_73_0,unit_tickets243_68_0,(26520597207246328848815,37778931862957161709568),(262227584690790116790,373546567492618420224),3357617,4782969,88,true⟩
private theorem chart11 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (3357617+4782969*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (3357617+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (3357617+4782969*k)) := by
  exact Row314SignedCarryBuyer.original c11 .zero .minus (by decide +kernel) k trivial hi inv below

private def foot_b243_65_0 : FootEntry :=
  ⟨⟨1420210,1119744⟩, Row314FootRank.b243_65[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_65, .b243_65, .of243_65, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_621_12 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_621[12]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_621, .breplace729_621, List.getElem_mem (by decide +kernel)⟩⟩

private def c12 : Chart := ⟨foot_b243_65_0,unit_replace729_621_12,(1501755430610740766,2305843009213693952),(14500879034930,22265110462464),346118,531441,81,false⟩
private theorem chart12 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (346118+531441*k))) :
    ThreeLowPairRank.Q P (buyer (346118+531441*k)) := by
  exact Row314SignedCarryBuyer.original c12 .zero .zero (by decide +kernel) k trivial trivial inv below

private def foot_b243_227_0 : FootEntry :=
  ⟨⟨2166706,1119744⟩, Row314FootRank.b243_227[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_227, .b243_227, .of243_227, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def c13 : Chart := ⟨foot_b243_227_0,unit_replace729_621_12,(2270369767015305416,2305843009213693952),(21922582522418,22265110462464),523265,531441,81,false⟩
private theorem chart13 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (523265+531441*k))) :
    ThreeLowPairRank.Q P (buyer (523265+531441*k)) := by
  exact Row314SignedCarryBuyer.original c13 .zero .zero (by decide +kernel) k trivial trivial inv below

private theorem branch168971_4782969M (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (168971+4782969*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (168971+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (168971+4782969*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with d|d|d
  · have eqn : 168971+4782969*k = 168971+14348907*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart2 (k/3) inv below
  · have eqn : 168971+4782969*k = 4951940+14348907*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart7 (k/3) hi inv below
  · have eqn : 168971+4782969*k = 9734909+14348907*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart3 (k/3) inv below

private theorem branch168971_1594323M (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (168971+1594323*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (168971+1594323*k))) :
    ThreeLowPairRank.Q P (buyer (168971+1594323*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with d|d|d
  · have eqn : 168971+1594323*k = 168971+4782969*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact branch168971_4782969M (k/3) hi inv below
  · have eqn : 168971+1594323*k = 1763294+4782969*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart10 (k/3) hi inv below
  · have eqn : 168971+1594323*k = 3357617+4782969*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart11 (k/3) hi inv below

private theorem branch2294735_4782969M (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (2294735+4782969*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (2294735+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (2294735+4782969*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with d|d|d
  · have eqn : 2294735+4782969*k = 2294735+14348907*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart6 (k/3) hi inv below
  · have eqn : 2294735+4782969*k = 7077704+14348907*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart8 (k/3) hi inv below
  · have eqn : 2294735+4782969*k = 11860673+14348907*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart9 (k/3) hi inv below

private theorem branch700412_1594323M (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (700412+1594323*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (700412+1594323*k))) :
    ThreeLowPairRank.Q P (buyer (700412+1594323*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with d|d|d
  · have eqn : 700412+1594323*k = 700412+4782969*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart1 (k/3) inv below
  · have eqn : 700412+1594323*k = 2294735+4782969*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact branch2294735_4782969M (k/3) hi inv below
  · have eqn : 700412+1594323*k = 3889058+4782969*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart5 (k/3) hi inv below

private theorem branch168971_531441M (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (168971+531441*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (168971+531441*k))) :
    ThreeLowPairRank.Q P (buyer (168971+531441*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with d|d|d
  · have eqn : 168971+531441*k = 168971+1594323*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact branch168971_1594323M (k/3) hi inv below
  · have eqn : 168971+531441*k = 700412+1594323*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact branch700412_1594323M (k/3) hi inv below
  · have eqn : 168971+531441*k = 1231853+1594323*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart4 (k/3) hi inv below

private theorem branch168971_177147M (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (168971+177147*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (168971+177147*k))) :
    ThreeLowPairRank.Q P (buyer (168971+177147*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with d|d|d
  · have eqn : 168971+177147*k = 168971+531441*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact branch168971_531441M (k/3) hi inv below
  · have eqn : 168971+177147*k = 346118+531441*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart12 (k/3) inv below
  · have eqn : 168971+177147*k = 523265+531441*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart13 (k/3) inv below

private theorem branch168971_177147P (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (168971+177147*k)-1)) 3) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (168971+177147*k))) :
    ThreeLowPairRank.Q P (buyer (168971+177147*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with d|d|d
  · have eqn : 168971+177147*k = 168971+531441*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart0 (k/3) hi inv below
  · have eqn : 168971+177147*k = 346118+531441*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart12 (k/3) inv below
  · have eqn : 168971+177147*k = 523265+531441*(k/3) := by omega
    rw [eqn] at below hi ⊢
    exact chart13 (k/3) inv below

theorem raw_original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (168971+177147*k))) :
    ThreeLowPairRank.Q P (buyer (168971+177147*k)) := by
  rcases arbitrary (shortcutStep^[24] (9*val source (168971+177147*k)-1)) with lo | hi
  · exact branch168971_177147M k lo inv below
  · exact branch168971_177147P k hi inv below

theorem signed_original (g : Guard) (mem : g ∈ guards) (i : ℕ)
    (addr : raw g.nativeRow i % 177147 = 168971) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ mem] at below ⊢
  have eqn : raw g.nativeRow i = 168971+177147*(raw g.nativeRow i/177147) := by omega
  rw [eqn] at below ⊢
  exact raw_original _ inv below
#print axioms raw_original
#print axioms signed_original
end CollatzConjecture.Row314Raw53Original168971
