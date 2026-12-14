import Collatz.Community.Ledger.RayQuarterBranch0
import Collatz.Community.Ledger.RayQuarterBranch1
import Collatz.Community.Ledger.RayQuarterBranch2
import Collatz.Community.Ledger.RayQuarterBranch3
import Collatz.Community.Ledger.RayQuarterBranch4
import Collatz.Community.Ledger.RayQuarterBranch5
import Collatz.Community.Ledger.RayQuarterFareB
import Collatz.Community.Ledger.RaySiblingClass10033

namespace CollatzConjecture.RayQuarterGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RayQuarterLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
theorem close {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (x : Need0 P H) (y : Need1 P H) : Result H (X P false) (X P true) 0 1 := by
  have a := build0 inv x
  have b := build1 inv y
  exact (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (Row314BinaryJoin.fork (r:=0) (p:=8) (Row314BinaryJoin.fork (r:=0) (p:=16) (go0of32 inv a b) (go16of32 inv a b)) (Row314BinaryJoin.fork (r:=8) (p:=16) (Row314BinaryJoin.fork (r:=8) (p:=32) (go8of64 inv a b) (go40of64 inv a b)) (go24of32 inv a b))) (Row314BinaryJoin.fork (r:=4) (p:=8) (Row314BinaryJoin.fork (r:=4) (p:=16) (Row314BinaryJoin.fork (r:=4) (p:=32) (Row314BinaryJoin.fork (r:=4) (p:=64) (go4of128 inv a b) (Row314BinaryJoin.fork (r:=68) (p:=128) (go68of256 inv a b) (go196of256 inv a b))) (go36of64 inv a b)) (Row314BinaryJoin.fork (r:=20) (p:=32) (Row314BinaryJoin.fork (r:=20) (p:=64) (Row314BinaryJoin.fork (r:=20) (p:=128) (go20of256 inv a b) (Row314BinaryJoin.fork (r:=148) (p:=256) (go148of512 inv a b) (go404of512 inv a b))) (go84of128 inv a b)) (Row314BinaryJoin.fork (r:=52) (p:=64) (go52of128 inv a b) (Row314BinaryJoin.fork (r:=116) (p:=128) (Row314BinaryJoin.fork (r:=116) (p:=256) (go116of512 inv a b) (go372of512 inv a b)) (go244of256 inv a b))))) (Row314BinaryJoin.fork (r:=12) (p:=16) (Row314BinaryJoin.fork (r:=12) (p:=32) (go12of64 inv a b) (go44of64 inv a b)) (Row314BinaryJoin.fork (r:=28) (p:=32) (go28of64 inv a b) (Row314BinaryJoin.fork (r:=60) (p:=64) (Row314BinaryJoin.fork (r:=60) (p:=128) (Row314BinaryJoin.fork (r:=60) (p:=256) (Row314BinaryJoin.fork (r:=60) (p:=512) (go60of1024 inv a b) (go572of1024 inv a b)) (go316of512 inv a b)) (go188of256 inv a b)) (Row314BinaryJoin.fork (r:=124) (p:=128) (go124of256 inv a b) (Row314BinaryJoin.fork (r:=252) (p:=256) (Row314BinaryJoin.fork (r:=252) (p:=512) (go252of1024 inv a b) (Row314BinaryJoin.fork (r:=764) (p:=1024) (go764of2048 inv a b) (Row314BinaryJoin.fork (r:=1788) (p:=2048) (go1788of4096 inv a b) (go3836of4096 inv a b)))) (go508of512 inv a b)))))))) (Row314BinaryJoin.fork (r:=2) (p:=4) (Row314BinaryJoin.fork (r:=2) (p:=8) (Row314BinaryJoin.fork (r:=2) (p:=16) (Row314BinaryJoin.fork (r:=2) (p:=32) (Row314BinaryJoin.fork (r:=2) (p:=64) (go2of128 inv a b) (Row314BinaryJoin.fork (r:=66) (p:=128) (go66of256 inv a b) (go194of256 inv a b))) (go34of64 inv a b)) (Row314BinaryJoin.fork (r:=18) (p:=32) (go18of64 inv a b) (Row314BinaryJoin.fork (r:=50) (p:=64) (go50of128 inv a b) (go114of128 inv a b)))) (Row314BinaryJoin.fork (r:=10) (p:=16) (go10of32 inv a b) (Row314BinaryJoin.fork (r:=26) (p:=32) (go26of64 inv a b) (Row314BinaryJoin.fork (r:=58) (p:=64) (Row314BinaryJoin.fork (r:=58) (p:=128) (Row314BinaryJoin.fork (r:=58) (p:=256) (go58of512 inv a b) (go314of512 inv a b)) (go186of256 inv a b)) (Row314BinaryJoin.fork (r:=122) (p:=128) (Row314BinaryJoin.fork (r:=122) (p:=256) (Row314BinaryJoin.fork (r:=122) (p:=512) (Row314BinaryJoin.fork (r:=122) (p:=1024) (go122of2048 inv a b) (Row314BinaryJoin.fork (r:=1146) (p:=2048) (go1146of4096 inv a b) (go3194of4096 inv a b))) (go634of1024 inv a b)) (Row314BinaryJoin.fork (r:=378) (p:=512) (go378of1024 inv a b) (Row314BinaryJoin.fork (r:=890) (p:=1024) (Row314BinaryJoin.fork (r:=890) (p:=2048) (go890of4096 inv a b) (Row314BinaryJoin.fork (r:=2938) (p:=4096) (go2938of8192 inv a b) (Row314BinaryJoin.fork (r:=7034) (p:=8192) (go7034of16384 inv a b) (go15226of16384 inv a b)))) (go1914of2048 inv a b)))) (go250of256 inv a b)))))) (Row314BinaryJoin.fork (r:=6) (p:=8) (Row314BinaryJoin.fork (r:=6) (p:=16) (go6of32 inv a b) (Row314BinaryJoin.fork (r:=22) (p:=32) (go22of64 inv a b) (Row314BinaryJoin.fork (r:=54) (p:=64) (Row314BinaryJoin.fork (r:=54) (p:=128) (Row314BinaryJoin.fork (r:=54) (p:=256) (Row314BinaryJoin.fork (r:=54) (p:=512) (Row314BinaryJoin.fork (r:=54) (p:=1024) (go54of2048 inv a b) (go1078of2048 inv a b)) (Row314BinaryJoin.fork (r:=566) (p:=1024) (go566of2048 inv a b) (Row314BinaryJoin.fork (r:=1590) (p:=2048) (go1590of4096 inv a b) (go3638of4096 inv a b)))) (Row314BinaryJoin.fork (r:=310) (p:=512) (go310of1024 inv a b) (Row314BinaryJoin.fork (r:=822) (p:=1024) (go822of2048 inv a b) (go1846of2048 inv a b)))) (go182of256 inv a b)) (Row314BinaryJoin.fork (r:=118) (p:=128) (go118of256 inv a b) (Row314BinaryJoin.fork (r:=246) (p:=256) (go246of512 inv a b) (Row314BinaryJoin.fork (r:=502) (p:=512) (go502of1024 inv a b) (go1014of1024 inv a b))))))) (go14of16 inv a b)))) (Row314BinaryJoin.fork (r:=1) (p:=2) (Row314BinaryJoin.fork (r:=1) (p:=4) (Row314BinaryJoin.fork (r:=1) (p:=8) (Row314BinaryJoin.fork (r:=1) (p:=16) (Row314BinaryJoin.fork (r:=1) (p:=32) (go1of64 inv a b) (go33of64 inv a b)) (Row314BinaryJoin.fork (r:=17) (p:=32) (go17of64 inv a b) (Row314BinaryJoin.fork (r:=49) (p:=64) (go49of128 inv a b) (Row314BinaryJoin.fork (r:=113) (p:=128) (go113of256 inv a b) (go241of256 inv a b))))) (Row314BinaryJoin.fork (r:=9) (p:=16) (Row314BinaryJoin.fork (r:=9) (p:=32) (go9of64 inv a b) (Row314BinaryJoin.fork (r:=41) (p:=64) (Row314BinaryJoin.fork (r:=41) (p:=128) (go41of256 inv a b) (go169of256 inv a b)) (go105of128 inv a b))) (Row314BinaryJoin.fork (r:=25) (p:=32) (Row314BinaryJoin.fork (r:=25) (p:=64) (go25of128 inv a b) (go89of128 inv a b)) (Row314BinaryJoin.fork (r:=57) (p:=64) (Row314BinaryJoin.fork (r:=57) (p:=128) (go57of256 inv a b) (go185of256 inv a b)) (go121of128 inv a b))))) (Row314BinaryJoin.fork (r:=5) (p:=8) (go5of16 inv a b) (Row314BinaryJoin.fork (r:=13) (p:=16) (go13of32 inv a b) (Row314BinaryJoin.fork (r:=29) (p:=32) (go29of64 inv a b) (Row314BinaryJoin.fork (r:=61) (p:=64) (go61of128 inv a b) (Row314BinaryJoin.fork (r:=125) (p:=128) (go125of256 inv a b) (go253of256 inv a b))))))) (Row314BinaryJoin.fork (r:=3) (p:=4) (Row314BinaryJoin.fork (r:=3) (p:=8) (go3of16 inv a b) (Row314BinaryJoin.fork (r:=11) (p:=16) (Row314BinaryJoin.fork (r:=11) (p:=32) (Row314BinaryJoin.fork (r:=11) (p:=64) (Row314BinaryJoin.fork (r:=11) (p:=128) (go11of256 inv a b) (Row314BinaryJoin.fork (r:=139) (p:=256) (go139of512 inv a b) (Row314BinaryJoin.fork (r:=395) (p:=512) (Row314BinaryJoin.fork (r:=395) (p:=1024) (Row314BinaryJoin.fork (r:=395) (p:=2048) (Row314BinaryJoin.fork (r:=395) (p:=4096) (go395of8192 inv a b) (Row314BinaryJoin.fork (r:=4491) (p:=8192) (go4491of16384 inv a b) (go12683of16384 inv a b))) (Row314BinaryJoin.fork (r:=2443) (p:=4096) (go2443of8192 inv a b) (go6539of8192 inv a b))) (go1419of2048 inv a b)) (go907of1024 inv a b)))) (go75of128 inv a b)) (go43of64 inv a b)) (Row314BinaryJoin.fork (r:=27) (p:=32) (Row314BinaryJoin.fork (r:=27) (p:=64) (go27of128 inv a b) (go91of128 inv a b)) (go59of64 inv a b)))) (Row314BinaryJoin.fork (r:=7) (p:=8) (go7of16 inv a b) (Row314BinaryJoin.fork (r:=15) (p:=16) (Row314BinaryJoin.fork (r:=15) (p:=32) (Row314BinaryJoin.fork (r:=15) (p:=64) (go15of128 inv a b) (Row314BinaryJoin.fork (r:=79) (p:=128) (Row314BinaryJoin.fork (r:=79) (p:=256) (go79of512 inv a b) (Row314BinaryJoin.fork (r:=335) (p:=512) (go335of1024 inv a b) (go847of1024 inv a b))) (go207of256 inv a b))) (Row314BinaryJoin.fork (r:=47) (p:=64) (Row314BinaryJoin.fork (r:=47) (p:=128) (go47of256 inv a b) (Row314BinaryJoin.fork (r:=175) (p:=256) (go175of512 inv a b) (Row314BinaryJoin.fork (r:=431) (p:=512) (Row314BinaryJoin.fork (r:=431) (p:=1024) (go431of2048 inv a b) (Row314BinaryJoin.fork (r:=1455) (p:=2048) (go1455of4096 inv a b) (go3503of4096 inv a b))) (go943of1024 inv a b)))) (Row314BinaryJoin.fork (r:=111) (p:=128) (go111of256 inv a b) (go239of256 inv a b)))) (go31of32 inv a b))))))
#print axioms close
end CollatzConjecture.RayQuarterGraphBook

namespace CollatzConjecture.RayQuarterGraphBook
open RayQuarterLabelGraph (B U X Need)
open RayQuarterTicket (Ready)
open ThreeLowPairRank (Q)
set_option maxRecDepth 70000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

def Valid (z c : ℕ) : Prop :=
  (Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors c ∧ c%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*B z) ∨
  (Row314TwoFamilyIndependentFootprints.Shield c ∧ c%576=82 ∧ c<B z)

theorem all_labels {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (pay : ∀ {a s}, Ready a s → Need P H a s) :
    Row314BinaryJoin.Result H (X P false) (X P true) 0 1 := by
  apply close inv
  · exact ⟨⟨⟨⟨⟨⟨⟨pay RayQuarterTicket.p1,
    pay RayQuarterTicket.p2⟩,
    ⟨pay RayQuarterTicket.p3,
    ⟨pay RayQuarterTicket.p4,
    pay RayQuarterTicket.p5⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p6,
    pay RayQuarterTicket.p7⟩,
    ⟨pay RayQuarterTicket.p8,
    ⟨pay RayQuarterTicket.p9,
    pay RayQuarterTicket.p10⟩⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p11,
    pay RayQuarterTicket.p12⟩,
    ⟨pay RayQuarterTicket.p13,
    ⟨pay RayQuarterTicket.p14,
    pay RayQuarterTicket.p15⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p16,
    ⟨pay RayQuarterTicket.p17,
    pay RayQuarterTicket.p18⟩⟩,
    ⟨pay RayQuarterTicket.p19,
    ⟨pay RayQuarterTicket.p20,
    pay RayQuarterTicket.p21⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p22,
    pay RayQuarterTicket.p23⟩,
    ⟨pay RayQuarterTicket.p24,
    ⟨pay RayQuarterTicket.p25,
    pay RayQuarterTicket.p26⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p27,
    ⟨pay RayQuarterTicket.p28,
    pay RayQuarterTicket.p29⟩⟩,
    ⟨pay RayQuarterTicket.p30,
    ⟨pay RayQuarterTicket.p31,
    pay RayQuarterTicket.p32⟩⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p33,
    pay RayQuarterTicket.p34⟩,
    ⟨pay RayQuarterTicket.p35,
    ⟨pay RayQuarterTicket.p36,
    pay RayQuarterTicket.p37⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p38,
    ⟨pay RayQuarterTicket.p39,
    pay RayQuarterTicket.p40⟩⟩,
    ⟨pay RayQuarterTicket.p41,
    ⟨pay RayQuarterTicket.p42,
    pay RayQuarterTicket.p43⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayQuarterTicket.p44,
    pay RayQuarterTicket.p45⟩,
    ⟨pay RayQuarterTicket.p46,
    ⟨pay RayQuarterTicket.p47,
    pay RayQuarterTicket.p48⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p49,
    ⟨pay RayQuarterTicket.p50,
    pay RayQuarterTicket.p51⟩⟩,
    ⟨pay RayQuarterTicket.p52,
    ⟨pay RayQuarterTicket.p53,
    pay RayQuarterTicket.p54⟩⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p55,
    pay RayQuarterTicket.p56⟩,
    ⟨pay RayQuarterTicket.p57,
    ⟨pay RayQuarterTicket.p58,
    pay RayQuarterTicket.p59⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p60,
    ⟨pay RayQuarterTicket.p61,
    pay RayQuarterTicket.p62⟩⟩,
    ⟨pay RayQuarterTicket.p63,
    ⟨pay RayQuarterTicket.p64,
    pay RayQuarterTicket.p65⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p66,
    pay RayQuarterTicket.p67⟩,
    ⟨pay RayQuarterTicket.p68,
    ⟨pay RayQuarterTicket.p69,
    pay RayQuarterTicket.p70⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p71,
    ⟨pay RayQuarterTicket.p72,
    pay RayQuarterTicket.p73⟩⟩,
    ⟨pay RayQuarterTicket.p74,
    ⟨pay RayQuarterTicket.p75,
    pay RayQuarterTicket.p76⟩⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p77,
    pay RayQuarterTicket.p78⟩,
    ⟨pay RayQuarterTicket.p79,
    ⟨pay RayQuarterTicket.p80,
    pay RayQuarterTicket.p81⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p82,
    ⟨pay RayQuarterTicket.p83,
    pay RayQuarterTicket.p84⟩⟩,
    ⟨pay RayQuarterTicket.p85,
    ⟨pay RayQuarterTicket.p86,
    pay RayQuarterTicket.p87⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨pay RayQuarterTicket.p88,
    pay RayQuarterTicket.p89⟩,
    ⟨pay RayQuarterTicket.p90,
    ⟨pay RayQuarterTicket.p91,
    pay RayQuarterTicket.p92⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p93,
    ⟨pay RayQuarterTicket.p94,
    pay RayQuarterTicket.p95⟩⟩,
    ⟨pay RayQuarterTicket.p96,
    ⟨pay RayQuarterTicket.p97,
    pay RayQuarterTicket.p98⟩⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p99,
    pay RayQuarterTicket.p100⟩,
    ⟨pay RayQuarterTicket.p101,
    ⟨pay RayQuarterTicket.p102,
    pay RayQuarterTicket.p103⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p104,
    ⟨pay RayQuarterTicket.p105,
    pay RayQuarterTicket.p106⟩⟩,
    ⟨pay RayQuarterTicket.p107,
    ⟨pay RayQuarterTicket.p108,
    pay RayQuarterTicket.p109⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p110,
    pay RayQuarterTicket.p111⟩,
    ⟨pay RayQuarterTicket.p112,
    ⟨pay RayQuarterTicket.p113,
    pay RayQuarterTicket.p114⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p115,
    ⟨pay RayQuarterTicket.p116,
    pay RayQuarterTicket.p117⟩⟩,
    ⟨pay RayQuarterTicket.p118,
    ⟨pay RayQuarterTicket.p119,
    pay RayQuarterTicket.p120⟩⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p121,
    pay RayQuarterTicket.p122⟩,
    ⟨pay RayQuarterTicket.p123,
    ⟨pay RayQuarterTicket.p124,
    pay RayQuarterTicket.p125⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p126,
    ⟨pay RayQuarterTicket.p127,
    pay RayQuarterTicket.p128⟩⟩,
    ⟨pay RayQuarterTicket.p129,
    ⟨pay RayQuarterTicket.p130,
    pay RayQuarterTicket.p131⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayQuarterTicket.p132,
    pay RayQuarterTicket.p133⟩,
    ⟨pay RayQuarterTicket.p134,
    ⟨pay RayQuarterTicket.p135,
    pay RayQuarterTicket.p136⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p137,
    ⟨pay RayQuarterTicket.p138,
    pay RayQuarterTicket.p139⟩⟩,
    ⟨pay RayQuarterTicket.p140,
    ⟨pay RayQuarterTicket.p141,
    pay RayQuarterTicket.p142⟩⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p143,
    pay RayQuarterTicket.p144⟩,
    ⟨pay RayQuarterTicket.p145,
    ⟨pay RayQuarterTicket.p146,
    pay RayQuarterTicket.p147⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p148,
    ⟨pay RayQuarterTicket.p149,
    pay RayQuarterTicket.p150⟩⟩,
    ⟨pay RayQuarterTicket.p151,
    ⟨pay RayQuarterTicket.p152,
    pay RayQuarterTicket.p153⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p154,
    pay RayQuarterTicket.p155⟩,
    ⟨pay RayQuarterTicket.p156,
    ⟨pay RayQuarterTicket.p157,
    pay RayQuarterTicket.p158⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p159,
    ⟨pay RayQuarterTicket.p160,
    pay RayQuarterTicket.p161⟩⟩,
    ⟨pay RayQuarterTicket.p162,
    ⟨pay RayQuarterTicket.p163,
    pay RayQuarterTicket.p164⟩⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p165,
    pay RayQuarterTicket.p166⟩,
    ⟨pay RayQuarterTicket.p167,
    ⟨pay RayQuarterTicket.p168,
    pay RayQuarterTicket.p169⟩⟩⟩,
    ⟨⟨pay RayQuarterTicket.p170,
    ⟨pay RayQuarterTicket.p171,
    pay RayQuarterTicket.p172⟩⟩,
    ⟨pay RayQuarterTicket.p173,
    ⟨pay RayQuarterTicket.p174,
    pay RayQuarterTicket.p175⟩⟩⟩⟩⟩⟩⟩⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨pay RayQuarterTicket.p177,
    pay RayQuarterTicket.p178⟩,
    ⟨pay RayQuarterTicket.p179,
    pay RayQuarterTicket.p180⟩⟩,
    ⟨⟨pay RayQuarterTicket.p181,
    pay RayQuarterTicket.p182⟩,
    ⟨pay RayQuarterTicket.p183,
    pay RayQuarterTicket.p184⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p185,
    pay RayQuarterTicket.p186⟩,
    ⟨pay RayQuarterTicket.p187,
    pay RayQuarterTicket.p188⟩⟩,
    ⟨⟨pay RayQuarterTicket.p189,
    pay RayQuarterTicket.p190⟩,
    ⟨pay RayQuarterTicket.p191,
    pay RayQuarterTicket.p192⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p193,
    pay RayQuarterTicket.p194⟩,
    ⟨pay RayQuarterTicket.p195,
    pay RayQuarterTicket.p196⟩⟩,
    ⟨⟨pay RayQuarterTicket.p197,
    pay RayQuarterTicket.p198⟩,
    ⟨pay RayQuarterTicket.p199,
    pay RayQuarterTicket.p200⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p201,
    pay RayQuarterTicket.p202⟩,
    ⟨pay RayQuarterTicket.p203,
    pay RayQuarterTicket.p204⟩⟩,
    ⟨⟨pay RayQuarterTicket.p205,
    pay RayQuarterTicket.p206⟩,
    ⟨pay RayQuarterTicket.p207,
    pay RayQuarterTicket.p208⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayQuarterTicket.p209,
    pay RayQuarterTicket.p210⟩,
    ⟨pay RayQuarterTicket.p211,
    pay RayQuarterTicket.p212⟩⟩,
    ⟨⟨pay RayQuarterTicket.p213,
    pay RayQuarterTicket.p214⟩,
    ⟨pay RayQuarterTicket.p215,
    pay RayQuarterTicket.p216⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p217,
    pay RayQuarterTicket.p218⟩,
    ⟨pay RayQuarterTicket.p219,
    pay RayQuarterTicket.p220⟩⟩,
    ⟨⟨pay RayQuarterTicket.p221,
    pay RayQuarterTicket.p222⟩,
    ⟨pay RayQuarterTicket.p223,
    pay RayQuarterTicket.p224⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p225,
    pay RayQuarterTicket.p226⟩,
    ⟨pay RayQuarterTicket.p227,
    pay RayQuarterTicket.p228⟩⟩,
    ⟨⟨pay RayQuarterTicket.p229,
    pay RayQuarterTicket.p230⟩,
    ⟨pay RayQuarterTicket.p231,
    pay RayQuarterTicket.p232⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p233,
    pay RayQuarterTicket.p234⟩,
    ⟨pay RayQuarterTicket.p235,
    pay RayQuarterTicket.p236⟩⟩,
    ⟨⟨pay RayQuarterTicket.p237,
    pay RayQuarterTicket.p238⟩,
    ⟨pay RayQuarterTicket.p239,
    pay RayQuarterTicket.p240⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨pay RayQuarterTicket.p241,
    pay RayQuarterTicket.p242⟩,
    ⟨pay RayQuarterTicket.p243,
    pay RayQuarterTicket.p244⟩⟩,
    ⟨⟨pay RayQuarterTicket.p245,
    pay RayQuarterTicket.p246⟩,
    ⟨pay RayQuarterTicket.p247,
    pay RayQuarterTicket.p248⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p249,
    pay RayQuarterTicket.p250⟩,
    ⟨pay RayQuarterTicket.p251,
    pay RayQuarterTicket.p252⟩⟩,
    ⟨⟨pay RayQuarterTicket.p253,
    pay RayQuarterTicket.p254⟩,
    ⟨pay RayQuarterTicket.p255,
    pay RayQuarterTicket.p256⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p257,
    pay RayQuarterTicket.p258⟩,
    ⟨pay RayQuarterTicket.p259,
    pay RayQuarterTicket.p260⟩⟩,
    ⟨⟨pay RayQuarterTicket.p261,
    pay RayQuarterTicket.p262⟩,
    ⟨pay RayQuarterTicket.p263,
    pay RayQuarterTicket.p264⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p265,
    pay RayQuarterTicket.p266⟩,
    ⟨pay RayQuarterTicket.p267,
    pay RayQuarterTicket.p268⟩⟩,
    ⟨⟨pay RayQuarterTicket.p269,
    pay RayQuarterTicket.p270⟩,
    ⟨pay RayQuarterTicket.p271,
    pay RayQuarterTicket.p272⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayQuarterTicket.p273,
    pay RayQuarterTicket.p274⟩,
    ⟨pay RayQuarterTicket.p275,
    pay RayQuarterTicket.p276⟩⟩,
    ⟨⟨pay RayQuarterTicket.p277,
    pay RayQuarterTicket.p278⟩,
    ⟨pay RayQuarterTicket.p279,
    pay RayQuarterTicket.p280⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p281,
    pay RayQuarterTicket.p282⟩,
    ⟨pay RayQuarterTicket.p283,
    pay RayQuarterTicket.p284⟩⟩,
    ⟨⟨pay RayQuarterTicket.p285,
    pay RayQuarterTicket.p286⟩,
    ⟨pay RayQuarterTicket.p287,
    pay RayQuarterTicket.p288⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p289,
    pay RayQuarterTicket.p290⟩,
    ⟨pay RayQuarterTicket.p291,
    pay RayQuarterTicket.p292⟩⟩,
    ⟨⟨pay RayQuarterTicket.p293,
    pay RayQuarterTicket.p294⟩,
    ⟨pay RayQuarterTicket.p295,
    pay RayQuarterTicket.p296⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p297,
    pay RayQuarterTicket.p298⟩,
    ⟨pay RayQuarterTicket.p299,
    pay RayQuarterTicket.p300⟩⟩,
    ⟨⟨pay RayQuarterTicket.p301,
    pay RayQuarterTicket.p302⟩,
    ⟨pay RayQuarterTicket.p303,
    ⟨pay RayQuarterTicket.p304,
    pay RayQuarterTicket.p305⟩⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨pay RayQuarterTicket.p306,
    pay RayQuarterTicket.p307⟩,
    ⟨pay RayQuarterTicket.p308,
    pay RayQuarterTicket.p309⟩⟩,
    ⟨⟨pay RayQuarterTicket.p310,
    pay RayQuarterTicket.p311⟩,
    ⟨pay RayQuarterTicket.p312,
    pay RayQuarterTicket.p313⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p314,
    pay RayQuarterTicket.p315⟩,
    ⟨pay RayQuarterTicket.p316,
    pay RayQuarterTicket.p317⟩⟩,
    ⟨⟨pay RayQuarterTicket.p318,
    pay RayQuarterTicket.p319⟩,
    ⟨pay RayQuarterTicket.p320,
    pay RayQuarterTicket.p321⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p322,
    pay RayQuarterTicket.p323⟩,
    ⟨pay RayQuarterTicket.p324,
    pay RayQuarterTicket.p325⟩⟩,
    ⟨⟨pay RayQuarterTicket.p326,
    pay RayQuarterTicket.p327⟩,
    ⟨pay RayQuarterTicket.p328,
    pay RayQuarterTicket.p329⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p330,
    pay RayQuarterTicket.p331⟩,
    ⟨pay RayQuarterTicket.p332,
    pay RayQuarterTicket.p333⟩⟩,
    ⟨⟨pay RayQuarterTicket.p334,
    pay RayQuarterTicket.p335⟩,
    ⟨pay RayQuarterTicket.p336,
    pay RayQuarterTicket.p337⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayQuarterTicket.p338,
    pay RayQuarterTicket.p339⟩,
    ⟨pay RayQuarterTicket.p340,
    pay RayQuarterTicket.p341⟩⟩,
    ⟨⟨pay RayQuarterTicket.p342,
    pay RayQuarterTicket.p343⟩,
    ⟨pay RayQuarterTicket.p344,
    pay RayQuarterTicket.p345⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p346,
    pay RayQuarterTicket.p347⟩,
    ⟨pay RayQuarterTicket.p348,
    pay RayQuarterTicket.p349⟩⟩,
    ⟨⟨pay RayQuarterTicket.p350,
    pay RayQuarterTicket.p351⟩,
    ⟨pay RayQuarterTicket.p352,
    pay RayQuarterTicket.p353⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p354,
    pay RayQuarterTicket.p355⟩,
    ⟨pay RayQuarterTicket.p356,
    pay RayQuarterTicket.p357⟩⟩,
    ⟨⟨pay RayQuarterTicket.p358,
    pay RayQuarterTicket.p359⟩,
    ⟨pay RayQuarterTicket.p360,
    pay RayQuarterTicket.p361⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p362,
    pay RayQuarterTicket.p363⟩,
    ⟨pay RayQuarterTicket.p364,
    pay RayQuarterTicket.p365⟩⟩,
    ⟨⟨pay RayQuarterTicket.p366,
    pay RayQuarterTicket.p367⟩,
    ⟨pay RayQuarterTicket.p368,
    pay RayQuarterTicket.p369⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨pay RayQuarterTicket.p370,
    pay RayQuarterTicket.p371⟩,
    ⟨pay RayQuarterTicket.p372,
    pay RayQuarterTicket.p373⟩⟩,
    ⟨⟨pay RayQuarterTicket.p374,
    pay RayQuarterTicket.p375⟩,
    ⟨pay RayQuarterTicket.p376,
    pay RayQuarterTicket.p377⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p378,
    pay RayQuarterTicket.p379⟩,
    ⟨pay RayQuarterTicket.p380,
    pay RayQuarterTicket.p381⟩⟩,
    ⟨⟨pay RayQuarterTicket.p382,
    pay RayQuarterTicket.p383⟩,
    ⟨pay RayQuarterTicket.p384,
    pay RayQuarterTicket.p385⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p386,
    pay RayQuarterTicket.p387⟩,
    ⟨pay RayQuarterTicket.p388,
    pay RayQuarterTicket.p389⟩⟩,
    ⟨⟨pay RayQuarterTicket.p390,
    pay RayQuarterTicket.p391⟩,
    ⟨pay RayQuarterTicket.p392,
    pay RayQuarterTicket.p393⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p394,
    pay RayQuarterTicket.p395⟩,
    ⟨pay RayQuarterTicket.p396,
    pay RayQuarterTicket.p397⟩⟩,
    ⟨⟨pay RayQuarterTicket.p398,
    pay RayQuarterTicket.p399⟩,
    ⟨pay RayQuarterTicket.p400,
    pay RayQuarterTicket.p401⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayQuarterTicket.p402,
    pay RayQuarterTicket.p403⟩,
    ⟨pay RayQuarterTicket.p404,
    pay RayQuarterTicket.p405⟩⟩,
    ⟨⟨pay RayQuarterTicket.p406,
    pay RayQuarterTicket.p407⟩,
    ⟨pay RayQuarterTicket.p408,
    pay RayQuarterTicket.p409⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p410,
    pay RayQuarterTicket.p411⟩,
    ⟨pay RayQuarterTicket.p412,
    pay RayQuarterTicket.p413⟩⟩,
    ⟨⟨pay RayQuarterTicket.p414,
    pay RayQuarterTicket.p415⟩,
    ⟨pay RayQuarterTicket.p416,
    pay RayQuarterTicket.p417⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayQuarterTicket.p418,
    pay RayQuarterTicket.p419⟩,
    ⟨pay RayQuarterTicket.p420,
    pay RayQuarterTicket.p421⟩⟩,
    ⟨⟨pay RayQuarterTicket.p422,
    pay RayQuarterTicket.p423⟩,
    ⟨pay RayQuarterTicket.p424,
    pay RayQuarterTicket.p425⟩⟩⟩,
    ⟨⟨⟨pay RayQuarterTicket.p426,
    pay RayQuarterTicket.p427⟩,
    ⟨pay RayQuarterTicket.p428,
    pay RayQuarterTicket.p429⟩⟩,
    ⟨⟨pay RayQuarterTicket.p430,
    pay RayQuarterTicket.p431⟩,
    ⟨pay RayQuarterTicket.p432,
    ⟨pay RayQuarterTicket.p433,
    pay RayQuarterTicket.p434⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_z {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (budget : ∀ c, Valid z c → Q P c) : Q P (B z) := by
  have h : ∀ {a s}, Ready a s → Need P (fun n => n=z) a s := by
    intro a s cert k eq
    change k=z at eq
    subst k
    exact budget _ (cert z)
  have r := all_labels inv h z
  rw [Nat.one_mul,Nat.zero_add] at r
  exact r rfl

#print axioms all_labels
#print axioms all_z
end CollatzConjecture.RayQuarterGraphBook

namespace CollatzConjecture.RayQuarterClass5937
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open RayQuarterLabelGraph (B)
open RayQuarterGraphBook (Valid)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/- Definitionally FifthBatchPhysical.cost. Keep the common dependency
independent of either path for Row314BatchShieldGeometry. -/
noncomputable abbrev cost (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra
open RayFortyClass1841 (stock)
abbrev Mark (extra : ℕ → Prop) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
abbrev t (z : ℕ) := 5937+8192*z

theorem on_ray (z : ℕ) : B z=27023769890578+21134460321792*t z := by unfold B t;ring

theorem buyer (extra : ℕ → Prop) (z : ℕ) : cost extra (B z)=Row314CostedPointed.K*(2^30*B z) := by
  classical
  have clear : ¬Mark extra (B z) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold B;omega)
  have sh : Shield (B z) := by
    rw [on_ray]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 (t z))
  have sc : stock (B z)=2^30*B z := shield_stock (by unfold B;omega) sh
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

theorem wallet (extra : ℕ → Prop) {z c : ℕ} (valid : Valid z c) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (B z) := by
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  have buy (fit : stock c<2^30*B z) (physical : c<2^30*B z) :
      cost extra c<cost extra (B z) := by
    rw [buyer]
    by_cases hit : Mark extra c
    · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount hit]
      exact physical.trans_le (Nat.le_mul_of_pos_left _ k)
    rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained hit]
    exact Nat.mul_lt_mul_of_pos_left fit k
  rcases valid with ⟨fl,five,nr,lt⟩|⟨sh,one,lt⟩
  · exact ⟨by omega,by omega,buy (by rw [RayFortyClass1841.floor_stock five nr fl];exact lt) lt⟩
  · have sc : stock c=2^30*c := shield_stock one sh
    exact ⟨by omega,by omega,buy
      (by rw [sc];exact Nat.mul_lt_mul_of_pos_left lt (by decide))
      (lt.trans_le (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem all_extra {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ) (below : Below (cost extra) P (B z)) : Q P (B z) := by
  apply RayQuarterGraphBook.all_z inv
  intro c valid
  obtain ⟨pos,one,lt⟩:=wallet extra valid
  exact below c pos one lt

theorem original_rank {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (B z)) : Q P (B z) :=
  all_extra inv Extra z below

theorem support (z : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (B z) → Q P (B z) :=
  fun _ inv => original_rank inv z

abbrev family (w : ℕ) := 27023769890578+21134460321792*(1841+4096*w)

theorem family_all {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (w : ℕ) (below : Below (cost extra) P (family w)) :
    Q P (family w) := by
  have parity : w%2=0 ∨ w%2=1 := by omega
  rcases parity with even|odd
  · have eq : family w=RaySiblingClass10033.family (w/2) := by
      unfold family RaySiblingClass10033.family
      omega
    rw [eq] at below ⊢
    exact RaySiblingClass10033.family_all inv extra _ below
  · have eq : family w=B (w/2) := by
      unfold family B
      omega
    rw [eq] at below ⊢
    exact all_extra inv extra _ below

theorem family_support (w : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (family w) → Q P (family w) :=
  fun _ inv => family_all inv Extra w

#print axioms family_all
#print axioms family_support
#print axioms buyer
#print axioms wallet
#print axioms all_extra
#print axioms original_rank
#print axioms support
end CollatzConjecture.RayQuarterClass5937
