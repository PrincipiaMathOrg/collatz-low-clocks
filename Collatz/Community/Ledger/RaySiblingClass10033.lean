import Collatz.Community.Ledger.RaySiblingBranch0
import Collatz.Community.Ledger.RaySiblingBranch1
import Collatz.Community.Ledger.RaySiblingBranch2
import Collatz.Community.Ledger.RaySiblingBranch3
import Collatz.Community.Ledger.RaySiblingBranch4
import Collatz.Community.Ledger.RaySiblingFareB
import Collatz.Community.Ledger.RayFortyClass1841

namespace CollatzConjecture.RaySiblingGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RaySiblingLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
theorem close {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (x : Need0 P H) (y : Need1 P H) : Result H (X P false) (X P true) 0 1 := by
  have a := build0 inv x
  have b := build1 inv y
  exact (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (Row314BinaryJoin.fork (r:=0) (p:=8) (Row314BinaryJoin.fork (r:=0) (p:=16) (go0of32 inv a b) (Row314BinaryJoin.fork (r:=16) (p:=32) (go16of64 inv a b) (go48of64 inv a b))) (go8of16 inv a b)) (Row314BinaryJoin.fork (r:=4) (p:=8) (Row314BinaryJoin.fork (r:=4) (p:=16) (Row314BinaryJoin.fork (r:=4) (p:=32) (go4of64 inv a b) (go36of64 inv a b)) (Row314BinaryJoin.fork (r:=20) (p:=32) (go20of64 inv a b) (Row314BinaryJoin.fork (r:=52) (p:=64) (go52of128 inv a b) (Row314BinaryJoin.fork (r:=116) (p:=128) (go116of256 inv a b) (go244of256 inv a b))))) (go12of16 inv a b))) (Row314BinaryJoin.fork (r:=2) (p:=4) (Row314BinaryJoin.fork (r:=2) (p:=8) (Row314BinaryJoin.fork (r:=2) (p:=16) (Row314BinaryJoin.fork (r:=2) (p:=32) (go2of64 inv a b) (Row314BinaryJoin.fork (r:=34) (p:=64) (go34of128 inv a b) (Row314BinaryJoin.fork (r:=98) (p:=128) (go98of256 inv a b) (Row314BinaryJoin.fork (r:=226) (p:=256) (go226of512 inv a b) (Row314BinaryJoin.fork (r:=482) (p:=512) (go482of1024 inv a b) (go994of1024 inv a b)))))) (Row314BinaryJoin.fork (r:=18) (p:=32) (Row314BinaryJoin.fork (r:=18) (p:=64) (go18of128 inv a b) (go82of128 inv a b)) (Row314BinaryJoin.fork (r:=50) (p:=64) (go50of128 inv a b) (go114of128 inv a b)))) (Row314BinaryJoin.fork (r:=10) (p:=16) (Row314BinaryJoin.fork (r:=10) (p:=32) (go10of64 inv a b) (go42of64 inv a b)) (go26of32 inv a b))) (Row314BinaryJoin.fork (r:=6) (p:=8) (Row314BinaryJoin.fork (r:=6) (p:=16) (go6of32 inv a b) (go22of32 inv a b)) (Row314BinaryJoin.fork (r:=14) (p:=16) (Row314BinaryJoin.fork (r:=14) (p:=32) (Row314BinaryJoin.fork (r:=14) (p:=64) (go14of128 inv a b) (go78of128 inv a b)) (go46of64 inv a b)) (Row314BinaryJoin.fork (r:=30) (p:=32) (Row314BinaryJoin.fork (r:=30) (p:=64) (Row314BinaryJoin.fork (r:=30) (p:=128) (go30of256 inv a b) (go158of256 inv a b)) (go94of128 inv a b)) (Row314BinaryJoin.fork (r:=62) (p:=64) (Row314BinaryJoin.fork (r:=62) (p:=128) (go62of256 inv a b) (go190of256 inv a b)) (go126of128 inv a b))))))) (Row314BinaryJoin.fork (r:=1) (p:=2) (Row314BinaryJoin.fork (r:=1) (p:=4) (Row314BinaryJoin.fork (r:=1) (p:=8) (Row314BinaryJoin.fork (r:=1) (p:=16) (Row314BinaryJoin.fork (r:=1) (p:=32) (go1of64 inv a b) (go33of64 inv a b)) (Row314BinaryJoin.fork (r:=17) (p:=32) (Row314BinaryJoin.fork (r:=17) (p:=64) (go17of128 inv a b) (Row314BinaryJoin.fork (r:=81) (p:=128) (Row314BinaryJoin.fork (r:=81) (p:=256) (go81of512 inv a b) (Row314BinaryJoin.fork (r:=337) (p:=512) (go337of1024 inv a b) (go849of1024 inv a b))) (go209of256 inv a b))) (Row314BinaryJoin.fork (r:=49) (p:=64) (Row314BinaryJoin.fork (r:=49) (p:=128) (go49of256 inv a b) (go177of256 inv a b)) (Row314BinaryJoin.fork (r:=113) (p:=128) (go113of256 inv a b) (Row314BinaryJoin.fork (r:=241) (p:=256) (go241of512 inv a b) (go497of512 inv a b)))))) (Row314BinaryJoin.fork (r:=9) (p:=16) (Row314BinaryJoin.fork (r:=9) (p:=32) (go9of64 inv a b) (Row314BinaryJoin.fork (r:=41) (p:=64) (go41of128 inv a b) (Row314BinaryJoin.fork (r:=105) (p:=128) (go105of256 inv a b) (go233of256 inv a b)))) (go25of32 inv a b))) (Row314BinaryJoin.fork (r:=5) (p:=8) (Row314BinaryJoin.fork (r:=5) (p:=16) (Row314BinaryJoin.fork (r:=5) (p:=32) (Row314BinaryJoin.fork (r:=5) (p:=64) (go5of128 inv a b) (Row314BinaryJoin.fork (r:=69) (p:=128) (Row314BinaryJoin.fork (r:=69) (p:=256) (go69of512 inv a b) (go325of512 inv a b)) (Row314BinaryJoin.fork (r:=197) (p:=256) (go197of512 inv a b) (go453of512 inv a b)))) (go37of64 inv a b)) (Row314BinaryJoin.fork (r:=21) (p:=32) (go21of64 inv a b) (go53of64 inv a b))) (Row314BinaryJoin.fork (r:=13) (p:=16) (go13of32 inv a b) (Row314BinaryJoin.fork (r:=29) (p:=32) (Row314BinaryJoin.fork (r:=29) (p:=64) (go29of128 inv a b) (go93of128 inv a b)) (Row314BinaryJoin.fork (r:=61) (p:=64) (go61of128 inv a b) (go125of128 inv a b)))))) (Row314BinaryJoin.fork (r:=3) (p:=4) (Row314BinaryJoin.fork (r:=3) (p:=8) (Row314BinaryJoin.fork (r:=3) (p:=16) (go3of32 inv a b) (Row314BinaryJoin.fork (r:=19) (p:=32) (go19of64 inv a b) (go51of64 inv a b))) (go11of16 inv a b)) (Row314BinaryJoin.fork (r:=7) (p:=8) (Row314BinaryJoin.fork (r:=7) (p:=16) (go7of32 inv a b) (Row314BinaryJoin.fork (r:=23) (p:=32) (go23of64 inv a b) (go55of64 inv a b))) (Row314BinaryJoin.fork (r:=15) (p:=16) (go15of32 inv a b) (go31of32 inv a b))))))
#print axioms close
end CollatzConjecture.RaySiblingGraphBook

namespace CollatzConjecture.RaySiblingGraphBook
open RaySiblingLabelGraph (B U X Need)
open RaySiblingTicket (Ready)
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
  · exact ⟨⟨⟨⟨⟨⟨⟨pay RaySiblingTicket.p1,
    ⟨pay RaySiblingTicket.p2,
    pay RaySiblingTicket.p3⟩⟩,
    ⟨pay RaySiblingTicket.p4,
    ⟨pay RaySiblingTicket.p5,
    pay RaySiblingTicket.p6⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p7,
    ⟨pay RaySiblingTicket.p8,
    pay RaySiblingTicket.p9⟩⟩,
    ⟨pay RaySiblingTicket.p10,
    ⟨pay RaySiblingTicket.p11,
    pay RaySiblingTicket.p12⟩⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p13,
    ⟨pay RaySiblingTicket.p14,
    pay RaySiblingTicket.p15⟩⟩,
    ⟨pay RaySiblingTicket.p16,
    ⟨pay RaySiblingTicket.p17,
    pay RaySiblingTicket.p18⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p19,
    ⟨pay RaySiblingTicket.p20,
    pay RaySiblingTicket.p21⟩⟩,
    ⟨⟨pay RaySiblingTicket.p22,
    pay RaySiblingTicket.p23⟩,
    ⟨pay RaySiblingTicket.p24,
    pay RaySiblingTicket.p25⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p26,
    ⟨pay RaySiblingTicket.p27,
    pay RaySiblingTicket.p28⟩⟩,
    ⟨pay RaySiblingTicket.p29,
    ⟨pay RaySiblingTicket.p30,
    pay RaySiblingTicket.p31⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p32,
    ⟨pay RaySiblingTicket.p33,
    pay RaySiblingTicket.p34⟩⟩,
    ⟨⟨pay RaySiblingTicket.p35,
    pay RaySiblingTicket.p36⟩,
    ⟨pay RaySiblingTicket.p37,
    pay RaySiblingTicket.p38⟩⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p39,
    ⟨pay RaySiblingTicket.p40,
    pay RaySiblingTicket.p41⟩⟩,
    ⟨pay RaySiblingTicket.p42,
    ⟨pay RaySiblingTicket.p43,
    pay RaySiblingTicket.p44⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p45,
    ⟨pay RaySiblingTicket.p46,
    pay RaySiblingTicket.p47⟩⟩,
    ⟨⟨pay RaySiblingTicket.p48,
    pay RaySiblingTicket.p49⟩,
    ⟨pay RaySiblingTicket.p50,
    pay RaySiblingTicket.p51⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RaySiblingTicket.p52,
    ⟨pay RaySiblingTicket.p53,
    pay RaySiblingTicket.p54⟩⟩,
    ⟨pay RaySiblingTicket.p55,
    ⟨pay RaySiblingTicket.p56,
    pay RaySiblingTicket.p57⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p58,
    ⟨pay RaySiblingTicket.p59,
    pay RaySiblingTicket.p60⟩⟩,
    ⟨⟨pay RaySiblingTicket.p61,
    pay RaySiblingTicket.p62⟩,
    ⟨pay RaySiblingTicket.p63,
    pay RaySiblingTicket.p64⟩⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p65,
    ⟨pay RaySiblingTicket.p66,
    pay RaySiblingTicket.p67⟩⟩,
    ⟨pay RaySiblingTicket.p68,
    ⟨pay RaySiblingTicket.p69,
    pay RaySiblingTicket.p70⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p71,
    ⟨pay RaySiblingTicket.p72,
    pay RaySiblingTicket.p73⟩⟩,
    ⟨⟨pay RaySiblingTicket.p74,
    pay RaySiblingTicket.p75⟩,
    ⟨pay RaySiblingTicket.p76,
    pay RaySiblingTicket.p77⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p78,
    ⟨pay RaySiblingTicket.p79,
    pay RaySiblingTicket.p80⟩⟩,
    ⟨pay RaySiblingTicket.p81,
    ⟨pay RaySiblingTicket.p82,
    pay RaySiblingTicket.p83⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p84,
    ⟨pay RaySiblingTicket.p85,
    pay RaySiblingTicket.p86⟩⟩,
    ⟨⟨pay RaySiblingTicket.p87,
    pay RaySiblingTicket.p88⟩,
    ⟨pay RaySiblingTicket.p89,
    pay RaySiblingTicket.p90⟩⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p91,
    ⟨pay RaySiblingTicket.p92,
    pay RaySiblingTicket.p93⟩⟩,
    ⟨pay RaySiblingTicket.p94,
    ⟨pay RaySiblingTicket.p95,
    pay RaySiblingTicket.p96⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p97,
    ⟨pay RaySiblingTicket.p98,
    pay RaySiblingTicket.p99⟩⟩,
    ⟨⟨pay RaySiblingTicket.p100,
    pay RaySiblingTicket.p101⟩,
    ⟨pay RaySiblingTicket.p102,
    pay RaySiblingTicket.p103⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨pay RaySiblingTicket.p104,
    ⟨pay RaySiblingTicket.p105,
    pay RaySiblingTicket.p106⟩⟩,
    ⟨pay RaySiblingTicket.p107,
    ⟨pay RaySiblingTicket.p108,
    pay RaySiblingTicket.p109⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p110,
    ⟨pay RaySiblingTicket.p111,
    pay RaySiblingTicket.p112⟩⟩,
    ⟨pay RaySiblingTicket.p113,
    ⟨pay RaySiblingTicket.p114,
    pay RaySiblingTicket.p115⟩⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p116,
    ⟨pay RaySiblingTicket.p117,
    pay RaySiblingTicket.p118⟩⟩,
    ⟨pay RaySiblingTicket.p119,
    ⟨pay RaySiblingTicket.p120,
    pay RaySiblingTicket.p121⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p122,
    ⟨pay RaySiblingTicket.p123,
    pay RaySiblingTicket.p124⟩⟩,
    ⟨⟨pay RaySiblingTicket.p125,
    pay RaySiblingTicket.p126⟩,
    ⟨pay RaySiblingTicket.p127,
    pay RaySiblingTicket.p128⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p129,
    ⟨pay RaySiblingTicket.p130,
    pay RaySiblingTicket.p131⟩⟩,
    ⟨pay RaySiblingTicket.p132,
    ⟨pay RaySiblingTicket.p133,
    pay RaySiblingTicket.p134⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p135,
    ⟨pay RaySiblingTicket.p136,
    pay RaySiblingTicket.p137⟩⟩,
    ⟨⟨pay RaySiblingTicket.p138,
    pay RaySiblingTicket.p139⟩,
    ⟨pay RaySiblingTicket.p140,
    pay RaySiblingTicket.p141⟩⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p142,
    ⟨pay RaySiblingTicket.p143,
    pay RaySiblingTicket.p144⟩⟩,
    ⟨pay RaySiblingTicket.p145,
    ⟨pay RaySiblingTicket.p146,
    pay RaySiblingTicket.p147⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p148,
    ⟨pay RaySiblingTicket.p149,
    pay RaySiblingTicket.p150⟩⟩,
    ⟨⟨pay RaySiblingTicket.p151,
    pay RaySiblingTicket.p152⟩,
    ⟨pay RaySiblingTicket.p153,
    pay RaySiblingTicket.p154⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RaySiblingTicket.p155,
    ⟨pay RaySiblingTicket.p156,
    pay RaySiblingTicket.p157⟩⟩,
    ⟨pay RaySiblingTicket.p158,
    ⟨pay RaySiblingTicket.p159,
    pay RaySiblingTicket.p160⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p161,
    ⟨pay RaySiblingTicket.p162,
    pay RaySiblingTicket.p163⟩⟩,
    ⟨⟨pay RaySiblingTicket.p164,
    pay RaySiblingTicket.p165⟩,
    ⟨pay RaySiblingTicket.p166,
    pay RaySiblingTicket.p167⟩⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p168,
    ⟨pay RaySiblingTicket.p169,
    pay RaySiblingTicket.p170⟩⟩,
    ⟨pay RaySiblingTicket.p171,
    ⟨pay RaySiblingTicket.p172,
    pay RaySiblingTicket.p173⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p174,
    ⟨pay RaySiblingTicket.p175,
    pay RaySiblingTicket.p176⟩⟩,
    ⟨⟨pay RaySiblingTicket.p177,
    pay RaySiblingTicket.p178⟩,
    ⟨pay RaySiblingTicket.p179,
    pay RaySiblingTicket.p180⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p181,
    ⟨pay RaySiblingTicket.p182,
    pay RaySiblingTicket.p183⟩⟩,
    ⟨pay RaySiblingTicket.p184,
    ⟨pay RaySiblingTicket.p185,
    pay RaySiblingTicket.p186⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p187,
    ⟨pay RaySiblingTicket.p188,
    pay RaySiblingTicket.p189⟩⟩,
    ⟨⟨pay RaySiblingTicket.p190,
    pay RaySiblingTicket.p191⟩,
    ⟨pay RaySiblingTicket.p192,
    pay RaySiblingTicket.p193⟩⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p194,
    ⟨pay RaySiblingTicket.p195,
    pay RaySiblingTicket.p196⟩⟩,
    ⟨pay RaySiblingTicket.p197,
    ⟨pay RaySiblingTicket.p198,
    pay RaySiblingTicket.p199⟩⟩⟩,
    ⟨⟨pay RaySiblingTicket.p200,
    ⟨pay RaySiblingTicket.p201,
    pay RaySiblingTicket.p202⟩⟩,
    ⟨⟨pay RaySiblingTicket.p203,
    pay RaySiblingTicket.p204⟩,
    ⟨pay RaySiblingTicket.p205,
    pay RaySiblingTicket.p206⟩⟩⟩⟩⟩⟩⟩⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨pay RaySiblingTicket.p208,
    pay RaySiblingTicket.p209⟩,
    ⟨pay RaySiblingTicket.p210,
    pay RaySiblingTicket.p211⟩⟩,
    ⟨⟨pay RaySiblingTicket.p212,
    pay RaySiblingTicket.p213⟩,
    ⟨pay RaySiblingTicket.p214,
    pay RaySiblingTicket.p215⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p216,
    pay RaySiblingTicket.p217⟩,
    ⟨pay RaySiblingTicket.p218,
    pay RaySiblingTicket.p219⟩⟩,
    ⟨⟨pay RaySiblingTicket.p220,
    pay RaySiblingTicket.p221⟩,
    ⟨pay RaySiblingTicket.p222,
    pay RaySiblingTicket.p223⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p224,
    pay RaySiblingTicket.p225⟩,
    ⟨pay RaySiblingTicket.p226,
    pay RaySiblingTicket.p227⟩⟩,
    ⟨⟨pay RaySiblingTicket.p228,
    pay RaySiblingTicket.p229⟩,
    ⟨pay RaySiblingTicket.p230,
    pay RaySiblingTicket.p231⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p232,
    pay RaySiblingTicket.p233⟩,
    ⟨pay RaySiblingTicket.p234,
    pay RaySiblingTicket.p235⟩⟩,
    ⟨⟨pay RaySiblingTicket.p236,
    pay RaySiblingTicket.p237⟩,
    ⟨pay RaySiblingTicket.p238,
    pay RaySiblingTicket.p239⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RaySiblingTicket.p240,
    pay RaySiblingTicket.p241⟩,
    ⟨pay RaySiblingTicket.p242,
    pay RaySiblingTicket.p243⟩⟩,
    ⟨⟨pay RaySiblingTicket.p244,
    pay RaySiblingTicket.p245⟩,
    ⟨pay RaySiblingTicket.p246,
    pay RaySiblingTicket.p247⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p248,
    pay RaySiblingTicket.p249⟩,
    ⟨pay RaySiblingTicket.p250,
    pay RaySiblingTicket.p251⟩⟩,
    ⟨⟨pay RaySiblingTicket.p252,
    pay RaySiblingTicket.p253⟩,
    ⟨pay RaySiblingTicket.p254,
    pay RaySiblingTicket.p255⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p256,
    pay RaySiblingTicket.p257⟩,
    ⟨pay RaySiblingTicket.p258,
    pay RaySiblingTicket.p259⟩⟩,
    ⟨⟨pay RaySiblingTicket.p260,
    pay RaySiblingTicket.p261⟩,
    ⟨pay RaySiblingTicket.p262,
    pay RaySiblingTicket.p263⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p264,
    pay RaySiblingTicket.p265⟩,
    ⟨pay RaySiblingTicket.p266,
    pay RaySiblingTicket.p267⟩⟩,
    ⟨⟨pay RaySiblingTicket.p268,
    pay RaySiblingTicket.p269⟩,
    ⟨pay RaySiblingTicket.p270,
    pay RaySiblingTicket.p271⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨pay RaySiblingTicket.p272,
    pay RaySiblingTicket.p273⟩,
    ⟨pay RaySiblingTicket.p274,
    pay RaySiblingTicket.p275⟩⟩,
    ⟨⟨pay RaySiblingTicket.p276,
    pay RaySiblingTicket.p277⟩,
    ⟨pay RaySiblingTicket.p278,
    pay RaySiblingTicket.p279⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p280,
    pay RaySiblingTicket.p281⟩,
    ⟨pay RaySiblingTicket.p282,
    pay RaySiblingTicket.p283⟩⟩,
    ⟨⟨pay RaySiblingTicket.p284,
    pay RaySiblingTicket.p285⟩,
    ⟨pay RaySiblingTicket.p286,
    pay RaySiblingTicket.p287⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p288,
    pay RaySiblingTicket.p289⟩,
    ⟨pay RaySiblingTicket.p290,
    pay RaySiblingTicket.p291⟩⟩,
    ⟨⟨pay RaySiblingTicket.p292,
    pay RaySiblingTicket.p293⟩,
    ⟨pay RaySiblingTicket.p294,
    pay RaySiblingTicket.p295⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p296,
    pay RaySiblingTicket.p297⟩,
    ⟨pay RaySiblingTicket.p298,
    pay RaySiblingTicket.p299⟩⟩,
    ⟨⟨pay RaySiblingTicket.p300,
    pay RaySiblingTicket.p301⟩,
    ⟨pay RaySiblingTicket.p302,
    pay RaySiblingTicket.p303⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RaySiblingTicket.p304,
    pay RaySiblingTicket.p305⟩,
    ⟨pay RaySiblingTicket.p306,
    pay RaySiblingTicket.p307⟩⟩,
    ⟨⟨pay RaySiblingTicket.p308,
    pay RaySiblingTicket.p309⟩,
    ⟨pay RaySiblingTicket.p310,
    pay RaySiblingTicket.p311⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p312,
    pay RaySiblingTicket.p313⟩,
    ⟨pay RaySiblingTicket.p314,
    pay RaySiblingTicket.p315⟩⟩,
    ⟨⟨pay RaySiblingTicket.p316,
    pay RaySiblingTicket.p317⟩,
    ⟨pay RaySiblingTicket.p318,
    pay RaySiblingTicket.p319⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p320,
    pay RaySiblingTicket.p321⟩,
    ⟨pay RaySiblingTicket.p322,
    pay RaySiblingTicket.p323⟩⟩,
    ⟨⟨pay RaySiblingTicket.p324,
    pay RaySiblingTicket.p325⟩,
    ⟨pay RaySiblingTicket.p326,
    pay RaySiblingTicket.p327⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p328,
    pay RaySiblingTicket.p329⟩,
    ⟨pay RaySiblingTicket.p330,
    pay RaySiblingTicket.p331⟩⟩,
    ⟨⟨pay RaySiblingTicket.p332,
    pay RaySiblingTicket.p333⟩,
    ⟨pay RaySiblingTicket.p334,
    pay RaySiblingTicket.p335⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨pay RaySiblingTicket.p336,
    pay RaySiblingTicket.p337⟩,
    ⟨pay RaySiblingTicket.p338,
    pay RaySiblingTicket.p339⟩⟩,
    ⟨⟨pay RaySiblingTicket.p340,
    pay RaySiblingTicket.p341⟩,
    ⟨pay RaySiblingTicket.p342,
    pay RaySiblingTicket.p343⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p344,
    pay RaySiblingTicket.p345⟩,
    ⟨pay RaySiblingTicket.p346,
    pay RaySiblingTicket.p347⟩⟩,
    ⟨⟨pay RaySiblingTicket.p348,
    pay RaySiblingTicket.p349⟩,
    ⟨pay RaySiblingTicket.p350,
    pay RaySiblingTicket.p351⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p352,
    pay RaySiblingTicket.p353⟩,
    ⟨pay RaySiblingTicket.p354,
    pay RaySiblingTicket.p355⟩⟩,
    ⟨⟨pay RaySiblingTicket.p356,
    pay RaySiblingTicket.p357⟩,
    ⟨pay RaySiblingTicket.p358,
    pay RaySiblingTicket.p359⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p360,
    pay RaySiblingTicket.p361⟩,
    ⟨pay RaySiblingTicket.p362,
    pay RaySiblingTicket.p363⟩⟩,
    ⟨⟨pay RaySiblingTicket.p364,
    pay RaySiblingTicket.p365⟩,
    ⟨pay RaySiblingTicket.p366,
    pay RaySiblingTicket.p367⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RaySiblingTicket.p368,
    pay RaySiblingTicket.p369⟩,
    ⟨pay RaySiblingTicket.p370,
    pay RaySiblingTicket.p371⟩⟩,
    ⟨⟨pay RaySiblingTicket.p372,
    pay RaySiblingTicket.p373⟩,
    ⟨pay RaySiblingTicket.p374,
    pay RaySiblingTicket.p375⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p376,
    pay RaySiblingTicket.p377⟩,
    ⟨pay RaySiblingTicket.p378,
    pay RaySiblingTicket.p379⟩⟩,
    ⟨⟨pay RaySiblingTicket.p380,
    pay RaySiblingTicket.p381⟩,
    ⟨pay RaySiblingTicket.p382,
    pay RaySiblingTicket.p383⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p384,
    pay RaySiblingTicket.p385⟩,
    ⟨pay RaySiblingTicket.p386,
    pay RaySiblingTicket.p387⟩⟩,
    ⟨⟨pay RaySiblingTicket.p388,
    pay RaySiblingTicket.p389⟩,
    ⟨pay RaySiblingTicket.p390,
    pay RaySiblingTicket.p391⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p392,
    pay RaySiblingTicket.p393⟩,
    ⟨pay RaySiblingTicket.p394,
    pay RaySiblingTicket.p395⟩⟩,
    ⟨⟨pay RaySiblingTicket.p396,
    pay RaySiblingTicket.p397⟩,
    ⟨pay RaySiblingTicket.p398,
    pay RaySiblingTicket.p399⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨pay RaySiblingTicket.p400,
    pay RaySiblingTicket.p401⟩,
    ⟨pay RaySiblingTicket.p402,
    pay RaySiblingTicket.p403⟩⟩,
    ⟨⟨pay RaySiblingTicket.p404,
    pay RaySiblingTicket.p405⟩,
    ⟨pay RaySiblingTicket.p406,
    pay RaySiblingTicket.p407⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p408,
    pay RaySiblingTicket.p409⟩,
    ⟨pay RaySiblingTicket.p410,
    pay RaySiblingTicket.p411⟩⟩,
    ⟨⟨pay RaySiblingTicket.p412,
    pay RaySiblingTicket.p413⟩,
    ⟨pay RaySiblingTicket.p414,
    pay RaySiblingTicket.p415⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p416,
    pay RaySiblingTicket.p417⟩,
    ⟨pay RaySiblingTicket.p418,
    pay RaySiblingTicket.p419⟩⟩,
    ⟨⟨pay RaySiblingTicket.p420,
    pay RaySiblingTicket.p421⟩,
    ⟨pay RaySiblingTicket.p422,
    pay RaySiblingTicket.p423⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p424,
    pay RaySiblingTicket.p425⟩,
    ⟨pay RaySiblingTicket.p426,
    pay RaySiblingTicket.p427⟩⟩,
    ⟨⟨pay RaySiblingTicket.p428,
    pay RaySiblingTicket.p429⟩,
    ⟨pay RaySiblingTicket.p430,
    pay RaySiblingTicket.p431⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RaySiblingTicket.p432,
    pay RaySiblingTicket.p433⟩,
    ⟨pay RaySiblingTicket.p434,
    pay RaySiblingTicket.p435⟩⟩,
    ⟨⟨pay RaySiblingTicket.p436,
    pay RaySiblingTicket.p437⟩,
    ⟨pay RaySiblingTicket.p438,
    pay RaySiblingTicket.p439⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p440,
    pay RaySiblingTicket.p441⟩,
    ⟨pay RaySiblingTicket.p442,
    pay RaySiblingTicket.p443⟩⟩,
    ⟨⟨pay RaySiblingTicket.p444,
    pay RaySiblingTicket.p445⟩,
    ⟨pay RaySiblingTicket.p446,
    pay RaySiblingTicket.p447⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RaySiblingTicket.p448,
    pay RaySiblingTicket.p449⟩,
    ⟨pay RaySiblingTicket.p450,
    pay RaySiblingTicket.p451⟩⟩,
    ⟨⟨pay RaySiblingTicket.p452,
    pay RaySiblingTicket.p453⟩,
    ⟨pay RaySiblingTicket.p454,
    pay RaySiblingTicket.p455⟩⟩⟩,
    ⟨⟨⟨pay RaySiblingTicket.p456,
    pay RaySiblingTicket.p457⟩,
    ⟨pay RaySiblingTicket.p458,
    pay RaySiblingTicket.p459⟩⟩,
    ⟨⟨pay RaySiblingTicket.p460,
    pay RaySiblingTicket.p461⟩,
    ⟨pay RaySiblingTicket.p462,
    pay RaySiblingTicket.p463⟩⟩⟩⟩⟩⟩⟩⟩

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
end CollatzConjecture.RaySiblingGraphBook

namespace CollatzConjecture.RaySiblingClass10033
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open RaySiblingLabelGraph (B)
open RaySiblingGraphBook (Valid)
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
abbrev t (z : ℕ) := 10033+16384*z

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
  apply RaySiblingGraphBook.all_z inv
  intro c valid
  obtain ⟨pos,one,lt⟩:=wallet extra valid
  exact below c pos one lt

theorem original_rank {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (B z)) : Q P (B z) :=
  all_extra inv Extra z below

theorem support (z : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (B z) → Q P (B z) :=
  fun _ inv => original_rank inv z

abbrev family (w : ℕ) := 27023769890578+21134460321792*(1841+8192*w)

theorem family_all {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (w : ℕ) (below : Below (cost extra) P (family w)) :
    Q P (family w) := by
  have parity : w%2=0 ∨ w%2=1 := by omega
  rcases parity with even|odd
  · have eq : family w=RayFortyLabelGraph.B (w/2) := by
      unfold family RayFortyLabelGraph.B
      omega
    rw [eq] at below ⊢
    exact RayFortyClass1841.all_extra inv extra _ below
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
end CollatzConjecture.RaySiblingClass10033
