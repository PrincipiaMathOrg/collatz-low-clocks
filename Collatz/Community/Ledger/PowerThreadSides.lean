import Collatz.Community.Ledger.PowerThreadUnwind
/-!
# A ternary cover with a shared book of eligible helpers

Numbers only select candidate routes. The kernel checks each selected route
at its actual outer buyer and on the entire parameter progression.
-/
namespace CollatzConjecture.PowerThreadProof
open ThreeHeightSixGateCertificates (Form value)
open PowerThreadTernary (Token sub sub_value Covered Route)
open PowerThreadNeighbours (Good Holds split leaf)

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

abbrev Book := ℕ → Token

/-- Use the same parameter for a gate and its owner. -/
def useAt (t : Token) (w : Form) (back : Bool) (k : ℕ) : Token := by
  refine ⟨⟨sub t.hop.form w,back,k,k⟩,?_⟩
  intro n
  change Row314StratifiedPrice.Floor _ (value (sub _ _) n)
  rw [sub_value]
  exact t.duty _

def item (book : Book) (w : ℕ) : Token :=
  let id:=w%16384
  let k:=(w/2^14)%128
  let rev:=(w/2^21)%2
  let f:=(w/2^22)%128
  let g:=(w/2^29)%64
  let u:=w/2^35
  useAt (book id) ⟨u,2^f*3^g⟩ (rev==1) k

def unpack (book : Book) : ℕ → ℕ → List Token
  | 0, _ => []
  | n+1, y => if y=0 then [] else item book (y%2^116) :: unpack book n (y/2^116)

inductive Tree where
  | path (code : ℕ)
  | three (x y z : Tree)

def check (book : Book) (b : Form) (k limit : ℕ) : ℕ → ℕ → Tree → Bool
  | r,m,.path y =>
      let source:=sub b ⟨r,m⟩
      decide (0< source.slope ∧ Route source k k (unpack book limit y))
  | r,m,.three x y z =>
      check book b k limit r (3*m) x &&
      check book b k limit (r+m) (3*m) y &&
      check book b k limit (r+2*m) (3*m) z

variable {f : Form} {book : Book} {k limit r m : ℕ}

theorem checked (good : Good f) (tree : Tree)
    (ok : check book f k limit r m tree=true) : Holds f r m := by
  induction tree generalizing r m with
  | path code =>
    simp only [check,decide_eq_true_eq] at ok
    exact leaf good ok.1 ok.2
  | three x y z xh yh zh =>
    simp only [check,Bool.and_eq_true] at ok
    exact split (xh ok.1.1) (yh ok.1.2) (zh ok.2)

/-- The range test is separated so each chunk can be checked once. -/
theorem part (good : Good f) (book : Book) (tree : Tree)
    (ok : check book f 32 64 r m tree=true) :
    Holds f r m := checked good tree ok


/-- The checked predicate can be used below any coarser branch. -/
theorem refineLine (h : Holds f r m) (i s : ℕ) :
    Holds f (r+m*i) (m*s) := by
  intro n
  rw [show r+m*i+m*s*n=r+m*(i+s*n) by ring]
  exact h _

/-- All representatives of a checked progression are joined at the
original price. -/
theorem paid (good : Good f) (tree : Tree)
    (ok : check book f k limit r m tree=true) (u : ℕ)
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Row314CommonRank.Below Row314ResidualBuyerRank.rank P (value f (r+m*u)) →
      ThreeLowPairRank.Q P (value f (r+m*u)) :=
  PowerThreadTernary.use_covered (checked good tree ok u) inv

#print axioms checked
#print axioms part
#print axioms refineLine
#print axioms paid
end CollatzConjecture.PowerThreadProof

namespace CollatzConjecture.PowerThreadSides
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open PowerThreadTernary (Token joint paired Covered)
open PowerThreadNeighbours (Holds Good split leaf lifted direct)
open PowerThreadUnwind (virtualGate)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 4096
open PowerThreadProof (Tree part)

def B : Form := ⟨8481923924050,9393093476352⟩

theorem good : Good B := fun t =>
  ⟨by unfold value B;dsimp;omega,PowerThreadMask.unmarked Extra (by unfold value B;dsimp;omega)⟩

theorem center : Holds B 373 729 := by
  intro t
  rw [show value B (373+729*t)=value PowerThreadUnwind.B t by
    unfold B PowerThreadUnwind.B value;dsimp;omega]
  exact PowerThreadUnwind.covered _

private def a0 : Token := joint .b4608_1202Path 21 (by decide) ⟨5042746162,19327352832⟩ false 0 (by decide +kernel)
private def a1 : Token := joint .b4608_1202Path 3 (by decide) ⟨2521372978,9663676416⟩ false 0 (by decide +kernel)
private def a2 : Token := joint .b41472_22194Path 0 (by decide) ⟨161613874,301989888⟩ false 0 (by decide +kernel)
private def a3 : Token := joint .b41472_41138Path 3 (by decide) ⟨76687321906,77309411328⟩ false 0 (by decide +kernel)
private def a4 : Token := joint .b124416_44722Path 7 (by decide) ⟨13894730290,38654705664⟩ false 0 (by decide +kernel)
private def a5 : Token := joint .b124416_6322Path 7 (by decide) ⟨636422369842,12524124635136⟩ false 0 (by decide +kernel)
private def a6 : Token := joint .b124416_6322Path 6 (by decide) ⟨106070395186,2087354105856⟩ false 0 (by decide +kernel)
private def a7 : Token := joint .b124416_6322Path 10 (by decide) ⟨15714127666,309237645312⟩ false 0 (by decide +kernel)
private def a8 : Token := joint .b124416_6322Path 0 (by decide) ⟨736600114,14495514624⟩ false 0 (by decide +kernel)
private def a9 : Token := joint .b124416_6322Path 19 (by decide) ⟨414337330,8153726976⟩ false 0 (by decide +kernel)
private def a10 : Token := joint .b124416_6322Path 18 (by decide) ⟨47142381106,927712935936⟩ false 0 (by decide +kernel)
private def a11 : Token := joint .b124416_6322Path 16 (by decide) ⟨3928531762,77309411328⟩ false 0 (by decide +kernel)
private def a12 : Token := joint .b41472_28338Path 0 (by decide) ⟨412706098,603979776⟩ false 0 (by decide +kernel)
private def a13 : Token := joint .b41472_12772Path 0 (by decide) ⟨372019762,1207959552⟩ false 0 (by decide +kernel)
private def a14 : Token := paired .of729_220 3 (by decide) ⟨285,1024⟩ .of243_157 1 (by decide) false 0 (by decide +kernel)
private def a15 : Token := joint .b41472_28338Path 4 (by decide) ⟨825412402,1207959552⟩ false 0 (by decide +kernel)
private def a16 : Token := joint .b124416_42162Path 12 (by decide) ⟨314384785714,927712935936⟩ false 0 (by decide +kernel)
private def a17 : Token := joint .b13824_11442Path 10 (by decide) ⟨143977254706,173946175488⟩ false 0 (by decide +kernel)
private def a18 : Token := joint .b13824_11442Path 11 (by decide) ⟨47992418866,57982058496⟩ false 0 (by decide +kernel)
private def a19 : Token := joint .b13824_11442Path 12 (by decide) ⟨3999368242,4831838208⟩ false 0 (by decide +kernel)
private def a20 : Token := joint .b41472_23140Path 0 (by decide) ⟨674009650,1207959552⟩ false 0 (by decide +kernel)
private def a21 : Token := joint .b41472_37042Path 0 (by decide) ⟨269733682,301989888⟩ false 0 (by decide +kernel)
private def a22 : Token := joint .b41472_40420Path 0 (by decide) ⟨37674436402,38654705664⟩ false 0 (by decide +kernel)
private def a23 : Token := paired .of729_220 0 (by decide) ⟨60,128⟩ .of81_64 0 (by decide) false 0 (by decide +kernel)
private def a24 : Token := joint .b41472_15538Path 16 (by decide) ⟨28965468466,77309411328⟩ false 0 (by decide +kernel)
private def a25 : Token := joint .b41472_33508Path 0 (by decide) ⟨975999538,1207959552⟩ false 0 (by decide +kernel)
private def a26 : Token := paired .of729_76 15 (by decide) ⟨84,256⟩ .of81_28 0 (by decide) false 0 (by decide +kernel)
private def a27 : Token := paired .of729_76 0 (by decide) ⟨84,256⟩ .of81_28 0 (by decide) false 0 (by decide +kernel)
private def a28 : Token := paired .of729_600 0 (by decide) ⟨97,128⟩ .of81_73 0 (by decide) false 0 (by decide +kernel)
private def a29 : Token := joint .b41472_16050Path 2 (by decide) ⟨179519390002,463856467968⟩ false 0 (by decide +kernel)
private def a30 : Token := joint .b41472_16050Path 1 (by decide) ⟨119679593266,309237645312⟩ false 0 (by decide +kernel)
private def a31 : Token := joint .b41472_19684Path 0 (by decide) ⟨18347083570,38654705664⟩ false 0 (by decide +kernel)
private def a32 : Token := joint .b41472_19684Path 1 (by decide) ⟨34830791218,73383542784⟩ false 0 (by decide +kernel)
private def a33 : Token := joint .b124416_60594Path 0 (by decide) ⟨294156082,603979776⟩ false 0 (by decide +kernel)
private def a34 : Token := paired .of729_90 0 (by decide) ⟨3790,8192⟩ .of729_269 0 (by decide) false 0 (by decide +kernel)
private def a35 : Token := paired .of729_114 0 (by decide) ⟨54,128⟩ .of81_73 0 (by decide) false 0 (by decide +kernel)
private def a36 : Token := joint .b41472_31204Path 9 (by decide) ⟨1047042118450,1391569403904⟩ false 0 (by decide +kernel)
private def a37 : Token := joint .b41472_31204Path 8 (by decide) ⟨698028078898,927712935936⟩ false 0 (by decide +kernel)
private def a38 : Token := joint .b41472_9316Path 3 (by decide) ⟨104200888114,463856467968⟩ false 0 (by decide +kernel)
private def a39 : Token := joint .b41472_9316Path 4 (by decide) ⟨29306499634,130459631616⟩ false 0 (by decide +kernel)
private def a40 : Token := joint .b41472_10468Path 0 (by decide) ⟨152455474,603979776⟩ false 0 (by decide +kernel)
private def a41 : Token := paired .of729_90 0 (by decide) ⟨150,256⟩ .of81_28 0 (by decide) false 0 (by decide +kernel)
private def a42 : Token := paired .of729_220 3 (by decide) ⟨104684,131072⟩ .of729_176 0 (by decide) false 0 (by decide +kernel)
private def a43 : Token := paired .of729_220 0 (by decide) ⟨104684,131072⟩ .of729_176 0 (by decide) false 0 (by decide +kernel)
private def a44 : Token := paired .of729_220 0 (by decide) ⟨18363,32768⟩ .of729_135 0 (by decide) false 0 (by decide +kernel)
private def a45 : Token := paired .of729_357 0 (by decide) ⟨1005,1024⟩ .of243_130 7 (by decide) false 0 (by decide +kernel)
private def a46 : Token := lifted ⟨5269,12288⟩ .of243_104 12 (by decide) false 0 (by decide +kernel)
private def a47 : Token := paired .of729_212 0 (by decide) ⟨631,2048⟩ .of243_189 24 (by decide) false 0 (by decide +kernel)
private def a48 : Token := paired .of729_220 0 (by decide) ⟨12278,16384⟩ .of243_88 17 (by decide) false 0 (by decide +kernel)
private def a49 : Token := joint .b41472_17586Path 5 (by decide) ⟨157537091890,371504185344⟩ false 0 (by decide +kernel)
private def a50 : Token := joint .b41472_17586Path 7 (by decide) ⟨11669414194,27518828544⟩ false 0 (by decide +kernel)
private def a51 : Token := joint .b41472_17586Path 8 (by decide) ⟨16391605042,38654705664⟩ false 0 (by decide +kernel)
private def a52 : Token := joint .b41472_100Path 0 (by decide) ⟨1460530,603979776⟩ false 0 (by decide +kernel)
private def a53 : Token := joint .b41472_100Path 5 (by decide) ⟨93473074,38654705664⟩ false 0 (by decide +kernel)
private def a54 : Token := paired .of729_76 0 (by decide) ⟨76,128⟩ .of81_64 0 (by decide) false 0 (by decide +kernel)
private def a55 : Token := joint .b41472_13490Path 3 (by decide) ⟨100590856498,309237645312⟩ false 0 (by decide +kernel)
private def a56 : Token := paired .of729_13 8 (by decide) ⟨63,64⟩ .of243_0 12 (by decide) false 0 (by decide +kernel)
private def a57 : Token := joint .b4608_1202Path 2 (by decide) ⟨797778226,3057647616⟩ false 0 (by decide +kernel)
private def a58 : Token := joint .b124416_27314Path 2 (by decide) ⟨33945011506,154618822656⟩ false 0 (by decide +kernel)
private def a59 : Token := joint .b124416_27314Path 1 (by decide) ⟨21480827698,97844723712⟩ false 0 (by decide +kernel)
private def a60 : Token := paired .of729_212 0 (by decide) ⟨28182,32768⟩ .of243_0 10 (by decide) false 0 (by decide +kernel)
private def a61 : Token := paired .of729_212 0 (by decide) ⟨140,256⟩ .of81_28 0 (by decide) false 0 (by decide +kernel)
private def a62 : Token := joint .b124416_23730Path 0 (by decide) ⟨1843185970,9663676416⟩ false 0 (by decide +kernel)
private def a63 : Token := paired .of729_220 0 (by decide) ⟨68,256⟩ .of81_28 0 (by decide) false 0 (by decide +kernel)
private def a64 : Token := paired .of729_90 0 (by decide) ⟨42,64⟩ .of729_491 12 (by decide) false 0 (by decide +kernel)
private def a65 : Token := paired .of729_256 0 (by decide) ⟨3896,8192⟩ .of243_130 8 (by decide) false 0 (by decide +kernel)
private def a66 : Token := paired .of243_123 9 (by decide) ⟨436,1024⟩ .of243_130 7 (by decide) false 0 (by decide +kernel)
private def a67 : Token := paired .of243_123 13 (by decide) ⟨436,1024⟩ .of243_130 7 (by decide) false 0 (by decide +kernel)
private def a68 : Token := paired .of729_357 0 (by decide) ⟨12,128⟩ .of81_73 0 (by decide) false 0 (by decide +kernel)
private def a69 : Token := paired .of729_600 0 (by decide) ⟨968,2048⟩ .of243_77 14 (by decide) false 0 (by decide +kernel)
private def a70 : Token := paired .of729_87 0 (by decide) ⟨6093,8192⟩ .of81_25 0 (by decide) false 0 (by decide +kernel)
private def a71 : Token := joint .b41472_9394Path 4 (by decide) ⟨6233596210,27518828544⟩ false 0 (by decide +kernel)
private def a72 : Token := direct ⟨31129325362,19327352832⟩ (fun t => .gate0 t) ⟨0,1⟩ false 0
private def a73 : Token := joint .b4608_2738Path 1 (by decide) ⟨4845318706,8153726976⟩ false 0 (by decide +kernel)
private def a74 : Token := joint .b41472_2404Path 0 (by decide) ⟨70029874,1207959552⟩ false 0 (by decide +kernel)
private def a75 : Token := joint .b124416_33970Path 3 (by decide) ⟨21108399922,77309411328⟩ false 0 (by decide +kernel)
private def a76 : Token := joint .b124416_33970Path 2 (by decide) ⟨22541050162,82556485632⟩ false 0 (by decide +kernel)
private def a77 : Token := paired .of729_548 0 (by decide) ⟨188,256⟩ .of81_28 0 (by decide) false 0 (by decide +kernel)
private def a78 : Token := paired .of729_413 0 (by decide) ⟨1492,8192⟩ .of243_184 13 (by decide) false 0 (by decide +kernel)
private def a79 : Token := joint .b41472_31204Path 18 (by decide) ⟨98160194098,130459631616⟩ false 0 (by decide +kernel)
private def a80 : Token := joint .b41472_31204Path 13 (by decide) ⟨1766883501874,2348273369088⟩ false 0 (by decide +kernel)
private def a81 : Token := joint .b13824_178Path 1 (by decide) ⟨249260338,19327352832⟩ false 0 (by decide +kernel)
private def a82 : Token := joint .b41472_100Path 2 (by decide) ⟨747792946,309237645312⟩ false 0 (by decide +kernel)
private def a83 : Token := joint .b124416_42162Path 0 (by decide) ⟨9824523058,28991029248⟩ false 0 (by decide +kernel)
private def a84 : Token := paired .of729_76 0 (by decide) ⟨50,4096⟩ .of243_23 0 (by decide) false 0 (by decide +kernel)
private def a85 : Token := paired .of729_76 0 (by decide) ⟨2700,8192⟩ .of729_269 0 (by decide) false 0 (by decide +kernel)
private def a86 : Token := joint .b124416_75954Path 1 (by decide) ⟨2949771826,4831838208⟩ false 0 (by decide +kernel)
private def a87 : Token := joint .b124416_115378Path 1 (by decide) ⟨143387140402,154618822656⟩ false 0 (by decide +kernel)
private def a88 : Token := joint .b41472_10468Path 6 (by decide) ⟨9757149490,38654705664⟩ false 0 (by decide +kernel)
private def a89 : Token := paired .of729_13 0 (by decide) ⟨63,64⟩ .of243_0 12 (by decide) false 0 (by decide +kernel)
private def a90 : Token := joint .b4608_1202Path 1 (by decide) ⟨80683943986,309237645312⟩ false 0 (by decide +kernel)
private def a91 : Token := joint .b4608_1202Path 14 (by decide) ⟨3782059570,14495514624⟩ false 0 (by decide +kernel)
private def a92 : Token := joint .b4608_1202Path 19 (by decide) ⟨242051816242,927712935936⟩ false 0 (by decide +kernel)
private def a93 : Token := joint .b41472_28338Path 3 (by decide) ⟨178289079346,260919263232⟩ false 0 (by decide +kernel)
private def a94 : Token := joint .b124416_106674Path 4 (by decide) ⟨33142546738,38654705664⟩ false 0 (by decide +kernel)
private def a95 : Token := paired .of729_76 0 (by decide) ⟨5182,16384⟩ .of729_452 0 (by decide) false 0 (by decide +kernel)
private def a96 : Token := joint .b41472_18610Path 0 (by decide) ⟨152455474,339738624⟩ false 0 (by decide +kernel)
private def a97 : Token := joint .b124416_32946Path 3 (by decide) ⟨20472108850,77309411328⟩ false 0 (by decide +kernel)
private def a98 : Token := paired .of729_170 0 (by decide) ⟨15896438,16777216⟩ .of729_531 3 (by decide) false 0 (by decide +kernel)
private def a99 : Token := joint .b41472_15538Path 0 (by decide) ⟨5431025458,14495514624⟩ false 0 (by decide +kernel)
private def a100 : Token := joint .b124416_37554Path 0 (by decide) ⟨729231922,2415919104⟩ false 0 (by decide +kernel)
private def a101 : Token := paired .of729_212 0 (by decide) ⟨113268,131072⟩ .of243_239 1 (by decide) false 0 (by decide +kernel)
private def a102 : Token := paired .of729_131 5 (by decide) ⟨6,16⟩ .of81_28 1 (by decide) false 0 (by decide +kernel)
private def a103 : Token := paired .of729_131 0 (by decide) ⟨6,16⟩ .of81_28 1 (by decide) false 0 (by decide +kernel)
private def a104 : Token := joint .b41472_31204Path 0 (by decide) ⟨454445362,603979776⟩ false 0 (by decide +kernel)
private def a105 : Token := paired .of729_220 3 (by decide) ⟨2667,8192⟩ .of729_328 0 (by decide) false 0 (by decide +kernel)
private def a106 : Token := paired .of729_87 0 (by decide) ⟨73,128⟩ .of81_73 0 (by decide) false 0 (by decide +kernel)
private def a107 : Token := joint .b41472_40420Path 6 (by decide) ⟨47681708338,48922361856⟩ false 0 (by decide +kernel)
private def a108 : Token := joint .b13824_178Path 5 (by decide) ⟨498520882,38654705664⟩ false 0 (by decide +kernel)
private def a109 : Token := joint .b41472_17074Path 4 (by decide) ⟨63657547570,154618822656⟩ false 0 (by decide +kernel)
private def a110 : Token := joint .b41472_29874Path 3 (by decide) ⟨23494095154,32614907904⟩ false 0 (by decide +kernel)
private def a111 : Token := paired .of729_76 15 (by decide) ⟨76,128⟩ .of81_64 0 (by decide) false 0 (by decide +kernel)
private def a112 : Token := joint .b41472_29874Path 0 (by decide) ⟨27844853554,38654705664⟩ false 0 (by decide +kernel)
private def a113 : Token := joint .b41472_34660Path 0 (by decide) ⟨129222917938,154618822656⟩ false 0 (by decide +kernel)
private def a114 : Token := joint .b41472_35506Path 9 (by decide) ⟨264754049842,309237645312⟩ false 0 (by decide +kernel)
private def a115 : Token := joint .b41472_19684Path 2 (by decide) ⟨23220527410,48922361856⟩ false 0 (by decide +kernel)
private def a116 : Token := joint .b41472_30052Path 0 (by decide) ⟨28010759986,38654705664⟩ false 0 (by decide +kernel)
private def a117 : Token := paired .of729_413 0 (by decide) ⟨1720,8192⟩ .of243_27 0 (by decide) false 0 (by decide +kernel)
private def a118 : Token := paired .of729_656 0 (by decide) ⟨7181,8192⟩ .of243_27 0 (by decide) false 0 (by decide +kernel)
private def a119 : Token := paired .of729_67 0 (by decide) ⟨311,2048⟩ .of243_22 0 (by decide) false 0 (by decide +kernel)
private def a120 : Token := paired .of729_256 17 (by decide) ⟨20,64⟩ .of243_0 12 (by decide) false 0 (by decide +kernel)
private def a121 : Token := lifted ⟨72737,73728⟩ .of729_719 18 (by decide) false 0 (by decide +kernel)
private def a122 : Token := joint .b41472_29874Path 4 (by decide) ⟨66903107122,92876046336⟩ false 0 (by decide +kernel)
private def a123 : Token := paired .of729_90 0 (by decide) ⟨8418,16384⟩ .of243_147 0 (by decide) false 0 (by decide +kernel)
private def a124 : Token := joint .b124416_6322Path 4 (by decide) ⟨8839201330,173946175488⟩ false 0 (by decide +kernel)
private def a125 : Token := joint .b4608_2738Path 2 (by decide) ⟨137822402098,231928233984⟩ false 0 (by decide +kernel)
private def a126 : Token := paired .of729_548 0 (by decide) ⟨394852,524288⟩ .of729_2 7 (by decide) false 0 (by decide +kernel)
private def a127 : Token := paired .of729_76 0 (by decide) ⟨45,1024⟩ .of243_157 1 (by decide) false 0 (by decide +kernel)
private def a128 : Token := paired .of729_170 0 (by decide) ⟨7678,8192⟩ .of729_269 0 (by decide) false 0 (by decide +kernel)
private def a129 : Token := paired .of729_548 0 (by decide) ⟨26204,32768⟩ .of243_189 25 (by decide) false 0 (by decide +kernel)
private def a130 : Token := joint .b41472_23218Path 9 (by decide) ⟨43282019890,77309411328⟩ false 0 (by decide +kernel)
private def a131 : Token := joint .b41472_31204Path 3 (by decide) ⟨10906688818,14495514624⟩ false 0 (by decide +kernel)
private def a132 : Token := paired .of729_170 0 (by decide) ⟨4450,8192⟩ .of243_27 0 (by decide) false 0 (by decide +kernel)
private def a133 : Token := joint .b124416_32946Path 2 (by decide) ⟨10236054322,38654705664⟩ false 0 (by decide +kernel)
private def a134 : Token := joint .b41472_21682Path 10 (by decide) ⟨631542322,1207959552⟩ false 0 (by decide +kernel)
private def a135 : Token := paired .of729_220 0 (by decide) ⟨13098,16384⟩ .of243_206 0 (by decide) false 0 (by decide +kernel)
private def a136 : Token := paired .of729_90 0 (by decide) ⟨1140,4096⟩ .of243_23 0 (by decide) false 0 (by decide +kernel)
private def a137 : Token := joint .b41472_40420Path 1 (by decide) ⟨71522562610,73383542784⟩ false 0 (by decide +kernel)
private def a138 : Token := joint .b41472_15538Path 9 (by decide) ⟨260689217842,695784701952⟩ false 0 (by decide +kernel)
private def a139 : Token := paired .of729_600 0 (by decide) ⟨105,256⟩ .of81_28 0 (by decide) false 0 (by decide +kernel)
private def a140 : Token := paired .of729_170 0 (by decide) ⟨198,256⟩ .of81_28 0 (by decide) false 0 (by decide +kernel)
private def a141 : Token := paired .of729_220 0 (by decide) ⟨1398,2048⟩ .of243_22 0 (by decide) false 0 (by decide +kernel)
private def a142 : Token := paired .of729_87 0 (by decide) ⟨2632,4096⟩ .of729_155 10 (by decide) false 0 (by decide +kernel)
private def a143 : Token := paired .of729_90 0 (by decide) ⟨14506,16384⟩ .of27_13 23 (by decide) false 0 (by decide +kernel)
private def a144 : Token := joint .b13824_4274Path 1 (by decide) ⟨7563227698,24461180928⟩ false 0 (by decide +kernel)
private def a145 : Token := joint .b13824_4274Path 8 (by decide) ⟨1493970994,4831838208⟩ false 0 (by decide +kernel)
private def a146 : Token := paired .of729_90 0 (by decide) ⟨1327978,8388608⟩ .of2187_888 0 (by decide) false 0 (by decide +kernel)
private def a147 : Token := joint .b4608_2738Path 5 (by decide) ⟨11485200178,19327352832⟩ false 0 (by decide +kernel)
private def a148 : Token := paired .of729_67 0 (by decide) ⟨13902,65536⟩ .of729_476 0 (by decide) false 0 (by decide +kernel)
private def a149 : Token := joint .b41472_30052Path 1 (by decide) ⟨378145260082,521838526464⟩ false 0 (by decide +kernel)
private def a150 : Token := paired .of729_259 0 (by decide) ⟨61,128⟩ .of81_37 0 (by decide) false 0 (by decide +kernel)
private def a151 : Token := paired .of729_259 4 (by decide) ⟨61,128⟩ .of81_37 0 (by decide) false 0 (by decide +kernel)
private def a152 : Token := paired .of729_114 0 (by decide) ⟨8054,8192⟩ .of243_157 2 (by decide) false 0 (by decide +kernel)
private def a153 : Token := joint .b124416_20146Path 1 (by decide) ⟨6259232818,38654705664⟩ false 0 (by decide +kernel)
private def a154 : Token := paired .of729_357 0 (by decide) ⟨5324,8192⟩ .of243_157 2 (by decide) false 0 (by decide +kernel)
private def a155 : Token := joint .b124416_31410Path 10 (by decide) ⟨19517672242,77309411328⟩ false 0 (by decide +kernel)

def book (n : ℕ) : Token :=
  if n < 78 then
    if n < 39 then
      if n < 19 then
        if n < 9 then
          if n < 4 then
            if n < 2 then
              if n < 1 then
                a0
              else
                a1
            else
              if n < 3 then
                a2
              else
                a3
          else
            if n < 6 then
              if n < 5 then
                a4
              else
                a5
            else
              if n < 7 then
                a6
              else
                if n < 8 then
                  a7
                else
                  a8
        else
          if n < 14 then
            if n < 11 then
              if n < 10 then
                a9
              else
                a10
            else
              if n < 12 then
                a11
              else
                if n < 13 then
                  a12
                else
                  a13
          else
            if n < 16 then
              if n < 15 then
                a14
              else
                a15
            else
              if n < 17 then
                a16
              else
                if n < 18 then
                  a17
                else
                  a18
      else
        if n < 29 then
          if n < 24 then
            if n < 21 then
              if n < 20 then
                a19
              else
                a20
            else
              if n < 22 then
                a21
              else
                if n < 23 then
                  a22
                else
                  a23
          else
            if n < 26 then
              if n < 25 then
                a24
              else
                a25
            else
              if n < 27 then
                a26
              else
                if n < 28 then
                  a27
                else
                  a28
        else
          if n < 34 then
            if n < 31 then
              if n < 30 then
                a29
              else
                a30
            else
              if n < 32 then
                a31
              else
                if n < 33 then
                  a32
                else
                  a33
          else
            if n < 36 then
              if n < 35 then
                a34
              else
                a35
            else
              if n < 37 then
                a36
              else
                if n < 38 then
                  a37
                else
                  a38
    else
      if n < 58 then
        if n < 48 then
          if n < 43 then
            if n < 41 then
              if n < 40 then
                a39
              else
                a40
            else
              if n < 42 then
                a41
              else
                a42
          else
            if n < 45 then
              if n < 44 then
                a43
              else
                a44
            else
              if n < 46 then
                a45
              else
                if n < 47 then
                  a46
                else
                  a47
        else
          if n < 53 then
            if n < 50 then
              if n < 49 then
                a48
              else
                a49
            else
              if n < 51 then
                a50
              else
                if n < 52 then
                  a51
                else
                  a52
          else
            if n < 55 then
              if n < 54 then
                a53
              else
                a54
            else
              if n < 56 then
                a55
              else
                if n < 57 then
                  a56
                else
                  a57
      else
        if n < 68 then
          if n < 63 then
            if n < 60 then
              if n < 59 then
                a58
              else
                a59
            else
              if n < 61 then
                a60
              else
                if n < 62 then
                  a61
                else
                  a62
          else
            if n < 65 then
              if n < 64 then
                a63
              else
                a64
            else
              if n < 66 then
                a65
              else
                if n < 67 then
                  a66
                else
                  a67
        else
          if n < 73 then
            if n < 70 then
              if n < 69 then
                a68
              else
                a69
            else
              if n < 71 then
                a70
              else
                if n < 72 then
                  a71
                else
                  a72
          else
            if n < 75 then
              if n < 74 then
                a73
              else
                a74
            else
              if n < 76 then
                a75
              else
                if n < 77 then
                  a76
                else
                  a77
  else
    if n < 117 then
      if n < 97 then
        if n < 87 then
          if n < 82 then
            if n < 80 then
              if n < 79 then
                a78
              else
                a79
            else
              if n < 81 then
                a80
              else
                a81
          else
            if n < 84 then
              if n < 83 then
                a82
              else
                a83
            else
              if n < 85 then
                a84
              else
                if n < 86 then
                  a85
                else
                  a86
        else
          if n < 92 then
            if n < 89 then
              if n < 88 then
                a87
              else
                a88
            else
              if n < 90 then
                a89
              else
                if n < 91 then
                  a90
                else
                  a91
          else
            if n < 94 then
              if n < 93 then
                a92
              else
                a93
            else
              if n < 95 then
                a94
              else
                if n < 96 then
                  a95
                else
                  a96
      else
        if n < 107 then
          if n < 102 then
            if n < 99 then
              if n < 98 then
                a97
              else
                a98
            else
              if n < 100 then
                a99
              else
                if n < 101 then
                  a100
                else
                  a101
          else
            if n < 104 then
              if n < 103 then
                a102
              else
                a103
            else
              if n < 105 then
                a104
              else
                if n < 106 then
                  a105
                else
                  a106
        else
          if n < 112 then
            if n < 109 then
              if n < 108 then
                a107
              else
                a108
            else
              if n < 110 then
                a109
              else
                if n < 111 then
                  a110
                else
                  a111
          else
            if n < 114 then
              if n < 113 then
                a112
              else
                a113
            else
              if n < 115 then
                a114
              else
                if n < 116 then
                  a115
                else
                  a116
    else
      if n < 136 then
        if n < 126 then
          if n < 121 then
            if n < 119 then
              if n < 118 then
                a117
              else
                a118
            else
              if n < 120 then
                a119
              else
                a120
          else
            if n < 123 then
              if n < 122 then
                a121
              else
                a122
            else
              if n < 124 then
                a123
              else
                if n < 125 then
                  a124
                else
                  a125
        else
          if n < 131 then
            if n < 128 then
              if n < 127 then
                a126
              else
                a127
            else
              if n < 129 then
                a128
              else
                if n < 130 then
                  a129
                else
                  a130
          else
            if n < 133 then
              if n < 132 then
                a131
              else
                a132
            else
              if n < 134 then
                a133
              else
                if n < 135 then
                  a134
                else
                  a135
      else
        if n < 146 then
          if n < 141 then
            if n < 138 then
              if n < 137 then
                a136
              else
                a137
            else
              if n < 139 then
                a138
              else
                if n < 140 then
                  a139
                else
                  a140
          else
            if n < 143 then
              if n < 142 then
                a141
              else
                a142
            else
              if n < 144 then
                a143
              else
                if n < 145 then
                  a144
                else
                  a145
        else
          if n < 151 then
            if n < 148 then
              if n < 147 then
                a146
              else
                a147
            else
              if n < 149 then
                a148
              else
                if n < 150 then
                  a149
                else
                  a150
          else
            if n < 153 then
              if n < 152 then
                a151
              else
                a152
            else
              if n < 154 then
                a153
              else
                if n < 155 then
                  a154
                else
                  a155

private def dsc346_6561 : Tree :=
  .three (.path 21518629321183594756761554559626459177036162567350878345404872052790469795171400039097497796377323310487387879836001270271792828772811289944584523772393677875537320407536174860532952664529722058951380072356554871853803706666901824536612) (.three (.path 7366651278021820484208166431455253857591252455395013016624862618857256774356593719252647609755662326714457819323690135525343796222905133330896269759771141501493510215) (.path 1278552691100086422702483222052738273350574634947375691937251956064620746994615936685295706199856183275799684956224782207446884270100) (.path 134965641613966265218486569382346830592156246737939679390842884467954513657147130926734553964840344010118079635421736640508518177645388438669516842479171831621192757504679695420563037285290465205223495)) (.three (.path 104758205207173580816633276578809802855952632826785901376016703709067835734678487728620572865275633692142182396746329478829905246113265350327097143208946720163418802469330479817595217381644598229925942) (.path 1059408594704941608604017621719901447324207146733271541104290443190114109023121165211449562270252817719251622643336109432050914354039464732860528714506309371347521044534) (.path 51051468323296934020070101635936766080854472502704284177248850300268939176438269996278200665975104206128967183467024234781271002983725386982590257095760290310725736622762644820643779383449903187234187922147164047806573214802703861063469639978365249857000677745130772693046))
private theorem sc346_6561 : Holds B 346 6561 :=
  part good book dsc346_6561 (by decide +kernel)

private def dsc2533_19683 : Tree :=
  .three (.three (.path 186287087704346791874419488056282161532888154315540486382460061985782208184899900241122552438262108024373942469174361548735630920033868424418554576470984546233872433850107986885576908655180396430229681149396542111043002753304982073753679) (.path 2546686303562157247491673775485638324326515013771165339439597366123038206794154485239099428362858996040393743614781238700805129416057315778622163691068466062949670364421409349134944839599965233865844798386168001182913662594644695074422861) (.path 29050275401464973979298087208467311535659269209932755590228166513340235239055995268324780658055737620540101070740855652310791176444349219870348762351554122597623086192471671740388456528551036610595168503636989466230553237922481726920630767980496443736194270796588929302554273902452646642971018692002332131407)) (.path 2892127643513091975291781601580565095370867047195983261800122659413361684307050737664956667185055856450588140751504371208044117378474080543139318699955522658058317) (.path 869035612390846676931465289487647349922794944255657670069183987049214743022095919822834119296685910051735770062009530062401084165300355395893830984759161713834842949547272765805064262683514276292968527)
private theorem sc2533_19683 : Holds B 2533 19683 :=
  part good book dsc2533_19683 (by decide +kernel)

private def dsc9094_19683 : Tree :=
  .three (.path 5038762466040184012795062491829460950730876806751613063221349855897777390618566438000966427771329152656106266397104359395063545573008347761265186231260811552311915867764755724044627186676654897169546958933608290903525417240313702325420647183390273659748810012439561504915816917385003040168237428909875644387609915360997995706225280411104094466412178826326019281028073924067409) (.path 4163947075819104026768355400323273818007289416138981561501556161711952595415438694801833310093363) (.path 2454110507052763733314691424812240499953715985267786755579103550306939879794659555278545343756962327389674499879137685192574537798048445376754286335893574110359047779876618439037168013181835597804853485414027876651113713333271819987795221174261204213470110026271802944422183999926381362565013481088611419071502110235321512760643571122252808274)
private theorem sc9094_19683 : Holds B 9094 19683 :=
  part good book dsc9094_19683 (by decide +kernel)

private def dsc15655_19683 : Tree :=
  .three (.three (.path 1298860978160123250848043231685655037968163468097630243976397081680770857296123139799802749304873095044012809213274471836016398946902362445753649936034921854846540190900847417245470326722951333935104017) (.path 171629483737755188891162141715330057943858990798021691902025373688527887723974828197478687701538360739591608348336511028427463834426175972412948759591257782091316077136713817331260513863191741671224838642067674473871312838161525934194709) (.path 29591006931932821386880826649504539402526872019901354179267032976544510508882799722594155402029588129198549946672709787885312615958437668016138760741726524435332073624009782452048389433960157794595553389)) (.path 178658280875649563156214314555295735995580993910797950966847515990451803786637746832427015791279474958264145813918422083102973218326403642457386370971706954189462831190) (.three (.path 403719033963281935416833973333489457971226689349181508116268141523379754825312519263525293638592714228776505523284519366005759195927245877400230144091779018165526662108011663032609908215153590921143171988274786961592063769793628346106584724321569297498962020715422897192977) (.path 17625431855816894373051174386619676795353477670353176262720710674025423489005981436997126052970508) (.path 1960268732497772495272887959735074122315617815735063375865015282932858226063117903322202856715474366836647818512863073925740244856173085865519991067690548127109836787172174058751377995922125083981620576338114073170598151486158828543784624635922130584812047434207970263154))
private theorem sc15655_19683 : Holds B 15655 19683 :=
  part good book dsc15655_19683 (by decide +kernel)

private theorem sc2533_6561 : Holds B 2533 6561 :=
  split (r:=2533) (m:=6561) sc2533_19683 sc9094_19683 sc15655_19683

private def dsc4720_19683 : Tree :=
  .path 418242782431623998866656262624285172612420443605156996646394990387476545420896257935538741861648066911225039056554113743414757258447913883827616242770914467268283197438942519300894849981322597275844621
private theorem sc4720_19683 : Holds B 4720 19683 :=
  part good book dsc4720_19683 (by decide +kernel)

private def dsc11281_19683 : Tree :=
  .three (.path 19012148306495539251236026936822576628544662641810102745248614449926342576230730939038576856244797617866929095421247385900309071326299617338608420626715752849051222103) (.three (.path 1458460156139026585162727654937058638663480599519265013092687654948263700611626973595386019956) (.path 4239693275827553493482080387546808493740336471469304699811079384765030687345380863418532315210) (.three (.path 13206050486911190737624691202740512492578902822546972002600579381166378840159597860629676157491921330414655541804136938357373323017906679796477893269030503797721553533892716997856837658410790231708368922) (.path 1276443168609302043293082438916054347146289714128787378613310603604154184028701175107159087973065286083312112383287339352052777091) (.path 163628846241646038528533571405178965166142821174608309483186405878291943736049419978569302768418724278916377978524690130509538030039575501274109872912774328801722425))) (.path 30968761766399187293249928738654253239835931355095534468929000120623686031705178518225146781480910970617308567906730289766253513667257172984787831995787600048313018573181164244734518001659237454316452075217731111567477885490051730090022896842413638537526530147391812780111)
private theorem sc11281_19683 : Holds B 11281 19683 :=
  part good book dsc11281_19683 (by decide +kernel)

private def dsc17842_19683 : Tree :=
  .path 628365548843941919774037435155187389721892964124018147152629157733508264625196383763562754827669342069647750356285632441088262186
private theorem sc17842_19683 : Holds B 17842 19683 :=
  part good book dsc17842_19683 (by decide +kernel)

private theorem sc4720_6561 : Holds B 4720 6561 :=
  split (r:=4720) (m:=6561) sc4720_19683 sc11281_19683 sc17842_19683

private theorem sc346_2187 : Holds B 346 2187 :=
  split (r:=346) (m:=2187) sc346_6561 sc2533_6561 sc4720_6561

private def dsc1075_6561 : Tree :=
  .path 7918738330237136378214948735218009851620244412943798129239790259565718013280672908468997552191806610522732157947615982571844338554336858534024933774386936058911349423390336220202189365205982918851591735160100952466922761511963439955970
private theorem sc1075_6561 : Holds B 1075 6561 :=
  part good book dsc1075_6561 (by decide +kernel)

private def dsc3262_19683 : Tree :=
  .three (.path 155212681291830177567461628432948034755363262628747455500388676098616646788593090937538657599601536014653183225407227089720701900204924062150088421331032129139882395424968370520697566223426493335396302835118738271992731594726133732853599482116456832460949130810233155027297979526883474475212696192304594961) (.path 3723612464383684207544011007258927509506946385402392461158296622083325243113820527030655636584480085656842673252664055086019706667010) (.path 2281285908870085318767434597718515511219559259707960446940390778448104696863298308033177798941047975355085652553087483268484127866335931562154335208517592838589803247162788426153929546264258204203932216279285580637655591789155460095439233188805874962058778838417575984394954825105520879606327091394700804169)
private theorem sc3262_19683 : Holds B 3262 19683 :=
  part good book dsc3262_19683 (by decide +kernel)

private def dsc9823_19683 : Tree :=
  .three (.path 924644080402864576152126085142634167392013571015238134581837751486173156679782048109710877372850287800603556723780684131028188033826907412100829903165023887361843282122243041374596302212606949017499565958735925958617137313666546010463751296163059009410075825690718592939669164773338889154171816202066091702493231561597257684105173876647513368787257855552444573397274461367647884410605409259275343011628400131480646483438230760859630023004019944595400353140334162749745565426302993) (.path 7243153151856781244964493376953804258586462823892305996719659969414402638700293590196117316855715272038020844567378709565967659430862518892341608540052275290749001874682465177927345901545818432738627680813957692880666756240572664020721896725016652008105103686113218833707378302782070375230354343765390646471014641802665719459288628053821258019273786677986552837391626672814631555245401235005441369313830033735697) (.path 5090768788828430809843581366950340595530512228817626727301465920893709215463250191623454817)
private theorem sc9823_19683 : Holds B 9823 19683 :=
  part good book dsc9823_19683 (by decide +kernel)

private def dsc16384_19683 : Tree :=
  .three (.path 3469899695815634274813644717393367770878047776481459131822005462319251620853785845974621932732212383281603771913260944826997075198284025597052246300069943734891584736296122399913993182973647386780869906027126851354769323842079256874906259074936634411287523082122754864466235049003860125125597810352745588065286431104077262211495725762783051153618397434171380748956801341184674447416020556683792600917146343774480359098171609252731110742594763504631473999627903411761601613923401745) (.path 721586608768685330608842715713575539999671494499795626840980199067178761365465076442564814183241750863714222667052682151392209293441974882929603979201441409091863899352435127751240890250388729508783435489309315848820272375819801677484577145518828195690027731030000348282796643100957408502706212602889054436280030183128558525036985615566290956) (.path 34089001340919210154518435593317429973845308916594024789796590430424443332450362605786317577984760951763054824812465373113195027052653454829415453698127644769958668507555057160919748241329001864945428748420871283844273994319157142076268830584387456624371136843667469287441)
private theorem sc16384_19683 : Holds B 16384 19683 :=
  part good book dsc16384_19683 (by decide +kernel)

private theorem sc3262_6561 : Holds B 3262 6561 :=
  split (r:=3262) (m:=6561) sc3262_19683 sc9823_19683 sc16384_19683

private def dsc5449_6561 : Tree :=
  .path 1337804989799838512204307627867667266950694319484387013641005506326931885366882279279380289518304945641694596153717314814939220938864343482966726262579903431367967977271313229650486934227359917596563550485276263373561477085708049447102517140543234345786696411264186918844506543719952390490704112596702277046695543412134848654827523970057979013632630649087127553185214050451311812655825579789384735021435362263057
private theorem sc5449_6561 : Holds B 5449 6561 :=
  part good book dsc5449_6561 (by decide +kernel)

private theorem sc1075_2187 : Holds B 1075 2187 :=
  split (r:=1075) (m:=2187) sc1075_6561 sc3262_6561 sc5449_6561

private def dsc1804_2187 : Tree :=
  .three (.three (.path 18861302298338820602168925322016684215353538936520213928411155) (.path 3050070861783594917063956994463541792245429555994925211209965969677270006964027755607433576837279506147162448940297300434266242977037651388379656536524030809011593876277737334725829103951455532023810) (.path 5442103728315500403854899573272936130396680535784272816385969187894576033283802820600735315536964503092079580145817040911668311505537678853006142183062955349384749833419833022585346785307568270229566)) (.path 118074638458531332336794929008223761183810615935938338439878458398308570494211529982150821982296386569903909485680949615135376818994985564097178696896352245725313444983645343766631454559351806709336111179032501791875590061827342353) (.three (.path 1487988079845482032183934979652772370024664695877328557460557644845270698263173804489101884650978860264085187445703630225021656411943942279117370636849482791809999904903284676898438017559232928833711214769915722330244065893081202957144576691466654020593201080502708956659767211392178510165231695196369076278) (.path 12140922343897381964869482769083960636016391941165452947543017036609630300689531495899470327602612509488116118671541824503842720673339572395518412616210847481552121627735465024175441013148726509118641496085649001648481557154148466169815764198306746676264727093037663381749985267156187599965525947236962028043090409301472220405543875250031544547401438999744353202770791256023471711531345739122425421095752233192263624688475470390233444916907318158727606818434498897758312821976776721) (.path 9282200886008677431969388703612252512156705784396164519059072044680967987748863948327728601985491010034176309154139170935948213825078100736174668203295977859429725443646058867257244328182349914056720760724616526324303167802759399612949130714232427830415589681830378505365671156489604810210637912446842455565836725773290134255820398031526383009998828123368658795233665040396))
private theorem sc1804_2187 : Holds B 1804 2187 :=
  part good book dsc1804_2187 (by decide +kernel)

theorem minus : Holds B 346 729 :=
  split (r:=346) (m:=729) sc346_2187 sc1075_2187 sc1804_2187

private def dsc400_6561 : Tree :=
  .path 23696359486338460368675966079233032673527577364211151127194933792418879317208604224009266697122370623676832288725626404563158824950442622831604851017922152432382404342536319693691521305386431600412699766233429115940917616723977316824418085055039011569715802758595593142855257648547491006750331292823023655035372818443846989607238731410997755572792963760638030370299903956700002746271082458420465754710746732012177600070837269777940666870410158427179426813686740291279106340060930321498762755624272257659217732007813628914768614881416041214040003965645575526303511455530372222938485515035802312806222207848629499363328
private theorem sc400_6561 : Holds B 400 6561 :=
  part good book dsc400_6561 (by decide +kernel)

private def dsc2587_19683 : Tree :=
  .path 359544850640750391776835303799254401104331660218895939294362628707833700613014344180196877548738226954821207756176973158160415506458073178027174667086195028512800582819549495065210801096412738980250935552807360052589613324831166180240386624253759484411103870159219883550842392963995548833022173193097967233186620279803297326353196101468162
private theorem sc2587_19683 : Holds B 2587 19683 :=
  part good book dsc2587_19683 (by decide +kernel)

private def dsc9148_19683 : Tree :=
  .three (.path 27409134893112654991267482214578021295515731454187400207273968335276494330925936397842124006225637648624536799925363488452054532458714752452547127305431501395021004835) (.path 86377297780949238620041772542519722630154771553891977355265699044316049144932571467307949822188799706044996476405606985922322588147981393281491793594316955299261710404) (.path 145345460668785822248816062870461424055410545731727734124182496421395445312465100943494123122474227141313614998259491797538357520398047952812025443414499042860859654172)
private theorem sc9148_19683 : Holds B 9148 19683 :=
  part good book dsc9148_19683 (by decide +kernel)

private def dsc15709_19683 : Tree :=
  .three (.three (.path 61282798423252436819693570079537151758260839094191577218887125422315013131550494154992655818694291484106304519265368004213742702410720254557812742465978925959168104) (.path 65303843214638170812825644) (.path 75628912561702867725927421368982156081846800321827293315953776147887194473791038570485247098882)) (.path 8575960550796863940728947703960033666079085647558802038656878880151899313805521008291767466078147943429656744018949948458150423033433636093523776789780246150559895544484453728309858777841046305993719918821718401280609675591673630228483) (.path 58733449418598219504585770896810720570696132575338319259789812738473596807447435039762980529897455142178712611261703981380993211114177219590594599956251239549565681690)
private theorem sc15709_19683 : Holds B 15709 19683 :=
  part good book dsc15709_19683 (by decide +kernel)

private theorem sc2587_6561 : Holds B 2587 6561 :=
  split (r:=2587) (m:=6561) sc2587_19683 sc9148_19683 sc15709_19683

private def dsc4774_6561 : Tree :=
  .path 127764476153725555750106584285024939638711296152566430397785993965066636640504268648492861649467781536194525039272123501467706500907601449167862398472908804540534843150757366889100868268375397476044107273948010835201744570384530682921955892346859269438673631902450349543845084835307064821419761212918382609
private theorem sc4774_6561 : Holds B 4774 6561 :=
  part good book dsc4774_6561 (by decide +kernel)

private theorem sc400_2187 : Holds B 400 2187 :=
  split (r:=400) (m:=2187) sc400_6561 sc2587_6561 sc4774_6561

private def dsc1129_6561 : Tree :=
  .three (.path 10077793865797756717346570630434657179986919032849752824266823160392483615505610917727290827068713046139728665105604418790809269088992390357901957606161640979615443263668213859403179811865983884737509743740507781803360709496335978987358279095945501033160650365510379138709053930244289549531816667384954897) (.path 12861834487424438842068253739082750688625372310012078226236221003342973308427164696393050009236675411890854707158443652335861200045485599028831574298743102631605821870687882355605920978280583873496730169170928558844813406980734365122648305772628456460912700892978125437612106706646341274953034669380124689) (.three (.path 500357544413583653280228030085717556448791316843657498636341558930225448705939068971858817647042574675825811558412338720803986216832246066986351316128250840653021204) (.three (.path 1191390703255418643253290869054892795993293959580007207883247428360720928921207111978276494019975452674252290793613756662052848245324954103748009820829446770825297942) (.path 11795043386865616205195968109118827325405389785610943376809392868686244357896232266316004049163385506776626961161819654028144327947748729062375883520063594679358600304811614418689045722410147808098517546902289888846296327771845259447530983492462331139395678293960247117042088954363990065307078822501188419601) (.path 162129285810307776078464055220041641445065239057697964736769573869563641913156048045340301568652359432559321053791959339323373169715614411920340423410701354857026404377)) (.path 52972731682709705827340576109672342781163377688740268890659141715411794181375612636216700752508628458349901602362017458352432159699567636791656736864841512663960283824564985680913572985586731539762592344149982084798679903902196444881269414827397525819137843348332264860076470795740840640663490031241597423746359384733847742721136074662395921))
private theorem sc1129_6561 : Holds B 1129 6561 :=
  part good book dsc1129_6561 (by decide +kernel)

private def dsc3316_59049 : Tree :=
  .path 2028126982623525516510814896196327764494892604213921470843250917025292547996578428426387482983933549583923986519641287889332437842208009474144443895705509014019677353443565322318290933462574642230249248541656897668297354794566871211784261266431251561260692268451900948501
private theorem sc3316_59049 : Holds B 3316 59049 :=
  part good book dsc3316_59049 (by decide +kernel)

private def dsc22999_59049 : Tree :=
  .three (.path 42777105484041097483102726406511253907196019055671296249921548) (.three (.path 87497704655389599948869958147929038541073252347862708506201291128819301142819955518856932961025555810353189399315861445395337245837242579820135308084902383295458017377) (.path 13691979596797805052875383115279733658802534457546944785219153463523611277460030542915662883182330665878264186969037199753730015306) (.path 22165104651597668385642799823537225373503526180639132573635714964266718596801101727145291097643520870190294875554152327888940704664447800460669781914791315165841091696902199128279092661746086631278263616986531079786283921952024259660687634156570745997418336453990516254832291738708634919924461691777401946134)) (.path 11396353011184481082126930455403248367506884803948372917553501694292731145038203108613248458258635998556128785531836255201518688639174186090744812186335026866255299529018996690387736171244381280155205182484188198385622661579731113132049)
private theorem sc22999_59049 : Holds B 22999 59049 :=
  part good book dsc22999_59049 (by decide +kernel)

private def dsc42682_59049 : Tree :=
  .three (.path 1585912522352213325324989035971321866929917460147665109576351759) (.path 446452003519384194266692153077309343238209552720896950658487757481669673898681908318321066386825320226028137735762952390191431234912848093860038998826364481196687362) (.path 103889052301603275917643256079761495058475123199148129606227764575667018558330877015006441943847548189221504214315697134216474648679895014976654565251999329437449823740902024716887687610045967398477470758211872902454568520406213168791579)
private theorem sc42682_59049 : Holds B 42682 59049 :=
  part good book dsc42682_59049 (by decide +kernel)

private theorem sc3316_19683 : Holds B 3316 19683 :=
  split (r:=3316) (m:=19683) sc3316_59049 sc22999_59049 sc42682_59049

private def dsc9877_19683 : Tree :=
  .path 14251459627478897407358459195418000144571896163665649040265806180804046379369935436855400169384191079234800743013953012934351259779373588427108143090367380671820966932866308098012282030980539727226309458698331790911828476225727199403306027238916349275356642036654108767361708776469835641268236177336616022975908540140450225033710903463929918492184711809545910097681600004113
private theorem sc9877_19683 : Holds B 9877 19683 :=
  part good book dsc9877_19683 (by decide +kernel)

private def dsc16438_19683 : Tree :=
  .path 125820657244647766212160109100547525866469740114920827224066
private theorem sc16438_19683 : Holds B 16438 19683 :=
  part good book dsc16438_19683 (by decide +kernel)

private theorem sc3316_6561 : Holds B 3316 6561 :=
  split (r:=3316) (m:=6561) sc3316_19683 sc9877_19683 sc16438_19683

private def dsc5503_6561 : Tree :=
  .path 850424294414590765625793428220585681661864569551939226159513863229491914729538500845725493166102
private theorem sc5503_6561 : Holds B 5503 6561 :=
  part good book dsc5503_6561 (by decide +kernel)

private theorem sc1129_2187 : Holds B 1129 2187 :=
  split (r:=1129) (m:=2187) sc1129_6561 sc3316_6561 sc5503_6561

private def dsc1858_59049 : Tree :=
  .three (.three (.path 1862091573937568273686276907640630963990327988838901376703507333014799920789495074665247650671497034166162712492603533727995658312) (.path 728867119728654376297604721577932656513364369501656221162440829493943410999277707934640078963012591625341395880320119340103511601596009716801975893669999806396203033750401169376037341911484824202848591341488041542680295180319658743682227786340169375984701389296776682455057) (.path 3584698043376967899214967972926766901989285740469818053448175979378548570082333139286767021811868746010559586713578053520381260656712544935726104946607169474390749398348707250104107499708053393467609616030439427128611479093392546574771741945536743696305006955151230304268)) (.path 7379216299179396968916990781080455181807954498435852526465665054837594206040440003925189134644445676088244191929058406915846231553103369436771047515426588591960853822779134192964741539780248174173985304086141000543012176603814106022011) (.three (.path 1584175761779035416989227615614306942357602933032958556404852522638363206249042491678493064187228854788830789315877896702620188811) (.path 35995229776466064238083853131684935030688665462459543629795474190643524869113747316672024052294098560469449699365851143312540379581562658095099634435686468523511904334333503484573362689307588218967245411980588659917955460360136803336217) (.path 3196811213712815184234421501239159401649412751440365353727923970382726367326766594802733661552182354143547400273926938757278125620597056386572023847212465190285190955029))
private theorem sc1858_59049 : Holds B 1858 59049 :=
  part good book dsc1858_59049 (by decide +kernel)

private def dsc21541_59049 : Tree :=
  .path 83259036436647292738905955517049770909432732530818993811915872321323139386208321878996506777968070110152475423288767894951801262942001372317684315197936103843180958620128476312615295682513161274023105835164405096601845836885802634367396476412947683255119846346239012552721
private theorem sc21541_59049 : Holds B 21541 59049 :=
  part good book dsc21541_59049 (by decide +kernel)

private def dsc41224_59049 : Tree :=
  .path 3201907159317153832753810398671290500354892302078139768320113323379761592622769947603335624248687464429064019451114772853987784655397877696543422772370658883857041694209308292986929983506570505628159275700760136361021615338282772596194788631260508386999036492409078514724807876046939644075909529829595532967750633840233260799640637308962441452717604290995848441122988735129268383234923444369083831961568733610001
private theorem sc41224_59049 : Holds B 41224 59049 :=
  part good book dsc41224_59049 (by decide +kernel)

private theorem sc1858_19683 : Holds B 1858 19683 :=
  split (r:=1858) (m:=19683) sc1858_59049 sc21541_59049 sc41224_59049

private def dsc8419_59049 : Tree :=
  .three (.path 12354998530804075659810334893988560393255098583969924962545593969204675942754684351495843450075409895648181260315232246122725501) (.three (.path 5977327164251772356542462729578522917915095957216964204714958305494036072955815088688544366788405001253090403641197524714663093780356351696157056061205890722940455445827404127093791865256799388877291533) (.path 5089188079960198803286540360722431227892482449073927610092152559510456343047077553011781676804478077009201959381453163054593884363466870942895314818655347976013479956) (.three (.path 80997045710800724631512183184730653439925247956396806757508650925365360617098709174024168670079501899336427413381309277884589444705657701950926645687329391929613481438772224283594375319343048569176081) (.path 1263413772516234513137502376242193393840407642758932849692690899858282782161909200898082417864520962619582390833912573410074135481994274308919897786583824456504525661810964599404858174148751197860280998360035749196928944787059324276582140170774164791000655014258166251537) (.path 625477126703621285705193325038854000133004188170234042451669802911433778822759501616454698581231566269422738236544356422936491802877391699205374241896694916181703065646))) (.path 772723731514213440498268072377103016679881779023333870300929588959155272606856205767359332579266599086717189831825011496320226635788798955095881757268029424186293087215676853045473509645308615100808391030190844978589413779970346552900985312518587736813778252231356093579391)
private theorem sc8419_59049 : Holds B 8419 59049 :=
  part good book dsc8419_59049 (by decide +kernel)

private def dsc28102_59049 : Tree :=
  .three (.path 29969194181806839137021676018258235674401554069893787132544982536859030780720751844765001289963699501227272765933032667849674297393472817714826293185585018412362629241) (.three (.path 102832142032702056041522236082643313972057468411675031297538918953785513036909711329790896791158159953803302000299170607074883783597045806067747659976852259805591914772631917965435855160916492937537585154) (.path 175416279349171124037441328190574652544452126017304051350252481538150424544984063777899391488833714026987781649349465326041323024781685749722123946683253282676894194709267324878456606797318733996607455234) (.path 3249079709264581166816039936885669767436809346914035676116169707719794329297081919973471590978119385921970719858008928533370636435483061636359057352024106027702211851517080682710038888183508155292739794628611782793064861420342209798307842)) (.path 89394835069184165646692125633024443478851647323834999595119437883536297702948601411886983440430844235727875489212894735802405207071663697002003515917182946020296364199232039250679834747647896926379379651412799827931774953604324543480467093317846495186920616809146094993462)
private theorem sc28102_59049 : Holds B 28102 59049 :=
  part good book dsc28102_59049 (by decide +kernel)

private def dsc47785_59049 : Tree :=
  .path 1672507735130869397156961978961884102198642088756481515559255485130283271494755511284493622720197246062122957553250018205517635539673122878809660875227475680326595896080707367972392726586334468967170069
private theorem sc47785_59049 : Holds B 47785 59049 :=
  part good book dsc47785_59049 (by decide +kernel)

private theorem sc8419_19683 : Holds B 8419 19683 :=
  split (r:=8419) (m:=19683) sc8419_59049 sc28102_59049 sc47785_59049

private def dsc14980_19683 : Tree :=
  .three (.path 90039598520839692117209588348708217286794972439746621301283734946719667432305557974207420087901693787267669214504964805123621781605) (.three (.three (.path 718955510966959117726631559522339172775580210715554826524840594758511289110201014992172145179849446655432345618920264047552910727268072905301646827226137815133757753093021942388557689911644530524012546) (.path 249919601434166950939250189530020261908218066588181259140692071807840218101016057821587796662785528538405280811386726666914397153914372359437457558484366280405913000855665282645673468068861889057188462594) (.path 3585457989756876801810364730583393354550711196269271536011595214890895974149101364319397607767453222437440358688884134674755167126309978184766369494165791724551612051187673663741326395991078391426301954)) (.path 161474312753339958833195945579474480109294062113901484717157940834941316282579734332039690620601232024650174889574117110594354975647537983765268140211929575672115458054873459986470777269916384097784603362863281847463564696871476963360785) (.path 21867473567662441077860046858984341783422409490275613535950424311361825664332784835009381649480367074597005407220647377440507942720316617035633645274805034836429975781680462330633462070322195238295579957395404814437031680384376007341483536419812460016498568092487729070097)) (.path 31022663725223341546186255898575074289761783398265270860220934536990411177916309492167671619026559004137586347634316369718230058242699984079788572778161948053970774845192024353049084362411701735278244577833068040378177054610493928288341399987287193314234895066117947876349332798365835589157779096156662448145)
private theorem sc14980_19683 : Holds B 14980 19683 :=
  part good book dsc14980_19683 (by decide +kernel)

private theorem sc1858_6561 : Holds B 1858 6561 :=
  split (r:=1858) (m:=6561) sc1858_19683 sc8419_19683 sc14980_19683

private def dsc4045_19683 : Tree :=
  .three (.path 335660327230696205413148759166159973829590637392527631412942232490088364485306450030859147740370209770759756054461545276603074876371618131193688599412304396144035525916626614640232986954970744033951761) (.path 730349893236228353525408137789480121679781306307215382191595158628407960139495938080719242256991778273446010559287434018888299455079093706241902371603946066457939508070531186864980761671384837436080401053656784680055328615126553487535908511985968628948980020780747713569961511082564004317524189902884204244345823227876766443123910460111500701948259639361999677481360244654097) (.path 46294852559445190145391194030760518616005494179568684505016742660385111406841603250389506541269636535147974199934699511978991826972857238908842001134461534044534685717)
private theorem sc4045_19683 : Holds B 4045 19683 :=
  part good book dsc4045_19683 (by decide +kernel)

private def dsc10606_59049 : Tree :=
  .three (.path 167668362986863398571555730485262366681975374155158288601247293976611140308566694925009577987993808472057167356069553632031779851035612368131430019879197413277277132392955873198615698778249479415572784886263895718645416549955849393961242990964997445582446149209802597588564383944674670091862289902575940431242612976119747917060609695800147985) (.three (.path 209972657982333047219172017749073033443220772543369078258267992751200421155890369160125162569741) (.path 2944100073296985785480506047320642765027775555624246057093977533472861493770854435121543319088596187874179625173602130827426994854843547107129422102487303749501166839301994748386609662343130560111308357766630741783462177792470291375559928345551274630530662704795008417805) (.path 8820198386135044574549008062518371324402340732772381034601720490599750900423759625205842684255542338417198825730173228696043658981063022544140836258629562550254436502)) (.path 514114832381197117834498676422225579335010605959420293394659189828431670561728093611162773437907948329159642879053337134708132101228020990964004174686082310319505719309)
private theorem sc10606_59049 : Holds B 10606 59049 :=
  part good book dsc10606_59049 (by decide +kernel)

private def dsc30289_59049 : Tree :=
  .path 540321425365367527303329808967813974499177035521873927081219569628219745852931682501971150715517373003766556856262448453405254837323755235644469007157305041237499881150427122516346631764027375510202674253186782318353500702657099303617787756036655851060102371350064045840929825580059882814104913465360564241
private theorem sc30289_59049 : Holds B 30289 59049 :=
  part good book dsc30289_59049 (by decide +kernel)

private def dsc49972_59049 : Tree :=
  .three (.path 3713554940118815517139323513714979488406711303366830244886675478) (.path 267470185652190381310240764779728613635438460828047559755386693700279506082328600511700717814287643678561392020886115125732157243206322718566397894085078825008858198873465634864885696091421067656132386493381747972036130540346220676939778) (.path 12159300577979030732052660949176674136143022172969969217171799123816840285731508816353564315385858)
private theorem sc49972_59049 : Holds B 49972 59049 :=
  part good book dsc49972_59049 (by decide +kernel)

private theorem sc10606_19683 : Holds B 10606 19683 :=
  split (r:=10606) (m:=19683) sc10606_59049 sc30289_59049 sc49972_59049

private def dsc17167_19683 : Tree :=
  .three (.path 72450037936941187496615201029193925373600243604564821141887217797496610151444084516589283249591150551572447996821726448584871657580164464123493514176168363014496464078651464309589561038861175430859681194665479138615475219805284794915180400354402507230393677412522483420054446176489199150055453650740019647142556941684630469551098846657052694) (.path 9200113678555035145792077260802681971889537094058194473373065747688639902398367446637631515557586014520968248120917244418889963296938876987895589759289643945296216172) (.path 79525989434502550229941997586968455420464020277693077160011421050781270663388801010360951157838251424039225693039834309640154265389228486140662278917035814166017107719034351287403975784452392181967317208713940005393141396660999502006887059897402129954753006963357288852518789199532682332934321002762064700790440521933543839317754124449431661)
private theorem sc17167_19683 : Holds B 17167 19683 :=
  part good book dsc17167_19683 (by decide +kernel)

private theorem sc4045_6561 : Holds B 4045 6561 :=
  split (r:=4045) (m:=6561) sc4045_19683 sc10606_19683 sc17167_19683

private def dsc6232_6561 : Tree :=
  .path 45874700650804868424737199269149272571045887709899865824575725263162878131252142098705420620943653017395953497628469640372307398377627999488219767620080591207607199381829365860496296608150666165956483731827298094277485677672448946012182
private theorem sc6232_6561 : Holds B 6232 6561 :=
  part good book dsc6232_6561 (by decide +kernel)

private theorem sc1858_2187 : Holds B 1858 2187 :=
  split (r:=1858) (m:=2187) sc1858_6561 sc4045_6561 sc6232_6561

theorem plus : Holds B 400 729 :=
  split (r:=400) (m:=729) sc400_2187 sc1129_2187 sc1858_2187

theorem neighbours (r : ℕ) (h : r=346 ∨ r=373 ∨ r=400) :
    Holds B r 729 := by
  rcases h with rfl|rfl|rfl
  · exact minus
  · exact center
  exact plus

theorem entire (r n : ℕ) (h : r=346 ∨ r=373 ∨ r=400)
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P (value B (r+729*n)) → Q P (value B (r+729*n)) :=
  PowerThreadTernary.use_covered (neighbours r h n) inv

theorem joined (r n : ℕ) (h : r=346 ∨ r=373 ∨ r=400) :
    PowerThreadLine.Joined (value B (r+729*n)) :=
  PowerThreadLine.by_rank.mpr (fun _ inv => entire r n h inv)

theorem avoids {j : ℕ} (s : PowerThreadLine.Separated j) (r n : ℕ)
    (h : r=346 ∨ r=373 ∨ r=400) : parent j ≠ value B (r+729*n) := by
  intro e
  apply s.2
  rw [e]
  exact joined r n h

#print axioms good
#print axioms center
#print axioms minus
#print axioms plus
#print axioms neighbours
#print axioms entire
#print axioms joined
#print axioms avoids
end CollatzConjecture.PowerThreadSides
