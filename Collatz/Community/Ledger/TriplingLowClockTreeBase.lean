import Mathlib
import Collatz.Community.Ledger.TriplingLowClockRank
import Collatz.Community.Ledger.TriplingLowClockWordsA
import Collatz.Community.Ledger.TriplingLowClockWordsB

/-! # The low-clock interval tree: checker on letter lists, decoder and first chunks

`nSafe` is `TriplingLowClockRank.lowSafe` with words given as lists of letters; `interval_of` and
`agreement_of` turn an accepted cover into the 38-interval and into the reduction of every
tripling comparison to the free parents.  `tree` decodes a chunk of the cover from one number;
the chunks `p_i` are checked by kernel evaluation (`v_i`). -/

namespace CollatzConjecture.TriplingLowClockTree
open TriplingAffineRoute TriplingTowerForkRoute TriplingLowClockRank
open private follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute
open private small_sound finish_sound walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- Cover trees whose leaves carry their words as lists of letters `0..5`. -/
inductive NCover where
  | word (w : List ℕ)
  | fork (p l r : List ℕ)
  | two (l r : NCover)
  | three (l m r : NCover)

def nPlain (a s F den : ℕ) (word : List ℕ) : Bool :=
  finish (F*a) (F*s) den (follow (lowPay (F*a) (F*s)) (a,s) word)

def nFork (a s F den : ℕ) (pre left right : List ℕ) : Bool :=
  let fee := lowPay (F*a) (F*s)
  let doneWord := fun x w => finish (F*a) (F*s) den (follow fee x w)
  match follow fee (a,s) pre with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) left && doneWord (2*x.1+1,2*x.2) right

/-- The cover test of `TriplingLowClockRank.lowSafe` on letter lists. -/
def nSafe (F den : ℕ) : NCover → ℕ → ℕ → Bool
  | .word w, a, s => nPlain a s F den w
  | .fork p l r, a, s => nFork a s F den p l r
  | .two l r, a, s => nSafe F den l a (2*s) && nSafe F den r (a+s) (2*s)
  | .three l m r, a, s =>
      nSafe F den l a (3*s) && nSafe F den m (a+s) (3*s) && nSafe F den r (a+2*s) (3*s)

private theorem n_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices V) {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ V B) (below : TriplingAgreementBelowWith V P B)
    {x y : Form} {w : List ℕ} (h : follow (lowPay Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  obtain ⟨ok,sz⟩ := Bool.and_eq_true_iff.mp paid
  have strict : 1*value c k < Ab+Sb*k := small_sound sz k
  rw [one_mul] at strict
  exact below _ hc hm ((price c k ok).trans_lt (strict.trans_le budget))

private theorem nPlain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices V) {B a s F den k : ℕ} {w : List ℕ}
    (h : nPlain a s F den w=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  obtain ⟨x,hx,pos,fee⟩ := finish_sound h k
  exact ⟨value x k,pos,fee,n_label hp price budget below hx⟩

private theorem nFork_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices V) {B a s F den k : ℕ} {pre wa wb : List ℕ}
    (h : nFork a s F den pre wa wb=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  unfold nFork at h
  cases hx : follow (lowPay (F*a) (F*s)) (a,s) pre with
  | none => simp [hx] at h
  | some x =>
    simp only [hx,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd,even⟩,fa⟩,fb⟩ := h
    have first : P (a+s*k) ↔ P (value x k) := n_label hp price budget below hx
    have vodd : value x k%2=1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya,hya,posa,feea⟩ := finish_sound fa k
    obtain ⟨yb,hyb,posb,feeb⟩ := finish_sound fb k
    have la := n_label hp price budget below hya
    have lb := n_label hp price budget below hyb
    have va : value ((x.1-1)/2,x.2/2) k=(value x k-1)/2 := by
      change (x.1-1)/2+x.2/2*k=(x.1+x.2*k-1)/2
      have hs : x.2*k=2*(x.2/2*k) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
      rw [hs]; omega
    have vb : value (2*x.1+1,2*x.2) k=2*value x k+1 := by
      change 2*x.1+1+2*x.2*k=2*(x.1+x.2*k)+1
      ring
    rw [va] at la
    rw [vb] at lb
    rcases tower_fork hp vodd with t|t
    · exact ⟨value ya k,posa,feea,first.trans (t.trans la)⟩
    · exact ⟨value yb k,posb,feeb,first.trans (t.trans lb)⟩

/-- Every point of an accepted cover descends under the budget. -/
theorem nSafe_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices V) {B F den : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (t : NCover) (a s k : ℕ) (h : nSafe F den t a s=true) (budget : F*(a+s*k) ≤ V B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  induction t generalizing a s k with
  | word w =>
    simp only [nSafe] at h
    exact nPlain_sound hp price h budget below
  | fork p wa wb =>
    simp only [nSafe] at h
    exact nFork_sound hp price h budget below
  | two l r hl hr =>
    simp only [nSafe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1 budget
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget
  | three l m r hl hm hr =>
    simp only [nSafe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget

/-- The 38-interval from an accepted cover of the integers from 2 on. -/
theorem interval_of {t : NCover} (ht : nSafe 38 38 t 2 1=true) {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices V)
    {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (fee : 38*n<V B) : P n ↔ P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=n) ?_ n pos le_rfl
  intro x hx bound
  have e : 2+1*(x-2)=x := by omega
  have budget : 38*(2+1*(x-2)) ≤ V B := by
    rw [e]
    exact ((Nat.mul_le_mul_left 38 bound).trans_lt fee).le
  obtain ⟨y,ypos,ylt,lab⟩ := nSafe_sound hp price below t 2 1 (x-2) ht budget
  rw [e] at ylt lab
  exact ⟨y,ypos,by omega,lab⟩

/-- With an accepted cover, the comparisons at the free parents give every comparison. -/
theorem agreement_of {t : NCover} (ht : nSafe 38 38 t 2 1=true) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ b, 0<b → b%9=1 → Free b →
      TriplingAgreementBelowWith rank P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  refine agreement_of_rank_step (V:=rank) ?_ pos adm
  intro c pc ac below
  by_cases free : Free c
  · exact callback c pc ac free below
  · exact charged hp pc (rank_charged free).ge
      (fun _ pn fee => interval_of ht hp prices below pn fee)

/-- A word: base 6, lowest letter first, under a leading 1. -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _, 0 => []
  | k+1, m+1 => if m=0 then [] else (m+1)%6 :: unpack k ((m+1)/6)

def look (i : ℕ) : List ℕ :=
  unpack 400 (if i<635 then TriplingLowClockWords.dictA[i]! else TriplingLowClockWords.dictB[i-635]!)

/-- A postfix token stream, lowest token first, under a leading 1: two bits `3` and eleven bits
of a word index push a word leaf; `1` and `2` join the top two or three trees; `0` joins the top
three word leaves into a fork leaf. -/
def dec : ℕ → ℕ → List NCover → List NCover
  | 0, _, st => st
  | _, 0, st => st
  | k+1, m+1, st =>
    if m=0 then st
    else if (m+1)%4=3 then dec k ((m+1)/8192) (.word (look ((m+1)/4%2048)) :: st)
    else if (m+1)%4=1 then
      (match st with
       | r :: l :: t => dec k ((m+1)/4) (.two l r :: t)
       | _ => st)
    else if (m+1)%4=2 then
      (match st with
       | r :: m' :: l :: t => dec k ((m+1)/4) (.three l m' r :: t)
       | _ => st)
    else
      (match st with
       | .word r :: .word m' :: .word l :: t => dec k ((m+1)/4) (.fork l m' r :: t)
       | _ => st)

def tree (n : ℕ) : NCover := (dec 100000 n []).headD (.word [])

theorem two {x y : NCover} {a s : ℕ} (l : nSafe 38 38 x a (2*s)=true)
    (r : nSafe 38 38 y (a+s) (2*s)=true) : nSafe 38 38 (.two x y) a s=true := by
  simp only [nSafe,Bool.and_eq_true]; exact ⟨l,r⟩

theorem three {x y z : NCover} {a s : ℕ} (l : nSafe 38 38 x a (3*s)=true)
    (m : nSafe 38 38 y (a+s) (3*s)=true) (r : nSafe 38 38 z (a+2*s) (3*s)=true) :
    nSafe 38 38 (.three x y z) a s=true := by
  simp only [nSafe,Bool.and_eq_true]; exact ⟨⟨l,m⟩,r⟩

set_option maxRecDepth 100000

def p2 : NCover := tree 0x2cf7
theorem v2 : nSafe 38 38 p2 2 2=true := by decide +kernel
def p6 : NCover := tree 0x2d03
theorem v6 : nSafe 38 38 p6 3 16=true := by decide +kernel
def p8 : NCover := tree 0x28c7
theorem v8 : nSafe 38 38 p8 11 48=true := by decide +kernel
def p10 : NCover := tree 0xa133a5550f7c55fa2afa48cabe55f2af957c826859e33fd19fc23e11f33f847ccfe0bf047a83ed549f66374a6698eca0e916c5d6914c696aa6ff54a9c6db823e6db608f9b6c23eb0b8db692336d9c6d8dbe6df92466df36fc74b3a5c74b823e74b08f847c26eb05ac2d705ac2d705ac23e16b0fba0ab60b5c16b0b5c16b0b5847c2d63ef5509ba9d2cdbe9bfd38da95336d85ad52298d2d45d645b531b93ed4a0e63b29983ed417ea41343de55f4cfe167047a823e1b59a1e1b58dacd0eaa1f782d705ac6d616b0b5b05ac2d70dac2d616b055a137a1b59a1c6d636b343a0fba3438dac6d66871b5ca83ee8e5e72f3a79cbe4099cbce5ea137a3a19d0ce9f1d0d0267433a1aa3efa4099d7cebe75f8ebe74f3af82ad5317316dce9e5b78b6e5b73a7c8132db96dcb6e1f7411e82fd50f7957c826859ccfeb2d7e483ad7d20e907047ad245d7169175c5a45c1f6ad08749fc93f49fad9c3ee82ad1f7c95786dcb674aba55d09bcba7925eba7497a4be12dc25b9c2e25b12d896e84b7096e12d896e12dbbcc4b625b12d896c4b72823c71ea8e5c26ea1f7257a8fbc9660ab4bb60fb562edc5db9f3e5db2ed976cbb60fb55a259975c9664b32598fbd681560ab2eb82ac15702ae2eb82ac1560ab5815702acbae0ab055c0ab055c0ab055975e81565d705582ac156c4af257c4af257975c3eec3971cbc39793f8e5c26e823e1c78e3e1c7c38f9298e3c71eb4def1c78e3c71e38f047a83ed48a634b522d8bad528398eca6693ecc6ea137536fc3971cbce531cb8e5d4e36a54e5616f831cb8e5cdfea0ab6259c4b375d92cc9663ef43ef12be74392bc95e4af
theorem v10 : nSafe 38 38 p10 27 144=true := by decide +kernel
def p11 : NCover := tree 0x665047a0bf552d3981c3de41342cf052d96f052d96e14b6a0a5c14b0a5af33853852c29614b82975414b76b852c29614b0a5852c29614b0a5852e0a5a0fb4c9c14b0a5a99307daa99307daaf3f0fba0ab5f463ef426eef7411ed166cb36f13a2cdb47cb3659b2cd966c17eab00ee01d80ee54c0e5a70f7904c07603b479b23ce807728301d80ec07603b0b382fc11f403b01dc7ac0768f3099a1339505fa904d4b4e6070f7aca1d79bc0cc2ce08f552298d2d48b62eba24194eca7714ecae653ba29dac6ca7653b29d83ed5055abf3d561df00f95bc887443c887910e483241920d576db33f7cbc4fdd6e3ef43eeaac638cfb18d593ece5d93f17b4c5b4483890705b241c4837fb920ea727935c9ae4d726bd2c6c9ae4d726b935c9af2c4e58995ccae657309bb420ba41e20b105882e105882e105882d4ce20b5584174e4c41620b841620b841620b533859d43df26072d3a5a7303882c8260bf047a823e151aa167869ca1ef4b4e6072098a8c5460bf417f0a8c546a57a151a95c5475479c5462a31518a8c5462a3151cb049c24f049c24f38dc24e1275cde08f099a133682fe17f09385fc24e823e417eb05fc24e17f0b3c1270bf85fc24e17f5411eb049c24f2a5a730387bc826127093a167824f049c24f30f09382fe824f049dc66127093849c24e133
theorem v11 : nSafe 38 38 p11 75 144=true := by decide +kernel
def p12 : NCover := tree 0x69a66a823d50b3a6c336b9acc17eab4403201a5ed2f64030fba0ab47df115c8ae403426f4967201900c80696741f6a4531a5a8bac8b74947201900d28e403099a133571d823d528e0fb548ae0ab52f61f752ce13765548a634b5175916e4cbc997133a65d4c6e4fb4a6698eca0e0fb5415645743ee915e44fc89f133c26784cf099c4cebc7133899e44fa27d70f322ad156b8709bc84dd157099e133899e5e3899c4ce267133a8ab09ba08f5359a9b0cdae16705facaa6d7361859cd660bf417ea1674dae6c3359a9acd4d866d70b382fc11ea0fb51a5914d5299a50731da63727da2eb22da84dd55f99c6cdff4ac0af815e0af815e0afaa057a63c15e0af05782bc15e0af05782bd5df502be815e0af815f263c15e0af05782bc15e0af05782bc15e0af86782be05782be815e0af85782bc15f41b7a4c61b70db86de0db86de0dbc1b7836e1b7a0dbc1b70dbbcec36e1b70db86dc36e1b796a069d2b6c1a60d3069834c1a60d3069834c1a6abbe81a60d381a60d3a069834d5b60d3069834c1a7034e069b32c1a60d39665cdcc1a60d3069ab115c3464571f782ad68347068c347068c347068e0d1c1a30d1c1a30d1c98f0d1868c3461a30d1c1a381a61a3069834c34698b0fbac473489b11cd28647350fbc94323991cd055915d5a23991cd286913239a45b175a4531a583ed9226a859d3619b5cd660bf239823c26721335047c7af64959ebcf5e0bf3d7aa1375a13d89ed25627b13dc27b925627b13d89ed57e671b37fa82ac8ae87de5b79c9ce4ea914c696a45b175a94cd31d941d31b93ec1f6aa72744f613741f65cf4f5e08f099a133555175916e2e7c5cf2e7c5cf531b93ed299a50731d973cb9e8d2c8a60fb543ef1c9ce4eb6f48ae0ab426f09ee13dc27b13dc5fc4f627b411eac9ec2cec9dc8260bf
theorem v12 : nSafe 38 38 p12 123 144=true := by decide +kernel
def p9 : NCover := .three p10 p11 p12
theorem v9 : nSafe 38 38 p9 27 48=true := three v10 v11 v12
def p13 : NCover := tree 0x3232e9099832d68197032c197032e065ca4c1960cb065832c196c0cb065b032dbee0cb05f823c26684cc1972a08f981960cb8c982fc1960cb81960cba9cb60cb065832c1960cb06584cd099832d06584cd099832e644dea0bf57b823d411ecaf7267c4cf92f933c17f09be13789be84df10713789bc4de26f613789be137cadf13789bc4de823e267c4cf899e4cf56f933c99e1339099aaa1679865c04cf3679b5293a4f72fda1ef2f982fc11ea0fb696d658f2c7963cb1ea2eb86de36f86deb6b1b7ac20c9f6a50786b94ce10fc21f10fc7e710f887e10fc21f10fd087c43f421f0ff887c43e21f10f887c43eaac58f624e34b2c7b42f785ee2f790d8bde17bc2f7a17bbc5c5ee2f717b8bdc5ee2f761b7c36f86decaee2ae36f1b78dbc5d60fb657fd053c29f053c29f55414f0a7c14f829e14f559071b3641a1f77e9853c29e14f0a7853c29e14f0a7853c29e14f0a7853c29ec3838706383870743837b98e0c7063831c18e0c26e823d543de5f352fd93dca4e859cf360bf099a133551c184dd5feaa36f175d122c917399c91648b891729ac91648b245922cb1e0fb505fd18be31798bd4d6e13317d477cc5e62f317a9e6c2cea5f30f7a5274bf64f7047b2a0bf85b742db16dbefe95ae2db16d8b6c5b62db85b62db85b62db9bfe2db16d823d68a5950ca860fb684c7098c4c7098c4c6ad7131898c4c684de6339c8ce46ad4263173898c4c6263131898d8e4672363384dd07dd21f2a1950d954a4e93dd8d1ca5d71387bd4560bf417ea87bcbe6949d2fd93dd456a9e6c2cea97ec9ee52743de5f305f823d411e82fdaa18daa4f72fd949d2f987bc63631b18d8c6c63631ba18dc31b50f797cd4bf64f72938c6c63631b18da8ad509b9c8c4c6c5432a1c5432a1be1c1f6133
theorem v13 : nSafe 38 38 p13 43 48=true := by decide +kernel
def p7 : NCover := .three p8 p9 p13
theorem v7 : nSafe 38 38 p7 11 16=true := three v8 v9 v13
def p5 : NCover := .two p6 p7
theorem v5 : nSafe 38 38 p5 3 8=true := two v6 v7
def p16 : NCover := tree 0xc8cb9907fa0b707fa83fc16e0ff5581fee4707f8c9d5a4560ff07fc0ffa26e0ff07f83fc6ae10781fe0ff692183fc1fe223506b8e1c16e15f94a6a0ff41fe0b70afa15f41fe82dc1feca0b707f83fd07fa0b707faa0d71c382dd81fe888de8e0ff5083b01b1abafa7193857e42bf2a0d71c382dd555a2efd78936f1b24d939d5431c4a781264a7253d129c94f129d457cecc94e4a725395dda24f927dd3649f24f9bac446ab041e820e107820e1078df841c20e1075b67041c20f3f6c20e1076820ef77083841c20ed7746aea9fdcd167bf27faa9aed35b999d43866c75425870c3869abccc63275546ae93fd3dfa7f7345841d193a998cd5ea999cd6e6bb50e1a1c3425a1c3363a2235273926d4dd649f5515f4e9d64f197ddf6b2743195dd470e0d705ba82dd06b8e1d55357998d5438684b0e1a6c70e1a6bb4cce6b7193aa9efd3459fdc9fe357083aa927cdd695dd431a8af5a2d596ae3df16ae2d5c17cb565ab2d5b28b8adb2578d3a49b273888d654ba632751ab978c20e96bc446a223524d939d4aeebe78b5f16bcb5eec32d7a8c9d560e1870e77f870c3866c78ba65d3666f017535b999cd76998cd5e841d1abad21327f93fd5a3a9bd8bc65e38bc6f4b2f1a68b66daa107527fa9a2cfef178cbc67bf1abaa663357a9aed3339ade2e9974e50e19b1d438684b0e1974cba6327911196bd54dd649f4aeebe749ce49b111a2232d7a0b7906b8e1d1c3835d06b8e1c2bf215f5470e0d705bb2223a5ae733399a733111a2238e671ccc32e1970cbaab44cb832e197265865c9964cb6265870c3866c74d769adccce998cd5e32751abaaa6f5a3c4ff27f980d59b668b8c066033df841d555375927d9df95dd24d939c446a980c6ae107464e4cb416e8e1c1ae15f42beaa32789964cb95e60df265a1076301980e579980c1be357549ce49b524f9bad2bbaa2be496863111a835c70e0b7
theorem v16 : nSafe 38 38 p16 7 48=true := by decide +kernel
def p17 : NCover := tree 0x28c7
theorem v17 : nSafe 38 38 p17 23 48=true := by decide +kernel
def p18 : NCover := tree 0x3215f9a82461231f3848c246123091a0b7aa32da0d75433e34f1b1a2af12b996d57e65b41aea867c69e363455e257687ce3e7571c3e71f3ab8c7ce0d741af005d887310c02e01763a9d080cea62031019d4e08fc11f08f9d4cea60d75544aeb4fdcbeb067c33f067e0cfc19f833e19f75f867c33e19f1a78d8c1ae0b7091ca888e091a926c9cf001c246007003ac007800e123003848c64f4007091801c00e123416e835e800e007800f001cd26007003c007512b8abd1b1a34f0cf801c00ea835d46c68d3c33e8abc4ae0b7091a12355157895d433e34f1b1835c16f4aa0d75469e19f1b1a25715782dc24615f42bea0b741aea2af12ba867c69e363091a848d68466bab119b4dd7560d705b857d0afca0b75a26d936e1f9936c9b64db26da2af12b835c246848d05ba0d785f70bee85f74a2af12b936c5f62fb17d8bec5f62fb17d8bee17da895c55e4db17daa0d7512b8abc9b60b7091b355d58b7716ecb770cacb765bb946c68d3c33e8abc4ae5bb2dd835c16e1234246a0d7a181c303181b4ec6063038606303860630386070c0c606a257157a867c69e36318182dc2bf4857d416e00f007a803d00782dc2be857d091a0b741aea2af12ba8d3c33e3635416e00f007857e42be848d801f3e2c01e00f00782de01d961ea01d80ed34b857c07603b01d80ed0afa82dc01e00f
theorem v18 : nSafe 38 38 p18 39 48=true := by decide +kernel
def p15 : NCover := .three p16 p17 p18
theorem v15 : nSafe 38 38 p15 7 16=true := three v16 v17 v18
def p23 : NCover := tree 0x6540b6a8d4c6e6a4071f5918d0c1866d56107883e11ead278b9a68350b8bcc276aa0c7081d47770c9864c3267778eee7773eb9ddd526ea35d1cea37d6a089844e089d044c226f1f089844c226113089844c226aa6d8068e355a0c9842e085842c3271f5c21610b0858c5da0859f5c21610b832610b821619308586fd821630f187b0c3c61e10b60858c3c61e8ff47feb0a2c51610b821628b145b47d7085842c216855c28f5042c2161930c9842e0859f5c21610b051a0a35255816d5461ea1bf52c1967e736c8a4d88472a38847322c8464232118a4e1adc35b41b8d6e41b8d6c6b6c293149d107c45e22f149907da149c22f117907c83e293149ac293852708bc45e41f1498a4e1498a4e20f8a4e20f88bc45ea9d361169d353a709318bb228b86b720dc6b635b86b68371add422f117907e117907c45e41f45172e3ce771cee5c79cece7673b542ae14750069e7d3c99c2c517108d84b8a2e211c423211b22c8463ff4226a103063a8acc5372f3441e13b5999089c1e759b879c3ce1e783cf079d66e1e70f3879d83ce1e760f3a9fc3ce113a0f3a9fc3ce1e70f3c883c27684ec41e1e7509d883d67a7c49347b924c92611356892649347b924e04628b1ffa30fa47b924c926faf249ac5538aa655396865532a9c3f32a9ca3ff61ee28b9b3954caa74844cf56c18c2263f35889c7ab3d5a103063844e42267ab4f561135a1a13b107c816c95692ac0b6816c9560a3
theorem v23 : nSafe 38 38 p23 15 864=true := by decide +kernel
def p24 : NCover := tree 0x141472d220f09d86ad10784ed09d883d10784ee5089b287e559a87d43f1cf418e10355386d20ed076a5832cfa22d445a59f2c1cab341da0ec37e30f5145a851c2aea00e4f3e9e4ce166233118ffd5542ae1473118a2c7fe8c3e83561ab8356a930d586ae83561ab5ab86ac356844e83561ab83561ab549c1ab0d5cb570d586ac356aa0c7081a8acc536bbbd29593cc226a3ff55007188cc47172cc4662342ae147145aa1bf69e3a22d116967cb069c3187a4ab02da816e255beac956c84ec41e883c27684ee7f3883c41f2aa1bf859a70e16ec2c7163c2c7858e2c7858ef6f1638b1c7feafe342060c7833c2c7163c32b1638b1e6ed8b1c58ed87
theorem v24 : nSafe 38 38 p24 303 864=true := by decide +kernel
def p25 : NCover := tree 0xcaaaa317a119804c026013009a1bf802601384660130098c3d1ffa28b6009c013119804c027004c027004c0262334226c013009c013119804d081831d10784ed02d92ac146828c026a92ac0b6ac013009b004c436013418e103089b004d554fe681b435c01310d804c62e86fe10d804c02630f009c013009a8a2d53cfa70b3c9a00d0a3855c7fe84ec41e0a3
theorem v25 : nSafe 38 38 p25 591 864=true := by decide +kernel
def p22 : NCover := .three p23 p24 p25
theorem v22 : nSafe 38 38 p22 15 288=true := three v23 v24 v25
def p27 : NCover := tree 0x5940f6c0138436013009804d029a8cbc67f004c027004c4360135a10d804c026013009aa0034006b5086c43710b30d886cc3621b001800c00600358027086c026013009aa29f8026013802601310da2bb8027086c026013009ac0130099cfd8e7e013009a9dfcfb71cfc026013802601339f81fd4026a0134026804d4026804e8c3661b785986cc36013009804d540a6c0138026013119804d19f8cbe8026013119804c02607b503fa9cfd6009804e119804c0262bb453f004c027004c026233a00988cc026013009b004c027004c4660134006aa800cc36003001800c007206f555177b004e009804c4660138026013846601300987ad50bd889e8026013119804c02687cc426892c31604b409ec0130098c7d06d86cd8026a04b50c5892d5802601310da2270bda1f3109a8bbd802601310db086c026013802621b00987ad0278c7c02606f40de013
theorem v27 : nSafe 38 38 p27 159 864=true := by decide +kernel
def p28 : NCover := tree 0x1940deb0b0c63f0c7c5862c3027ad0b0c58635b161aa1f3109a85ec44f52dcc45e22f1618b0c5862c343d6a27f85870b0c58708bc45eb731618bbd0c5892c096a07b0b7aaaa0034006800d001a25bc1ee0f7001800c006003001a863c00600340fe067555001863c006800d4006aa003512de0f707b800c006003001800c006ab406731f819c0ce067580cf019cc7e067033a9f6ceff019c0cf019c0ce63fa03398fc0ce067033ac06780ce06731f819c53ed18fc0ce067033819c577019e033819cc7e06703fac16f0b7c16f82de3f30b785bd6a1f985bc2de16f0b785bc2de8cbc67e05303da06f5025a892c316a884c3e6a17b113b164cb2745932c98fccb265934d9e99bccd6a2ef5558beac384ff09fc4ff09fc4fe3f313f9c5e13fc27f13fc3f313f89fc4feb151e2a3951e1f9951ca8e547285940c3d6aca61730fd0fcc63e31f18f8c7c63e31f435e861c6be836c36604f5550c5892e5513fa942ca8e50317787ad44261f33bdd064d73e1930c9ae7d43d6a940d2a3942c4fe2ef5444e17b8ef677ba287cacb287943ca1e77b3bda2130f9812d0278c7c0dea81fda0c9819c0ce067033ac0678326067033819e033819e033864c0cea2bb80cf064c0ce067033b019c0cf019c0ce19314fa800d001863d4006a0034006a800d001a0034006800d001aaa0034006a00355001aa0035001aa0034006aaa809d013a027404ea809d404e809d013a809d013a809d404e809d5013a027404e809d013a02755405e80bd405eaa02f5405ea02f5405e80bd555017a02f405e80bd5017a80bd129a2535129a2535129b45f78bee5f7a565943ca1e50f28797dcbef17dcbee193129894c4a602f01780bc05e02f01780bc05e02f01780bc05e02f01780bc05e02f01780bc04e027013809c04e027013809c04e027013809c04e027013a11d08e003001800c006003001800c006003001800c006003001800c00600340f6c16f0b7c16f0b7864d029b05bc2df05bc32616f467e32f
theorem v28 : nSafe 38 38 p28 447 864=true := by decide +kernel
def p29 : NCover := tree 0xcaa07f55502ea1ccff629f53ffaa01d42fa29d57d6bfb5e78aeda01580ae2e580ac05700ae8ce602b01580ac05602b015aad3a80565cb01580ac05602b805602ba01580acce602b015d00ae805602b33980ac05602b015d00acb9602b01580ad50c7800c006800d001aa0035001a003400625bc1ee0f7001800c00681ed4136a09b08d826d51978cfe805602b8b9602b01580aea01580acce602b01580ac05605340dea04f18fa04b50c5892d5177a940d805700ae015972c05602b805700ac05719cc05602b015942d56396c9cdbf6ab0d8be71750ff500acb9602b01580ae805602b805602b33980ac05602b0f5aa2270bdaa66b3379b3cb2687cc426adbb0378d0b07b83dd55508d826c13609b40a6d1e2dc7e78b3c5c78b86f9e2d1978cfc0f6aaa4ed997f112c89691b997e44b225cd5d9c7aa3754fde94f8ffa3ed5569cbd78896e73225c44b48d912e889644b48dcced7aea29f502e9fed0e68aed3ffaaf3d5fdafad403a8a742f81fd5001a0034006800d001a003554006800d4006aa00354006a00354006800d555423a847404e809d5013a809d013a0275013a0275013a809d013aa027404e809d013a027404eaa809d013a809d5405ea80bd405ea80bd017aaaa02f405e80bd017aa02f5017a02f405ea02f405ea2535129a253544a6894ea886e4377c790dc86e43721bc437886f0cac6570cac6570cac6570cae6de32b19590dc86e253129894c05e02f01780bc05e02f01780bc05e02f01780bc05e02f01780bc05e02f013809c04e027013809c04e027013809c04e027013809c006003001800c006003001800c006003001800c006003001800c006003001800d400618f001aa04ba7018b3c59ea24b0c5c2cf167c32b1678b3e1678b3ea1678b3dda62cf1678b3c59e8c7c09e06f
theorem v29 : nSafe 38 38 p29 735 864=true := by decide +kernel
def p26 : NCover := .three p27 p28 p29
theorem v26 : nSafe 38 38 p26 159 288=true := three v27 v28 v29
def p21 : NCover := .two p22 p26
theorem v21 : nSafe 38 38 p21 15 144=true := two v22 v26
def p31 : NCover := tree 0x32828d554eae947cd070c4c02f005c62601717984ee802ee9f00b805e802f529f00b805c02e01700b805c02eaa3731a9a46347d6407430619b02daa81fd802e173802e17300bab417300b805c2e601715da29fa00b805c2e617300bc017802e17300b85ce802e017a802ef9300b805c02e01700bb005e5be017802e0174006863c00601740f6d0ebc02e0171d7805d029d005c02e3af00b8ebd037a813d41b61b362ab955c02f005e4d7805c02f5005e802e0174d1805c02e01700b805c02e0174096aa85ec44f005e00ba6bc02f401700bc01700bc017802e0174d1805c02e01743e621343d6d005d35e017a00bc01700bd005c02e9a300b805c02e01700b805c5de862c496a81bd4096a18b125aaa942d540ea2f542690f281c1bc5de1eb66185c30b185c30b185c30b7358c2e1858c2e86172031858c2c616889c2f6a17b113d40eccb665b55f996d5419aa1ed0ee8274d9e99accde85ec44f22130f9a1f3109a2130f9ab155caaf155caae3e75491e6d3243a61730fac1b30d9c1b31f386ce87ce1b30d986cc3660db027a8ebc0f6a17303fa800d001a800d87a70f4c7a63e71e9800c006800d001863d051a816d433618351a98dcd480e3eb231a84ec626a0b3416682cd5a5a8ff56feae5d55e8dfc166aaa1830cdaa3eb203918d1b98d4c0b6ac82cd059ab4b5555eb975bfa3fe33dd195ccae67b32b99ee03f4d13101880e101880e101880e101c15c406203a059880c1660b3059ab2b86fe37f86fe2031bfa8bcd862727574a3e6831898c4c6270c4c6270c4e1898c4d4c631309d828d5543660db54c2e61f490e923cda7155d430e35f0d7955c09eb287ad16e8b78bd7411f08faa2dc3d68b708f847c23f427ccf719ee32b99eccae657449618b02581bd55001a0035001c3d384063d387a6203101d298c7a63d31e98f4c0060035001863c00681fd60b985ce0b997ac23eb45eb08f85cc2e617314fb05cc2e717ac23e17315dc1730b9c11f2f585cd5029c3af875e11f2f58ebe1d7c5eb08f8ebc75e07b
theorem v31 : nSafe 38 38 p31 63 432=true := by decide +kernel
def p32 : NCover := tree 0x1595027a86cc1b6c07380e633303990ed430e35f0d7a04b580e701cc0e633321dc43b039c33303981cd125862c0de81bd554c3e6175369923c90f21af430e35f51af861c35e86bd1af861d06d86cc09ea892c316a87cc426aa0cd413a87743da99accde6cf444e17b55554dd937c9be4df43fa9eb38ba50368bce5e7169979e2f3979e2f390be217979c85e50b17787ac096aaaaa66f3359b3d543ba1ed04e83342f622744261f343d68bbd538ba7ad49bea4df4dd937d0fea50b5517a81d487a84ca06862c49604b409eaa35f0c386bd4c2e61f490e9b4c91e86cc1b606f9540a6a33f197a4e34e0e76b4136a11b04d826c0f6a07f5515daaa17d14e807a1dd8eed03e3bb1dd9ffd54399fed02e29f5554baaa760dabf7581aabff555ac2ba3db9edd03e7b73dbaabc3609ac23551af8d5803adaf6b7a9dfcfb7216e40fa16d0b685b559375182cc16b07305982cc17207cc1660b551ec0b53daa4ed985ac02e276ad6b927b177829a9fae3ddcb073dd9eecf76a8fb53f7a53e266a375431e003001a0034006800d512e003001ab433303981cc8760735001aa00380e689780e6073199800c006003588770ccc0e6073039b01ce03981cc66643b5887607380e63330398aed14fc43b039c33303981cc0feb01ce19981cc0e643b40a701cc8770ccc0e607303da81ed56271938e2718b4e1698b4c9c69dace0e8cbc67e053504da09b08d826d5001a800d001a003912e89787f800d001a18f001a07f553dd9fad51baa7ef6b3a94f3f7a3ed8c5718acc5710be21790bcc5662b85a718ac5a62d3315a4ed514fa81750e67fb45769ffd500ea17d14f43bb1ddd442f1dd8eec85e42f1dd90bc7763bb55551ec0b56656c0bd7bdb71e23ec9b53dd4b5b48fa47d23eb5b85a735fc5a62d3a7a98b4c5a62d3169d0ecc7670ecc76742ac7663b3a1d98ecdb563b31d98ecd5581afdd54bac1b553aaf8d5546c235786c135555affd3dbb0ae5509d97bd416690fc1668dfc166a6ac0b60a34146ac073416637f91bf82cc0e6073a03981cd487e0b305981ce19981cc0e684ed179c5ef03997bd02da860c336c9ab4d581cd1b98d4d502daa46347d640746a63734336183545e6c5ef2f7c5ef7af97bd4d06a173ab84ed683582cc16637f605982ce059b75c166ba8e887e43f887e43f9ffe43f21f90fc87e0a3
theorem v32 : nSafe 38 38 p32 207 432=true := by decide +kernel

end CollatzConjecture.TriplingLowClockTree
