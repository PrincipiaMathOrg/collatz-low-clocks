import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingClockThreeFifthsTree


/-! First purchases are prefix certificates, not interval descent certificates.
The original induction parent B and its budget remain fixed throughout. -/
namespace CollatzConjecture.TriplingClockTwoFirstPurchase
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow small small_sound test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive PrefixCover where
  | leaf (pre : List ℕ) (helper : Form) (reverse : Bool)
  | three (left middle right : PrefixCover)
def endpoint (reverse : Bool) (helper : Form) : Form :=
  if reverse then helper else (9*helper.1-1,9*helper.2)

def prefixCheck (bl : List (ℕ × ℕ)) (a s : ℕ)
    (pre : List ℕ) (helper : Form) (reverse : Bool) : Bool :=
  decide (pre.all (fun op => decide (op<4))=true ∧
    follow (pay bl (38*a) (38*s)) (a,s)
      (pre ++ [if reverse then 5 else 4]) = some (endpoint reverse helper) ∧
    permit bl helper=true ∧ small (38*a) (38*s) 1 helper=true ∧
    helper.1%9=1 ∧ helper.2%9=0)

def prefixSafe (bl : List (ℕ × ℕ)) : PrefixCover → ℕ → ℕ → Bool
  | .leaf pre helper reverse, a, s => prefixCheck bl a s pre helper reverse
  | .three l m r, a, s =>
      prefixSafe bl l a (3*s) && prefixSafe bl m (a+s) (3*s) &&
      prefixSafe bl r (a+2*s) (3*s)

def FirstPurchase (bl : List (ℕ × ℕ)) (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ c, 0<c ∧ c%9=1 ∧ Free bl c ∧ c<38*n ∧
    ((P n ↔ P (9*c-1)) ∨ (P n ↔ P c))

private theorem endpoint_value {helper : Form} (h : helper.1%9=1)
    (reverse : Bool) (k : ℕ) :
    value (endpoint reverse helper) k =
      if reverse then value helper k else 9*value helper k-1 := by
  cases reverse
  · simp only [endpoint, Bool.false_eq_true, ↓reduceIte, value]
    have pos : 0<helper.1 := by omega
    simp only [Nat.mul_add, Nat.mul_assoc]
    omega
  · rfl

theorem prefixCheck_sound {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices bl V) {B a s k : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (budget : 38*(a+s*k) ≤ V B)
    {pre : List ℕ} {helper : Form} {reverse : Bool}
    (checked : prefixCheck bl a s pre helper reverse=true) :
    FirstPurchase bl P (a+s*k) := by
  simp only [prefixCheck, decide_eq_true_eq] at checked
  obtain ⟨_ordinary,walk,ok,smallEnough,adm,div⟩ := checked
  have hadm : value helper k%9=1 := test_mod _ _ _ _ _ adm div
  have hpos : 0<value helper k := by omega
  have hfree := permit_free ok k
  have hsmall : value helper k < 38*(a+s*k) := by
    have h := small_sound smallEnough k
    simp only [one_mul] at h
    convert h using 1 <;> ring
  have budget' : 38*a+(38*s)*k ≤ V B := by
    convert budget using 1 <;> ring
  have lab := g_label hp price budget' below walk
  rw [endpoint_value adm] at lab
  refine ⟨value helper k,hpos,hadm,hfree,hsmall,?_⟩
  cases reverse
  · exact Or.inl lab
  · exact Or.inr lab

theorem prefixSafe_sound {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices bl V) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (t : PrefixCover) (a s k : ℕ)
    (checked : prefixSafe bl t a s=true)
    (budget : 38*(a+s*k) ≤ V B) : FirstPurchase bl P (a+s*k) := by
  induction t generalizing a s k with
  | leaf pre helper reverse => exact prefixCheck_sound hp price below budget checked
  | three l m r hl hm hr =>
    simp only [prefixSafe,Bool.and_eq_true] at checked
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ checked.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ checked.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ checked.2 budget

theorem prices_append {base extra : List (ℕ × ℕ)} {V : ℕ → ℕ}
    (price : Prices base V) : Prices (base++extra) V := by
  intro x k h
  have hh : permit base x=true ∧ permit extra x=true := by
    simpa only [permit,List.all_append,Bool.and_eq_true] using h
  exact price x k hh.1

theorem free_append_left {base extra : List (ℕ × ℕ)} {c : ℕ}
    (h : Free (base++extra) c) : Free base c := by
  intro z hz
  exact h z (List.mem_append.mpr (Or.inl hz))

/-- The original six cofactor classes, from the source decider. -/
def sixCofactors : List ℕ := [12196,25777,30880,31096,46189,57124]

/-- An overapproximation that ignores the binary cylinder entirely.
Only helper freedom is asserted for this list; no global interval is assumed. -/
def broadSix : List (ℕ × ℕ) :=
  [(944784,195130),(944784,412426),(944784,494074),
   (944784,497530),(944784,739018),(944784,913978)]

def SelectiveCharge (J c : ℕ) : Prop :=
  ∃ t, c+6=16*t ∧ t%59049∈sixCofactors ∧ t%2^J=2^J-1

private theorem cofactor_mod {c t r : ℕ} (eq : c+6=16*t)
    (ht : t%59049=r) (pos : 0<r) (top : r<59049) :
    c%944784=16*r-6 := by
  have teq : t=r+59049*(t/59049) := by
    simpa only [ht] using (Nat.mod_add_div t 59049).symm
  have ceq : c=16*r-6+944784*(t/59049) := by omega
  have small : 16*r-6<944784 := by omega
  rw [ceq,Nat.add_mod,Nat.mul_mod]
  simp [Nat.mod_eq_of_lt small]

theorem no_selective_of_broad {c : ℕ} (h : Free broadSix c) (J : ℕ) :
    ¬SelectiveCharge J c := by
  rintro ⟨t,eq,member,_⟩
  have h₁ : c%944784≠195130 := h (944784,195130) (by simp [broadSix])
  have h₂ : c%944784≠412426 := h (944784,412426) (by simp [broadSix])
  have h₃ : c%944784≠494074 := h (944784,494074) (by simp [broadSix])
  have h₄ : c%944784≠497530 := h (944784,497530) (by simp [broadSix])
  have h₅ : c%944784≠739018 := h (944784,739018) (by simp [broadSix])
  have h₆ : c%944784≠913978 := h (944784,913978) (by simp [broadSix])
  simp only [sixCofactors,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ht|ht|ht|ht|ht|ht
  all_goals
    have hm := cofactor_mod eq ht (by omega) (by omega)
    norm_num at hm
    omega

#print axioms prefixCheck_sound
#print axioms prefixSafe_sound
#print axioms no_selective_of_broad
end CollatzConjecture.TriplingClockTwoFirstPurchase


/-! Exact prefix cover from JulianJuan's n-5d69cc0c4d.
This file verifies first purchases, not a global interval or whole profile.
The literal [(9216,4672),(4608,2368),(4608,3520),(4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(1099511627776,1099511627759),(1099511627776,1099511627768),(1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),(16,9),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,32),(1024,64),(1024,704),(1024,192)]/W31 masks are separately bound to canonical definitions.
The ten-mark list is a proposed successor; no global interval is assumed. -/
namespace CollatzConjecture.TriplingClockTwoFirstPurchase
open TriplingAffineRoute TriplingChargedClassRank
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def w29 : List (ℕ × ℕ) := [(9216,4672),(4608,2368),(4608,3520),(4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(1099511627776,1099511627759),(1099511627776,1099511627768),(1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),(16,9),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,32),(1024,64),(1024,704),(1024,192)]
def w31 : List (ℕ × ℕ) := [(2304,1504),(2304,928)]++w29
def ten : List (ℕ × ℕ) := [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(576,136),(576,172),(576,280)]

def sourceA : ℕ := 1125899906842623
def sourceS : ℕ := 3377699720527872

def cover47 : PrefixCover := (.three (.three (.three (.three (.leaf [2,0] (3377699720527870,820781032088272896) false) (.three (.three (.leaf [2,0] (276971377083285502,7387029288794456064) false) (.three (.leaf [2,0] (2739314473348104190,22161087866383368192) false) (.leaf [2,0] (10126343762142560254,22161087866383368192) false) (.three (.three (.three (.three (.leaf [2,0] (17513373050937016318,1795048117177052823552) false) (.leaf [2,0] (615862745443287957502,1795048117177052823552) false) (.three (.leaf [2,0] (1214212117835638898686,5385144351531158470656) false) (.leaf [2,0,0,0,0,3,3,0,0,3,3,3] (1408999762529948021752,2521439330575174336512) true) (.leaf [2,0] (4804308352189744545790,5385144351531158470656) false))) (.leaf [2,0] (216963163848387330046,598349372392350941184) false) (.leaf [2,0] (416412954645837643774,598349372392350941184) false)) (.leaf [2,0] (83996636650087120894,199449790797450313728) false) (.leaf [2,0] (150479900249237225470,199449790797450313728) false)) (.leaf [2,0] (39674460917320384510,66483263599150104576) false) (.leaf [2,0] (61835548783703752702,66483263599150104576) false))) (.leaf [2,0] (5201657569612922878,7387029288794456064) false)) (.leaf [2,0] (1097752409171558398,2462343096264818688) false) (.leaf [2,0] (1918533441259831294,2462343096264818688) false)) (.leaf [2,0] (550565054446043134,820781032088272896) false)) (.leaf [2,0] (94575592174780414,273593677362757632) false) (.leaf [2,0] (185773484629032958,273593677362757632) false)) (.leaf [2,0] (33776997205278718,91197892454252544) false) (.leaf [2,0] (64176294690029566,91197892454252544) false)) (.leaf [2,0] (13510798882111486,30399297484750848) false) (.three (.leaf [2,0] (23643898043695102,91197892454252544) false) (.three (.three (.leaf [2,0] (54043195528445950,820781032088272896) false) (.leaf [2,0] (327636872891203582,820781032088272896) false) (.three (.leaf [2,0] (601230550253961214,2462343096264818688) false) (.three (.leaf [2,0] (1422011582342234110,7387029288794456064) false) (.three (.leaf [2,0] (3884354678607052798,22161087866383368192) false) (.leaf [2,0] (11271383967401508862,22161087866383368192) false) (.three (.leaf [2,0] (18658413256195964926,66483263599150104576) false) (.leaf [2,0] (40819501122579333118,66483263599150104576) false) (.three (.leaf [2,0] (62980588988962701310,199449790797450313728) false) (.leaf [2,0] (129463852588112805886,199449790797450313728) false) (.three (.leaf [2,0] (195947116187262910462,598349372392350941184) false) (.leaf [2,0] (395396906984713224190,598349372392350941184) false) (.three (.leaf [2,0] (594846697782163537918,1795048117177052823552) false) (.three (.leaf [2,0] (1193196070174514479102,5385144351531158470656) false) (.leaf [2,0] (2988244187351567302654,5385144351531158470656) false) (.leaf [2,0,0,0,0,3,0] (51021784581638614679530,57441539749665690353664) false)) (.leaf [2,0] (1791545442566865420286,1795048117177052823552) false)))))) (.leaf [2,0] (6346697774871871486,7387029288794456064) false)) (.leaf [2,0] (2242792614430507006,2462343096264818688) false))) (.leaf [2,0] (145241087982698494,273593677362757632) false) (.leaf [2,0] (236438980436951038,273593677362757632) false)) (.leaf [2,0] (84442493013196798,91197892454252544) false)))

theorem cover47_checked :
    prefixSafe (w31++broadSix) cover47 sourceA sourceS=true := by
  decide +kernel

theorem source_parameter {n : ℕ} (bin : n%1125899906842624=1125899906842623)
    (ter : n%3=0) : ∃ k, n=sourceA+sourceS*k := by
  let q := n/1125899906842624
  have eqn : n=1125899906842623+1125899906842624*q := by
    simpa only [q,bin] using (Nat.mod_add_div n 1125899906842624).symm
  have qm : q%3=0 := by
    have h := congrArg (fun x : ℕ => x%3) eqn
    norm_num [Nat.add_mod,Nat.mul_mod,ter] at h
    exact h.symm
  have hq : q=3*(q/3) := by
    simpa only [qm,zero_add] using (Nat.mod_add_div q 3).symm
  refine ⟨q/3,?_⟩
  change n=1125899906842623+3377699720527872*(q/3)
  calc n = 1125899906842623+1125899906842624*q := eqn
    _ = 1125899906842623+1125899906842624*(3*(q/3)) :=
      congrArg (fun x => 1125899906842623+1125899906842624*x) hq
    _ = 1125899906842623+3377699720527872*(q/3) := by ring

theorem first_purchase_w31 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith (rank w31) P B)
    (budget : 38*n ≤ rank w31 B)
    (bin : n%1125899906842624=1125899906842623) (ter : n%3=0) :
    FirstPurchase (w31++broadSix) P n := by
  obtain ⟨k,rfl⟩ := source_parameter bin ter
  exact prefixSafe_sound hp (prices_append (prices w31)) below cover47
    sourceA sourceS k cover47_checked budget

theorem w29_prices : Prices (w31++broadSix) (rank w29) := by
  intro x k h
  have both := permit_free h k
  have free31 := free_append_left both
  have free29 : Free w29 (value x k) := by
    intro c hc
    apply free31 c
    exact List.mem_append.mpr (Or.inr hc)
  exact (rank_free free29).le

theorem first_purchase_w29 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith (rank w29) P B)
    (budget : 38*n ≤ rank w29 B)
    (bin : n%1125899906842624=1125899906842623) (ter : n%3=0) :
    FirstPurchase (w31++broadSix) P n := by
  obtain ⟨k,rfl⟩ := source_parameter bin ter
  exact prefixSafe_sound hp w29_prices below cover47
    sourceA sourceS k cover47_checked budget

theorem purchase_avoids_every_depth {P : ℕ → Prop} {n : ℕ}
    (p : FirstPurchase (w31++broadSix) P n) :
    ∃ c, 0<c ∧ c%9=1 ∧ Free w31 c ∧ (∀ J, ¬SelectiveCharge J c) ∧
      c<38*n ∧ ((P n↔P (9*c-1)) ∨ (P n↔P c)) := by
  obtain ⟨c,pos,adm,free,fee,lab⟩ := p
  have sixFree : Free broadSix c := by
    intro x hx
    exact free x (List.mem_append.mpr (Or.inr hx))
  exact ⟨c,pos,adm,free_append_left free,no_selective_of_broad sixFree,fee,lab⟩

/-- At the literal ten-mark successor, one word suffices for all ternary cases. -/
theorem ten_prefix_checked : prefixCheck (ten++broadSix) sourceA sourceS
    [2,0] (3*sourceA+1,3*sourceS) false=true := by decide +kernel

theorem ten_first_purchase {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith (rank ten) P B)
    (budget : 38*n ≤ rank ten B)
    (bin : n%1125899906842624=1125899906842623) (ter : n%3=0) :
    FirstPurchase (ten++broadSix) P n := by
  obtain ⟨k,rfl⟩ := source_parameter bin ter
  exact prefixCheck_sound hp (prices_append (prices ten)) below budget ten_prefix_checked

def minusA : ℕ := 1003086745004230574079
def minusS : ℕ := 1795048117177052823552
def minusWord : List ℕ := [2,0,0,0,0,3,3,0,0,3,3,3,5,1]

theorem minus_six_checked : gPlain (w31++broadSix) minusA minusS 38 38 minusWord=true := by
  decide +kernel

theorem minus_six_descent {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B k : ℕ}
    (below : TriplingAgreementBelowWith (rank w31) P B)
    (budget : 38*(minusA+minusS*k) ≤ rank w31 B) :
    ∃ y : ℕ, 0 < y ∧ y < minusA + minusS*k ∧ (P (minusA+minusS*k) ↔ P y) := by
  have h : gSafe (w31++broadSix) 38 38
      (.word minusWord) minusA minusS=true := minus_six_checked
  obtain ⟨y,pos,fee,lab⟩ := gSafe_sound hp (prices_append (prices w31)) below
    (.word minusWord) minusA minusS k h budget
  exact ⟨y,pos,by omega,lab⟩

#print axioms cover47_checked
#print axioms first_purchase_w31
#print axioms first_purchase_w29
#print axioms purchase_avoids_every_depth
#print axioms ten_first_purchase
#print axioms minus_six_descent
end CollatzConjecture.TriplingClockTwoFirstPurchase

namespace CollatzConjecture.TriplingClockTwoFirstPurchase
open TriplingChargedClassRank

/-- Literal masks are bound to the current checked definitions, not feed labels. -/
theorem canonical_w29 : TriplingClockThreeDepthSixTree.banned=w29 := by decide +kernel
theorem canonical_w31 : TriplingClockThreeFifthsTree.banned=w31 := by decide +kernel

/-- All binary depths of the six proposed refinements, at the actual W31 rank.
The external induction parent B is unchanged; this is only a first purchase. -/
theorem canonical_first_purchase {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith TriplingClockThreeFifthsTree.rank P B)
    (budget : 38*n ≤ TriplingClockThreeFifthsTree.rank B)
    (bin : n%1125899906842624=1125899906842623) (ter : n%3=0) :
    ∃ c, 0<c ∧ c%9=1 ∧ TriplingClockThreeFifthsTree.Free c ∧
      (∀ J, ¬SelectiveCharge J c) ∧ c<38*n ∧
      ((P n↔P (9*c-1)) ∨ (P n↔P c)) := by
  have rank_eq : TriplingClockThreeFifthsTree.rank=rank w31 := by
    funext x
    change rank TriplingClockThreeFifthsTree.banned x=rank w31 x
    rw [canonical_w31]
  rw [rank_eq] at below budget
  have result := purchase_avoids_every_depth (first_purchase_w31 hp below budget bin ter)
  change ∃ c, 0<c ∧ c%9=1 ∧ Free TriplingClockThreeFifthsTree.banned c ∧
    (∀ J, ¬SelectiveCharge J c) ∧ c<38*n ∧
    ((P n↔P (9*c-1)) ∨ (P n↔P c))
  simpa only [canonical_w31] using result

theorem canonical_first_purchase_w29 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith TriplingClockThreeDepthSixTree.rank P B)
    (budget : 38*n ≤ TriplingClockThreeDepthSixTree.rank B)
    (bin : n%1125899906842624=1125899906842623) (ter : n%3=0) :
    ∃ c, 0<c ∧ c%9=1 ∧ TriplingClockThreeDepthSixTree.Free c ∧
      (∀ J, ¬SelectiveCharge J c) ∧ c<38*n ∧
      ((P n↔P (9*c-1)) ∨ (P n↔P c)) := by
  have rank_eq : TriplingClockThreeDepthSixTree.rank=rank w29 := by
    funext x
    change rank TriplingClockThreeDepthSixTree.banned x=rank w29 x
    rw [canonical_w29]
  rw [rank_eq] at below budget
  obtain ⟨c,pos,adm,free31,off,fee,lab⟩ :=
    purchase_avoids_every_depth (first_purchase_w29 hp below budget bin ter)
  have free29 : Free w29 c := by
    intro x hx
    exact free31 x (List.mem_append.mpr (Or.inr hx))
  refine ⟨c,pos,adm,?_,off,fee,lab⟩
  change Free TriplingClockThreeDepthSixTree.banned c
  simpa only [canonical_w29] using free29

#print axioms canonical_w29
#print axioms canonical_w31
#print axioms canonical_first_purchase
#print axioms canonical_first_purchase_w29
end CollatzConjecture.TriplingClockTwoFirstPurchase
