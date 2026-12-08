import Collatz.Community.Ledger.TriplingDyadicRankOddPhase
import Collatz.Community.Ledger.TriplingDyadicRankHighClocks

namespace CollatzConjecture.TriplingAffinePriceBank
open TriplingAffineRoute TriplingDescentWords
open private checked checked_sound fits fits_sound avoids avoids_sound walk walk_label
  from Collatz.Ledger.TriplingIntervalRoute

/-- A permitted affine gate costs at most the stated multiple of its value. -/
structure Rule where
  permit : Form → Bool
  fee : Form → ℕ

def Prices (r : Rule) (V : ℕ → ℕ) : Prop :=
  ∀ x k, r.permit x=true → V (value x k) ≤ r.fee x * value x k

def checkDescent (r : Rule) (a s F : ℕ) (w : List ℕ) : Bool :=
  checked (fun x => r.permit x && fits a s F (r.fee x) x) a s w

theorem interval_of_cover {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule} {F B n : ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (price : Prices r V)
    (cover : Covers (checkDescent r) F)
    (below : TriplingAgreementBelowWith V P B) (hn : 0<n) (small : F*n<V B) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) _ _ hn le_rfl
  intro z hz hzn
  obtain ⟨a,s,k,w,rfl,pass⟩ := cover z hz
  apply checked_sound hp _ pass
  intro x pos adm afford
  obtain ⟨allowed,bound⟩ := Bool.and_eq_true_iff.mp afford
  exact below _ pos adm ((price x k allowed).trans_lt
    ((fits_sound k bound).trans_lt ((Nat.mul_le_mul_left F hzn).trans_lt small)))
def checkExit (r : Rule) (a s F den : ℕ) (w : List ℕ) : Bool :=
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  match walk (fun x => r.permit x && small (r.fee x) x) (a,s) w with
  | none => false
  | some x => decide (0<x.1) && small den x

theorem exit_sound {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} {r : Rule} (oracle : Prices r W) {B a s F den : ℕ} {w : List ℕ}
    (pass : checkExit r a s F den w=true) (k : ℕ)
    (budget : F*(a+s*k) ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  have bound {fee : ℕ} {x : Form} (h : small fee x=true) : fee*value x k < F*(a+s*k) := by
    obtain ⟨base,slope⟩ := of_decide_eq_true h
    dsimp [value]; nlinarith only [base,Nat.mul_le_mul_right k slope]
  let pay (x : Form) := r.permit x && small (r.fee x) x
  change (match walk pay (a,s) w with | none => false | some x => decide (0<x.1) && small den x)=true at pass
  cases path : walk pay (a,s) w with
  | none => simp [path] at pass
  | some x =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨value x k,by dsimp [value]; have := pass.1; omega,bound pass.2,?_⟩
    apply walk_label hp _ w (a,s) x path
    intro c hc hm paid
    obtain ⟨free,size⟩ := Bool.and_eq_true_iff.mp paid
    exact below _ hc hm ((oracle c k free).trans_lt ((bound size).trans_le budget))
abbrev sparseMod : ℕ := 705841640443892003065823232
abbrev sparseResidue : ℕ := 444678841622456290934438419

def maskRule : Rule :=
  ⟨fun x => light x && avoids x 256 0 && avoids x 512 128,
   fun x => if avoids x sparseMod sparseResidue && avoids x 512 384 then 1 else 4⟩

def mask (n : ℕ) : Prop := n%256=0 ∨ n%512=128 ∨ n%4=1
instance (n : ℕ) : Decidable (mask n) := inferInstanceAs (Decidable (n%256=0 ∨ n%512=128 ∨ n%4=1))

def rank (base : ℕ → ℕ) (n : ℕ) : ℕ :=
  if mask n then max (base n) (152*n)
  else if n%sparseMod=sparseResidue ∨ n%512=384 then max (base n) (4*n) else base n

theorem bounds {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n≤rank base n ∧ rank base n≤2^20*n := by
  unfold rank
  split
  · exact ⟨le_max_left ..,max_le (hb.2.1 n) (Nat.mul_le_mul_right n (by decide))⟩
  · split
    · exact ⟨le_max_left ..,max_le (hb.2.1 n) (Nat.mul_le_mul_right n (by decide))⟩
    · exact ⟨le_rfl,hb.2.1 n⟩

theorem sparse_budget (base : ℕ → ℕ) {n : ℕ} (physical : n%sparseMod=sparseResidue) :
    4*n≤rank base n := by
  simp only [rank,physical,true_or,ite_true]
  split
  · exact (Nat.mul_le_mul_right n (by decide : 4≤152)).trans (le_max_right ..)
  · exact le_max_right ..

theorem prices {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices maskRule (rank base) := by
  intro x k test
  change (light x && avoids x 256 0 && avoids x 512 128)=true at test
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨lt,off256⟩,off128⟩ := test
  have off : ¬ mask (value x k) := by
    simp only [mask,not_or]
    exact ⟨avoids_sound off256 k,avoids_sound off128 k,TriplingDyadicRankOddPhase.light_mod_four lt k⟩
  have cheap := light_sound hb lt k
  rw [rank,ite_eq_right off]
  change (if value x k%sparseMod=sparseResidue ∨ value x k%512=384 then _ else _) ≤
    (if avoids x sparseMod sparseResidue && avoids x 512 384 then 1 else 4)*value x k
  by_cases safe : (avoids x sparseMod sparseResidue && avoids x 512 384)=true
  · obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp safe
    simpa [safe,avoids_sound s k,avoids_sound t k] using cheap
  · rw [ite_eq_right safe]
    split
    · exact max_le (cheap.trans (by omega)) le_rfl
    · omega

open private part0 from Collatz.Community.Ledger.TriplingInitialInterval38
open private decode lowerRow from Collatz.Community.Ledger.TriplingDyadicRankHighClocks

private def choose (a s : ℕ) (w : List ℕ) : List ℕ :=
  if a=104959 ∧ s=165888 then decode "OOOOOOOOOHODDIIIIIIIIIDGOHHIDIIGHOHOOOOHODDIIIRHHHIII" else w

private def check (a s F : ℕ) (w : List ℕ) : Bool := checkDescent maskRule a s F (choose a s w)
private abbrev ok' (t : Tree) (a s : ℕ) := accepts check 38 t a s = true
private theorem b2 {x y : Tree} {a s : ℕ} (l : ok' x a (2*s)) (r : ok' y (a+s) (2*s)) :
    ok' (.two x y) a s := Bool.and_eq_true_iff.mpr ⟨l,r⟩
private theorem b3 {x y z : Tree} {a s : ℕ} (l : ok' x a (3*s))
    (m : ok' y (a+s) (3*s)) (r : ok' z (a+2*s) (3*s)) :
    ok' (.three x y z) a s := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,m⟩,r⟩
open private part1 part5 part7 part11 part12 part13 part14 part15 part17 part19 part20 part21 part22 part27 part28 part29 part30 part31 part32 part33 part39 part40 part41 part44 part45 part46 part47 part48 part50 part52 part53 part54 part55 part58 part59 part60 part62 part63 part66 part69 part71 part72 part73 part74 part75 part77 part79 part80 part81 part83 part87 part89 part90 part91 part93 part94 part97 part98 part99 part101 part102 part105 part107 part108 part110 part111 part112 part114 part116 part117 part118 part119 part120 from Collatz.Community.Ledger.TriplingInitialInterval38

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
private theorem p1 : ok' part1 2 2 := by decide +kernel
private theorem p5 : ok' part5 3 16 := by decide +kernel
private theorem p7 : ok' part7 11 48 := by decide +kernel
private theorem p11 : ok' part11 27 864 := by decide +kernel
private theorem p12 : ok' part12 315 864 := by decide +kernel
private theorem p13 : ok' part13 603 864 := by decide +kernel
private theorem p14 : ok' part14 171 288 := by decide +kernel
private theorem p15 : ok' part15 75 144 := by decide +kernel
private theorem p17 : ok' part17 123 432 := by decide +kernel
private theorem p19 : ok' part19 267 864 := by decide +kernel
private theorem p20 : ok' part20 699 864 := by decide +kernel
private theorem p21 : ok' part21 411 432 := by decide +kernel
private theorem p22 : ok' part22 43 48 := by decide +kernel
private theorem p27 : ok' part27 7 432 := by decide +kernel
private theorem p28 : ok' part28 151 432 := by decide +kernel
private theorem p29 : ok' part29 295 432 := by decide +kernel
private theorem p30 : ok' part30 55 144 := by decide +kernel
private theorem p31 : ok' part31 103 144 := by decide +kernel
private theorem p32 : ok' part32 23 48 := by decide +kernel
private theorem p33 : ok' part33 39 48 := by decide +kernel
private theorem p39 : ok' part39 15 2592 := by decide +kernel
private theorem p40 : ok' part40 879 2592 := by decide +kernel
private theorem p41 : ok' part41 1743 2592 := by decide +kernel
private theorem p44 : ok' part44 303 5184 := by decide +kernel
private theorem p45 : ok' part45 2031 5184 := by decide +kernel
private theorem p46 : ok' part46 3759 5184 := by decide +kernel
private theorem p47 : ok' part47 1167 1728 := by decide +kernel
private theorem p48 : ok' part48 591 864 := by decide +kernel
private theorem p50 : ok' part50 159 864 := by decide +kernel
private theorem p52 : ok' part52 447 2592 := by decide +kernel
private theorem p53 : ok' part53 1311 2592 := by decide +kernel
private theorem p54 : ok' part54 2175 2592 := by decide +kernel
private theorem p55 : ok' part55 735 864 := by decide +kernel
private theorem p58 : ok' part58 63 1296 := by decide +kernel
private theorem p59 : ok' part59 495 1296 := by decide +kernel
private theorem p60 : ok' part60 927 1296 := by decide +kernel
private theorem p62 : ok' part62 207 864 := by decide +kernel
private theorem p63 : ok' part63 639 864 := by decide +kernel
private theorem p66 : ok' part66 351 2592 := by decide +kernel
private theorem p69 : ok' part69 1215 10368 := by decide +kernel
private theorem p71 : ok' part71 6399 20736 := by decide +kernel
private theorem p72 : ok' part72 16767 20736 := by decide +kernel
private theorem p73 : ok' part73 3807 5184 := by decide +kernel
private theorem p74 : ok' part74 2079 2592 := by decide +kernel
private theorem p75 : ok' part75 783 864 := by decide +kernel
private theorem p77 : ok' part77 111 288 := by decide +kernel
private theorem p79 : ok' part79 255 864 := by decide +kernel
private theorem p80 : ok' part80 543 864 := by decide +kernel
private theorem p81 : ok' part81 831 864 := by decide +kernel
private theorem p83 : ok' part83 31 144 := by decide +kernel
private theorem p87 : ok' part87 79 2592 := by decide +kernel
private theorem p89 : ok' part89 1375 5184 := by decide +kernel
private theorem p90 : ok' part90 3967 5184 := by decide +kernel
private theorem p91 : ok' part91 511 1296 := by decide +kernel
private theorem p93 : ok' part93 943 2592 := by decide +kernel
private theorem p94 : ok' part94 2239 2592 := by decide +kernel
private theorem p97 : ok' part97 223 2592 := by decide +kernel
private theorem p98 : ok' part98 1519 2592 := by decide +kernel
private theorem p99 : ok' part99 655 1296 := by decide +kernel
private theorem p101 : ok' part101 1087 2592 := by decide +kernel
private theorem p102 : ok' part102 2383 2592 := by decide +kernel
private theorem p105 : ok' part105 367 2592 := by decide +kernel
private theorem p107 : ok' part107 1663 5184 := by decide +kernel
private theorem p108 : ok' part108 4255 5184 := by decide +kernel
private theorem p110 : ok' part110 799 2592 := by decide +kernel
private theorem p111 : ok' part111 2095 2592 := by decide +kernel
private theorem p112 : ok' part112 1231 1296 := by decide +kernel
private theorem p114 : ok' part114 127 432 := by decide +kernel
private theorem p116 : ok' part116 271 864 := by decide +kernel
private theorem p117 : ok' part117 703 864 := by decide +kernel
private theorem p118 : ok' part118 415 432 := by decide +kernel
private theorem p119 : ok' part119 47 48 := by decide +kernel
private theorem p120 : ok' part120 5 4 := by decide +kernel
private theorem checked_cover : ok' part0 2 1 := (b2 p1 (b2 (b2 (b2 p5 (b3 p7 (b3 (b2 (b3 p11 p12 p13) p14) p15 (b3 p17 (b2 p19 p20) p21)) p22)) (b2 (b3 (b3 (b3 p27 p28 p29) p30 p31) p32 p33) (b3 (b3 (b2 (b3 (b3 p39 p40 p41) (b2 (b3 p44 p45 p46) p47) p48) (b3 p50 (b3 p52 p53 p54) p55)) (b3 (b3 p58 p59 p60) (b2 p62 p63) (b2 (b3 p66 (b2 (b2 p69 (b2 p71 p72)) p73) p74) p75)) (b2 p77 (b3 p79 p80 p81))) (b3 p83 (b3 (b3 (b2 p87 (b2 p89 p90)) p91 (b2 p93 p94)) (b3 (b2 p97 p98) p99 (b2 p101 p102)) (b3 (b2 p105 (b2 p107 p108)) (b2 p110 p111) p112)) (b3 p114 (b2 p116 p117) p118)) p119))) p120))

theorem interval_cover : Covers (checkDescent maskRule) 38 := by
  intro n hn
  obtain ⟨a,s,k,w,e,pass⟩ := covers_tree (check:=check) (C:=38) part0 2 1 (n-2) checked_cover
  exact ⟨a,s,k,choose a s w,by clear * - hn e; omega,pass⟩

theorem initial_interval {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (oracle : Prices maskRule V) {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (price : 38*n<V B) : P n ↔ P 1 :=
  interval_of_cover hp oracle interval_cover below pos price

theorem high_words : ∀ (i : Fin 9) (j : Fin 2), i.val≠0 ∨ j.val=1 →
    let row := lowerRow i.val (2+j.val)
    checkExit maskRule row.1 (2^22*9) (2^i.val) 869 (decode row.2)=true := by decide +kernel

#print axioms interval_of_cover
#print axioms exit_sound
#print axioms prices
#print axioms interval_cover
#print axioms high_words
end CollatzConjecture.TriplingAffinePriceBank
