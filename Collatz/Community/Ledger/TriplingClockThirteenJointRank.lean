import Mathlib
import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Community.Ledger.TriplingIntervalChargedExcept
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture.TriplingClockThirteenJointRank

def high (n : ℕ) : Prop := n%2097152=0
def shallow (n : ℕ) : Prop := n%147456=96787

def multiplier (n : ℕ) : ℕ :=
  if n%2097152=0 then 10 else if n%147456=96787 then 4 else 1

def rank (W : ℕ → ℕ) (n : ℕ) : ℕ := max (W n) (multiplier n*n)

theorem dominates (W : ℕ → ℕ) (n : ℕ) : W n≤rank W n := le_max_left _ _
theorem floor {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ) :
    n≤rank W n := (extendedTriplingWeight_ge n).trans ((hw.1 n).trans (dominates W n))

theorem highFund {W : ℕ → ℕ} {n : ℕ} (h : n%2097152=0) : 10*n≤rank W n := by
  simpa [rank,multiplier,h] using (le_max_right (W n) (10*n))

theorem shallowFund {W : ℕ → ℕ} {n : ℕ} (h : n%147456=96787) : 4*n≤rank W n := by
  by_cases t : n%2097152=0
  · exact (by omega : 4*n≤10*n).trans (highFund t)
  · simpa [rank,multiplier,t,h] using (le_max_right (W n) (4*n))

theorem agree {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {n : ℕ}
    (hi : n%16384≠0) (lo : n%147456≠96787) : rank W n=W n := by
  have off : n%2097152≠0 := fun h =>
    hi (Nat.mod_eq_zero_of_dvd ((by decide : 16384 ∣ 2097152).trans (Nat.dvd_of_mod_eq_zero h)))
  simpa [rank,multiplier,off,lo] using
    (max_eq_left ((extendedTriplingWeight_ge n).trans (hw.1 n)))

end CollatzConjecture.TriplingClockThirteenJointRank

namespace CollatzConjecture.TriplingClockThirteenJointTree
open TriplingIntervalChargedExcept

def cost (x : Form) : ℕ :=
  if avoids x 2097152 0 then (if avoids x 147456 96787 then 1 else 4) else 10

def allow (a s C : ℕ) (x : Form) : Bool :=
  lightS [] x && decide (cost x*x.1≤C*a ∧ cost x*x.2≤C*s)

private def ops (w : String) : List ℕ := w.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

/-- Replacements on eleven full affine leaves. Leaf coordinates and the original partition are fixed. -/
def repair (a s : ℕ) (w : List ℕ) : List ℕ :=
  if (a==3474159 && s==3981312) || (a==9962223 && s==11943936) || (a==672495 && s==11943936) then
    ops "OODDDGOOOHHIDIIIIGHOOHHOOHHIDROOHOHHHH"
  else if (a==5980911 && s==11943936) || (a==4653807 && s==11943936) then
    ops "OOODDDGOOOHOHHHHHOHODDIDDIDIDIRHOHODDIIIDIIDIIIIDGOHHOHHOHOOHHHHOOHHI"
  else if (a==1518207 && s==2654208) || (a==1813119 && s==2654208) || (a==1026687 && s==2654208) || (a==1321599 && s==2654208) then
    ops "OODDDGOOOHHIDIIIIGHOOHHOHHHOOOOOHODDIIIIRHHHH"
  else if (a==690687 && s==5308416) then
    ops "ODDDDIDGOHOOHOHOOHHHOHOHHHHHODDIDDDDDDIIIRHHHII"
  else if (a==110239 && s==663552) then
    ops "OODDDGOOOHHOHOHHORDIDIIDGOHHHOHHHODDIIDDDIDDIIIDIIIRHHH"
  else w

def mixedCheck (a s C : ℕ) (w : List ℕ) : Bool := checked (allow a s C) a s (repair a s w)
end CollatzConjecture.TriplingClockThirteenJointTree


namespace CollatzConjecture.TriplingClockThirteenJointRank
open TriplingIntervalChargedExcept TriplingClockThirteenJointTree
open private checked_sound from Collatz.Community.Ledger.TriplingIntervalChargedExcept

theorem costCovers (x : Form) (j : ℕ) : multiplier (value x j) ≤ cost x := by
  by_cases highFree : avoids x 2097152 0=true
  · have outside := avoids_sound highFree j
    by_cases lowFree : avoids x 147456 96787=true
    · simp [multiplier,cost,highFree,lowFree,outside,avoids_sound lowFree j]
    · simp [multiplier,cost,highFree,lowFree,outside] <;> split_ifs <;> decide
  · have c : cost x=10 := by simp [cost,highFree]
    rw [c]
    unfold multiplier
    split_ifs <;> decide

theorem oneLeaf {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B a s K : ℕ} {word : List ℕ} (pass : mixedCheck a s K word=true) (j : ℕ)
    (below : TriplingAgreementBelowWith (rank W) P B) (price : K*(a+s*j)<rank W B) :
    ∃ z, 0<z ∧ z<a+s*j ∧ (P (a+s*j) ↔ P z) := by
  apply checked_sound hp _ pass
  intro x pos adm paid
  obtain ⟨lit,fee⟩ := Bool.and_eq_true_iff.mp paid
  have fee' : cost x*x.1≤K*a ∧ cost x*x.2≤K*s := of_decide_eq_true fee
  have small : cost x*value x j≤K*(a+s*j) := by
    dsimp [value]
    nlinarith only [fee'.1,Nat.mul_le_mul_right j fee'.2]
  have basePrice := lightS_sound (compatibleExcept_of_compatible [] hw) lit j
  have one : 1≤cost x := by unfold cost; split_ifs <;> decide
  apply below _ pos adm
  apply lt_of_le_of_lt _ price
  apply le_trans _ small
  apply max_le
  · exact basePrice.trans (Nat.le_mul_of_pos_left _ one)
  · exact Nat.mul_le_mul_right _ (costCovers x j)

theorem intervalOfCertificate {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B n : ℕ} (below : TriplingAgreementBelowWith (rank W) P B)
    (tree : TriplingDescentWords.Tree)
    (cert : TriplingDescentWords.accepts mixedCheck 38 tree 2 1=true)
    (hn : 0<n) (fee : 38*n<rank W B) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) ?_ n hn le_rfl
  intro x hx bound
  obtain ⟨a,s,k,w,eq,pass⟩ := TriplingDescentWords.covers_tree tree 2 1 (x-2) cert
  have h : x=a+s*k := by omega
  subst x
  exact oneLeaf hp hw pass k below ((Nat.mul_le_mul_left 38 bound).trans_lt fee)

end CollatzConjecture.TriplingClockThirteenJointRank

namespace CollatzConjecture.TriplingClockThirteenJointTree
open TriplingDescentWords
open private part1 part5 part7 part11 part12 part13 part10 part14 part9 part15 part17 part19 part20 part18 part21 part16 part8 part22 part6 part4 part27 part28 part29 part26 part30 part31 part25 part32 part33 part24 part39 part40 part41 part38 part44 part45 part46 part43 part47 part42 part48 part37 part50 part52 part53 part54 part51 part55 part49 part36 part58 part59 part60 part57 part62 part63 part61 part66 part69 part71 part72 part70 part68 part73 part67 part74 part65 part75 part64 part56 part77 part79 part80 part81 part78 part76 part35 part83 part87 part89 part90 part88 part86 part91 part93 part94 part92 part85 part97 part98 part96 part99 part101 part102 part100 part95 part105 part107 part108 part106 part104 part110 part111 part109 part112 part103 part84 part114 part116 part117 part115 part118 part113 part82 part119 part34 part23 part3 part120 part2 part0 from Collatz.Community.Ledger.TriplingInitialInterval38
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
private abbrev passes (t : Tree) (a s : ℕ) := accepts mixedCheck 38 t a s=true

private theorem bin {t u : Tree} {a s : ℕ} (h : passes t a (2*s)) (k : passes u (a+s) (2*s)) :
    passes (.two t u) a s := Bool.and_eq_true_iff.mpr ⟨h,k⟩

private theorem tri {t u v : Tree} {a s : ℕ} (h : passes t a (3*s))
    (k : passes u (a+s) (3*s)) (l : passes v (a+2*s) (3*s)) : passes (.three t u v) a s :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,k⟩,l⟩

private theorem checked1 : passes part1 2 2 := by decide +kernel
private theorem checked5 : passes part5 3 16 := by decide +kernel
private theorem checked7 : passes part7 11 48 := by decide +kernel
private theorem checked11 : passes part11 27 864 := by decide +kernel
private theorem checked12 : passes part12 315 864 := by decide +kernel
private theorem checked13 : passes part13 603 864 := by decide +kernel
private theorem checked10 : passes part10 27 288 := tri checked11 checked12 checked13
private theorem checked14 : passes part14 171 288 := by decide +kernel
private theorem checked9 : passes part9 27 144 := bin checked10 checked14
private theorem checked15 : passes part15 75 144 := by decide +kernel
private theorem checked17 : passes part17 123 432 := by decide +kernel
private theorem checked19 : passes part19 267 864 := by decide +kernel
private theorem checked20 : passes part20 699 864 := by decide +kernel
private theorem checked18 : passes part18 267 432 := bin checked19 checked20
private theorem checked21 : passes part21 411 432 := by decide +kernel
private theorem checked16 : passes part16 123 144 := tri checked17 checked18 checked21
private theorem checked8 : passes part8 27 48 := tri checked9 checked15 checked16
private theorem checked22 : passes part22 43 48 := by decide +kernel
private theorem checked6 : passes part6 11 16 := tri checked7 checked8 checked22
private theorem checked4 : passes part4 3 8 := bin checked5 checked6
private theorem checked27 : passes part27 7 432 := by decide +kernel
private theorem checked28 : passes part28 151 432 := by decide +kernel
private theorem checked29 : passes part29 295 432 := by decide +kernel
private theorem checked26 : passes part26 7 144 := tri checked27 checked28 checked29
private theorem checked30 : passes part30 55 144 := by decide +kernel
private theorem checked31 : passes part31 103 144 := by decide +kernel
private theorem checked25 : passes part25 7 48 := tri checked26 checked30 checked31
private theorem checked32 : passes part32 23 48 := by decide +kernel
private theorem checked33 : passes part33 39 48 := by decide +kernel
private theorem checked24 : passes part24 7 16 := tri checked25 checked32 checked33
private theorem checked39 : passes part39 15 2592 := by decide +kernel
private theorem checked40 : passes part40 879 2592 := by decide +kernel
private theorem checked41 : passes part41 1743 2592 := by decide +kernel
private theorem checked38 : passes part38 15 864 := tri checked39 checked40 checked41
private theorem checked44 : passes part44 303 5184 := by decide +kernel
private theorem checked45 : passes part45 2031 5184 := by decide +kernel
private theorem checked46 : passes part46 3759 5184 := by decide +kernel
private theorem checked43 : passes part43 303 1728 := tri checked44 checked45 checked46
private theorem checked47 : passes part47 1167 1728 := by decide +kernel
private theorem checked42 : passes part42 303 864 := bin checked43 checked47
private theorem checked48 : passes part48 591 864 := by decide +kernel
private theorem checked37 : passes part37 15 288 := tri checked38 checked42 checked48
private theorem checked50 : passes part50 159 864 := by decide +kernel
private theorem checked52 : passes part52 447 2592 := by decide +kernel
private theorem checked53 : passes part53 1311 2592 := by decide +kernel
private theorem checked54 : passes part54 2175 2592 := by decide +kernel
private theorem checked51 : passes part51 447 864 := tri checked52 checked53 checked54
private theorem checked55 : passes part55 735 864 := by decide +kernel
private theorem checked49 : passes part49 159 288 := tri checked50 checked51 checked55
private theorem checked36 : passes part36 15 144 := bin checked37 checked49
private theorem checked58 : passes part58 63 1296 := by decide +kernel
private theorem checked59 : passes part59 495 1296 := by decide +kernel
private theorem checked60 : passes part60 927 1296 := by decide +kernel
private theorem checked57 : passes part57 63 432 := tri checked58 checked59 checked60
private theorem checked62 : passes part62 207 864 := by decide +kernel
private theorem checked63 : passes part63 639 864 := by decide +kernel
private theorem checked61 : passes part61 207 432 := bin checked62 checked63
private theorem checked66 : passes part66 351 2592 := by decide +kernel
private theorem checked69 : passes part69 1215 10368 := by decide +kernel
private theorem checked71 : passes part71 6399 20736 := by decide +kernel
private theorem checked72 : passes part72 16767 20736 := by decide +kernel
private theorem checked70 : passes part70 6399 10368 := bin checked71 checked72
private theorem checked68 : passes part68 1215 5184 := bin checked69 checked70
private theorem checked73 : passes part73 3807 5184 := by decide +kernel
private theorem checked67 : passes part67 1215 2592 := bin checked68 checked73
private theorem checked74 : passes part74 2079 2592 := by decide +kernel
private theorem checked65 : passes part65 351 864 := tri checked66 checked67 checked74
private theorem checked75 : passes part75 783 864 := by decide +kernel
private theorem checked64 : passes part64 351 432 := bin checked65 checked75
private theorem checked56 : passes part56 63 144 := tri checked57 checked61 checked64
private theorem checked77 : passes part77 111 288 := by decide +kernel
private theorem checked79 : passes part79 255 864 := by decide +kernel
private theorem checked80 : passes part80 543 864 := by decide +kernel
private theorem checked81 : passes part81 831 864 := by decide +kernel
private theorem checked78 : passes part78 255 288 := tri checked79 checked80 checked81
private theorem checked76 : passes part76 111 144 := bin checked77 checked78
private theorem checked35 : passes part35 15 48 := tri checked36 checked56 checked76
private theorem checked83 : passes part83 31 144 := by decide +kernel
private theorem checked87 : passes part87 79 2592 := by decide +kernel
private theorem checked89 : passes part89 1375 5184 := by decide +kernel
private theorem checked90 : passes part90 3967 5184 := by decide +kernel
private theorem checked88 : passes part88 1375 2592 := bin checked89 checked90
private theorem checked86 : passes part86 79 1296 := bin checked87 checked88
private theorem checked91 : passes part91 511 1296 := by decide +kernel
private theorem checked93 : passes part93 943 2592 := by decide +kernel
private theorem checked94 : passes part94 2239 2592 := by decide +kernel
private theorem checked92 : passes part92 943 1296 := bin checked93 checked94
private theorem checked85 : passes part85 79 432 := tri checked86 checked91 checked92
private theorem checked97 : passes part97 223 2592 := by decide +kernel
private theorem checked98 : passes part98 1519 2592 := by decide +kernel
private theorem checked96 : passes part96 223 1296 := bin checked97 checked98
private theorem checked99 : passes part99 655 1296 := by decide +kernel
private theorem checked101 : passes part101 1087 2592 := by decide +kernel
private theorem checked102 : passes part102 2383 2592 := by decide +kernel
private theorem checked100 : passes part100 1087 1296 := bin checked101 checked102
private theorem checked95 : passes part95 223 432 := tri checked96 checked99 checked100
private theorem checked105 : passes part105 367 2592 := by decide +kernel
private theorem checked107 : passes part107 1663 5184 := by decide +kernel
private theorem checked108 : passes part108 4255 5184 := by decide +kernel
private theorem checked106 : passes part106 1663 2592 := bin checked107 checked108
private theorem checked104 : passes part104 367 1296 := bin checked105 checked106
private theorem checked110 : passes part110 799 2592 := by decide +kernel
private theorem checked111 : passes part111 2095 2592 := by decide +kernel
private theorem checked109 : passes part109 799 1296 := bin checked110 checked111
private theorem checked112 : passes part112 1231 1296 := by decide +kernel
private theorem checked103 : passes part103 367 432 := tri checked104 checked109 checked112
private theorem checked84 : passes part84 79 144 := tri checked85 checked95 checked103
private theorem checked114 : passes part114 127 432 := by decide +kernel
private theorem checked116 : passes part116 271 864 := by decide +kernel
private theorem checked117 : passes part117 703 864 := by decide +kernel
private theorem checked115 : passes part115 271 432 := bin checked116 checked117
private theorem checked118 : passes part118 415 432 := by decide +kernel
private theorem checked113 : passes part113 127 144 := tri checked114 checked115 checked118
private theorem checked82 : passes part82 31 48 := tri checked83 checked84 checked113
private theorem checked119 : passes part119 47 48 := by decide +kernel
private theorem checked34 : passes part34 15 16 := tri checked35 checked82 checked119
private theorem checked23 : passes part23 7 8 := bin checked24 checked34
private theorem checked3 : passes part3 3 4 := bin checked4 checked23
private theorem checked120 : passes part120 5 4 := by decide +kernel
private theorem checked2 : passes part2 3 2 := bin checked3 checked120
private theorem checked0 : passes part0 2 1 := bin checked1 checked2

theorem existsCertificate : ∃ t : Tree, accepts mixedCheck 38 t 2 1=true := ⟨part0,checked0⟩
end CollatzConjecture.TriplingClockThirteenJointTree

namespace CollatzConjecture.TriplingClockThirteenJointRank
theorem initial_interval {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B n : ℕ} (below : TriplingAgreementBelowWith (rank W) P B)
    (pos : 0<n) (fee : 38*n<rank W B) : P n ↔ P 1 := by
  obtain ⟨t,h⟩ := TriplingClockThirteenJointTree.existsCertificate
  exact intervalOfCertificate hp hw below t h pos fee

#print axioms initial_interval
end CollatzConjecture.TriplingClockThirteenJointRank

namespace CollatzConjecture.TriplingClockThirteenJointRank
open Function
set_option maxHeartbeats 2000000

private theorem shallowResidue {b v : ℕ} (adm : b%9=1) (odd : Odd v)
    (physical : 27*b=1+8192*v) : b%147456=96787 := by
  have h : 27*b ≡ 27*96787 [MOD 16384] := by
    obtain ⟨j,hj⟩ := odd
    change (27*b)%16384=(27*96787)%16384
    rw [show (27*96787)%16384=8193 by decide +kernel]
    omega
  have h₂ := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 27) h
  have h₉ : b ≡ 96787 [MOD 9] := adm.trans (by decide +kernel : 1=96787%9)
  have cert := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 16384)).mp ⟨h₉,h₂⟩
  change b%147456=96787%147456 at cert
  exact cert.trans (Nat.mod_eq_of_lt (by decide : 96787<147456))

private theorem track {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (steps x : ℕ) :
    P x ↔ P (shortcutStep^[steps] x) := by
  induction steps with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- All physical (0,3) parents, at a single original outer parent and its current interval. -/
theorem shallowAtRank {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b v : ℕ} (adm : b%9=1) (odd : Odd v) (physical : 27*b=1+8192*v)
    (fund : 4*b≤V b)
    (interval : ∀ n, 0<n → 38*n<V b → (P n ↔ P 1)) : P b ↔ P (9*b-1) := by
  have row : b%147456=96787 := shallowResidue adm odd physical
  let j := b/147456
  have base : b=96787+147456*j := by
    simpa only [j,row] using (Nat.mod_add_div b 147456).symm
  have upper : v=319+486*j := by rw [base] at physical; omega
  have orbit : shortcutStep^[14] b=12920+19683*j := by
    rw [base,show 147456*j=2^14*(9*j) by ring,shortcutIterate_add_pow,
      show shortcutStep^[14] 96787=12920 by decide +kernel,
      show shortcutSlope 14 96787=2187 by decide +kernel]
    ring
  have middle : shortcutStep (27*v)=12920+19683*j := by
    rw [upper]; unfold shortcutStep
    split <;> rename_i h <;> simp only [Nat.even_iff] at h <;> omega
  have head := track hp 14 b
  rw [orbit,←middle] at head
  have donated := head.trans (hp (27*v)).symm
  have tail : P (9*b-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) (u:=b) (v:=v) (by omega)
      (by decide : 2≤13) (by decide : 3=0+2 ∨ 3=0+3) (by norm_num; omega))
  have low := interval (27*v) (by omega) ((show 38*(27*v)<4*b by omega).trans_le fund)
  have high := interval v (by omega) ((show 38*v<4*b by omega).trans_le fund)
  exact (donated.trans low).trans (tail.trans high).symm

theorem wholeShallow {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b v : ℕ} (adm : b%9=1) (odd : Odd v) (physical : 27*b=1+8192*v)
    (interval : ∀ n, 0<n → 38*n<rank W b → (P n ↔ P 1)) : P b ↔ P (9*b-1) := by
  have boundary : b%147456=96787 := shallowResidue adm odd physical
  exact shallowAtRank hp adm odd physical (shallowFund boundary) interval

#print axioms wholeShallow
end CollatzConjecture.TriplingClockThirteenJointRank
