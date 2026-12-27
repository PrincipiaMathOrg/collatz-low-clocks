import Collatz.Community.Ledger.Profile214GapThreeTower
import Collatz.Community.Ledger.DirectedPrefixSourceRule

namespace CollatzConjecture.GapThreeCofinalHelper
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open private paper_at from Collatz.Community.Ledger.DirectedPrefixSourceRule

def height (j : ℕ) := 245+39366*j
def quotient (j : ℕ) := 2^(height j)/59049
def k (j : ℕ) := 677300+1119744*quotient j
def B (j : ℕ) := 10+144*k j
def C (j : ℕ) := 2^(height j+11)-6
def tB (j : ℕ) := 1321+2187*quotient j
def tC (j : ℕ) := 76+128*quotient j

set_option exponentiation.threshold 40000 in
private theorem residue (j : ℕ) : 2^(height j) = 35717+59049*quotient j := by
  have period : Nat.ModEq 59049 (2^39366) 1 := by decide +kernel
  have init : Nat.ModEq 59049 (2^245) 35717 := by decide +kernel
  have rem : 2^(height j)%59049=35717 := by
    have m := init.mul (period.pow j)
    simpa [height,pow_add,pow_mul,Nat.ModEq] using m
  have eq := Nat.mod_add_div (2^(height j)) 59049
  unfold quotient
  omega

private def rB : RequestRay := ⟨12799,6912,136522,73728⟩
private def rC : RequestRay := ⟨118063,82944,1344826,944784⟩
private theorem memB : rB ∈ paperRequests :=
  List.mem_append_left _ (show rB ∈ initialRequests by decide)
set_option maxRecDepth 8192 in
private theorem memC : rC ∈ paperRequests :=
  paper_at 2 59 _ _ (by decide +kernel) rfl (by decide +kernel)

private theorem data_eq (j : ℕ) :
    4+27*k j = 2^(height j+9) ∧ parent rB (tB j) = B j ∧
    source rB (tB j) = 2^(height j+8)-1 ∧ parent rC (tC j) = C j ∧
    168103+118098*tC j = 2^(height j+8)-1 ∧ 4*C j=3*B j+10 ∧ C j<B j := by
  simp only [k,B,C,tB,tC,rB,rC,parent,source,pow_add]
  rw [residue j]
  norm_num; omega

private theorem tick {n f x : ℕ} (floor : n≤x) :
    drops n (f+1) x = drops n f (shortcutStep x) := by
  simp [drops,Nat.not_lt.mpr floor]

private theorem prefix9 (t f : ℕ) :
    shortcutStep^[9] (118063+82944*t)=168103+118098*t ∧
    drops (118063+82944*t) (f+9) (118063+82944*t) =
      drops (118063+82944*t) f (168103+118098*t) := by
  have h0 : shortcutStep (118063+82944*t) = 177095+124416*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  have h1 : shortcutStep (177095+124416*t) = 265643+186624*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  have h2 : shortcutStep (265643+186624*t) = 398465+279936*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  have h3 : shortcutStep (398465+279936*t) = 597698+419904*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  have h4 : shortcutStep (597698+419904*t) = 298849+209952*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  have h5 : shortcutStep (298849+209952*t) = 448274+314928*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  have h6 : shortcutStep (448274+314928*t) = 224137+157464*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  have h7 : shortcutStep (224137+157464*t) = 336206+236196*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  have h8 : shortcutStep (336206+236196*t) = 168103+118098*t := by
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  constructor
  · simp only [iterate_succ_apply,iterate_zero_apply,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  · rw [tick (by omega), h0, tick (by omega), h1, tick (by omega), h2, tick (by omega), h3, tick (by omega), h4, tick (by omega), h5, tick (by omega), h6, tick (by omega), h7, tick (by omega), h8]

theorem cofinal_witness (j : ℕ) :
    4+27*k j=2^(height j+9) ∧ S (B j) ∧ S (C j) ∧
    OneFamilyChainEndToEnd.V (C j)<B j ∧ 4*C j=3*B j+10 ∧
    shortcutStep^[9] (source rC (tC j))=2^(height j+8)-1 := by
  obtain ⟨phase,hb,src,hc,exit,price,less⟩ := data_eq j
  have low : S (B j) := by
    rw [←hb]
    change sparse Nat.size paperRequests _=true
    apply sparse_of_request memB (by decide)
    · rw [hb]; unfold B; omega
    · rw [src]; exact TriplingMersenneSurvival.survives _
  let n := 118063+82944*tC j
  have le : n ≤ 2^(height j+8)-1 := by dsimp [n]; rw [←exit]; omega
  have seed := TriplingMersenneSurvival.survives_prefix n (height j+8) 1 (by decide) (by simpa using le)
  simp only [one_mul] at seed
  have safe := (prefix9 (tC j) (height j+8)).2
  rw [exit,seed] at safe
  have powpos : 0 < (2:ℕ)^(height j+8) := by positivity
  have size : Nat.size n ≤ height j+8 := Nat.size_le.mpr (by omega)
  have live : drops n n.size n=false := by
    cases chk : drops n n.size n with
    | false => rfl
    | true =>
      have bad := drops_mono n (height j+8+9) n.size n (by omega) chk
      exact Bool.noConfusion (bad.symm.trans safe)
  have high : S (C j) := by
    rw [←hc]
    change sparse Nat.size paperRequests _=true
    apply sparse_of_request memC (by decide)
    · change (1344826+944784*tC j)%144=10; omega
    · exact live
  have rank : OneFamilyChainEndToEnd.V (C j) = C j := by
    change sparse Nat.size paperRequests (C j)=true at high
    change (if sparse Nat.size paperRequests (C j)=true then C j else 9*196609*C j)=C j
    exact ite_eq_left high
  exact ⟨phase,low,high,rank.trans_lt less,price,(prefix9 (tC j) 0).1.trans exit⟩


theorem lands_larger (j : ℕ) :
    shortcutStep^[height j+11] (C j) = 3^(height j+8)-1 := by
  let q := 2^(height j+7)
  have pq : 0<q := by dsimp [q]; positivity
  have hc : C j = 16*q-6 := by
    unfold C q
    rw [show height j+11=(height j+7)+4 by omega,pow_add]
    omega
  have even (x : ℕ) (e : x%2=0) : shortcutStep x=x/2 := by
    rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr e)]
  have odd (x : ℕ) (e : x%2=1) : shortcutStep x=(3*x+1)/2 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
  have a : shortcutStep (16*q-6)=8*q-3 := by rw [even _ (by omega)]; omega
  have b : shortcutStep (8*q-3)=12*q-4 := by rw [odd _ (by omega)]; omega
  have c : shortcutStep (12*q-4)=6*q-2 := by rw [even _ (by omega)]; omega
  have d : shortcutStep (6*q-2)=q*3-1 := by rw [even _ (by omega)]; omega
  have init : shortcutStep^[4] (C j) = q*3-1 := by
    rw [hc]; simp only [iterate_succ_apply,iterate_zero_apply,a,b,c,d]
  rw [show height j+11=(height j+7)+4 by omega,iterate_add_apply,init]
  exact (AdjacentMergeRow18717.odd_run (height j+7) 3 (by decide)).trans
    (by rw [show height j+8=(height j+7)+1 by omega,pow_succ (3:ℕ) (height j+7)])

theorem nine_step_source (j : ℕ) :
    729 * source rC (tC j) + 1321 = 2^(height j+17) := by
  unfold source rC tC
  rw [pow_add,residue j]
  norm_num; omega

end CollatzConjecture.GapThreeCofinalHelper
