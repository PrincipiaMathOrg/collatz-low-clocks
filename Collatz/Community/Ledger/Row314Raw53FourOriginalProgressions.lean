import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314Raw53FourOriginalProgressions
open Row314RegisteredCarryCharts (FootEntry UsedEntry Chart buyer check)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def Paid (s : ℕ) := ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
  Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s) → ThreeLowPairRank.Q P (buyer s)

private def foot_b243_102_0 : FootEntry :=
  ⟨⟨1590706,1119744⟩, Row314FootRank.b243_102[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_102, .b243_102, .of243_102, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_184_13 : FootEntry :=
  ⟨⟨1968562,1119744⟩, Row314FootRank.b243_184[13]'(by decide +kernel),
    ⟨Row314FootRank.b243_184, .b243_184, .of243_184, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_206_0 : FootEntry :=
  ⟨⟨2069938,1119744⟩, Row314FootRank.b243_206[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_206, .b243_206, .of243_206, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_22_0 : FootEntry :=
  ⟨⟨1222066,1119744⟩, Row314FootRank.b243_22[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_22, .b243_22, .of243_22, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_19_0 : FootEntry :=
  ⟨⟨461746,373248⟩, Row314FootRank.b81_19[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_19, .b81_19, .of81_19, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_73_0 : FootEntry :=
  ⟨⟨710578,373248⟩, Row314FootRank.b81_73[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_73, .b81_73, .of81_73, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_1540_2 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_1540[2]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_1540, .breplace2187_1540, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_71_5 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_71[5]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_71, .breplace243_71, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_335_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_335[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_335, .breplace729_335, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_488_9 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_488[9]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_488, .breplace729_488, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_537_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_537[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_537, .breplace729_537, List.getElem_mem (by decide +kernel)⟩⟩

private def donor11916 : Chart := ⟨foot_b243_206_0,unit_replace729_488_9,(87248712194430909,144115188075855872),(23963574516291,39582418599936),11916,19683,77,false⟩
private theorem priced11916 : check donor11916 = true := by decide +kernel
private theorem pay11916 (k : ℕ) : Paid (11916+19683*k) := by
  intro P inv prior
  exact Row314RegisteredCarryCharts.original donor11916 priced11916 k inv prior

private def donor8531 : Chart := ⟨foot_b243_102_0,unit_replace729_537_0,(7808048128373541,18014398509481984),(38601800439345,89060441849856),8531,19683,77,true⟩
private theorem priced8531 : check donor8531 = true := by decide +kernel
private theorem pay8531 (k : ℕ) : Paid (8531+19683*k) := by
  intro P inv prior
  exact Row314RegisteredCarryCharts.original donor8531 priced8531 k inv prior

private def donor947 : Chart := ⟨foot_b243_22_0,unit_replace2187_1540_2,(221944872824541705,4611686018427387904),(52915781217,1099511627776),947,19683,79,true⟩
private theorem priced947 : check donor947 = true := by decide +kernel
private theorem pay947 (k : ℕ) : Paid (947+19683*k) := by
  intro P inv prior
  exact Row314RegisteredCarryCharts.original donor947 priced947 k inv prior

private def donor9310 : Chart := ⟨foot_b243_184_13,unit_replace243_71_5,(5680672924170192,36028797018963968),(56168763044161,356241767399424),9310,59049,74,true⟩
private theorem priced9310 : check donor9310 = true := by decide +kernel
private theorem pay9310 (k : ℕ) : Paid (9310+59049*k) := by
  intro P inv prior
  exact Row314RegisteredCarryCharts.original donor9310 priced9310 k inv prior

private def donor28993 : Chart := ⟨foot_b81_19_0,unit_replace729_335_0,(72459353827293253113,147573952589676412928),(6793064421308742478,13835058055282163712),28993,59049,80,true⟩
private theorem priced28993 : check donor28993 = true := by decide +kernel
private theorem pay28993 (k : ℕ) : Paid (28993+59049*k) := by
  intro P inv prior
  exact Row314RegisteredCarryCharts.original donor28993 priced28993 k inv prior

private def donor48676 : Chart := ⟨foot_b81_73_0,unit_replace729_335_0,(121650671357185390755,147573952589676412928),(11404750439736130382,13835058055282163712),48676,59049,80,true⟩
private theorem priced48676 : check donor48676 = true := by decide +kernel
private theorem pay48676 (k : ℕ) : Paid (48676+59049*k) := by
  intro P inv prior
  exact Row314RegisteredCarryCharts.original donor48676 priced48676 k inv prior

def residues : List ℕ := [11916,8531,947,9310]

theorem original (r : ℕ) (hr : r ∈ residues) (k : ℕ) : Paid (r+19683*k) := by
  simp only [residues,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact pay11916 k
  · exact pay8531 k
  · exact pay947 k
  · have split : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases split with h | h | h
    · have who : 9310+19683*k = 9310+59049*(k/3) := by omega
      rw [who]
      intro P inv prior
      exact pay9310 (k/3) inv prior
    · have who : 9310+19683*k = 28993+59049*(k/3) := by omega
      rw [who]
      intro P inv prior
      exact pay28993 (k/3) inv prior
    · have who : 9310+19683*k = 48676+59049*(k/3) := by omega
      rw [who]
      intro P inv prior
      exact pay48676 (k/3) inv prior

private def inverse : ℕ → ℕ
  | 13 => 9842
  | 14 => 4921
  | 15 => 12302
  | 16 => 6151
  | 17 => 12917
  | 18 => 16300
  | 19 => 8150
  | 20 => 4075
  | 21 => 11879
  | 22 => 15781
  | 23 => 17732
  | 24 => 8866
  | 25 => 4433
  | 26 => 12058
  | 27 => 6029
  | 28 => 12856
  | 29 => 6428
  | 30 => 3214
  | 31 => 1607
  | 32 => 10645
  | 33 => 15164
  | 34 => 7582
  | 35 => 3791
  | 36 => 11737
  | 37 => 15710
  | 38 => 7855
  | 39 => 13769
  | 40 => 16726
  | 41 => 8363
  | 42 => 14023
  | 43 => 16853
  | 44 => 18268
  | 45 => 9134
  | 46 => 4567
  | 47 => 12125
  | 48 => 15904
  | 49 => 7952
  | 50 => 3976
  | 51 => 1988
  | 52 => 994
  | 53 => 497
  | 54 => 10090
  | 55 => 5045
  | 56 => 12364
  | 57 => 6182
  | 58 => 3091
  | 59 => 11387
  | 60 => 15535
  | 61 => 17609
  | 62 => 18646
  | 63 => 9323
  | 64 => 14503
  | 65 => 17093
  | _ => 0

def first (g : Guard) (r : ℕ) := ((r+19683-g.nativeRow.2.1%19683)*inverse g.nativeRow.1)%19683

private def valid (g : Guard) : Bool :=
  residues.all fun r => decide (raw g.nativeRow (first g r)%19683=r)

private theorem table : guards.all valid = true := by decide +kernel

theorem first_spec (g : Guard) (hg : g ∈ guards) (r : ℕ) (hr : r ∈ residues) :
    first g r < 19683 ∧ raw g.nativeRow (first g r)%19683=r := by
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  have h := List.all_eq_true.mp table g hg
  unfold valid at h
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- Every lift of each of the four progressions at the original signed buyer. -/
theorem signed_original (g : Guard) (hg : g ∈ guards) (r : ℕ) (hr : r ∈ residues) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer g (first g r+19683*j))) :
    ThreeLowPairRank.Q P (signedBuyer g (first g r+19683*j)) := by
  rw [same_buyer g hg] at prior ⊢
  let x := raw g.nativeRow (first g r)
  have eqn : x=r+19683*(x/19683) := by
    have hz : x%19683=r := (first_spec g hg r hr).2
    omega
  have addr : raw g.nativeRow (first g r+19683*j) = r+19683*(x/19683+g.nativeRow.2.2*j) := by
    calc
      _ = x+19683*(g.nativeRow.2.2*j) := by unfold x raw val; ring
      _ = _ := by rw [Nat.mul_add]; omega
  rw [addr] at prior ⊢
  exact original r hr _ inv prior

#print axioms original
#print axioms first_spec
#print axioms signed_original
end CollatzConjecture.Row314Raw53FourOriginalProgressions
