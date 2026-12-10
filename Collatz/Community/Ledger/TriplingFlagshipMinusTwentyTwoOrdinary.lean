import Collatz.Community.Ledger.TriplingJoint224225Six

/-! The literal flagship centre B=-22, with one oversized 235 comparison
replaced by two lower laps and eleven upper laps of the centre -8 square.
Credits: TriplingFlagshipMinusTwentyTwo supplies both original arms;
TriplingPairedCycleMerger supplies the three-comparison square mechanism.
All eight final purchases use the original physical parent and ordinary rank.
This closes the stated mixed cylinder, not the whole 214 profile. -/
namespace CollatzConjecture.TriplingFlagshipMinusTwentyTwoOrdinary
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def parent : Form := (857579733438223158475595613623345986282717162,929932746671863145322511609352211435991597056)
def upper : Form := (7718217600944008426280360522610113876544454457,8369394720046768307902604484169902923924373504)
def common : Form := (418740104217882401599411920714524407364607,454068723960870676427007621754009490230272)
def lowerWord : String := "HOHHHHIOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"
def upperWord : String := "IIOOOHOOHOHOOHHHOHHOOHHIDIIDIIDIIDIDDIIIDDDHHHIIDDDGOOOHHIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIDDIIIRHHHOODDDGOOOHHOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHODDIIIOOOHHOHHOOHHOHHOHHHHHHIIIIIIIIII"

private theorem lower_checked :
    follow (pay TriplingJoint224225Six.marks parent.1 parent.2) parent
      (digits lowerWord) = some common := by decide +kernel
private theorem upper_checked :
    follow (pay TriplingJoint224225Six.marks parent.1 parent.2) upper
      (digits upperWord) = some common := by decide +kernel

/-- No interval is needed: every literal helper is free at Six and strictly
below the same original parent. Prices suffice for any compatible rank. -/
theorem at_original_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (price : Prices TriplingJoint224225Six.marks V) (j : ℕ)
    (budget : value parent j ≤ V (value parent j))
    (below : TriplingAgreementBelowWith V P (value parent j)) :
    P (value parent j) ↔ P (9*value parent j-1) := by
  have left := g_label hp price budget below lower_checked
  have right := g_label hp price budget below upper_checked
  have top : value upper j=9*value parent j-1 := by
    simp only [value,parent,upper];omega
  rw [top] at right
  exact left.trans right.symm

/-- The complete arithmetic progression at the literal ordinary Six rank. -/
theorem at_six {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith TriplingJoint224225Six.rank P (value parent j)) :
    P (value parent j) ↔ P (9*value parent j-1) := by
  apply at_original_prices hp (prices _) j _ below
  unfold rank
  split <;> omega

/-- Exact CRT description: it includes every cofactor satisfying both displayed
precision bounds, hence exact binary heights of 2+9k are unbounded. -/
theorem domain (k : ℕ) :
    (131072 ∣ 2+9*k ∧ 3^79 ∣ k) ↔ ∃ j : ℕ, k=5955414815543216378302747316828791571407758+6457866296332382953628552842723690527719424*j := by
  constructor
  · rintro ⟨binary, ⟨z,hz⟩⟩
    norm_num at hz
    rw [hz] at binary ⊢
    have hb : (2+9*(49269609804781974438694403402127765867*z))%131072=0 := Nat.mod_eq_zero_of_dvd binary
    have hc : (5099*(2+9*(49269609804781974438694403402127765867*z)))%131072=0 := by
      rw [Nat.mul_mod, hb]
    norm_num [Nat.mul_add, Nat.mul_assoc, Nat.add_mod, Nat.mul_mod] at hc
    have hr : z%131072=120874 := by
      clear binary hz hb
      omega
    refine ⟨z/131072,?_⟩
    have division := Nat.mod_add_div z 131072
    rw [hr] at division
    calc
      49269609804781974438694403402127765867*z =
          49269609804781974438694403402127765867*(120874+131072*(z/131072)) :=
        congrArg (fun n : ℕ => 49269609804781974438694403402127765867*n) division.symm
      _ = _ := by ring
  · rintro ⟨j,rfl⟩
    constructor <;> norm_num [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]

/-- All k with 2^17 | 2+9k and 3^79 | k. The same original Below is preserved. -/
theorem mixed_cylinder {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (binary : 131072 ∣ 2+9*k) (ternary : 3^79 ∣ k)
    (below : TriplingAgreementBelowWith TriplingJoint224225Six.rank P (10+144*k)) :
    P (10+144*k) ↔ P (9*(10+144*k)-1) := by
  obtain ⟨j,rfl⟩ := (domain k).mp ⟨binary,ternary⟩
  have eq : 10+144*(5955414815543216378302747316828791571407758+6457866296332382953628552842723690527719424*j)=value parent j := by
    simp only [value,parent];ring
  rw [eq] at below ⊢
  exact at_six hp j below

#print axioms lower_checked
#print axioms upper_checked
#print axioms at_original_prices
#print axioms at_six
#print axioms domain
#print axioms mixed_cylinder
end CollatzConjecture.TriplingFlagshipMinusTwentyTwoOrdinary
