import Collatz.Community.Ledger.TriplingSelectiveScaledRank

/-! Profile303, outer height two, internal minus-five height at least31.
With z=78+486j and 2^31 dividing z, the lower and upper labels are reduced
into the SAME original38-interval. All eight purchases are235 parents.
The scaled rank keeps their integer grades and funds the off-centre bridge. -/
namespace CollatzConjecture.TriplingClockThreeInnerMinusFiveTail
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 100000

def parent (k : ℕ) : ℕ := 374139373339+618475290624*k
def upper (k : ℕ) : ℕ := 1262720385019+2087354105856*k
def lowerExit (k : ℕ) : ℕ := 2466250751+4076863488*k
def upperExit (k : ℕ) : ℕ := 4932501503+8153726976*k

private def helpers : List Form := [(11364483465208,18786186952704),(12135803387896,20061226008576),(710280216568,1174136684544),(758487711736,1253826625536),(215504279043832,356241767399424),(7191587192824,11888133931008),(1420560433144,2348273369088),(1516975423480,2507653251072)]
private def allowed (c : Form) : Bool := decide (c∈helpers)

private theorem lower_checked :
    follow allowed (374139373339,618475290624) (digits "OOHOOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIII") = some (2466250751,4076863488) := by
  decide +kernel

private theorem upper_checked :
    follow allowed (1262720385019,2087354105856) (digits "OOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHDIDDIIDDIDDDIIDIDIIDIIIDDDIIDDDIDIDIIDDIIIRHHHOOOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIII") = some (4932501503,8153726976) := by
  decide +kernel

private theorem labels {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (k : ℕ)
    (fees : ∀ c∈helpers, V (value c k)<V B) :
    (P (parent k) ↔ P (lowerExit k)) ∧ (P (upper k) ↔ P (upperExit k)) := by
  have gate : ∀ c : Form, 0<value c k → value c k%9=1 → allowed c=true →
      (P (value c k) ↔ P (9*value c k-1)) := by
    intro c pc ac yes
    have member : c∈helpers := by simpa only [allowed,decide_eq_true_eq] using yes
    exact below _ pc ac (fees c member)
  constructor
  · exact walk_label hp gate (digits "OOHOOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIII") (374139373339,618475290624) (2466250751,4076863488) lower_checked
  · exact walk_label hp gate (digits "OOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHDIDDIIDDIDDDIIDIDIIDIIIDDDIIDDDIDIDIIDDIIIRHHHOOOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIII") (1262720385019,2087354105856) (4932501503,8153726976) upper_checked

/-- Complete comparison on the internal minus-five tail. The interval premise
and original-parent Below remain explicit; no whole303 closure is asserted. -/
theorem agreement {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (free_parent : permit bl (91,576)=true) (k : ℕ)
    (below : TriplingAgreementBelowWith (TriplingSelectiveScaledRank.weight bl) P (parent k))
    (interval : ∀ n, 0<n → 38*n<parent k → (P n ↔ P 1)) :
    P (parent k) ↔ P (upper k) := by
  have free : Free bl (parent k) := by
    have h := permit_free free_parent (649547523+1073741824*k)
    change Free bl (91+576*(649547523+1073741824*k)) at h
    convert h using 1 <;> simp only [parent] <;> omega
  have outside : parent k%576≠568 := by simp only [parent]; omega
  have original_price : TriplingSelectiveScaledRank.weight bl (parent k)=4*parent k := by
    unfold TriplingSelectiveScaledRank.weight
    rw [if_neg outside,rank_free free]
  have fees : ∀ c∈helpers,
      TriplingSelectiveScaledRank.weight bl (value c k)<TriplingSelectiveScaledRank.weight bl (parent k) := by
    intro c member
    simp only [helpers,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change TriplingSelectiveScaledRank.weight bl (11364483465208+18786186952704*k)<_
      rw [original_price]
      have price : TriplingSelectiveScaledRank.weight bl (11364483465208+18786186952704*k)≤1911+3159*k := by
        rw [TriplingSelectiveScaledRank.weight_at_discount (by omega)]
        have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
          (n:=11364483465208+18786186952704*k) (a:=33) (b:=3) (q:=49+81*k)
          (by decide) (by decide) (by omega) (by ring)
        convert h using 1 <;> ring
      simp only [parent]
      omega
    · change TriplingSelectiveScaledRank.weight bl (12135803387896+20061226008576*k)<_
      rw [original_price]
      have price : TriplingSelectiveScaledRank.weight bl (12135803387896+20061226008576*k)≤2058+3402*k := by
        rw [TriplingSelectiveScaledRank.weight_at_discount (by omega)]
        have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
          (n:=12135803387896+20061226008576*k) (a:=22) (b:=10) (q:=49+81*k)
          (by decide) (by decide) (by omega) (by ring)
        convert h using 1 <;> ring
      simp only [parent]
      omega
    · change TriplingSelectiveScaledRank.weight bl (710280216568+1174136684544*k)<_
      rw [original_price]
      have price : TriplingSelectiveScaledRank.weight bl (710280216568+1174136684544*k)≤1715+2835*k := by
        rw [TriplingSelectiveScaledRank.weight_at_discount (by omega)]
        have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
          (n:=710280216568+1174136684544*k) (a:=29) (b:=3) (q:=49+81*k)
          (by decide) (by decide) (by omega) (by ring)
        convert h using 1 <;> ring
      simp only [parent]
      omega
    · change TriplingSelectiveScaledRank.weight bl (758487711736+1253826625536*k)<_
      rw [original_price]
      have price : TriplingSelectiveScaledRank.weight bl (758487711736+1253826625536*k)≤1862+3078*k := by
        rw [TriplingSelectiveScaledRank.weight_at_discount (by omega)]
        have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
          (n:=758487711736+1253826625536*k) (a:=18) (b:=10) (q:=49+81*k)
          (by decide) (by decide) (by omega) (by ring)
        convert h using 1 <;> ring
      simp only [parent]
      omega
    · change TriplingSelectiveScaledRank.weight bl (215504279043832+356241767399424*k)<_
      rw [original_price]
      have price : TriplingSelectiveScaledRank.weight bl (215504279043832+356241767399424*k)≤1122418120020+1855425871872*k := by
        rw [TriplingSelectiveScaledRank.weight_at_discount (by omega)]
        have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
          (n:=215504279043832+356241767399424*k) (a:=8) (b:=2) (q:=93534843335+154618822656*k)
          (by decide) (by decide) (by omega) (by ring)
        convert h using 1 <;> ring
      simp only [parent]
      omega
    · change TriplingSelectiveScaledRank.weight bl (7191587192824+11888133931008*k)<_
      rw [original_price]
      have price : TriplingSelectiveScaledRank.weight bl (7191587192824+11888133931008*k)≤1960+3240*k := by
        rw [TriplingSelectiveScaledRank.weight_at_discount (by omega)]
        have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
          (n:=7191587192824+11888133931008*k) (a:=26) (b:=7) (q:=49+81*k)
          (by decide) (by decide) (by omega) (by ring)
        convert h using 1 <;> ring
      simp only [parent]
      omega
    · change TriplingSelectiveScaledRank.weight bl (1420560433144+2348273369088*k)<_
      rw [original_price]
      have price : TriplingSelectiveScaledRank.weight bl (1420560433144+2348273369088*k)≤1764+2916*k := by
        rw [TriplingSelectiveScaledRank.weight_at_discount (by omega)]
        have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
          (n:=1420560433144+2348273369088*k) (a:=30) (b:=3) (q:=49+81*k)
          (by decide) (by decide) (by omega) (by ring)
        convert h using 1 <;> ring
      simp only [parent]
      omega
    · change TriplingSelectiveScaledRank.weight bl (1516975423480+2507653251072*k)<_
      rw [original_price]
      have price : TriplingSelectiveScaledRank.weight bl (1516975423480+2507653251072*k)≤1911+3159*k := by
        rw [TriplingSelectiveScaledRank.weight_at_discount (by omega)]
        have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
          (n:=1516975423480+2507653251072*k) (a:=19) (b:=10) (q:=49+81*k)
          (by decide) (by decide) (by omega) (by ring)
        convert h using 1 <;> ring
      simp only [parent]
      omega
  have both := labels hp below k fees
  have low := interval (lowerExit k) (by simp only [lowerExit]; omega)
    (by simp only [lowerExit,parent]; omega)
  have high := interval (upperExit k) (by simp only [upperExit]; omega)
    (by simp only [upperExit,parent]; omega)
  exact both.1.trans (low.trans (high.symm.trans both.2.symm))

/-- The parametrization contains every303 height-two input with the stated
internal height; no odd cofactor or further ternary restriction is omitted. -/
theorem agreement_of_height {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (free_parent : permit bl (91,576)=true) (j : ℕ)
    (height : 2147483648∣78+486*j)
    (below : TriplingAgreementBelowWith (TriplingSelectiveScaledRank.weight bl) P (91+576*j))
    (interval : ∀ n, 0<n → 38*n<91+576*j → (P n ↔ P 1)) :
    P (91+576*j) ↔ P (307+1944*j) := by
  obtain ⟨t,ht⟩ := height
  have rem : t%243=147 := by omega
  have ej : j=649547523+1073741824*(t/243) := by omega
  have ep : 91+576*j=parent (t/243) := by simp only [parent]; omega
  have eu : 307+1944*j=upper (t/243) := by simp only [upper]; omega
  rw [ep] at below interval ⊢
  rw [eu]
  exact agreement hp free_parent (t/243) below interval

#print axioms agreement
#print axioms agreement_of_height
end CollatzConjecture.TriplingClockThreeInnerMinusFiveTail
