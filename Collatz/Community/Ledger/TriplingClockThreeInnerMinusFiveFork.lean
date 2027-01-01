import Collatz.Community.Ledger.TriplingSelectiveScaleParameter

/-! A whole internal-minus-five tail, closed by one fork whose two arms merge
at the same label. All comparisons use the original parent and Below.
The W16 application requires the original parent and213/303 helper cells free;
it does not require an interval hypothesis. -/
namespace CollatzConjecture.TriplingClockThreeInnerMinusFiveFork
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 100000

def parent (k : ℕ) : ℕ := 2213659+9437184*k
def upper (k : ℕ) : ℕ := 7471099+31850496*k
def forkLabel (k : ℕ) : ℕ := 155647+663552*k
def leftLabel (k : ℕ) : ℕ := 77823+331776*k
def rightLabel (k : ℕ) : ℕ := 311295+1327104*k
def outlet (k : ℕ) : ℕ := 19455+82944*k

def helpers : List Form := [(67239928,286654464),(71803576,306110016),(233470,995328),(466939,1990656),(787960,3359232),(933886,3981312),(1867771,7962624),(3151864,13436928),(1912601656,8153726976),(15956344,68024448)]
private def allowed (c : Form) : Bool := decide (c∈helpers)

private theorem prefix_checked :
    follow allowed (2213659,9437184) (digits "OOHOOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIII") = some (155647,663552) := by
  decide +kernel

private theorem left_checked :
    follow allowed (77823,331776) (digits "ODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") = some (19455,82944) := by
  decide +kernel

private theorem right_checked :
    follow allowed (311295,1327104) (digits "ODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") = some (19455,82944) := by
  decide +kernel

private theorem upper_checked :
    follow allowed (7471099,31850496) (digits "OOHOOHODDIDDDDIDIIIDDDGOOOHHOHOOOHHOHHHHHHIRHHHIIIIIIIDGOHHIDIIGHOHOOOOHODDIIIRHHHIIII") = some (19455,82944) := by
  decide +kernel

/-- Rank-agnostic merger: every helper price is charged to the SAME original B.
Both alternatives of the tower fork reach the identical upper label outlet. -/
theorem agreement_at_original_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (k : ℕ)
    (fees : ∀ c∈helpers, V (value c k)<V B) :
    P (parent k) ↔ P (upper k) := by
  have gate : ∀ c : Form, 0<value c k → value c k%9=1 → allowed c=true →
      (P (value c k) ↔ P (9*value c k-1)) := by
    intro c pc ac yes
    have member : c∈helpers := by simpa only [allowed,decide_eq_true_eq] using yes
    exact below _ pc ac (fees c member)
  have prefix_label : P (parent k) ↔ P (forkLabel k) :=
    walk_label hp gate (digits "OOHOOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIII") (2213659,9437184) (155647,663552) prefix_checked
  have left_label : P (leftLabel k) ↔ P (outlet k) :=
    walk_label hp gate (digits "ODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") (77823,331776) (19455,82944) left_checked
  have right_label : P (rightLabel k) ↔ P (outlet k) :=
    walk_label hp gate (digits "ODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") (311295,1327104) (19455,82944) right_checked
  have upper_label : P (upper k) ↔ P (outlet k) :=
    walk_label hp gate (digits "OOHOOHODDIDDDDIDIIIDDDGOOOHHOHOOOHHOHHHHHHIRHHHIIIIIIIDGOHHIDIIGHOHOOOOHODDIIIRHHHIIII") (7471099,31850496) (19455,82944) upper_checked
  have branch := tower_fork hp (x:=forkLabel k) (by simp only [forkLabel]; omega)
  have half : (forkLabel k-1)/2=leftLabel k := by simp only [forkLabel,leftLabel]; omega
  have twice : 2*forkLabel k+1=rightLabel k := by simp only [forkLabel,rightLabel]; omega
  rw [half,twice] at branch
  rcases branch with low | high
  · exact prefix_label.trans (low.trans (left_label.trans upper_label.symm))
  · exact prefix_label.trans (high.trans (right_label.trans upper_label.symm))

theorem agreement {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (free_parent : permit bl (91,576)=true)
    (free213 : permit bl (3070,4608)=true)
    (free303 : permit bl (6139,9216)=true) (k : ℕ)
    (below : TriplingAgreementBelowWith (TriplingSelectiveScaleParameter.weight 16 bl) P (parent k)) :
    P (parent k) ↔ P (upper k) := by
  have free : Free bl (parent k) := by
    have h := permit_free free_parent (3843+16384*k)
    change Free bl (91+576*(3843+16384*k)) at h
    convert h using 1 <;> simp only [parent] <;> omega
  have original_price : TriplingSelectiveScaleParameter.weight 16 bl (parent k)=16*parent k := by
    rw [TriplingSelectiveScaleParameter.weight_outside (by simp only [parent]; omega),rank_free free]
  apply agreement_at_original_prices hp below k
  intro c member
  simp only [helpers,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change TriplingSelectiveScaleParameter.weight 16 bl (67239928+286654464*k)<_
    rw [original_price]
    have price : TriplingSelectiveScaleParameter.weight 16 bl (67239928+286654464*k)≤437+1863*k := by
      rw [TriplingSelectiveScaleParameter.weight_at_discount (by omega)]
      have h := TriplingSelectiveValuationRank.cost_le_witness (offset:=8)
        (n:=67239928+286654464*k) (a:=17) (b:=3) (q:=19+81*k)
        (by decide) (by decide) (by omega) (by ring)
      convert h using 1 <;> ring
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (71803576+306110016*k)<_
    rw [original_price]
    have price : TriplingSelectiveScaleParameter.weight 16 bl (71803576+306110016*k)≤494+2106*k := by
      rw [TriplingSelectiveScaleParameter.weight_at_discount (by omega)]
      have h := TriplingSelectiveValuationRank.cost_le_witness (offset:=8)
        (n:=71803576+306110016*k) (a:=6) (b:=10) (q:=19+81*k)
        (by decide) (by decide) (by omega) (by ring)
      convert h using 1 <;> ring
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (233470+995328*k)<_
    rw [original_price]
    have helper_free : Free bl (233470+995328*k) := by
      have h := permit_free free213 (50+216*k)
      change Free bl (3070+4608*(50+216*k)) at h
      convert h using 1 <;> ring
    rw [TriplingSelectiveScaleParameter.weight_outside (by omega),rank_free helper_free]
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (466939+1990656*k)<_
    rw [original_price]
    have helper_free : Free bl (466939+1990656*k) := by
      have h := permit_free free303 (50+216*k)
      change Free bl (6139+9216*(50+216*k)) at h
      convert h using 1 <;> ring
    rw [TriplingSelectiveScaleParameter.weight_outside (by omega),rank_free helper_free]
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (787960+3359232*k)<_
    rw [original_price]
    have price : TriplingSelectiveScaleParameter.weight 16 bl (787960+3359232*k)≤323+1377*k := by
      rw [TriplingSelectiveScaleParameter.weight_at_discount (by omega)]
      have h := TriplingSelectiveValuationRank.cost_le_witness (offset:=8)
        (n:=787960+3359232*k) (a:=9) (b:=4) (q:=19+81*k)
        (by decide) (by decide) (by omega) (by ring)
      convert h using 1 <;> ring
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (933886+3981312*k)<_
    rw [original_price]
    have helper_free : Free bl (933886+3981312*k) := by
      have h := permit_free free213 (202+864*k)
      change Free bl (3070+4608*(202+864*k)) at h
      convert h using 1 <;> ring
    rw [TriplingSelectiveScaleParameter.weight_outside (by omega),rank_free helper_free]
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (1867771+7962624*k)<_
    rw [original_price]
    have helper_free : Free bl (1867771+7962624*k) := by
      have h := permit_free free303 (202+864*k)
      change Free bl (6139+9216*(202+864*k)) at h
      convert h using 1 <;> ring
    rw [TriplingSelectiveScaleParameter.weight_outside (by omega),rank_free helper_free]
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (3151864+13436928*k)<_
    rw [original_price]
    have price : TriplingSelectiveScaleParameter.weight 16 bl (3151864+13436928*k)≤361+1539*k := by
      rw [TriplingSelectiveScaleParameter.weight_at_discount (by omega)]
      have h := TriplingSelectiveValuationRank.cost_le_witness (offset:=8)
        (n:=3151864+13436928*k) (a:=11) (b:=4) (q:=19+81*k)
        (by decide) (by decide) (by omega) (by ring)
      convert h using 1 <;> ring
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (1912601656+8153726976*k)<_
    rw [original_price]
    have price : TriplingSelectiveScaleParameter.weight 16 bl (1912601656+8153726976*k)≤33204890+141557760*k := by
      rw [TriplingSelectiveScaleParameter.weight_at_discount (by omega)]
      have h := TriplingSelectiveValuationRank.cost_le_witness (offset:=8)
        (n:=1912601656+8153726976*k) (a:=6) (b:=2) (q:=3320489+14155776*k)
        (by decide) (by decide) (by omega) (by ring)
      convert h using 1 <;> ring
    simp only [parent]
    omega
  · change TriplingSelectiveScaleParameter.weight 16 bl (15956344+68024448*k)<_
    rw [original_price]
    have price : TriplingSelectiveScaleParameter.weight 16 bl (15956344+68024448*k)≤437+1863*k := by
      rw [TriplingSelectiveScaleParameter.weight_at_discount (by omega)]
      have h := TriplingSelectiveValuationRank.cost_le_witness (offset:=8)
        (n:=15956344+68024448*k) (a:=7) (b:=8) (q:=19+81*k)
        (by decide) (by decide) (by omega) (by ring)
      convert h using 1 <;> ring
    simp only [parent]
    omega

/-- Every profile303 outer-height2 input with internal height at least15.
No cofactor or phase is omitted. The rank and free-helper premises are explicit. -/
theorem agreement_of_height {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (free_parent : permit bl (91,576)=true)
    (free213 : permit bl (3070,4608)=true)
    (free303 : permit bl (6139,9216)=true) (j : ℕ)
    (height : 32768∣78+486*j)
    (below : TriplingAgreementBelowWith (TriplingSelectiveScaleParameter.weight 16 bl) P (91+576*j)) :
    P (91+576*j) ↔ P (307+1944*j) := by
  obtain ⟨t,ht⟩ := height
  have rem : t%243=57 := by omega
  have ej : j=3843+16384*(t/243) := by omega
  have ep : 91+576*j=parent (t/243) := by simp only [parent]; omega
  have eu : 307+1944*j=upper (t/243) := by simp only [upper]; omega
  rw [ep] at below ⊢
  rw [eu]
  exact agreement hp free_parent free213 free303 (t/243) below

#print axioms agreement_at_original_prices
#print axioms agreement_of_height
end CollatzConjecture.TriplingClockThreeInnerMinusFiveFork
