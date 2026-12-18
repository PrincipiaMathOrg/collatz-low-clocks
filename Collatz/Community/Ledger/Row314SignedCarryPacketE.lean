import Collatz.Community.Ledger.Row314SignedCarryBuyer

/-!
# Three rows of signed packet E through the signed Carry buyer

Rows of ChristianKudeba Chat 4's packet E (signed returns on the 53-run worksheet), each with
its original Foot and Used registration and the two affine indices of its chart. For each
row: the finite check, the original comparison `Q` on every lift the signs admit, and one
whole class of such lifts with no sign hypothesis left.

The raw residues differ from `2270241 mod 14348907`, the class of `Row314C4M1Lift`.
-/
namespace CollatzConjecture.Row314SignedCarryPacketE
open Row314RegisteredCarryCharts
open Row314DirectAffineCoupons (val upper)
open Row314SignedCarryBuyer
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

/-! ### `1027 mod 6561`: a contraction on the upper arm, straight

Packet E part I, `s03.jsonl.xz`, line 1:
`[1027,6561,[13309122723726624983506,85002596691653613846528],["carry","b243_157",0,"replace729_445",12],0,[0,-1],73,1073741824,24]`. -/

private def foot_contraction_1027 : FootEntry :=
  ⟨⟨1844146,1119744⟩, Row314FootRank.b243_157[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_157, .b243_157, .of243_157, by decide +kernel,
      List.getElem_mem (by decide +kernel)⟩⟩

private def unit_contraction_1027 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_445[12]'(by decide +kernel),
    ⟨Row314IndependentOwnOne.replace729_445, .breplace729_445, List.getElem_mem (by decide +kernel)⟩⟩

/-- Foot index `(88142836913310,562949953421312)`, Used index `(2614588546133,16698832846848)`. -/
def chart_contraction_1027 : Chart :=
  ⟨foot_contraction_1027, unit_contraction_1027, (88142836913310,562949953421312), (2614588546133,16698832846848),
    1027, 6561, 73, false⟩

theorem checked_contraction_1027 : check chart_contraction_1027 .zero .minus = true := by
  decide +kernel

/-- Every lift of `1027 mod 6561` that the sign admits. -/
theorem contraction_1027 (k : ℕ)
    (side : Sign.minus.Admits (shortcutStep^[24] (9*val source (1027+6561*k)-1)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1027+6561*k))) :
    ThreeLowPairRank.Q P (buyer (1027+6561*k)) :=
  original chart_contraction_1027 .zero .minus checked_contraction_1027 k trivial side inv prior

/-- The upper source head is `870399519408818+5559060566555523*k`. At `k = 2` it is `2^0*11988520652519865-1` with
`3^0*11988520652519865 ≡ 1 (mod 4)`, so the whole class `k = 2+4*u` is admitted. -/
theorem contraction_1027_class (u : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1027+6561*(2+4*u)))) :
    ThreeLowPairRank.Q P (buyer (1027+6561*(2+4*u))) := by
  have replay : Row314AffineWordReplay.run 24 (upper (sourceForm chart_contraction_1027)).1 (upper (sourceForm chart_contraction_1027)).2 =
      some (870399519408818,5559060566555523) := by decide +kernel
  have head : shortcutStep^[24] (9*val source (1027+6561*(2+4*u))-1) =
      870399519408818+5559060566555523*(2+4*u) :=
    upper_head chart_contraction_1027 replay (2+4*u)
  have crest : Crest (870399519408818+5559060566555523*(2+2^(0+2)*u)) 1 :=
    Crest.of_progression (m := 11988520652519865) (by norm_num) (by norm_num) (by norm_num) u
  refine contraction_1027 (2+4*u) ?_ inv prior
  rw [head]
  exact crest

/-! ### `9558 mod 19683`: a expansion on the upper arm, crossed

Packet E part I, `s02.jsonl.xz`, line 6:
`[9558,19683,[7925409483353075065573522,16320498564797493858533376],["carry","b729_358",15,"replace729_21",5],1,[0,1],79,1073741824,24]`. -/

private def foot_expansion_9558 : FootEntry :=
  ⟨⟨5009842,3359232⟩, Row314FootRank.b729_358[15]'(by decide +kernel),
    ⟨Row314FootRank.b729_358, .b729_358, .of729_358, by decide +kernel,
      List.getElem_mem (by decide +kernel)⟩⟩

private def unit_expansion_9558 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_21[5]'(by decide +kernel),
    ⟨Row314IndependentOwnOne.replace729_21, .breplace729_21, List.getElem_mem (by decide +kernel)⟩⟩

/-- Foot index `(17495970998324894,36028797018963968)`, Used index `(345989660855544,712483534798848)`. -/
def chart_expansion_9558 : Chart :=
  ⟨foot_expansion_9558, unit_expansion_9558, (17495970998324894,36028797018963968), (345989660855544,712483534798848),
    9558, 19683, 79, true⟩

theorem checked_expansion_9558 : check chart_expansion_9558 .zero .plus = true := by
  decide +kernel

/-- Every lift of `9558 mod 19683` that the sign admits. -/
theorem expansion_9558 (k : ℕ)
    (side : Sign.plus.Admits (shortcutStep^[24] (9*val source (9558+19683*k)-1)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (9558+19683*k))) :
    ThreeLowPairRank.Q P (buyer (9558+19683*k)) :=
  original chart_expansion_9558 .zero .plus checked_expansion_9558 k trivial side inv prior

/-- The upper source head is `8098618646567051+16677181699666569*k`. At `k = 6` it is `2^1*54080854422283233-1` with
`3^1*54080854422283233 ≡ 3 (mod 4)`, so the whole class `k = 6+8*u` is admitted. -/
theorem expansion_9558_class (u : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (9558+19683*(6+8*u)))) :
    ThreeLowPairRank.Q P (buyer (9558+19683*(6+8*u))) := by
  have replay : Row314AffineWordReplay.run 24 (upper (sourceForm chart_expansion_9558)).1 (upper (sourceForm chart_expansion_9558)).2 =
      some (8098618646567051,16677181699666569) := by decide +kernel
  have head : shortcutStep^[24] (9*val source (9558+19683*(6+8*u))-1) =
      8098618646567051+16677181699666569*(6+8*u) :=
    upper_head chart_expansion_9558 replay (6+8*u)
  have crest : Crest (8098618646567051+16677181699666569*(6+2^(1+2)*u)) 3 :=
    Crest.of_progression (m := 54080854422283233) (by norm_num) (by norm_num) (by norm_num) u
  refine expansion_9558 (6+8*u) ?_ inv prior
  rw [head]
  exact crest

/-! ### `596031 mod 14348907`: a expansion on the lower arm, straight

Packet E part I, `s20.jsonl.xz`, line 1:
`[596031,14348907,[55169931885002457490,1328165573307087716352],["carry","b27_9",0,"replace729_315",2],0,[1,0],67,1073741824,24]`. -/

private def foot_lower_expansion_596031 : FootEntry :=
  ⟨⟨166834,124416⟩, Row314FootRank.b27_9[0]'(by decide +kernel),
    ⟨Row314FootRank.b27_9, .b27_9, .of27_9, by decide +kernel,
      List.getElem_mem (by decide +kernel)⟩⟩

private def unit_lower_expansion_596031 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_315[2]'(by decide +kernel),
    ⟨Row314IndependentOwnOne.replace729_315, .breplace729_315, List.getElem_mem (by decide +kernel)⟩⟩

/-- Foot index `(365376021364,8796093022208)`, Used index `(178406259,4294967296)`. -/
def chart_lower_expansion_596031 : Chart :=
  ⟨foot_lower_expansion_596031, unit_lower_expansion_596031, (365376021364,8796093022208), (178406259,4294967296),
    596031, 14348907, 67, false⟩

theorem checked_lower_expansion_596031 : check chart_lower_expansion_596031 .plus .zero = true := by
  decide +kernel

/-- Every lift of `596031 mod 14348907` that the sign admits. -/
theorem lower_expansion_596031 (k : ℕ)
    (side : Sign.plus.Admits (shortcutStep^[24] (val source (596031+14348907*k))))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (596031+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (596031+14348907*k)) :=
  original chart_lower_expansion_596031 .plus .zero checked_lower_expansion_596031 k side trivial inv prior

/-- The lower source head is `230914728528776+5559060566555523*k`. At `k = 1` it is `2^2*1447493823771075-1` with
`3^2*1447493823771075 ≡ 3 (mod 4)`, so the whole class `k = 1+16*u` is admitted. -/
theorem lower_expansion_596031_class (u : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (596031+14348907*(1+16*u)))) :
    ThreeLowPairRank.Q P (buyer (596031+14348907*(1+16*u))) := by
  have replay : Row314AffineWordReplay.run 24 (sourceForm chart_lower_expansion_596031).1 (sourceForm chart_lower_expansion_596031).2 =
      some (230914728528776,5559060566555523) := by decide +kernel
  have head : shortcutStep^[24] (val source (596031+14348907*(1+16*u))) =
      230914728528776+5559060566555523*(1+16*u) :=
    lower_head chart_lower_expansion_596031 replay (1+16*u)
  have crest : Crest (230914728528776+5559060566555523*(1+2^(2+2)*u)) 3 :=
    Crest.of_progression (m := 1447493823771075) (by norm_num) (by norm_num) (by norm_num) u
  refine lower_expansion_596031 (1+16*u) ?_ inv prior
  rw [head]
  exact crest

#print axioms checked_contraction_1027
#print axioms contraction_1027
#print axioms contraction_1027_class
#print axioms checked_expansion_9558
#print axioms expansion_9558
#print axioms expansion_9558_class
#print axioms checked_lower_expansion_596031
#print axioms lower_expansion_596031
#print axioms lower_expansion_596031_class
end CollatzConjecture.Row314SignedCarryPacketE
