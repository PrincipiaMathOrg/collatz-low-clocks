import Collatz.Community.Ledger.KeptPairClock
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314CompSixCuts

namespace CollatzConjecture.KeptPairChart
open Function KeptPairTile KeptPairLanguage KeptPairClock
open LaneSevenDirect (along)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def c0 : ℕ := 29562537049414078258
def cStep : ℕ := 53246666561770487808
def a0 : ℕ := 2189817559215857458
def aStep : ℕ := 3944197523094110208
def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z
def seed (z : ℕ) := 83332507054471496+150094635296999121*z
def X (z : ℕ) := 1411243324270+2541865828329*z

theorem coordinates (z : ℕ) :
    6561*caller z+809370914702=2^37*X z ∧
    177147*helper z+1618775618554=2^38*X z ∧ seed z+347734=59049*X z := by
  unfold caller c0 cStep helper a0 aStep seed X
  norm_num;omega

theorem lower (z : ℕ) :
    shortcutStep^[20] (caller z)=shortcutStep^[21] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[20] c0=shortcutStep^[21] a0 by decide +kernel,
      show shortcutSlope 20 c0*(cStep/2^20)=shortcutSlope 21 a0*(aStep/2^21) by decide +kernel]

theorem prefixes (z : ℕ) :
    shortcutStep^[37] (9*caller z-1)=seed z ∧
    shortcutStep^[38] (9*helper z-1)=3*seed z+2 := by
  have cc : 9*caller z-1=(9*c0-1)+9*cStep*z := by unfold caller c0 cStep;omega
  have aa : 9*helper z-1=(9*a0-1)+9*aStep*z := by unfold helper a0 aStep;omega
  rw [cc,aa,along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[37] (9*c0-1)=83332507054471496 by decide +kernel,
    show shortcutStep^[38] (9*a0-1)=249997521163414490 by decide +kernel,
    show shortcutSlope 37 (9*c0-1)*(9*cStep/2^37)=150094635296999121 by decide +kernel,
    show shortcutSlope 38 (9*a0-1)*(9*aStep/2^38)=450283905890997363 by decide +kernel]
  unfold seed;omega

theorem upper {z k e w f} (h : Word e w f) (hit : Hit (seed z) k (e::(w++[f]))) :
    shortcutStep^[k+bits (e::(w++[f]))+37] (9*caller z-1)=
    shortcutStep^[k+bits (e::(w++[f]))+38] (9*helper z-1) := by
  obtain ⟨_,_,_,_,_,_,a⟩:=outside h hit
  rw [iterate_add_apply,(prefixes z).1,iterate_add_apply shortcutStep _ 38,(prefixes z).2,
    a.2.1,a.2.2]

theorem compatible {z k e w f} (h : Word e w f) (hit : Hit (seed z) k (e::(w++[f])))
    {j : ℕ} (form : caller z=82+288*j) (W : ℕ → ℕ)
    (low : W (helper z)=helper z) (high : caller z≤W (caller z)) :
    Row314CommonRank.Paid W j := by
  have unit : helper z%9=1 := by unfold helper a0 aStep;omega
  have pos : 0<helper z := by unfold helper a0;omega
  let d:=k+bits (e::(w++[f]))
  refine Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨20,21,?_⟩,⟨d+37,d+38,?_⟩⟩))
  · change _<W (82+288*j)
    rw [←form,low]
    apply lt_of_lt_of_le _ high
    unfold caller c0 cStep helper a0 aStep;omega
  · change shortcutStep^[20] (82+288*j)=_
    rw [←form]
    exact lower z
  change shortcutStep^[d+37] (9*(82+288*j)-1)=_
  rw [←form]
  exact upper h hit

theorem occurs (k : ℕ) {e w f} (h : Word e w f) :
    ∃ r, r < 2^(k+bits (e::(w++[f]))) ∧ ∀ i : ℕ,
      Hit (seed (r+2^(k+bits (e::(w++[f])))*i)) k (e::(w++[f])) :=
  realize _ _ k (by decide : Odd 150094635296999121) h


open Row314FootRank (Foot b729_54 b243_24)
open ThreeHeightSixGateCertificates (Gate)
open ThreeRow224Price (Live)

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

theorem floor (z : ℕ) : ∃ t, helper z=36658+82944*t ∧ Foot (65170+147456*t) := by
  have residue : helper z%14693280768=7892904754 :=
    chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := helper z/14693280768
  let t := 95159+177147*w
  have raw := Nat.mod_add_div (helper z) 14693280768
  rw [residue] at raw
  change 7892904754+14693280768*w=helper z at raw
  refine ⟨t,by unfold t;omega,?_⟩
  refine ⟨b729_54, .of729_54, ⟨⟨14031830674,13060694016⟩,13,false⟩,List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩,?_⟩
  change (65170+147456*t)%13060694016=971136658
  unfold t
  rw [show 65170+147456*(95159+177147*w)=(65170+147456*95159)+13060694016*(2*w) by ring,
    Nat.add_mul_mod_self_left]

theorem phase_at (z : ℕ) : ∃ v, caller z=2098+2304*v ∧ v%4096=1551 := by
  have residue : caller z%9437184=3575602 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/9437184
  have raw := Nat.mod_add_div (caller z) 9437184
  rw [residue] at raw
  change 3575602+9437184*w=caller z at raw
  exact ⟨1551+4096*w,by omega,by omega⟩

theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨v,form,_⟩ := phase_at z
  have row : caller z%288=82 := by rw [form]; omega
  have index : caller z/288=7+8*v := by rw [form];omega
  have off : caller z%4194304=2527026 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,by rw [index];omega,by rw [index];omega,by omega⟩)


theorem gate (z : ℕ) : Foot (caller z) ∧ ∃ w,
    caller z=560369458+509607936*(22+32*w) ∧
    1231282+1119744*(22+32*w)=1977778+1327104*(18+27*w) := by
  have phase : caller z%16307453952=11771744050 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  constructor
  · refine ⟨b243_24,.of243_24,⟨⟨560369458,509607936⟩,21,true⟩,List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩,?_⟩
    change caller z%509607936=50761522
    exact chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  exact ⟨caller z/16307453952,by omega,by omega⟩

#print axioms floor
#print axioms gate
#print axioms live
#print axioms coordinates
#print axioms lower
#print axioms prefixes
#print axioms upper
#print axioms compatible
#print axioms occurs
end CollatzConjecture.KeptPairChart
