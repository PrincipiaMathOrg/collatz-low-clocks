import Collatz.Community.Ledger.Row314Ray29Periodic
import Collatz.Community.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314Ray29Positive588053

open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old L)
open Row314Ray29Transfer (B)
open Row314Ray29Periodic (X Y arms)
open Row314DyadicAnchor (contact)
open Row314UnitContacts (price29)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (endpoint)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048

private theorem eight {P : ℕ → Prop} (inv : Inv P) {a s b q : ℕ} (w : ℕ)
    (test : 2^8 ∣ s ∧ endpoint ⟨a,s⟩ 8 = endpoint ⟨b,q⟩ 0) :
    P (a+s*w) ↔ P (b+q*w) :=
  contact inv ⟨a,s⟩ ⟨b,q⟩ 8 0 w test.1 (one_dvd _) test.2

private theorem x_path {P : ℕ → Prop} (inv : Inv P) (w : ℕ) :
    P (428690555+8278198304389821989201626499091171115008*w) ↔ P (2+30903154382632612361920641803529*w) :=
  calc
    P (428690555+8278198304389821989201626499091171115008*w) ↔ P (406921114+7857821046745026341312481403434197581824*w) := eight inv w (by decide +kernel)
    _ ↔ P (42917462+828754563523889496935300773018450526208*w) := eight inv w (by decide +kernel)
    _ ↔ P (13579354+262223123614980661139685010212869111808*w) := eight inv w (by decide +kernel)
    _ ↔ P (1432198+27656345068767491604576153420888539136*w) := eight inv w (by decide +kernel)
    _ ↔ P (453158+8750640431914714140510423543328014336*w) := eight inv w (by decide +kernel)
    _ ↔ P (143383+2768757324160515021020876199256129536*w) := eight inv w (by decide +kernel)
    _ ↔ P (45368+876052122097662955869886609920884736*w) := eight inv w (by decide +kernel)
    _ ↔ P (14357+277188366757463669630706310170279936*w) := eight inv w (by decide +kernel)
    _ ↔ P (505+9744903518817082135454518716923904*w) := eight inv w (by decide +kernel)
    _ ↔ P (481+9250045137002152183263468938330112*w) := eight inv w (by decide +kernel)
    _ ↔ P (1376+26340948847166284928121362718916608*w) := eight inv w (by decide +kernel)
    _ ↔ P (49+926048982908189704504266658086912*w) := eight inv w (by decide +kernel)
    _ ↔ P (17+293007685998294398690803122285312*w) := eight inv w (by decide +kernel)
    _ ↔ P (2+30903154382632612361920641803529*w) := eight inv w (by decide +kernel)

private theorem y_path {P : ℕ → Prop} (inv : Inv P) (w : ℕ) :
    P (588053+11355553229615668023596195472004349952*w) ↔ P (2+10301051460877537453973547267843*w) :=
  calc
    P (588053+11355553229615668023596195472004349952*w) ↔ P (20674+399218668228675828954553747062652928*w) := eight inv w (by decide +kernel)
    _ ↔ P (19628+378945845232688384515455314594627584*w) := eight inv w (by decide +kernel)
    _ ↔ P (6212+119900833843155309163093283133456384*w) := eight inv w (by decide +kernel)
    _ ↔ P (656+12645791069395286513294994705481728*w) := eight inv w (by decide +kernel)
    _ ↔ P (71+1333735776850284124449081472843776*w) := eight inv w (by decide +kernel)
    _ ↔ P (206+3798021020796316901263204662902784*w) := eight inv w (by decide +kernel)
    _ ↔ P (593+10815458297502011800862797653344256*w) := eight inv w (by decide +kernel)
    _ ↔ P (566+10266235805831987764100233710010368*w) := eight inv w (by decide +kernel)
    _ ↔ P (1619+29234710556451246406363556150771712*w) := eight inv w (by decide +kernel)
    _ ↔ P (4616+83250406233019369649371220444971008*w) := eight inv w (by decide +kernel)
    _ ↔ P (488+8780316282388761642707120906305536*w) := eight inv w (by decide +kernel)
    _ ↔ P (53+926048982908189704504266658086912*w) := eight inv w (by decide +kernel)
    _ ↔ P (2+32556409555366044298978124698368*w) := eight inv w (by decide +kernel)
    _ ↔ P (2+10301051460877537453973547267843*w) := eight inv w (by decide +kernel)

/-- The center 588053 gives the phase at 2 from a single original-price Floor ticket. -/
theorem pay {P : ℕ → Prop} {t : ℕ} (inv : Inv P)
    (low : Below old P (B t)) (hit : 2^112 ∣ Y t - 588053) : Q P (B t) := by
  obtain ⟨u, hu⟩ := hit
  have hi : 588053 ≤ Y t := by unfold Y; omega
  have full : Y t = 588053 + 2^112*u := calc
    Y t = (Y t - 588053) + 588053 := (Nat.sub_add_cancel hi).symm
    _ = 588053 + 2^112*u := by rw [hu, Nat.add_comm]
  have div : 3^7 ∣ 2^112*u := by
    rw [← hu]
    refine ⟨894526 + 531441*t, ?_⟩
    unfold Y
    norm_num
    omega
  obtain ⟨w, hw⟩ := (show Nat.Coprime (3^7) (2^112) by decide +kernel).dvd_of_dvd_mul_left div
  have y_eq : Y t = 588053 + 11355553229615668023596195472004349952*w := by
    rw [full, hw]
    rw [← Nat.mul_assoc]
    norm_num
  have x_eq : X t = 428690555 + 8278198304389821989201626499091171115008*w := by
    have joined : X t + 82 = (428690555 + 8278198304389821989201626499091171115008*w) + 82 := calc
      X t + 82 = 729 * Y t := by unfold X Y; ring
      _ = (428690555 + 8278198304389821989201626499091171115008*w) + 82 := by rw [y_eq]; ring
    exact Nat.add_right_cancel joined
  have pos : 0 < w := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero, Nat.add_zero] at y_eq
    unfold Y at y_eq
    omega
  have fit : 3^66*w ≤ B t := calc
    3^66*w ≤ 11355553229615668023596195472004349952*w := Nat.mul_le_mul_right w (by decide +kernel)
    _ ≤ Y t := by rw [y_eq]; exact Nat.le_add_left _ _
    _ ≤ B t := by unfold Y B; omega
  have funds : L*(3^66*w) ≤ old (B t) :=
    (Nat.mul_le_mul_left L fit).trans_eq (price29 t).symm
  have phase := (Row314PositiveFloor.lower (M:=old (B t)) inv low w pos funds).2
  apply (arms inv t).mpr
  rw [x_eq, y_eq]
  exact (x_path inv w).trans (phase.trans (y_path inv w).symm)

#print axioms pay

end CollatzConjecture.Row314Ray29Positive588053
