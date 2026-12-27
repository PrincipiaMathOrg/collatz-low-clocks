import Collatz.Community.Ledger.Row314ShieldFloorCuts

namespace CollatzConjecture.Row314SecondI6Shield
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield)
open private found from Collatz.Community.Ledger.Row314JointInteriorCore
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option maxHeartbeats 15000000

def caller : Form := ⟨6661374558535515083941522, 6979147079584381377970176⟩
def helper : Form := ⟨126319399035932730480657202, 132345307583229750574841856⟩
abbrev C (z : ℕ) : ℕ := value caller z
abbrev A (z : ℕ) : ℕ := value helper z
def h (z : ℕ) : ℕ := 23129772772692760708130+24233149581890213117952*z

theorem caller_address (z : ℕ) : C z = Row314CommonRank.parent (h z) := by
  change 6661374558535515083941522+6979147079584381377970176*z =
    82+288*(23129772772692760708130+24233149581890213117952*z)
  omega

theorem contacts (z : ℕ) :
    shortcutStep^[39] (C z) = shortcutStep^[48] (A z) ∧
    shortcutStep^[54] (9*C z-1) = shortcutStep^[63] (9*A z-1) := by
  constructor
  · change shortcutStep^[39] (value caller z) = shortcutStep^[48] (value helper z)
    rw [endpoint_value caller 39 z (by decide +kernel),
      endpoint_value helper 48 z (by decide +kernel),
      show endpoint caller 39 = endpoint helper 48 by decide +kernel]
  · rw [←upper_value caller z (by decide +kernel),←upper_value helper z (by decide +kernel),
      endpoint_value (upper caller) 54 z (by decide +kernel),
      endpoint_value (upper helper) 63 z (by decide +kernel),
      show endpoint (upper caller) 54 = endpoint (upper helper) 63 by decide +kernel]

private def gateIndex (z : ℕ) : ℕ := 10038963877036788500+10517860061584293888*z
private def ticketIndex (z : ℕ) : ℕ := 88233080950518646+92442129447518208*z
private def source (z : ℕ) : ℕ := 669106+373248*gateIndex z

private theorem gate0 : ∃ g ∈ Row314FootRank.b81_64, g.form = ⟨1189522,663552⟩ :=
  ⟨_, List.getElem_mem (l := Row314FootRank.b81_64) (n := 0) (by decide +kernel), rfl⟩

private theorem ticket0 : ∃ r ∈ Row314IndependentOwnOne.replace2187_2059,
    r.gate.form = ⟨124919218,42467328⟩ :=
  ⟨_, List.getElem_mem (l := Row314IndependentOwnOne.replace2187_2059) (n := 0)
    (by decide +kernel), rfl⟩

private theorem caller_gate (z : ℕ) : C z = 1189522+663552*gateIndex z := by
  change 6661374558535515083941522+6979147079584381377970176*z = _
  unfold gateIndex
  omega

private theorem source_ticket (z : ℕ) : source z = 124919218+42467328*ticketIndex z := by
  unfold source gateIndex ticketIndex
  omega

private theorem caller_one (z : ℕ) : C z % 576 = 82 :=
  mod_val caller z _ _ (by decide +kernel) (by decide +kernel)

theorem caller_shield (z : ℕ) : Shield (C z) := by
  obtain ⟨g, member, shape⟩ := gate0
  have legacy : Row314RebookCompSix.LegacyH1 (C z) := by
    refine ⟨caller_one z, Row314FootRank.b81_64, .of81_64, by decide +kernel, g, member, ?_⟩
    rw [shape, caller_gate]
    change (1189522+663552*gateIndex z)%663552 = 1189522%663552
    rw [Nat.add_mul_mod_self_left]
  have edge : Row314CarrySix.Edge (source z) (C z) := by
    refine ⟨⟨669106,373248⟩, Row314FootRank.b81_64, .b81_64, g, member, gateIndex z, rfl, ?_⟩
    rw [shape, caller_gate]
    rfl
  have six : Row314TwoFamilyIndependentOne.SixDonor (source z) := by
    obtain ⟨r, rm, rf⟩ := ticket0
    refine ⟨?_, _, .breplace2187_2059, r, rm, ticketIndex z, ?_⟩
    · rw [source_ticket]
      have eq : 42467328 = 4608*9216 := by decide +kernel
      rw [eq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · rw [rf, source_ticket]
      rfl
  exact Row314CarrySixShield.Shield.seed (Row314RebookedFootprints.Shield.seed (Or.inl legacy))
    (Or.inr ⟨source z, Or.inl six, edge⟩)

theorem helper_low (z : ℕ) : LowDonors (A z) := by
  let r := Row314JointInterior.b41472_34660[12]'(by decide +kernel)
  have mem : r ∈ Row314JointInterior.b41472_34660 := List.getElem_mem (by decide +kernel)
  have form : r.gate.form=⟨2666655580978,940369969152⟩ := rfl
  have eq : A z = value r.gate.form (134329469442587+140737488355328*z) := by
    rw [form]
    change 126319399035932730480657202+132345307583229750574841856*z =
      2666655580978+940369969152*(134329469442587+140737488355328*z)
    omega
  rw [eq]
  exact Or.inr (Or.inl (found Row314JointInterior.PathData.b41472_34660Path mem _))

private theorem caller_live (z : ℕ) : Live (C z) := by
  have eq : C z=82+576*(C z/576) := by have := caller_one z; omega
  rw [eq]
  exact Original54HeightOneRank.live _

private theorem helper_safe : ThreeHeightSixGateCertificates.Safe helper := by decide +kernel

private theorem helper_five (z : ℕ) : A z%2304=2098 :=
  mod_val helper z _ _ (by decide +kernel) (by decide +kernel)

private theorem helper_live (z : ℕ) : Live (A z) :=
  ThreeRow224Price.live_of_cheap (ThreeHeightSixGateCertificates.safe_at helper_safe z).1
    (Or.inr (mod_val helper z _ _ (by decide +kernel) (by decide +kernel)))

theorem caller_weight (L z : ℕ) : Row314ShieldFloor.joint L (C z) = 2^30*C z := by
  change ThreeRow314Price.weight L (Row314ShieldFloor.price' Row314MiddleFootprints.Allowed) _ (C z) = _
  have row : C z%288=82 := by have := caller_one z; omega
  have no_five : C z%2304≠2098 := by have := caller_one z; omega
  have no_six : C z%4608≠946 := by have := caller_one z; omega
  rw [ThreeRow314Price.at_open314 (caller_live z) row, Row314ShieldFloor.non_five no_five]
  change Row314TwoFamilyPrice.price Row314TwoFamilyIndependentFootprints.CheapSix Shield
    LowDonors Row314TwoFamilyIndependentFootprints.Donors grade (C z)*C z = 2^30*C z
  rw [Row314TwoFamilyPrice.off_six grade no_six,
    Row314FlexiblePrice.at_low grade (caller_one z) (caller_shield z)] <;> rfl

theorem helper_weight (L z : ℕ) : Row314ShieldFloor.joint L (A z) = A z := by
  change ThreeRow314Price.weight L (Row314ShieldFloor.price' Row314MiddleFootprints.Allowed) _ (A z) = _
  have five := helper_five z
  have row : A z%288=82 := by omega
  have no_one : A z%576≠82 := by omega
  have no_six : A z%4608≠946 := by omega
  have nr : ¬Row314OwnThreeFourFive.Raised (A z) := by
    unfold Row314OwnThreeFourFive.Raised
    rw [five, mod_val helper z 4608 4402 (by decide +kernel) (by decide +kernel),
      mod_val helper z 9216 9010 (by decide +kernel) (by decide +kernel),
      mod_val helper z 9437184 525106 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  rw [ThreeRow314Price.at_open314 (helper_live z) row,
    Row314ShieldFloor.at_floor (Or.inl (helper_low z))]
  change Row314TwoFamilyPrice.price Row314TwoFamilyIndependentFootprints.CheapSix Shield
    LowDonors Row314TwoFamilyIndependentFootprints.Donors grade (A z)*A z = A z
  rw [Row314TwoFamilyPrice.off_six grade no_six, Row314FlexiblePrice.at_not_one grade no_one,
    Row314StratifiedPrice.of_A grade five nr (helper_low z), one_mul]

private theorem h_mod {m : ℕ} (z : ℕ) (flat : 24233149581890213117952%m=0) :
    h z%m=23129772772692760708130%m := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero flat
  change (23129772772692760708130+24233149581890213117952*z)%m=_
  rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem caller_phase (z : ℕ) : h z % 71663616 = 8897570 :=
  (h_mod z (by decide +kernel)).trans (by decide +kernel)

private theorem h_no_progression {a m : ℕ} (z t : ℕ) (flat : 24233149581890213117952%m=0)
    (apart : 23129772772692760708130%m≠a%m) (eq : h z=a+m*t) : False := by
  have e := congrArg (fun b : ℕ => b%m) eq
  change h z%m=(a+m*t)%m at e
  rw [h_mod z flat, Nat.add_mul_mod_self_left] at e
  exact apart e

private theorem h_no_residue {a m : ℕ} (z : ℕ) (flat : 24233149581890213117952%m=0)
    (apart : 23129772772692760708130%m≠a) (eq : h z%m=a) : False :=
  apart ((h_mod z flat).symm.trans eq)

private theorem unchecked (z : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Checked (h z) := by
  rintro (⟨t,e⟩ | ⟨t,e⟩ | (p|p|p) | ⟨v,e,_⟩)
  · repeat' first | exact h_no_progression z t (by decide +kernel) (by decide +kernel) e | rcases e with e | e
  · repeat' first | exact h_no_progression z t (by decide +kernel) (by decide +kernel) e | rcases e with e | e
  · unfold Row314JointInterior.Part0 at p
    repeat' first | exact h_no_residue z (by decide +kernel) (by decide +kernel) p | rcases p with p | p
  · unfold Row314JointInterior.Part1 at p
    repeat' first | exact h_no_residue z (by decide +kernel) (by decide +kernel) p | rcases p with p | p
  · exact h_no_residue z (by decide +kernel) (by decide +kernel)
      (show h z%41472=40420 from p)
  · exact h_no_progression z v (by decide +kernel) (by decide +kernel) e

theorem explicit (z : ℕ) : Row314ShieldFloor.Explicit' (h z) := by
  refine ⟨Or.inl ⟨h_mod z (m:=2) (by decide +kernel),?_⟩,?_,?_,unchecked z⟩
  · change Shield (Row314CommonRank.parent (h z))
    rw [← caller_address]
    exact caller_shield z
  · exact h_no_residue z (by decide +kernel) (by decide +kernel)
  · rintro ⟨t,e⟩
    repeat' first | exact h_no_progression z t (by decide +kernel) (by decide +kernel) e | rcases e with e | e

theorem paid (L z : ℕ) : Row314CommonRank.Paid (Row314ShieldFloor.joint L) (h z) := by
  have pos : 0<A z := Nat.add_pos_left (by decide +kernel : 0<helper.constant) _
  have unit := (ThreeHeightSixGateCertificates.safe_at helper_safe z).2.2
  have cheaper : Row314ShieldFloor.joint L (A z)<Row314ShieldFloor.joint L (C z) := by
    rw [helper_weight, caller_weight]
    change 126319399035932730480657202+132345307583229750574841856*z <
      2^30*(6661374558535515083941522+6979147079584381377970176*z)
    rw [show (2:ℕ)^30=1073741824 by decide +kernel]
    omega
  refine Or.inr (Or.inr (Or.inl ⟨A z,pos,unit,?_,?_,?_⟩))
  · exact (caller_address z) ▸ cheaper
  · rw [←caller_address]
    exact ⟨39,48,(contacts z).1⟩
  · rw [←caller_address]
    exact ⟨54,63,(contacts z).2⟩

theorem callback_guard_removed (L z : ℕ) :
    ¬(Row314ShieldFloor.Explicit' (h z) ∧ ¬Row314CommonRank.Paid (Row314ShieldFloor.joint L) (h z)) :=
  fun hit => hit.2 (paid L z)

private theorem affine_exponent_lift (a b c d m x t : ℕ) (small : x < m)
    (initial : Nat.powMod 2 (a+b*c) m=x)
    (step : Nat.powMod 2 (b*d) m=1%m) :
    ∃ z, 2^(a+b*(c+d*t))=x+m*z := by
  have base : 2^(a+b*c) ≡ x [MOD m] := by
    change _%m=x%m
    rw [Nat.mod_eq_of_lt small]
    exact (Nat.powMod_def 2 (a+b*c) m).symm.trans initial
  have jump : 2^(b*d) ≡ 1 [MOD m] :=
    (Nat.powMod_def 2 (b*d) m).symm.trans step
  have phase : 2^(a+b*(c+d*t)) ≡ x [MOD m] := by
    induction t with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using base
    | succ t ih =>
      rw [show a+b*(c+d*(t+1))=(a+b*(c+d*t))+b*d by ring, pow_add]
      exact (ih.mul_right _).trans (by simpa only [Nat.mul_one] using jump.mul_left x)
  let y := 2^(a+b*(c+d*t))
  have residue : y%m=x := Eq.trans phase (Nat.mod_eq_of_lt small)
  have eq := Nat.mod_add_div y m
  rw [residue] at eq
  exact ⟨y/m, eq.symm⟩

/-- The original exponent progression lies on the checked physical chart. -/
theorem literal_exponent (t : ℕ) :
    ∃ z, 2^(834+4374*(2807945794+3486784401*t)) =
      21835172909044+22876792454961*z :=
  affine_exponent_lift 834 4374 2807945794 3486784401 22876792454961 21835172909044 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Both divisions in the original chart have the stated affine values. -/
theorem literal_forms (z : ℕ) :
    let X := 2^25*(21835172909044+22876792454961*z)
    (2^29*X-3125730718)/3^10=C z ∧
      (2^38*X-1618963343306)/3^13=A z := by
  dsimp only
  have hc : 2^29*(2^25*(21835172909044+22876792454961*z)) =
      3125730718+3^10*C z := by
    change _ = 3125730718+3^10*(6661374558535515083941522+6979147079584381377970176*z)
    ring
  have ha : 2^38*(2^25*(21835172909044+22876792454961*z)) =
      1618963343306+3^13*A z := by
    change _ = 1618963343306+3^13*(126319399035932730480657202+132345307583229750574841856*z)
    ring
  rw [hc, ha, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by decide +kernel), Nat.mul_div_cancel_left _ (by decide +kernel)]
  exact ⟨rfl,rfl⟩

theorem literal_explicit_paid (L t : ℕ) :
    let X := 2^25*2^(834+4374*(2807945794+3486784401*t))
    ∃ z, (2^29*X-3125730718)/3^10=C z ∧
      (2^38*X-1618963343306)/3^13=A z ∧
      Row314ShieldFloor.Explicit' (h z) ∧
      Row314CommonRank.Paid (Row314ShieldFloor.joint L) (h z) := by
  obtain ⟨z,eq⟩ := literal_exponent t
  dsimp only
  rw [eq]
  exact ⟨z,(literal_forms z).1,(literal_forms z).2,explicit z,paid L z⟩

end CollatzConjecture.Row314SecondI6Shield
