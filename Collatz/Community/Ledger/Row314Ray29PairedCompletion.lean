import Collatz.Community.Ledger.Row314CompletionExponentCriterion

namespace CollatzConjecture.Row314Ray29PairedCompletion

open Function
open CoefficientForms (Hits hits_step)
open CollatzCompletionExponent (Model ones)
open Row314RayFirstFailureCriteria (Goals)

def lower (t : ℕ) := CollatzSequentialRay.ray29 t
def upper (t : ℕ) := 9 * lower t - 1

/-- Even indices examine the physical lower arm; the next odd index examines its upper. -/
def lane (n : ℕ) := if n%2 = 0 then lower (n/2) else upper (n/2)

theorem lane_even (t : ℕ) : lane (2*t) = lower t := by
  unfold lane
  rw [ite_eq_left (by omega), show 2*t/2=t by omega]

theorem lane_odd (t : ℕ) : lane (2*t+1) = upper t := by
  unfold lane
  rw [ite_eq_right (by omega), show (2*t+1)/2=t by omega]

private theorem start (n : ℕ) : lane n ≠ 1 := by
  unfold lane upper lower CollatzSequentialRay.ray29
  split <;> omega

private theorem lower_start (n : ℕ) : CollatzSequentialRay.ray29 n ≠ 1 := by
  unfold CollatzSequentialRay.ray29
  omega

private theorem hits_inv (n : ℕ) : Hits n ↔ Hits (shortcutStep n) := by
  simpa only [CoefficientForms.shortcut, shortcutStep, Nat.even_iff] using hits_step n

private theorem hits_iterate (n h : ℕ) : Hits n ↔ Hits (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hits_inv n).trans (ih _)

/-- Absence of a finite alternating completion exponent is exactly the original two goals. -/
theorem goals_iff_no_model : Goals ↔ ¬∃ E, Model lane E := by
  rw [Row314CompletionExponentCriterion.goals_iff_no_exponent,
      CollatzCompletionExponent.exists_iff _ lower_start,
      CollatzCompletionExponent.exists_iff _ start]
  constructor
  · intro all
    have onray (t : ℕ) : Hits (Row314Ray29Ordinary.ray29 t) :=
      Classical.byContradiction (fun bad => all ⟨t,bad⟩)
    have every := (Row314Ray29Ordinary.ray29_iff Hits hits_inv).mp onray
    rintro ⟨t, bad⟩
    apply bad
    apply every
    unfold lane upper lower CollatzSequentialRay.ray29
    split <;> omega
  · rintro no ⟨t,bad⟩
    exact no ⟨2*t, fun h => bad (by simpa only [lane_even, lower] using h)⟩

/-- The integer population selects the first failed physical pair and identifies its failed arm. -/
theorem first_pair {E : ℕ} (model : Model lane E) :
    (∀ j < ones E / 2, Hits (lower j) ∧ Hits (upper j)) ∧
    ((ones E = 2 * (ones E / 2) ∧ ¬Hits (lower (ones E / 2))) ∨
     (ones E = 2 * (ones E / 2) + 1 ∧ Hits (lower (ones E / 2)) ∧ ¬Hits (upper (ones E / 2)))) := by
  obtain ⟨early,bad⟩ := CollatzCompletionExponent.first lane start model
  constructor
  · intro j hj
    exact ⟨lane_even j ▸ early (2*j) (by omega), lane_odd j ▸ early (2*j+1) (by omega)⟩
  · by_cases e : ones E = 2 * (ones E / 2)
    · exact Or.inl ⟨e, fun h => bad ((congrArg Hits ((congrArg lane e).trans (lane_even _))).mpr h)⟩
    · have o : ones E = 2 * (ones E / 2) + 1 := by omega
      exact Or.inr ⟨o, lane_even _ ▸ early (2*(ones E / 2)) (by omega),
        fun h => bad ((congrArg Hits ((congrArg lane o).trans (lane_odd _))).mpr h)⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem leftLower (j : ℕ) : shortcutStep^[164] (lower (1393796574908163946345982392040522594123771 + 1393796574908163946345982392040522594123776*j)) =
    26183890704263137277674192438430182020124286 + 26183890704263137277674192438430182020124347*j := by
  have addr : lower (1393796574908163946345982392040522594123771 + 1393796574908163946345982392040522594123776*j) =
      4142410088772119348016450512979062209327821858937388434 + 2^164*(177147*j) := by
    unfold lower CollatzSequentialRay.ray29
    norm_num [Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [addr, shortcutIterate_add_pow, ← Nat.mul_assoc]
  have baseValue : shortcutStep^[164] 4142410088772119348016450512979062209327821858937388434 = 26183890704263137277674192438430182020124286 := by decide +kernel
  have stepValue : shortcutSlope 164 4142410088772119348016450512979062209327821858937388434 * 177147 = 26183890704263137277674192438430182020124347 := by decide +kernel
  rw [baseValue, stepValue]

private theorem rightUpper (j : ℕ) : shortcutStep^[151] (upper (124032922742682069932400044408879513075710 + 124032922742682069932400044408879513075712*j)) =
    26183890704263137277674192438430182020124286 + 26183890704263137277674192438430182020124347*j := by
  have addr : upper (124032922742682069932400044408879513075710 + 124032922742682069932400044408879513075712*j) =
      3317669994193588262003897926715774799243143869297601057 + 2^151*(1162261467*j) := by
    unfold upper lower CollatzSequentialRay.ray29
    norm_num [Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [addr, shortcutIterate_add_pow, ← Nat.mul_assoc]
  have baseValue : shortcutStep^[151] 3317669994193588262003897926715774799243143869297601057 = 26183890704263137277674192438430182020124286 := by decide +kernel
  have stepValue : shortcutSlope 151 3317669994193588262003897926715774799243143869297601057 * 1162261467 = 26183890704263137277674192438430182020124347 := by decide +kernel
  rw [baseValue, stepValue]

private theorem leftUpper (j : ℕ) : shortcutStep^[162] (upper (1393796574908163946345982392040522594123771 + 1393796574908163946345982392040522594123776*j)) =
    431010546572232712389698640961813695804515 + 431010546572232712389698640961813695804516*j := by
  have addr : upper (1393796574908163946345982392040522594123771 + 1393796574908163946345982392040522594123776*j) =
      37281690798949074132148054616811559883950396730436495905 + 2^162*(6377292*j) := by
    unfold upper lower CollatzSequentialRay.ray29
    norm_num [Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [addr, shortcutIterate_add_pow, ← Nat.mul_assoc]
  have baseValue : shortcutStep^[162] 37281690798949074132148054616811559883950396730436495905 = 431010546572232712389698640961813695804515 := by decide +kernel
  have stepValue : shortcutSlope 162 37281690798949074132148054616811559883950396730436495905 * 6377292 = 431010546572232712389698640961813695804516 := by decide +kernel
  rw [baseValue, stepValue]

private theorem rightLower (j : ℕ) : shortcutStep^[148] (lower (85070591730234615865843651857942052857 + 85070591730234615865843651857942052864*j)) =
    431010546572232712389698640961813695804515 + 431010546572232712389698640961813695804516*j := by
  have addr : lower (85070591730234615865843651857942052857 + 85070591730234615865843651857942052864*j) =
      252832647019782675049832184630069714908994237513106 + 2^148*(708588*j) := by
    unfold lower CollatzSequentialRay.ray29
    norm_num [Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [addr, shortcutIterate_add_pow, ← Nat.mul_assoc]
  have baseValue : shortcutStep^[148] 252832647019782675049832184630069714908994237513106 = 431010546572232712389698640961813695804515 := by decide +kernel
  have stepValue : shortcutSlope 148 252832647019782675049832184630069714908994237513106 * 708588 = 431010546572232712389698640961813695804516 := by decide +kernel
  rw [baseValue, stepValue]

def earlierUpper (m : ℕ) := 729*(m+5)/8192-2
def earlierLower (m : ℕ) := (m+5)/16384-7

/-- Both ordinary contacts on the entire natural signed-minus-five tube. -/
theorem minus_five_contacts (m : ℕ) (hm : 2^140 ∣ m+5) :
    earlierUpper m < m ∧ earlierLower m < m ∧
    shortcutStep^[164] (lower m) = shortcutStep^[151] (upper (earlierUpper m)) ∧
    shortcutStep^[162] (upper m) = shortcutStep^[148] (lower (earlierLower m)) := by
  obtain ⟨w,hw⟩ := hm
  cases w with
  | zero => simp at hw
  | succ j =>
    have t : m = 1393796574908163946345982392040522594123771 + 1393796574908163946345982392040522594123776*j := by norm_num [Nat.mul_succ] at hw; omega
    have g : earlierUpper m = 124032922742682069932400044408879513075710 + 124032922742682069932400044408879513075712*j := by
      unfold earlierUpper; omega
    have s : earlierLower m = 85070591730234615865843651857942052857 + 85070591730234615865843651857942052864*j := by
      unfold earlierLower; omega
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [g,t,leftLower,rightUpper]
    · rw [s,t,leftUpper,rightLower]

/-- The original first failed pair cannot have physical index -5 modulo 2^140. -/
theorem exclude_minus_five {E : ℕ} (model : Model lane E) :
    ¬ 2^140 ∣ ones E / 2 + 5 := by
  intro tube
  obtain ⟨early,who⟩ := first_pair model
  obtain ⟨gu,sl,left,right⟩ := minus_five_contacts _ tube
  have hl := (hits_iterate (lower _) 164).trans
    ((iff_of_eq (congrArg Hits left)).trans (hits_iterate (upper _) 151).symm)
  have hu := (hits_iterate (upper _) 162).trans
    ((iff_of_eq (congrArg Hits right)).trans (hits_iterate (lower _) 148).symm)
  rcases who with ⟨_,bad⟩ | ⟨_,_,bad⟩
  · exact bad (hl.mpr (early _ gu).2)
  · exact bad (hu.mpr (early _ sl).1)

theorem exclude_two_counts (m : ℕ) (tube : 2^140 ∣ m+5) {E : ℕ} (model : Model lane E) :
    ones E ≠ 2*m ∧ ones E ≠ 2*m+1 := by
  have ex := exclude_minus_five model
  constructor <;> intro eqn <;>
    exact ex (by rwa [show ones E / 2 = m by omega])

#print axioms goals_iff_no_model
#print axioms first_pair
#print axioms minus_five_contacts
#print axioms exclude_minus_five
#print axioms exclude_two_counts

end CollatzConjecture.Row314Ray29PairedCompletion
