import Collatz.Community.Ledger.TriplingSparseFirstContact

/-! The first-contact exclusion takes the dyadic and ternary addresses
independently of the choice of a CRT representative. A raised source
floor after the dyadic run suffices for the literal row-zero warranty. -/

namespace CollatzConjecture.RowZeroConditionedContact

open Function TriplingSparseWitness
open TriplingSparseObstruction (oorWitness)
open TriplingSparseSignedPrefix (cast_iter signed_contact step)

abbrev parentValue (k : ℕ) : ℕ := 10+144*k
abbrev sourceValue (k : ℕ) : ℕ := 39+576*k
abbrev pulseValue (k : ℕ) : ℕ := 17+243*k

private theorem source_four (k : ℕ) :
    shortcutStep^[4] (sourceValue k) = 4*pulseValue k-1 := by
  rw [show sourceValue k=39+2^4*(36*k) by dsimp [sourceValue]; ring,
    shortcutIterate_add_pow, show shortcutStep^[4] 39=67 by decide,
    show shortcutSlope 4 39=27 by decide]
  dsimp [pulseValue]
  omega

private theorem source_two (k : ℕ) :
    shortcutStep^[2] (sourceValue k) = 9*parentValue k-1 := by
  rw [show sourceValue k=39+2^2*(144*k) by dsimp [sourceValue]; ring,
    shortcutIterate_add_pow, show shortcutStep^[2] 39=89 by decide,
    show shortcutSlope 2 39=9 by decide]
  dsimp [parentValue]
  omega

theorem upper_three (k : ℕ) :
    shortcutStep^[3] (9*parentValue k-1) = 6*pulseValue k-1 := by
  rw [show 9*parentValue k-1 = 89+2^3*(162*k) by dsimp [parentValue]; omega,
    shortcutIterate_add_pow, show shortcutStep^[3] 89=101 by decide,
    show shortcutSlope 3 89=9 by decide]
  dsimp [pulseValue]
  omega

private theorem source_first {i : ℕ} (k : ℕ) (hi : i ≤ 3) :
    sourceValue k ≤ shortcutStep^[i] (sourceValue k) := by
  rw [show sourceValue k=2^3*(5+72*k)-1 by dsimp [sourceValue]; omega,
    tower_prefix i 3 _ hi (by omega)]
  have le := Nat.mul_le_mul_right (2^(3-i)*(5+72*k))
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)
  rw [←mul_assoc, ←pow_add, show i+(3-i)=3 by omega] at le
  omega

/-- The scaled bound after the pulse is the physical floor
(slope 111011) times (3/2)^h, divided by two. -/
theorem source_survives_of_floor {k h : ℕ} (address : 2^h ∣ pulseValue k)
    (floor : ∀ i, h+6 ≤ i → i ≤ (sourceValue k).size →
      (243*3^h)*sourceValue k ≤ (128*2^h)*shortcutStep^[i] (sourceValue k)) :
    ∀ i ≤ (sourceValue k).size, sourceValue k ≤ shortcutStep^[i] (sourceValue k) := by
  intro i hi
  by_cases tail : h+6 ≤ i
  · have scale : (128:ℕ)*2^h ≤ 243*3^h :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) h)
    exact Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right (sourceValue k) scale).trans (floor i tail hi)) (by positivity)
  by_cases first : i ≤ 3
  · exact source_first k first
  obtain ⟨u, hu⟩ := address
  have up : 0 < u := by
    refine Nat.pos_of_ne_zero ?_
    intro zero
    rw [zero,Nat.mul_zero] at hu
    dsimp [pulseValue] at hu
    omega
  let a := i-4
  have itime : i=a+4 := by dsimp only [a]; omega
  have short : a ≤ h+2 := by dsimp only [a]; omega
  have lifted : 4*pulseValue k=2^(h+2)*u := by rw [hu,pow_add]; ring
  rw [itime,iterate_add_apply,source_four,lifted,tower_prefix a (h+2) u short up]
  have orig : sourceValue k ≤ 4*pulseValue k-1 := by dsimp [sourceValue,pulseValue]; omega
  rw [lifted] at orig
  have le := Nat.mul_le_mul_right (2^(h+2-a)*u)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a)
  rw [←mul_assoc,←pow_add,show a+(h+2-a)=h+2 by omega] at le
  exact orig.trans (Nat.sub_le_sub_right le 1)

theorem literal_of_floor {k h : ℕ} (kp : 0 < k) (address : 2^h ∣ pulseValue k)
    (floor : ∀ i, h+6 ≤ i → i ≤ (sourceValue k).size →
      (243*3^h)*sourceValue k ≤ (128*2^h)*shortcutStep^[i] (sourceValue k)) :
    oorWitness (parentValue k) := by
  have parent_eq : 154+144*(k-1)=parentValue k := by dsimp [parentValue]; omega
  have source_eq : 615+576*(k-1)=sourceValue k := by dsimp [sourceValue]; omega
  refine ⟨k-1,parent_eq.symm,?_,?_⟩
  · rw [source_eq,source_two]
  · rw [source_eq]
    exact source_survives_of_floor address floor

private theorem contact_target {H k i : ℕ} (power : 2^H ∣ pulseValue k) (hi : i ≤ H) :
    (2:ℕ)^i*(shortcutStep^[i] (shortcutStep^[3] (9*parentValue k-1))+1)
      = 6*pulseValue k*3^i := by
  obtain ⟨u, eq⟩ := power
  have up : 0 < u := by
    refine Nat.pos_of_ne_zero ?_
    intro zero
    rw [zero,Nat.mul_zero] at eq
    dsimp [pulseValue] at eq
    omega
  have six : 6*pulseValue k=2^H*(6*u) := by rw [eq]; ring
  rw [upper_three,six,tower_prefix _ _ _ hi (by omega)]
  have pp : 0 < 3^i*(2^(H-i)*(6*u)) := by positivity
  rw [Nat.sub_add_cancel pp]
  calc
    _ = 6*(2^(i+(H-i))*u)*3^i := by rw [pow_add]; ring
    _ = _ := by rw [show i+(H-i)=H by omega] <;> ring

/-- The exact cap obstruction for any address on the original row.
The upper comparisons do not require a choice of CRT representative. -/
theorem address_first_contact {H k r : ℕ} (power : 2^H ∣ pulseValue k)
    (large : 2*2^H < pulseValue k) (size : 1024 ≤ pulseValue k)
    (phase : pulseValue k=17+3^(H+5)*r) :
    let B := parentValue k
    let v := shortcutStep^[3] (9*B-1)
    (∀ y i g : ℕ, i ≤ H → g ≤ H → 6*y ≤ B → shortcutStep^[i] v ≠ shortcutStep^[g] y) ∧
    (∀ c y i g : ℕ, 0<c → c ≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
      i ≤ H → g ≤ H → shortcutStep^[i] v=shortcutStep^[g] y →
      c=B ∧ y=9*B-1 ∧ g=i+3) := by
  let B := parentValue k
  let t := pulseValue k
  let v := shortcutStep^[3] (9*B-1)
  have bp : 27*(B:ℤ)=16*(t:ℤ)-2 := by dsimp [B,t,parentValue,pulseValue]; omega
  have ph : (t:ℤ)=17+3^(H+5)*(r:ℤ) := by exact_mod_cast phase
  have target {i g y : ℕ} (hi : i≤H) (hit : shortcutStep^[i] v=shortcutStep^[g] y) :
      (2:ℤ)^i*(step^[g] (y:ℤ)+1)=6*(t:ℤ)*3^i := by
    rw [cast_iter,←hit]
    exact_mod_cast (contact_target power hi)
  constructor
  · intro y i g hi hg cheap eq
    have impossible := signed_contact H i g hg B 0 t y r
      (by exact_mod_cast size) (by exact_mod_cast large) ph bp
      (Or.inl (by exact_mod_cast cheap)) (target hi eq)
    have positive : 0 < B := by dsimp [B,parentValue]; omega
    omega
  · intro c y i g cp bound res arm hi hg eq
    have ha : (y:ℤ)=c ∨ (y:ℤ)=9*c-1 := by rcases arm with h|h <;> omega
    have answer := signed_contact H i g hg B c t y r
      (by exact_mod_cast size) (by exact_mod_cast large) ph bp
      (Or.inr ⟨by exact_mod_cast bound, by exact_mod_cast res, ha⟩) (target hi eq)
    omega

#print axioms literal_of_floor
#print axioms address_first_contact

end CollatzConjecture.RowZeroConditionedContact
