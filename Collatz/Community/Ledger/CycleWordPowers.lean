import Collatz.Community.Ledger.FiniteCycleWords

namespace CollatzConjecture.CycleWordPowers

def wordPower (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | r+1 => w++wordPower w r

theorem wordPower_append_comm (w : List ℕ) (r : ℕ) :
    wordPower w r++w = w++wordPower w r := by
  induction r with
  | zero => simp [wordPower]
  | succ r ih =>
    simp only [wordPower,List.append_assoc]
    rw [ih]

theorem wordPower_length (w : List ℕ) (r : ℕ) :
    (wordPower w r).length=r*w.length := by
  induction r with
  | zero => simp [wordPower]
  | succ r ih => simp [wordPower,ih,Nat.succ_mul,Nat.add_comm]

theorem wordPower_sum (w : List ℕ) (r : ℕ) :
    (wordPower w r).sum=r*w.sum := by
  induction r with
  | zero => simp [wordPower]
  | succ r ih => simp [wordPower,ih,Nat.succ_mul,Nat.add_comm]

theorem base_mem_power {w : List ℕ} {r a : ℕ} (hr : 0<r) (ha : a∈w) :
    a∈wordPower w r := by
  cases r with
  | zero => omega
  | succ r => exact List.mem_append_left _ ha

theorem positive_base_of_power {w : List ℕ} {r : ℕ} (hr : 0<r)
    (hpos : ∀ a∈wordPower w r,0<a) : ∀ a∈w,0<a :=
  fun a ha => hpos a (base_mem_power hr ha)

theorem affineWord_base_of_integral_power (w : List ℕ) (r : ℕ)
    (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) :
    AffineWord w (cycleValue (wordPower w r)) (cycleValue (wordPower w r)) := by
  cases r with
  | zero => simp [wordPower,cycleDenominator] at hd
  | succ r =>
    have h := affineWord_prefix_of_integral_root w (wordPower w r) hd hi
    rw [wordPower_append_comm] at h
    exact h

theorem denominator_pos_base {w : List ℕ} (hw : w≠[]) (r : ℕ)
    (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) :
    0<cycleDenominator w :=
  cycleDenominator_pos_of_affineWord hw (affineWord_base_of_integral_power w r hd hi)

theorem base_root_eq_value {w : List ℕ} (hw : w≠[]) (r : ℕ)
    (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) :
    cycleRoot w=(cycleValue (wordPower w r) : ℚ) :=
  cycleRoot_of_affineWord hw (affineWord_base_of_integral_power w r hd hi)

theorem integral_base {w : List ℕ} (hw : w≠[]) (r : ℕ)
    (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) : (cycleRoot w).den=1 := by
  rw [base_root_eq_value hw r hd hi]
  simp

theorem root_power_eq_base {w : List ℕ} (hw : w≠[]) (r : ℕ)
    (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) :
    cycleRoot (wordPower w r)=cycleRoot w :=
  (cycleRoot_eq_cycleValue hd hi).trans (base_root_eq_value hw r hd hi).symm

theorem value_power_eq_base {w : List ℕ} (hw : w≠[]) (r : ℕ)
    (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) :
    cycleValue (wordPower w r)=cycleValue w := by
  have h := base_root_eq_value hw r hd hi
  rw [cycleRoot_eq_cycleValue (denominator_pos_base hw r hd hi) (integral_base hw r hd hi)] at h
  exact_mod_cast h.symm

theorem ordinary_return_base (w : List ℕ) (r : ℕ)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) :
    collatzStep^[w.length+w.sum] (cycleValue (wordPower w r)) =
      cycleValue (wordPower w r) :=
  iterate_of_affineWord (affineWord_base_of_integral_power w r hd hi) hpos

theorem root_one_power_of_checked_base {w : List ℕ} (hw : w≠[]) (r k : ℕ)
    (hc : FiniteCycleWords.check k (2*k-1)=true) (hlen : w.length=k)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) :
    cycleRoot (wordPower w r)=1 := by
  rw [root_power_eq_base hw r hd hi]
  exact FiniteCycleWords.root_eq_one_of_check hc w hlen hpos
    (denominator_pos_base hw r hd hi) (integral_base hw r hd hi)

theorem root_one_power_of_base_length_le_eight {w : List ℕ} (hw : w≠[]) (r : ℕ)
    (hlen : w.length≤8) (hpos : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator (wordPower w r))
    (hi : (cycleRoot (wordPower w r)).den=1) :
    cycleRoot (wordPower w r)=1 := by
  rw [root_power_eq_base hw r hd hi]
  exact FiniteCycleWords.root_length_le_eight w hlen hpos
    (denominator_pos_base hw r hd hi) (integral_base hw r hd hi)

def PowerPrimitive (w : List ℕ) : Prop :=
  ¬∃ u : List ℕ,∃ r : ℕ,u≠[] ∧ 2≤r ∧ w=wordPower u r

theorem integral_exclusion_of_power_primitive
    (hprimitive : ∀ w : List ℕ,w≠[] → (∀ a∈w,0<a) → PowerPrimitive w →
      0<cycleDenominator w → (cycleRoot w).den=1 → cycleRoot w=1) :
    IntegralCycleWordExclusion := by
  classical
  have hall (n : ℕ) : ∀ w : List ℕ,w.length=n → w≠[] → (∀ a∈w,0<a) →
      0<cycleDenominator w → (cycleRoot w).den=1 → cycleRoot w=1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlen hw hpos hd hi
      by_cases hp : PowerPrimitive w
      · exact hprimitive w hw hpos hp hd hi
      · have hfactor : ∃ u : List ℕ,∃ r : ℕ,u≠[] ∧ 2≤r ∧ w=wordPower u r := by
          simpa only [PowerPrimitive,not_not] using hp
        obtain ⟨u,r,hu,hr,rfl⟩ := hfactor
        have hul : 0<u.length := List.length_pos_iff.mpr hu
        have hlen' : r*u.length=n := by simpa only [wordPower_length] using hlen
        have hlt : u.length<n := by nlinarith
        have hupos := positive_base_of_power (by omega : 0<r) hpos
        have hbase := ih u.length hlt u rfl hu hupos
          (denominator_pos_base hu r hd hi) (integral_base hu r hd hi)
        exact (root_power_eq_base hu r hd hi).trans hbase
  intro w hw hpos hd hi
  exact hall w.length w rfl hw hpos hd hi

#print axioms affineWord_base_of_integral_power
#print axioms root_power_eq_base
#print axioms ordinary_return_base
#print axioms root_one_power_of_base_length_le_eight
#print axioms integral_exclusion_of_power_primitive

end CollatzConjecture.CycleWordPowers
