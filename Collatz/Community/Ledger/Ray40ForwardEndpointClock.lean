import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.Ray40ForwardEndpointClock

open Function

private theorem slope_succ (n x : ℕ) :
    shortcutSlope (n+1) x =
      (if Even x then 1 else 3) * shortcutSlope n (shortcutStep x) := rfl

private theorem slope_odd (n x : ℕ) : Odd (shortcutSlope n x) := by
  induction n generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    rw [slope_succ]
    split
    · simpa only [one_mul] using ih (shortcutStep x)
    · exact (show Odd (3 : ℕ) by decide).mul (ih (shortcutStep x))

private theorem forward_growth (n x : ℕ) :
    (shortcutStep^[n]) x + 1 ≤ 2^n*(x+1) := by
  have step (x : ℕ) : shortcutStep x + 1 ≤ 2*(x+1) := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  induction n generalizing x with
  | zero => simp only [iterate_zero,id_eq,pow_zero,one_mul,le_refl]
  | succ n ih =>
    calc
      _ = (shortcutStep^[n]) (shortcutStep x) + 1 := by rw [iterate_succ_apply]
      _ ≤ 2^n*(shortcutStep x+1) := ih _
      _ ≤ 2^n*(2*(x+1)) := Nat.mul_le_mul_left _ (step x)
      _ = _ := by rw [pow_succ]; ring

private theorem form_on_coset {q a z i b c : ℕ} (address : q = a+2^20*z)
    (bounded : i ≤ 20) :
    (shortcutStep^[i]) (b*q+c) =
      (shortcutStep^[i]) (b*a+c) + (shortcutSlope i (b*a+c)*b*2^(20-i))*z := by
  have powSplit : (2 : ℕ)^20 = 2^i*2^(20-i) := by
    rw [← pow_add, Nat.add_sub_of_le bounded]
  have start : b*(a+2^20*z)+c = b*a+c+2^i*(b*2^(20-i)*z) := by
    rw [powSplit]
    ring
  rw [address,start,shortcutIterate_add_pow]
  ring

private theorem same_coefficient {a b p q z : ℕ} (ap : a<z) (bp : b<z)
    (same : a+p*z=b+q*z) : p=q := by
  have positive := Nat.zero_lt_of_lt ap
  have contract (c d : ℕ) (small : c<z) : (c+d*z)/z=d := by
    rw [Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt small,zero_add]
  have quotients := congrArg (·/z) same
  rwa [contract a p ap,contract b q bp] at quotients

private theorem odd_power_cannot_smaller {a b i j : ℕ} (oddA : Odd a)
    (early : i<j) (same : a*2^i=b*2^j) : False := by
  have powSplit : (2 : ℕ)^j = 2^(j-i)*2^i := by
    rw [← pow_add,Nat.sub_add_cancel early.le]
  rw [powSplit,← Nat.mul_assoc] at same
  have eq := Nat.mul_right_cancel (show 0 < (2 : ℕ)^i by positivity) same
  have div : 2 ∣ b*2^(j-i) := dvd_mul_of_dvd_right
    (dvd_pow_self 2 (show j-i ≠ 0 by omega)) _
  rw [← eq] at div
  have zero := Nat.mod_eq_zero_of_dvd div
  rw [Nat.odd_iff] at oddA
  omega

private theorem odd_power_unique {a b i j : ℕ} (oddA : Odd a) (oddB : Odd b)
    (same : a*2^i=b*2^j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (odd_power_cannot_smaller oddA h same).elim
  · exact h
  · exact (odd_power_cannot_smaller oddB h same.symm).elim

private theorem same_clock_weighted {i j q m n c d : ℕ}
    (boundI : i≤20) (boundJ : j≤20) (large : 2^66≤q)
    (oddM : Odd m) (oddN : Odd n) (smallM : m≤9) (smallN : n≤9)
    (shiftC : c≤1) (shiftD : d≤1)
    (equal : m*(shortcutStep^[i]) (q+1)+c = n*(shortcutStep^[j]) (3*q+2)+d) :
    let a := q%2^20
    i=j ∧ m*(shortcutStep^[i]) (a+1)+c = n*(shortcutStep^[j]) (3*a+2)+d ∧
      m*shortcutSlope i (a+1) = n*shortcutSlope j (3*a+2)*3 := by
  let a := q%2^20
  let z := q/2^20
  have address : q = a+2^20*z := (Nat.mod_add_div q (2^20)).symm
  have small : a<2^20 := Nat.mod_lt q (by decide)
  have big : 2^45<z := by omega
  let l := (shortcutStep^[i]) (a+1)
  let r := (shortcutStep^[j]) (3*a+2)
  let lSlope := shortcutSlope i (a+1)
  let rSlope := shortcutSlope j (3*a+2)
  have low : (shortcutStep^[i]) (q+1) = l+(lSlope*2^(20-i))*z := by
    simpa only [one_mul,mul_one] using form_on_coset (b := 1) (c := 1) address boundI
  have high : (shortcutStep^[j]) (3*q+2) = r+(rSlope*3*2^(20-j))*z :=
    form_on_coset address boundJ
  have capL : l+1 ≤ (2 : ℕ)^20*(a+2) := calc
    _ ≤ 2^i*(a+1+1) := forward_growth i (a+1)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) boundI)
  have capR : r+1 ≤ (2 : ℕ)^20*(3*a+3) := calc
    _ ≤ 2^j*(3*a+2+1) := forward_growth j (3*a+2)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) boundJ)
  have restL : m*l+c<z := calc
    _ ≤ 9*l+1 := Nat.add_le_add (Nat.mul_le_mul_right _ smallM) shiftC
    _ < _ := by omega
  have restR : n*r+d<z := calc
    _ ≤ 9*r+1 := Nat.add_le_add (Nat.mul_le_mul_right _ smallN) shiftD
    _ < _ := by omega
  have exactForms :
      m*l+c+((m*lSlope)*2^(20-i))*z =
      n*r+d+((n*rSlope*3)*2^(20-j))*z := calc
    _ = m*(shortcutStep^[i]) (q+1)+c := by rw [low]; ring
    _ = n*(shortcutStep^[j]) (3*q+2)+d := equal
    _ = _ := by rw [high]; ring
  have coefficients := same_coefficient restL restR exactForms
  have exponents := odd_power_unique (oddM.mul (slope_odd i _))
    ((oddN.mul (slope_odd j _)).mul (show Odd (3 : ℕ) by decide)) coefficients
  have clocks : i=j := by omega
  have residues : m*l+c=n*r+d := by
    apply Nat.add_right_cancel (m := ((n*rSlope*3)*2^(20-j))*z)
    rwa [coefficients] at exactForms
  have raw : m*lSlope=n*rSlope*3 := by
    have reduced : (m*lSlope)*2^(20-i)=(n*rSlope*3)*2^(20-i) :=
      by simpa only [← clocks] using coefficients
    exact Nat.mul_right_cancel (by positivity) reduced
  exact ⟨clocks,residues,raw⟩

/-- Equality of the actual forward endpoints forces equal clocks and an
exact affine pairing on the small dyadic representative. -/
theorem endpoint_reduces_to_coset {i j q : ℕ} (boundI : i≤20) (boundJ : j≤20) (large : 2^66≤q)
    (matchArm :
      (shortcutStep^[j]) (3*q+2)+1 = 9*(shortcutStep^[i]) (q+1) ∨
      (shortcutStep^[i]) (q+1)+1 = 9*(shortcutStep^[j]) (3*q+2)) :
    let a := q%2^20
    i=j ∧
      (((shortcutStep^[i]) (3*a+2)+1 = 9*(shortcutStep^[i]) (a+1) ∧
          3*shortcutSlope i (3*a+2) = 9*shortcutSlope i (a+1)) ∨
        ((shortcutStep^[i]) (a+1)+1 = 9*(shortcutStep^[i]) (3*a+2) ∧
          shortcutSlope i (a+1) = 27*shortcutSlope i (3*a+2))) := by
  let a := q%2^20
  rcases matchArm with straight | crossed
  · obtain ⟨clock, h, slope⟩ := same_clock_weighted (m := 9) (n := 1) (c := 0) (d := 1)
      boundI boundJ large (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa only [one_mul,add_zero] using straight.symm)
    subst j
    refine ⟨rfl,.inl ⟨?_,?_⟩⟩
    · simpa only [one_mul,add_zero] using h.symm
    · simpa only [one_mul,Nat.mul_comm 3] using slope.symm
  · obtain ⟨clock, h, slope⟩ := same_clock_weighted (m := 1) (n := 9) (c := 1) (d := 0)
      boundI boundJ large (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa only [one_mul,add_zero] using crossed)
    subst j
    refine ⟨rfl,.inr ⟨?_,?_⟩⟩
    · simpa only [one_mul,add_zero] using h
    · simpa only [one_mul,show (27 : ℕ)=9*3 by decide,
        Nat.mul_assoc, Nat.mul_comm 3] using slope

theorem endpoint_same_clock {i j q : ℕ} (boundI : i≤20) (boundJ : j≤20) (large : 2^66≤q)
    (matchArm :
      (shortcutStep^[j]) (3*q+2)+1 = 9*(shortcutStep^[i]) (q+1) ∨
      (shortcutStep^[i]) (q+1)+1 = 9*(shortcutStep^[j]) (3*q+2)) : i=j :=
  (endpoint_reduces_to_coset boundI boundJ large matchArm).1

private theorem negative_five_finite :
    ∀ i : Fin 21,
      (((shortcutStep^[i.val]) (3*1048571+2)+1 = 9*(shortcutStep^[i.val]) (1048571+1) ∧
           3*shortcutSlope i.val (3*1048571+2) = 9*shortcutSlope i.val (1048571+1)) ∨
        ((shortcutStep^[i.val]) (1048571+1)+1 = 9*(shortcutStep^[i.val]) (3*1048571+2) ∧
           shortcutSlope i.val (1048571+1) = 27*shortcutSlope i.val (3*1048571+2))) → i.val=1 := by
  decide +kernel

/-- On the negative-five coset, an exact forward tripling pair through
twenty must use clock one on both arms. -/
theorem negative_five_forward_clock {i j q : ℕ} (boundI : i≤20) (boundJ : j≤20)
    (large : 2^66≤q) (phase : q%2^20=1048571)
    (matchArm : (shortcutStep^[j]) (3*q+2)+1 = 9*(shortcutStep^[i]) (q+1) ∨
       (shortcutStep^[i]) (q+1)+1 = 9*(shortcutStep^[j]) (3*q+2)) :
    i=1 ∧ j=1 := by
  obtain ⟨clock, possible⟩ := endpoint_reduces_to_coset boundI boundJ large matchArm
  rw [phase] at possible
  have one := negative_five_finite ⟨i,Nat.lt_succ_of_le boundI⟩ possible
  exact ⟨one,clock.symm.trans one⟩

/-- The negative-five coset has no unit helper given by the two exact
forward endpoints through twenty, in either orientation. -/
theorem negative_five_no_forward_unit_pair {i j q : ℕ} (boundI : i≤20) (boundJ : j≤20)
    (large : 2^66≤q) (phase : q%2^20=1048571) (unitCofactor : 9 ∣ q) :
    ¬(((shortcutStep^[j]) (3*q+2)+1 = 9*(shortcutStep^[i]) (q+1) ∧
          (shortcutStep^[i]) (q+1)%9=1) ∨
      ((shortcutStep^[i]) (q+1)+1 = 9*(shortcutStep^[j]) (3*q+2) ∧
          (shortcutStep^[j]) (3*q+2)%9=1)) := by
  intro matchUnit
  have pair := matchUnit.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  obtain ⟨rfl,rfl⟩ := negative_five_forward_clock boundI boundJ large phase pair
  have qOdd : q%2=1 :=
    (show q ≡ 1048571 [MOD 2^20] from phase).of_dvd (by decide)
  have qNine := Nat.mod_eq_zero_of_dvd unitCofactor
  have l : shortcutStep (q+1) = (q+1)/2 := by
    rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega))]
  have r : shortcutStep (3*q+2) = (9*q+7)/2 := by
    rw [shortcutStep,ite_eq_right (show ¬Even (3*q+2) by
      rw [Nat.even_iff]
      omega)]
    have eq : 3*(3*q+2)+1=9*q+7 := by ring
    rw [eq]
  simp only [iterate_one,l,r] at matchUnit
  rcases matchUnit with straight|crossed
  · have mod := straight.2
    omega
  · have exactPair := crossed.1
    omega

#print axioms endpoint_reduces_to_coset
#print axioms negative_five_forward_clock
#print axioms negative_five_no_forward_unit_pair
#print axioms endpoint_same_clock
end CollatzConjecture.Ray40ForwardEndpointClock
