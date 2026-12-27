import Collatz.Community.Ledger.Row314H2ResetEndpoint

namespace CollatzConjecture.Row314H2BadClock

open Function Row314H2ResetEndpoint

/-- The ray parameter on the exact valuation-eight chart. -/
def chartIndex (r : ℕ) : ℕ := 230841 + 2^20*r

/-- Address of the upper ordinary arm at clock 25 from the denied helper. -/
def lateArm (r : ℕ) : ℕ := 1223812755245920 + 5559060566555523*r

def budgetFactor : ℕ := 196609 * 2^4096

private theorem odd_formula (u : ℕ) (hu : 0 < u) :
    shortcutStep (2*u-1) = 3*u-1 := by
  have odd : ¬Even (2*u-1) := by rw [Nat.even_iff]; omega
  rw [shortcutStep, ite_eq_right odd]
  omega

private theorem pow_two_three (j : ℕ) : (2 : ℕ)^j ≤ 3^j :=
  Nat.pow_le_pow_left (by decide) _

private theorem odd_run (j u : ℕ) (hu : 0 < u) :
    (shortcutStep^[j]) (2^j*u-1) = 3^j*u-1 := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    rw [show (2 : ℕ)^(j+1)*u=2^j*(2*u) by rw [pow_succ]; ring]
    rw [ih _ (by omega), show 3^j*(2*u)=2*(3^j*u) by ring, odd_formula _ (by positivity)]
    rw [pow_succ]; ring_nf

/-- A consecutive finite odd prefix has exactly a dyadic divisibility condition. -/
theorem odd_prefix_iff (m x : ℕ) :
    (∀ j < m, Odd ((shortcutStep^[j]) x)) ↔ 2^m ∣ x+1 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    constructor
    · intro h
      have hx : Odd x := by simpa using h 0 (by omega)
      obtain ⟨q,hq⟩ := hx
      let u := q+1
      have xu : x=2*u-1 := by dsimp [u]; omega
      have tail : ∀ j < m, Odd ((shortcutStep^[j]) (shortcutStep x)) := by
        intro j hj
        rw [← iterate_succ_apply]
        exact h _ (by omega)
      have td := (ih _).mp tail
      rw [xu, odd_formula _ (by dsimp [u]; omega), show 3*u-1+1=3*u by dsimp [u]; omega] at td
      have hcop : Nat.Coprime (2^m) 3 := (show Nat.Coprime 2 3 by decide).pow_left _
      have du : 2^m ∣ u := hcop.dvd_of_dvd_mul_left td
      obtain ⟨v,hv⟩ := du
      refine ⟨v,?_⟩
      rw [xu, show 2*u-1+1=2*u by dsimp [u]; omega, hv, pow_succ]
      ring
    · rintro ⟨u,hu⟩ j hj
      obtain ⟨e,he⟩ : ∃ e : ℕ, m+1=j+1+e := ⟨m-j,by omega⟩
      have xp : x+1=2^j*(2*(2^e*u)) := by rw [hu,he,pow_add,pow_succ]; ring
      have positive : 0 < 2^e*u := by
        by_contra! npos
        rw [show 2^e*u=0 by omega] at xp
        simp at xp
      have xx : x=2^j*(2*(2^e*u))-1 := by omega
      rw [xx,odd_run _ _ (by omega),show 3^j*(2*(2^e*u))=2*(3^j*(2^e*u)) by ring]
      have pos : 0 < 3^j*(2^e*u) := by positivity
      refine ⟨3^j*(2^e*u)-1,?_⟩
      omega

/-- Every specific natural starting point eventually exits its initial odd run. -/
theorem exists_even_clock (x : ℕ) : ∃ j, Even ((shortcutStep^[j]) x) := by
  by_contra! miss
  have d := (odd_prefix_iff (x+1) x).mp (fun j _ => miss j)
  have le := Nat.le_of_dvd (by omega : 0<x+1) d
  exact (not_lt_of_ge le) (Nat.lt_two_pow_self (n := x+1))

private theorem affine_congruence (a b k r : ℕ) (odd : Odd b) :
    ∃ u, u < 2^k ∧ a+b*u ≡ r [MOD 2^k] := by
  have : NeZero ((2 : ℕ)^k) := ⟨by positivity⟩
  let unit := ZMod.unitOfCoprime b (odd.coprime_two_right.pow_right k)
  let q : ZMod (2^k) := ↑(unit⁻¹)*((r : ZMod (2^k))-a)
  refine ⟨q.val,ZMod.val_lt q,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hu : (b : ZMod (2^k))*(↑(unit⁻¹) : ZMod (2^k))=1 := by
    simpa only [unit,ZMod.coe_unitOfCoprime] using unit.mul_inv
  change (a : ZMod (2^k))+(b : ZMod (2^k))*q=r
  simp only [q,← mul_assoc,hu,one_mul]
  ring

theorem chart_exit (r : ℕ) :
    (resetInput (chartIndex r)+1)%512=256 ∧ originalHelper (chartIndex r)%9=1 ∧
      (shortcutStep^[25]) (9*originalHelper (chartIndex r)-1)=lateArm r := by
  have addr : 9*originalHelper (chartIndex r)-1=231809411825384858+2^25*(31381059609*r) := by
    unfold originalHelper chartIndex
    omega
  have input : resetInput (chartIndex r)=95502534779135+433811768034816*r := by
    unfold resetInput chartX chartIndex
    omega
  refine ⟨?_,?_,?_⟩
  · rw [input]; omega
  · unfold originalHelper chartIndex; omega
  · rw [addr,shortcutIterate_add_pow]
    rw [show (shortcutStep^[25]) 231809411825384858=1223812755245920 by decide +kernel,
      show shortcutSlope 25 231809411825384858=177147 by decide +kernel]
    unfold lateArm; omega

private theorem lower_bound (j x : ℕ) : x ≤ 2^j*(shortcutStep^[j]) x := by
  have one (y : ℕ) : y ≤ 2*shortcutStep y := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply,pow_succ]
    calc
      x ≤ 2*shortcutStep x := one x
      _ ≤ 2*(2^j*(shortcutStep^[j]) (shortcutStep x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ring

private theorem large_before_exit (r j : ℕ) (early : j≤25) :
    originalHelper (chartIndex r) < budgetFactor*(shortcutStep^[j]) (9*originalHelper (chartIndex r)-1) := by
  let c := originalHelper (chartIndex r)
  let y := (shortcutStep^[j]) (9*c-1)
  have positive : 0<c := by unfold c originalHelper; omega
  have cy : c≤2^j*y := (show c≤9*c-1 by omega).trans (lower_bound _ _)
  have yp : 0<y := by by_contra! no; rw [show y=0 by omega,Nat.mul_zero] at cy; omega
  have cmp : 2^j≤(2 : ℕ)^25 := Nat.pow_le_pow_right (by decide) early
  have huge : (2 : ℕ)^25 < budgetFactor := by decide +kernel
  exact cy.trans_lt (Nat.mul_lt_mul_of_pos_right (cmp.trans_lt huge) yp)

/-- For every finite clock budget, a whole cofinal chart cylinder keeps the
upper arm outside the budget interval at every forward clock in that budget. -/
theorem cofinal_bounded_inside_failure (m : ℕ) :
    ∃ r₀ < 2^m, ∀ z j : ℕ, j ≤ m →
      let r := r₀+2^m*(z+1)
      let c := originalHelper (chartIndex r)
      c < budgetFactor*(shortcutStep^[j]) (9*c-1) := by
  obtain ⟨r₀,small,h⟩ := affine_congruence 1223812755245921 5559060566555523 m 0 (by decide)
  refine ⟨r₀,small,?_⟩
  intro z j hj
  dsimp only
  let r := r₀+2^m*(z+1)
  let c := originalHelper (chartIndex r)
  change c < budgetFactor*(shortcutStep^[j]) (9*c-1)
  by_cases early : j≤25
  · exact large_before_exit r j early
  have mn : j-25 ≤ m := by omega
  have chosen : 2^m ∣ lateArm r+1 := by
    have dv : 2^m ∣ 1223812755245921+5559060566555523*r₀ := Nat.modEq_zero_iff_dvd.mp h
    rw [show lateArm r+1=(1223812755245921+5559060566555523*r₀)+2^m*(5559060566555523*(z+1)) by
      unfold lateArm r; ring]
    exact dvd_add dv (dvd_mul_right _ _)
  have dj : 2^(j-25) ∣ lateArm r+1 := (pow_dvd_pow 2 mn).trans chosen
  obtain ⟨u,hu⟩ := dj
  have up : 0<u := by
    by_contra! hzero
    rw [show u=0 by omega,Nat.mul_zero] at hu
    omega
  have same : (shortcutStep^[j]) (9*c-1) = (shortcutStep^[j-25]) (lateArm r) := by
    rw [show j=(j-25)+25 by omega,iterate_add_apply]
    exact congrArg _ (chart_exit r).2.2
  have mon : lateArm r ≤ (shortcutStep^[j-25]) (lateArm r) := by
    have start : lateArm r=2^(j-25)*u-1 := by omega
    conv_rhs => rw [start,odd_run _ _ up]
    rw [start]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (pow_two_three (j-25))) _
  have base := large_before_exit r 25 le_rfl
  rw [(chart_exit r).2.2] at base
  rw [same]
  exact base.trans_le (Nat.mul_le_mul_left _ mon)

/-- Even allowing independent forward clocks on the two original arms,
no one clock bound supplies all the basin witnesses on this chart. -/
theorem no_uniform_forward_inside :
    ¬ ∃ m, ∀ r, ∃ i j, i ≤ m ∧ j ≤ m ∧
      let c := originalHelper (chartIndex r)
      budgetFactor * max ((shortcutStep^[i]) c) ((shortcutStep^[j]) (9*c-1)) ≤ c := by
  rintro ⟨m,win⟩
  obtain ⟨r₀,_,miss⟩ := cofinal_bounded_inside_failure m
  let r := r₀+2^m*(0+1)
  obtain ⟨i,j,_,hj,room⟩ := win r
  exact (not_lt_of_ge ((Nat.mul_le_mul_left budgetFactor (le_max_right _ _)).trans room))
    (miss 0 j hj)

set_option maxHeartbeats 800000 in
private theorem ten_block_formula (s : ℕ) :
    (shortcutStep^[10]) (601+1024*s)=431+729*s ∧
      (shortcutStep^[10]) (595+1024*s)=425+729*s := by
  have lift (a : ℕ) : (shortcutStep^[10]) (a+1024*s) =
      (shortcutStep^[10]) a + shortcutSlope 10 a*s := by
    simpa only [show (2 : ℕ)^10=1024 by decide] using shortcutIterate_add_pow 10 a s
  rw [lift 601,lift 595]
  rw [show (shortcutStep^[10]) 601=431 by decide +kernel,
    show (shortcutStep^[10]) 595=425 by decide +kernel,
    show shortcutSlope 10 601=729 by decide +kernel,
    show shortcutSlope 10 595=729 by decide +kernel]
  exact ⟨rfl,rfl⟩

private theorem partial_even_blocks (a s j : ℕ) (hj : j<5) :
    (shortcutStep^[2*j]) (a+1024*s)%4=(shortcutStep^[2*j]) a%4 := by
  have le : 2*j+2≤10 := by omega
  have split : (2 : ℕ)^10=2^(2*j)*(4*2^(10-(2*j+2))) := by
    rw [show (4 : ℕ)=2^2 by decide,← pow_add,← pow_add]
    congr 1; omega
  change (shortcutStep^[2*j]) (a+2^10*s)%4=(shortcutStep^[2*j]) a%4
  rw [split,show 2^(2*j)*(4*2^(10-(2*j+2)))*s=2^(2*j)*(4*(2^(10-(2*j+2))*s)) by ring,
    shortcutIterate_add_pow]
  rw [show shortcutSlope (2*j) a*(4*(2^(10-(2*j+2))*s)) =
    4*(shortcutSlope (2*j) a*(2^(10-(2*j+2))*s)) by ring]
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- Every pair-step of the gap-six loop is bad, although the ten-step affine
slope is exactly 729/1024 and the gap stays six. -/
theorem gap_six_all_bad_contraction (s : ℕ) :
    ((shortcutStep^[10]) (601+1024*s)=431+729*s ∧
      (shortcutStep^[10]) (595+1024*s)=425+729*s) ∧
    (∀ j < 5, (shortcutStep^[2*j]) (601+1024*s)%4=3 ∨
              (shortcutStep^[2*j]) (595+1024*s)%4=3) ∧
    1024*(59*(431+729*s)-643)=729*(59*(601+1024*s)-643) := by
  refine ⟨ten_block_formula s,?_,?_⟩
  · intro j hj
    rw [partial_even_blocks 601 s j hj,partial_even_blocks 595 s j hj]
    interval_cases j <;> decide +kernel
  · have a : 59*(431+729*s)-643=24786+43011*s := by omega
    have b : 59*(601+1024*s)-643=34816+60416*s := by omega
    rw [a,b]; ring

#print axioms odd_prefix_iff
#print axioms exists_even_clock
#print axioms chart_exit
#print axioms cofinal_bounded_inside_failure
#print axioms no_uniform_forward_inside
#print axioms gap_six_all_bad_contraction

end CollatzConjecture.Row314H2BadClock
