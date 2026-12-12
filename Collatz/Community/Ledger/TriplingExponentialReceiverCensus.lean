import Collatz.Community.Ledger.TriplingExponentialColumnRefinement
import Collatz.Community.Ledger.TriplingExponentialColumns
import Collatz.Community.Ledger.SparseExponentialFamily

/-! Bounds on the least affordable inverse length at each admissible exponent. -/
namespace CollatzConjecture.TriplingExponentialPriceWindow
open TriplingExponentialPrecision TriplingExponentialUniformBudget

def Affordable (a b : ℕ) : Prop := 67240278*32*2^(a+b) ≤ 3^b

theorem affordable_mono {a b c : ℕ} (h : Affordable a b) (le : b ≤ c) :
    Affordable a c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have hk : (2:ℕ)^k ≤ 3^k := Nat.pow_le_pow_left (by decide) _
  unfold Affordable at *
  rw [← Nat.add_assoc,pow_add 2,pow_add 3]
  calc 67240278*32*(2^(a+b)*2^k) = (67240278*32*2^(a+b))*2^k := by ring
       _ ≤ _ := Nat.mul_le_mul h hk

/-- Ten more inverse steps still cannot pay for six more doublings. -/
theorem necessary (j b : ℕ) (paid : Affordable (6*j) b) : 53+10*j ≤ b := by
  by_contra! small
  have bad : Affordable (6*j) (52+10*j) := affordable_mono paid (by omega)
  have tail : (3^10:ℕ)^j ≤ (2^16)^j :=
    Nat.pow_le_pow_left (by decide) j
  have strict : (3^52:ℕ)*(3^10)^j < (67240278*32*2^52)*(2^16)^j :=
    Nat.mul_lt_mul_of_lt_of_le (by decide) tail (by positivity)
  unfold Affordable at bad
  rw [show 6*j+(52+10*j)=52+16*j by omega, pow_add 2, pow_mul 2,
    pow_add 3, pow_mul 3] at bad
  omega

/-- Eleven more inverses always pay for six more doublings at the original price. -/
theorem sufficient (j : ℕ) : Affordable (6*j) (53+11*j) := by
  have tail : (2^17:ℕ)^j ≤ (3^11)^j := Nat.pow_le_pow_left (by decide) j
  have bound := Nat.mul_le_mul (by decide : 67240278*32*2^53 ≤ 3^53) tail
  unfold Affordable
  rw [show 6*j+(53+11*j)=53+17*j by omega,pow_add 2,pow_mul 2,
    pow_add 3,pow_mul 3]
  omega

/-- A valid exponent in this chart is always a multiple of six. -/
theorem six_dvd_of_nine {t a : ℕ} (root : 9 ∣ 2^a*Z t+1) : 6 ∣ a := by
  have zero := Nat.mod_eq_zero_of_dvd root
  have p : 2^a ≡ 2^(a%6) [MOD 9] := by
    calc 2^a = 2^(6*(a/6)+a%6) := by rw [Nat.div_add_mod]
         _ = (2^6)^(a/6)*2^(a%6) := by rw [pow_add,pow_mul]
         _ ≡ 1^(a/6)*2^(a%6) [MOD 9] :=
           ((show 2^6 ≡ 1 [MOD 9] by decide).pow (a/6)).mul_right _
         _ = _ := by simp
  have zmod : Z t ≡ 8 [MOD 9] := by
    change Z t % 9 = 8 % 9
    exact Z_mod_nine t
  have eqn := (p.mul zmod).add_right 1
  change (2^a*Z t+1)%9 = (2^(a%6)*8+1)%9 at eqn
  rw [zero] at eqn
  apply Nat.dvd_of_mod_eq_zero
  have lt := Nat.mod_lt a (by decide : 0<6)
  generalize a%6 = r at lt eqn ⊢
  interval_cases r <;> norm_num at *

#print axioms necessary
#print axioms sufficient
end CollatzConjecture.TriplingExponentialPriceWindow

/-! Finite-volume bounds on the funded doubling/inverse receiver at all
affordable lengths. The finite inequalities imply bounds on ternary Haar measure. -/
namespace CollatzConjecture.TriplingExponentialReceiverMass
open TriplingExponentialPrecision TriplingExponentialUniformBudget
open TriplingExponentialPriceWindow
open scoped BigOperators

/-- For each candidate exponent 6j the divisibility condition selects exactly
one residue at the resulting ternary precision. -/
theorem root_class (j d : ℕ) : ∃ r < 3^d, ∀ t : ℕ,
    3^(d+2) ∣ 2^(6*j)*Z t+1 ↔ t ≡ r [MOD 3^d] := by
  have p : 2^(6*j) ≡ 1 [MOD 9] := by
    rw [pow_mul]
    simpa using (show 2^6 ≡ 1 [MOD 9] by decide).pow j
  have z : Z 0 ≡ 8 [MOD 9] := by change Z 0%9 = 8%9; exact Z_mod_nine 0
  have h := (p.mul z).add_right 1
  have coarse : (9:ℕ) ∣ 2^(6*j)*Z 0+1 := Nat.dvd_of_mod_eq_zero h
  obtain ⟨r,hr,_,all⟩ := TriplingTernaryRefinementLift.lift Z precision
    (a:=6*j) (t₀:=0) (s:=0) (b:=d+2) (by omega) coarse
  simp only [Nat.add_sub_cancel] at hr all
  exact ⟨r,hr,all⟩

/-- The initial paid residue already fills one ternary cylinder of depth 51. -/
theorem initial_cylinder : ∃ r < 3^51, ∀ t : ℕ, t ≡ r [MOD 3^51] →
    Affordable 0 53 ∧ 3^53 ∣ Z t+1 := by
  obtain ⟨r,hr,h⟩ := root_class 0 51
  refine ⟨r,hr,fun t ht => ⟨sufficient 0,?_⟩⟩
  simpa using (h t).mpr ht

private theorem card_class_le (m k r : ℕ) (hm : 0 < m) :
    ((Finset.range (k*m)).filter (fun t => t % m = r)).card ≤ k := by
  calc
   _ ≤ (Finset.range k).card := Finset.card_le_card_of_injOn (fun t => t/m) ?_ ?_
   _ = k := Finset.card_range _
  · intro t ht
    obtain ⟨lt,_⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (Finset.mem_range.mp lt))
  · intro x hx y hy eqn
    obtain ⟨_,xr⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,yr⟩ := Finset.mem_filter.mp hy
    have xeq := Nat.mod_add_div x m
    have yeq := Nat.mod_add_div y m
    dsimp at eqn
    rw [eqn,xr] at xeq
    rw [yr] at yeq
    omega

/-- A finite window sees only the proofs whose ternary tests it can resolve.
At D=51+10n these fill at most (A^(n+1)−1)/(A−1) of the 3^D residues,
where A=3^10. The estimate permits all exponents a and all funded lengths b. -/
theorem finite_mass_upper (n : ℕ) (R : Finset ℕ)
    (range : ∀ t ∈ R, t < 3^(51+10*n))
    (funded : ∀ t ∈ R, ∃ a b : ℕ, b ≤ 53+10*n ∧ Affordable a b ∧ 3^b ∣ 2^a*Z t+1) :
    R.card*(3^10-1) ≤ (3^10)^(n+1)-1 := by
  classical
  let A : ℕ := 3^10
  let M := 3^(51+10*n)
  have roots (j : ℕ) := root_class j (51+10*j)
  choose r hr root using roots
  let C (j : ℕ) := (Finset.range M).filter (fun t => t%3^(51+10*j)=r j)
  have cover : R ⊆ (Finset.range (n+1)).biUnion C := by
    intro t ht
    obtain ⟨a,b,hb,paid,div⟩ := funded t ht
    have paid0 : Affordable 0 b := by
      unfold Affordable at *
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) paid
    have len : 53 ≤ b := necessary 0 b paid0
    have mod9 : 9 ∣ 2^a*Z t+1 := (pow_dvd_pow 3 (show 2 ≤ b by omega)).trans div
    obtain ⟨j,rfl⟩ := six_dvd_of_nine mod9
    have lower := necessary j b paid
    have short : 3^(51+10*j+2) ∣ 2^(6*j)*Z t+1 :=
      (pow_dvd_pow 3 (by omega)).trans div
    have tcond := (root j t).mp short
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (range t ht),?_⟩⟩
    exact Eq.trans tcond (Nat.mod_eq_of_lt (hr j))
  have bound (j : ℕ) (hj : j ∈ Finset.range (n+1)) : (C j).card ≤ A^(n-j) := by
    have jn := Finset.mem_range.mp hj
    have fac : M = A^(n-j)*3^(51+10*j) := by
      change 3^(51+10*n) = (3^10)^(n-j)*3^(51+10*j)
      rw [←pow_mul,←pow_add]
      congr 1
      omega
    dsimp [C]
    rw [fac]
    exact card_class_le _ _ _ (by positivity)
  have count := (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound))
  have reverse := Finset.sum_range_reflect (fun j => A^j) (n+1)
  simp only [Nat.add_sub_cancel] at reverse
  rw [reverse] at count
  have geom := geom_sum_mul_of_one_le (show 1≤A by decide) (n+1)
  exact (Nat.mul_le_mul_right _ count).trans_eq geom

#print axioms root_class
#print axioms initial_cylinder
#print axioms finite_mass_upper
end CollatzConjecture.TriplingExponentialReceiverMass


/-! Exact cardinality of the bounded doubling test at a common ternary depth.
The existential refinement was established by @desenyon after @JulianJuan's
proposal. The quantitative column theorem fixes a common inverse length. -/
namespace CollatzConjecture.TriplingExponentialReceiverCount
open TriplingExponentialPrecision TriplingExponentialUniformBudget
open TriplingExponentialColumnRefinement

theorem six_dvd {s t a : ℕ} (root : 3^(uniformB s) ∣ 2^a*Z t+1) : 6 ∣ a :=
  TriplingExponentialPriceWindow.six_dvd_of_nine ((pow_dvd_pow 3 (show 2 ≤ uniformB s by have := fits_precision s; omega)).trans root)

/-- The bounded test has exactly one accepted fine residue in each coarse column.
The count includes all allowed exponents at the specified common length. -/
theorem exact_bounded_classes (s : ℕ) :
    let b := uniformB s
    let d := b-2
    ∃ R : Finset ℕ, R.card = 3^s ∧ (∀ r ∈ R, r < 3^d) ∧
      (∀ i < 3^s, ∃! r, r ∈ R ∧ r ≡ i [MOD 3^s]) ∧
      ∀ t, (∃ a < 6*3^s, 3^b ∣ 2^a*Z t+1) ↔ t%3^d ∈ R := by
  classical
  dsimp only
  let N := 3^s
  let M := 3^(uniformB s-2)
  have w (i : Fin N) := uniform_refinement s i.val
  choose a r abound _ rbound coarse _ root using w
  have rmod (i : Fin N) : r i % N = i :=
    Eq.trans (coarse i) (Nat.mod_eq_of_lt i.isLt)
  have rinj : Function.Injective r := by
    intro i j eqn
    apply Fin.ext
    rw [←rmod i,←rmod j,eqn]
  have self (i : Fin N) : 3^(uniformB s) ∣ 2^(a i)*Z (r i)+1 :=
    (root i (r i)).mpr (Nat.ModEq.refl _)
  have amod (i : Fin N) : 6 ∣ a i := six_dvd (self i)
  have ainj : Function.Injective a := by
    intro i j eqn
    apply rinj
    have hi := self i
    rw [eqn] at hi
    have e := (root j (r i)).mp hi
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (rbound i),Nat.mod_eq_of_lt (rbound j)] using e
  let exponent (i : Fin N) : Fin N := ⟨a i/6,by have := abound i; dsimp [N]; omega⟩
  have exinj : Function.Injective exponent := by
    intro i j eqn
    have f := congrArg Fin.val eqn
    change a i/6 = a j/6 at f
    apply ainj
    have := Nat.mod_eq_zero_of_dvd (amod i)
    have := Nat.mod_eq_zero_of_dvd (amod j)
    omega
  let R := Finset.univ.image r
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · dsimp [R]
    rw [Finset.card_image_of_injective _ rinj, Finset.card_univ, Fintype.card_fin]
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact rbound i
  · intro i hi
    let j : Fin N := ⟨i,hi⟩
    refine ⟨r j, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),coarse j⟩,?_⟩
    rintro z ⟨hz,he⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    have eqn : k = j := by
      apply Fin.ext
      exact (rmod k).symm.trans (Eq.trans he (Nat.mod_eq_of_lt hi))
    rw [eqn]
  · intro t
    constructor
    · rintro ⟨x,hx,hroot⟩
      have xm := Nat.mod_eq_zero_of_dvd (six_dvd hroot)
      let y : Fin N := ⟨x/6,by dsimp [N]; omega⟩
      obtain ⟨i,hi⟩ := Finite.surjective_of_injective exinj y
      have eqn := congrArg Fin.val hi
      change a i/6 = x/6 at eqn
      have am := Nat.mod_eq_zero_of_dvd (amod i)
      have ai : x = a i := by omega
      rw [ai] at hroot
      have ht := (root i t).mp hroot
      change t%M = r i%M at ht
      rw [Nat.mod_eq_of_lt (rbound i)] at ht
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ht.symm⟩
    · intro hmem
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp hmem
      refine ⟨a i,abound i,(root i t).mpr ?_⟩
      change t%M=r i%M
      rw [Nat.mod_eq_of_lt (rbound i), e]

#print axioms six_dvd
#print axioms exact_bounded_classes

/-- Membership in the bounded receiver test pays the original two labels.
The price estimate uses the same common exponent used in the exact count. -/
theorem bounded_below_return {s t : ℕ} (positive : 0<t)
    (pass : ∃ a < 6*3^s, 3^(uniformB s) ∣ 2^a*Z t+1)
    {P : ℕ → Prop} {V : ℕ → ℕ} (step : ∀ n, P n ↔ P (shortcutStep n))
    (cap : ∀ c, V c ≤ 1769481*c) (floor : B t ≤ V (B t))
    (below : TriplingAgreementBelowWith V P (B t)) :
    P (B t) ↔ P (9*B t-1) := by
  obtain ⟨a,ha,hroot⟩ := pass
  apply TriplingExponentialColumns.funded_labels step t a (uniformB s) positive hroot
    (TriplingExponentialUniformBudget.funds ha)
  exact fun x hx cost =>
    TriplingOneFamilyOriginalBelowInterval.one_family_interval step cap floor below hx cost

#print axioms bounded_below_return

/-- Every original ternary column has an exactly described subprogression
of actual sparse parents on which the one-family Below hypothesis pays Q. -/
theorem uniform_sparse_below (s t₀ : ℕ)
    (rays : List TriplingOneFamilySparseRequests.RequestRay)
    (ray : SparseExponentialFamily.ray ∈ rays) :
    let b := uniformB s
    let d := b-2
    ∃ a r : ℕ, a < 6*3^s ∧ r < 3^d ∧ r ≡ t₀ [MOD 3^s] ∧
      (∀ t, 3^b ∣ 2^a*Z t+1 ↔ t ≡ r [MOD 3^d]) ∧
      ∀ t, 0<t → t ≡ r [MOD 3^d] →
        TriplingOneFamilySparseRequests.sparse Nat.size rays (B t) = true ∧
          ∀ (P : ℕ → Prop) (V : ℕ → ℕ), (∀ n, P n ↔ P (shortcutStep n)) →
            (∀ c, V c ≤ 1769481*c) → B t ≤ V (B t) →
            TriplingAgreementBelowWith V P (B t) → (P (B t) ↔ P (9*B t-1)) := by
  obtain ⟨a,r,ha,_,hr,coarse,_,root⟩ := uniform_refinement s t₀
  refine ⟨a,r,ha,hr,coarse,root,?_⟩
  intro t positive congruence
  refine ⟨SparseExponentialFamily.sparse_member_size t ray,?_⟩
  intro P V step cap floor below
  exact bounded_below_return positive ⟨a,ha,(root t).mpr congruence⟩ step cap floor below

#print axioms uniform_sparse_below
end CollatzConjecture.TriplingExponentialReceiverCount

/-! Exact overlaps between doubling exponents on the same parent. -/
namespace CollatzConjecture.TriplingExponentialReceiverCensus
open TriplingExponentialPrecision TriplingExponentialReceiverMass

private theorem period (d k : ℕ) :
    1 ≡ 64^k [MOD 3^(d+2)] ↔ 3^d ∣ k := by
  have val : emultiplicity 3 (64^k-1 : ℕ) = (2 : ℕ∞) + emultiplicity 3 k := by
    have e : emultiplicity 3 (64-1 : ℕ) = 2 :=
      emultiplicity_eq_of_dvd_of_not_dvd (k:=2) (by decide) (by decide)
    rw [← e]
    simpa only [one_pow] using Nat.emultiplicity_pow_sub_pow Nat.prime_three
      (by decide : Odd 3) (x:=64) (y:=1) (by decide) (by decide) k
  rw [Nat.modEq_iff_dvd' (show 1 ≤ 64^k by exact Nat.one_le_iff_ne_zero.mpr (by positivity)),
    pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, val]
  rw [Nat.cast_add,add_comm (d : ℕ∞)]
  exact ENat.add_le_add_iff_left (by decide)

/-- On any parent passing exponent 6i at depth d, a second exponent
6(i+k) passes that depth exactly when its index differs by a multiple of 3^d. -/
theorem same_parent_shift (d i k t : ℕ) (base : 3^(d+2) ∣ 2^(6*i)*Z t+1) :
    3^(d+2) ∣ 2^(6*(i+k))*Z t+1 ↔ 3^d ∣ k := by
  let m := 3^(d+2)
  let u := 64^k
  let x := 2^(6*i)*Z t
  have zero : x+1 ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr base
  have ref : u*x+u ≡ 0 [MOD m] := by
    simpa only [Nat.mul_add, Nat.mul_one, Nat.mul_zero] using zero.mul_left u
  have factor : 2^(6*(i+k))*Z t = u*x := by
    dsimp only [u,x]
    rw [Nat.mul_add,pow_add,pow_mul 2 6 k]
    ring
  rw [factor,←Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    apply (period d k).mp
    exact Nat.ModEq.add_left_cancel' (u*x) (h.trans ref.symm)
  · intro h
    exact (((period d k).mpr h).add_left (u*x)).trans ref

/-- Two arbitrary receiver cylinders intersect exactly when their exponents
agree at the shallower precision. -/
theorem intersect_iff (d e i k : ℕ) (shallow : d ≤ e) :
    (∃ t, 3^(d+2) ∣ 2^(6*i)*Z t+1 ∧ 3^(e+2) ∣ 2^(6*(i+k))*Z t+1) ↔
    3^d ∣ k := by
  have down := pow_dvd_pow 3 (show d+2 ≤ e+2 by omega)
  constructor
  · rintro ⟨t,hi,hj⟩
    exact (same_parent_shift d i k t hi).mp (down.trans hj)
  · intro div
    obtain ⟨r,_,h⟩ := root_class (i+k) e
    have deep := (h r).mpr (Nat.ModEq.refl _)
    refine ⟨r,?_,deep⟩
    have hm : 1 ≡ 64^k [MOD 3^(d+2)] := (period d k).mpr div
    have ex : 2^(6*i)*Z r+1 ≡ 2^(6*(i+k))*Z r+1 [MOD 3^(d+2)] := by
      rw [Nat.mul_add,pow_add 2 (6*i) (6*k),pow_mul 2 6 k]
      simpa only [Nat.mul_one, Nat.mul_assoc, show (2:ℕ)^6 = 64 by decide] using
        (((hm.mul_left (2^(6*i))).mul_right (Z r)).add_right 1)
    exact Nat.modEq_zero_iff_dvd.mp (ex.trans (Nat.modEq_zero_iff_dvd.mpr (down.trans deep)))

#print axioms same_parent_shift
#print axioms intersect_iff
end CollatzConjecture.TriplingExponentialReceiverCensus
