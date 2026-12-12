import Collatz.Community.Ledger.EvenCoverParentDensity
import Collatz.Community.Ledger.Row224InverseTerminalAddress

namespace CollatzConjecture.Row224LowerTwoRun

open Function
open OriginalSinglePairReduction (Invariant upper)
open OriginalRankVariableArmBridge (Arms cap price_of_coefficient)
open OriginalTwoDonorVariableBridge (callback position upper_contact)
open OriginalPositiveCenterTwoBlock (lower_route upper_route word_counts)
open TriplingPhysicalBitHorizonWords (itinerary)
open TriplingNineStackedThree (rank)
open EvenCoverActualParent (W)
open private power_floor hdata grow_coefficient from Collatz.Community.Ledger.OriginalRankVariableArmBridge
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private cap_rank scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private floor224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private physical_height from Collatz.Community.Ledger.Row224InverseTerminalAddress

set_option exponentiation.threshold 1024
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

private theorem close_of_prices {R : ℕ → ℕ} {h t B Y v : ℕ} (arms : Arms t B Y) (vp : 0<v)
    (mass : 3^(144+3*h)*v=2^(27+2*t)*Y+1) (ad : (2^(144+3*h)*v-1)%9=1)
    (pU : R (2^(144+3*h)*v-1)<R B) (pH : R (callback h v)<R B)
    {P : ℕ → Prop} (hp : Invariant P) (below : TriplingAgreementBelowWith R P B) :
    P B ↔ P (upper B) := by
  let n := 144+3*h
  let m := 27+2*t
  let U := 2^n*v-1
  let D := 3^(96+2*h)*v-1
  let H := callback h v
  have up : 0<U := Nat.sub_pos_of_lt
    (power_floor ((by decide +kernel : 2≤(2:ℕ)^144).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [n]; omega))) vp)
  obtain ⟨hpH, adH⟩ := hdata (h:=h) vp
  have lower : shortcutStep^[n+m] U=Y := by
    rw [← (word_counts n m).1]
    exact (itinerary (lower_route vp mass)).1
  have upperU : shortcutStep^[n] (upper U)=upper D := by
    have three : 3*(48+h)=n := by dsimp only [n]; omega
    have two : 2*(48+h)=96+2*h := by omega
    simpa only [three, two, U, D] using upper_route (48+h) v vp
  have upperH : shortcutStep^[132+3*h] (upper H)=upper D := upper_contact (h:=h) vp
  have lowerH : shortcutStep^[(132+3*h)+m] H=3^(4+t)*Y+1 := position (h:=h) (t:=t) vp mass
  have link : P Y ↔ P (3^(4+t)*Y+1) := calc
    P Y ↔ P U := of_meet hp ⟨0,n+m,lower.symm⟩
    _ ↔ P (upper U) := below U up ad pU
    _ ↔ P (upper D) := of_meet hp ⟨n,0,upperU⟩
    _ ↔ P (upper H) := of_meet hp ⟨0,132+3*h,upperH.symm⟩
    _ ↔ P H := (below H hpH adH pH).symm
    _ ↔ P (3^(4+t)*Y+1) := of_meet hp ⟨(132+3*h)+m,0,lowerH⟩
  rcases arms with ⟨l,r⟩ | ⟨l,r⟩
  · exact (of_meet hp l).trans (link.trans (of_meet hp r).symm)
  · exact (of_meet hp l).trans (link.symm.trans (of_meet hp r).symm)


/-- Lower row-224 callers with an admitted clock-27 donor of height at
least 68 can buy both donor callbacks at the common rank. -/
theorem pay {k Y v h : ℕ} (live : ¬2^19 ∣ 56+72*k)
    (binary : (244+288*k)%4096=20) (entrance : 243*Y+485=512*(244+288*k))
    (height : 20≤h) (vp : 0<v) (mass : 3^(144+3*h)*v=2^27*Y+1)
    (ad : (2^(144+3*h)*v-1)%9=1)
    {P : ℕ → Prop} (hp : Invariant P)
    (below : TriplingAgreementBelowWith W P (244+288*k)) :
    P (244+288*k) ↔ P (upper (244+288*k)) := by
  let B := 244+288*k
  have no39 : ¬2^39 ∣ 56+72*k := fun d => live ((by decide : 2^19∣(2:ℕ)^39).trans d)
  have Wlo : 81000*B ≤ W B := by
    change 81000*B ≤ ThreeLow224RankWindow.W 1 B
    rw [scaled224 1 k no39, Nat.mul_one]
    have scaled := Nat.mul_le_mul_left 1000 (floor224 k)
    rw [← Nat.mul_assoc] at scaled
    exact scaled
  have coeff : 2^27*(55000*cap)*(2^(132+3*h)*3^12) ≤ 3^(144+3*h) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le height
    have t := grow_coefficient (j:=3*j)
      (by decide +kernel : (2^27*(55000*cap)*3^12)*2^192 ≤ (1:ℕ)*3^204)
    simpa [show 132+3*(20+j)=192+3*j by omega,
      show 144+3*(20+j)=204+3*j by omega, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] using t
  obtain ⟨pU,pH⟩ := price_of_coefficient (t:=0) (s:=55000) (by decide) vp mass coeff
  have strict (x : ℕ) (p : 55000*rank x<Y) : W x<W B := by
    have high : W x≤2097152000*rank x := by simpa using cap_rank 1 x (by decide)
    have yfit : 243*Y ≤ 512*B := by dsimp only [B]; omega
    apply Nat.lt_of_mul_lt_mul_left (a:=55000)
    calc
      55000*W x ≤ 2097152000*(55000*rank x) := by
        simpa only [Nat.mul_left_comm 55000] using Nat.mul_le_mul_left 55000 high
      _ < 2097152000*Y := Nat.mul_lt_mul_of_pos_left p (by decide)
      _ ≤ 55000*W B := by
        refine Nat.le_of_mul_le_mul_left (c:=243) ?_ (by decide)
        have estimate := Nat.mul_le_mul_left 2097152000 yfit
        have target := Nat.mul_le_mul_left (243*55000) Wlo
        omega
  obtain ⟨l,r⟩ := Row224AnalyticEntrance.inverse_arms binary entrance
  have arms : Arms 0 B Y := .inl ⟨⟨0,9,l.symm⟩,⟨12,21,r.symm⟩⟩
  exact close_of_prices arms vp mass ad (strict _ pU) (strict _ pH) hp below

/-- Executable clock-27 donor admission with sufficient common-rank depth. -/
def Test (B : ℕ) : Prop :=
  Row224InverseTerminal.Test B ∧ 20 ≤ Row224InverseTerminal.heightIndex B

instance (B : ℕ) : Decidable (Test B) := by unfold Test; infer_instance

theorem pay_test {k : ℕ} (live : ¬2^19 ∣ 56+72*k)
    (hit : Test (244+288*k))
    {P : ℕ → Prop} (hp : Invariant P)
    (below : TriplingAgreementBelowWith W P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  obtain ⟨⟨binary, entrance, _, pos, mass, ad⟩, height⟩ := hit
  exact pay live binary entrance height pos mass ad hp below

/-- The existing finite criterion with only the extra low-224 test removed. -/
theorem criterion {P : ℕ → Prop} (hp : Invariant P) :
    (∀ n, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k, ¬2^19 ∣ 56+72*k → ¬EvenCoverParentDensity.Accepted (244+288*k) →
        ¬Test (244+288*k) → TriplingAgreementBelowWith W P (244+288*k) →
        (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
     (∀ i, ¬2^23 ∣ 272+432*i → ¬EvenCoverParentDensity.Accepted (91+144*i) →
        TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
     (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
        (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
        ¬EvenCoverParentDensity.Accepted (82+288*h) →
        TriplingAgreementBelowWith W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  rw [EvenCoverParentDensity.finite_criterion hp]
  constructor
  · rintro ⟨lo, mid, hi⟩
    exact ⟨fun k live old _ => lo k live old, mid, hi⟩
  · rintro ⟨lo, mid, hi⟩
    refine ⟨?_, mid, hi⟩
    intro k live old below
    by_cases hit : Test (244+288*k)
    · exact pay_test live hit hp below
    · exact lo k live old hit below


private def scan (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, y =>
      decide (B ≤ CommonRankParentTail.budget*y ∧ x ≠ y ∧
        ¬(x=1 ∧ y=2) ∧ ¬(x=2 ∧ y=1)) &&
        scan B n (shortcutStep x) (shortcutStep y)

private theorem scan_sound (B n x y : ℕ) (checked : scan B n x y = true) :
    ∀ j < n, let a := shortcutStep^[j] x; let b := shortcutStep^[j] y
      B ≤ CommonRankParentTail.budget*b ∧ a ≠ b ∧
        ¬(a=1 ∧ b=2) ∧ ¬(a=2 ∧ b=1) := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at checked
    intro j hj
    cases j with
    | zero => exact checked.1
    | succ j =>
      simpa only [iterate_succ_apply] using
        ih _ _ checked.2 j (by omega)

private theorem not_accepted {B : ℕ}
    (checked : scan B (max 768 B.log2+1) B (9*B-1) = true) :
    EvenCoverParentDensity.Accepted B = false := by
  have safe := scan_sound _ _ _ _ checked
  cases hit : EvenCoverParentDensity.Accepted B
  · rfl
  · exfalso
    unfold EvenCoverParentDensity.Accepted EvenCoverParentDensity.Ready at hit
    rcases Bool.or_eq_true_iff.mp hit with test | contact
    · obtain ⟨j, mem, ok⟩ := List.any_eq_true.mp test
      have blocked := (safe j (List.mem_range.mp mem)).1
      exact (Nat.not_lt_of_ge blocked) (of_decide_eq_true ok).2.2.2
    · obtain ⟨j, mem, ok⟩ := List.any_eq_true.mp contact
      obtain ⟨_, diff, low, high⟩ := safe j (List.mem_range.mp mem)
      rcases of_decide_eq_true ok with e | e | e
      · exact diff e
      · exact low e
      · exact high e

def witnessParent : ℕ :=
  2^900*23375540591545983999135638779955635807604120337473485086001979620034357829652667583879126761365834574-12268

def witnessIndex : ℕ := (witnessParent-244)/288

/-- A height-ten caller in the finite residual satisfies the new test. -/
theorem strict_witness :
    let B := 244+288*witnessIndex
    2^10 ∣ 56+72*witnessIndex ∧ ¬2^11 ∣ 56+72*witnessIndex ∧
      EvenCoverParentDensity.Accepted B = false ∧ Test B := by
  have form : 244+288*witnessIndex = witnessParent := by decide +kernel
  rw [form]
  refine ⟨by decide +kernel, by decide +kernel, not_accepted ?_, ?_⟩
  · decide +kernel
  · decide +kernel

#print axioms strict_witness
#print axioms pay
#print axioms criterion


/-- For any exact physical height 10+j below 19 and chosen donor depth,
one full cofactor progression satisfies the new common-rank purchase test. -/
theorem progression (j h : ℕ) (low : j≤8) (height : 20≤h) :
    ∃ i₀, ∀ z,
      let i := i₀+3456*2^(j+1)*3^(146+3*h)*z
      2^(j+10) ∣ 56+72*i ∧ ¬2^(j+11) ∣ 56+72*i ∧
        ¬2^19 ∣ 56+72*i ∧ Test (244+288*i) := by
  obtain ⟨k₀, _, choose⟩ := linear_class (p:=2^(j+1)) (a:=243) (b:=215) (t:=2^j)
    (by positivity) ((by decide : Nat.Coprime 2 243).pow_left _)
  obtain ⟨r, _, pick⟩ := Row224InverseTerminalAddress.address h (j+1) k₀ (by omega)
  refine ⟨3057+3456*(k₀+2^(j+1)*r), ?_⟩
  intro z
  dsimp only
  let q := k₀+2^(j+1)*(r+3^(146+3*h)*z)
  let B := 880660+995328*q
  obtain ⟨binary, _, shape, _, value, hit, _⟩ := pick z
  change q ≡ k₀ [MOD 2^(j+1)] at binary
  change B=244+288*(3057+3456*q) at shape
  change padicValNat 3 (2^27*(1855545+2^21*q)+1)=144+3*h at value
  change Row224InverseTerminal.Test B at hit
  have phase := (choose q).mpr binary
  obtain ⟨div, exactHeight⟩ := physical_height phase
  have d : ¬2^19 ∣ 56+72*(3057+3456*q) := fun a =>
    exactHeight ((Nat.pow_dvd_pow 2 (by omega : j+11≤19)).trans a)
  have index_eq : 3057+3456*q = 3057+3456*(k₀+2^(j+1)*r)+3456*2^(j+1)*3^(146+3*h)*z := by
    dsimp [q]
    ring
  rw [← index_eq]
  have target : Row224InverseTerminal.target B = 1855545+2^21*q :=
    Row224InverseTerminalAddress.target_of_entrance (by dsimp [B]; omega)
  have depth : Row224InverseTerminal.heightIndex B=h := by
    unfold Row224InverseTerminal.heightIndex Row224InverseTerminal.donorMass
    rw [target,value]
    omega
  have accepted : Test B := ⟨hit, by rw [depth]; exact height⟩
  exact ⟨div, exactHeight, d, shape ▸ accepted⟩

private def parents : List (ℕ × ℕ × ℕ) :=
  [(10,12268,23375540591545983999135638779955635807604120337473485086001979620034357829652667583879126761365834574),
   (11,8172,14178616594688566167267812495070439557812586915638716425012386626468659575578061470065904543817423266),
   (12,114668,18035034076008490975545821628724274282801363697388327718701650723201726753052931374678350792337891539),
   (13,229356,40285299551043251447559483332148501507373207322807476334370100807066190438677013506917241475955182428),
   (14,458732,37733109213718184627529711884324702402598676136454898787298970227600100324232199960488756561642119059),
   (15,655340,8658248188928362916614425012091586853410096012615046730719126446803441662883515314460760188489410373),
   (16,1834988,22419967189767783707351083197381907773951489018339433504872186750803559637563318681917847075763738845),
   (17,2621420,225965665397672391804125417793952685033605397361774835368873122006959963554535719618394146248194395),
   (18,13631468,18878993335978228322546380486268356317610763764010676911178697549219686927282418923769917103864088124)]

private def parent (r : ℕ × ℕ × ℕ) : ℕ := 2^900*r.2.2-r.2.1
private def index (r : ℕ × ℕ × ℕ) : ℕ := (parent r-244)/288

private def check (r : ℕ × ℕ × ℕ) : Bool :=
  let b := parent r
  let k := index r
  decide (b=244+288*k ∧ 2^r.1 ∣ 56+72*k ∧ ¬2^(r.1+1) ∣ 56+72*k ∧ Test b) &&
    scan b (max 768 b.log2+1) b (9*b-1)

private theorem checked : parents.all check = true := by decide +kernel

/-- Every height from 10 through 18 contains a parent in the common rank's
finite residual that is discharged by the two-run donor test. -/
theorem live_each_height (j : ℕ) (lo : 10≤j) (hi : j≤18) :
    ∃ k, 2^j ∣ 56+72*k ∧ ¬2^(j+1) ∣ 56+72*k ∧
      EvenCoverParentDensity.Accepted (244+288*k)=false ∧ Test (244+288*k) := by
  have heights : parents.map Prod.fst = List.range' 10 9 := by decide +kernel
  have hj : j ∈ parents.map Prod.fst := by rw [heights, List.mem_range'_1]; omega
  obtain ⟨r, mem, eq⟩ := List.mem_map.mp hj
  have result := (List.all_eq_true.mp checked) r mem
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at result
  obtain ⟨⟨form, height, exactHeight, hit⟩, rejected⟩ := result
  rw [eq] at height exactHeight
  refine ⟨index r, height, exactHeight, ?_, ?_⟩
  · exact form ▸ not_accepted rejected
  · exact form ▸ hit

#print axioms live_each_height


#print axioms progression

end CollatzConjecture.Row224LowerTwoRun
