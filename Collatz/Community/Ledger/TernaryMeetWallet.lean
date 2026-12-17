import Collatz.Community.Ledger.MarkedBandSources
import Collatz.Community.Ledger.TriplingResistantTwoBlockNative
import Collatz.Community.Ledger.DirectedClock24

/-! Reverse odd steps give a lower-arm representative at every ternary depth
    supported by the physical parent. Depth 27 pays the original paper wallet. -/
namespace CollatzConjecture.TernaryLowerWallet

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (Joined HasSmaller ComponentMin joined_label joined_step)
open MarkedBandSources (LiveAt MarkedAt)
open TriplingForwardBandResidual (ResidualBand)
open OneFamilyChainEndToEnd (StepOnS V)

private theorem ramp (k : ℕ) : shortcutStep^[4] (1+32*k) = 1+18*k := by
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^4 ∣ 32)]
  rfl

/-- The ordinary clocks are 4 on C and h+5 on the representative. -/
theorem receipt {C h : ℕ} (phase : C%144=10) (power : 3^h ∣ (C-1)/9) :
    ∃ y, 0<y ∧ 9*3^h*(y+1)=2^(h+1)*(C-1) ∧ shortcutStep^[4] C=shortcutStep^[h+5] y := by
  obtain ⟨k,rfl⟩ : ∃ k,C=10+144*k := ⟨C/144,by omega⟩
  have quotient : (10+144*k-1)/9=16*k+1 := by omega
  rw [quotient] at power
  obtain ⟨w,dw⟩ := power
  have pw : 0<w := by
    by_contra! zero
    have z : w=0 := by omega
    simp [z] at dw
  let y := 2^h*(2*w)-1
  have evenPos : 0 < 2^h*w := Nat.mul_pos (Nat.pow_pos (by decide)) pw
  have shape : y+1=2^h*(2*w) := by
    dsimp only [y]
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega : 0<2*w))]
  have pos : 0<y := by
    have twice : 2^h*(2*w)=2*(2^h*w) := by ring
    omega
  have run : shortcutStep^[h] y=1+32*k := by
    have f := (ResistantTwoBlockNative.Price.odd_run_exact h (2*w) (by omega)).2
    have scaled : 3^h*(2*w)=2*(16*k+1) := by rw [dw]; ring
    change shortcutStep^[h] y=3^h*(2*w)-1 at f
    rw [f,scaled]
    omega
  refine ⟨y,pos,?_,?_⟩
  · calc
      _ = 2^(h+1)*(9*(3^h*w)) := by rw [shape,pow_succ]; ring
      _ = 2^(h+1)*(9*(16*k+1)) := by rw [dw]
      _ = _ := by congr 1; omega
  · rw [show h+5=1+4+h by omega,iterate_add_apply,run,iterate_add_apply,ramp]
    exact JointBandPrices.lower_clock k

theorem price_at_min {n C h : ℕ} (minimal : ComponentMin n) (phase : C%144=10)
    (power : 3^h ∣ (C-1)/9) (tied : OneFamilyComponentMinimum.Joined n C) : 9*3^h*(n+1)≤2^(h+1)*(C-1) := by
  obtain ⟨y,pos,price,clock⟩ := receipt phase power
  have peer : OneFamilyComponentMinimum.Joined C y := ⟨4,h+5,clock⟩
  have low := minimal y pos ((joined_label (joined_step n) peer).mp tied)
  exact (Nat.mul_le_mul_left (9*3^h) (Nat.succ_le_succ low)).trans_eq price

private theorem reserve27 {C : ℕ} (deep : 3^29 ∣ C-1) : 3^27 ∣ (C-1)/9 := by
  obtain ⟨w,dw⟩ := deep
  refine ⟨w,?_⟩
  rw [dw,show (3:ℕ)^29=9*3^27 by decide,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]

private theorem ratio_fee {k a b y C : ℕ} (scale : 0<b) (pos : 0<C)
    (tariff : k*b≤ a) (price : a*(y+1)=b*(C-1)) : k*y<C := by
  have bound : b*(k*y)≤ b*(C-1) := calc
    _ = k*b*y := by ring
    _ ≤ a*(y+1) := Nat.mul_le_mul tariff (by omega)
    _ = _ := price
  have cheaper := Nat.le_of_mul_le_mul_left bound scale
  omega

/-- The single lower arm lies in the literal original wallet with a strict margin. -/
theorem original_wallet {C : ℕ} (phase : C%144=10) (deep : 3^29 ∣ C-1) :
    ∃ y, 0<y ∧ 196609*y<C ∧ shortcutStep^[4] C=shortcutStep^[32] y := by
  obtain ⟨y,pos,price,clock⟩ := receipt (h:=27) phase (reserve27 deep)
  have tariff : 196609*2^28≤9*3^27 := by decide +kernel
  exact ⟨y,pos,ratio_fee (Nat.pow_pos (by decide)) (by omega) tariff price,clock⟩

/-- This pays the lower label from the same original Below and same sparse parent. -/
theorem original_lower_label {C : ℕ} (active : S C) (deep : 3^29 ∣ C-1)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P C) : P C ↔ P 1 := by
  obtain ⟨y,pos,fee,clock⟩ := original_wallet (sparse_profile active) deep
  have cash : 196609*y≤ V C := by rw [show V C=C from rank_at_sparse active]; exact fee.le
  have label := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below pos cash
  exact (joined_label hp (show OneFamilyComponentMinimum.Joined C y from ⟨4,32,clock⟩)).trans label

theorem original_gate_iff_upper {C : ℕ} (active : S C) (deep : 3^29 ∣ C-1)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P C) : Q P C ↔ (P (9*C-1) ↔ P 1) := by
  have lo := original_lower_label active deep hp below
  exact ⟨fun q => q.symm.trans lo,fun hi => lo.trans hi.symm⟩

/-- The same-parent lower orientation is excluded regardless of the source ratio. -/
theorem upper_only {rays : List RequestRay} {n C : ℕ} (mark : MarkedAt rays n C)
    (minimal : ComponentMin n) (deep : 3^29 ∣ C-1) : OneFamilyComponentMinimum.Joined n (9*C-1) ∧ ¬OneFamilyComponentMinimum.Joined n C := by
  obtain ⟨_,sparse,_,touch,_,tariff⟩ := mark
  obtain ⟨y,pos,cash,clock⟩ := original_wallet (sparse_profile sparse) deep
  have low : ¬OneFamilyComponentMinimum.Joined n C := by
    intro tied
    have peer : OneFamilyComponentMinimum.Joined C y := ⟨4,32,clock⟩
    have floor := minimal y pos ((joined_label (joined_step n) peer).mp tied)
    omega
  exact ⟨Or.resolve_left touch low,low⟩

/-- A single arithmetic test can use any available ternary depth of C-1. -/
def Priced (n C : ℕ) : Prop :=
  (OneFamilyComponentMinimum.Joined n C ∧ 8*n+2≤ C ∧ (C%288≠10 ∨ 32*n≤3*C+2) ∧
    ∀ h, 3^h ∣ (C-1)/9 → 9*3^h*(n+1)≤2^(h+1)*(C-1)) ∨
  (OneFamilyComponentMinimum.Joined n (9*C-1) ∧ n≤4*C-1 ∧ (C%128≠122 ∨ 64*n+14≤243*C))

def PricedSource (rays : List RequestRay) (n : ℕ) : Prop :=
  1<n ∧ ∃ C, LiveAt rays n C ∧ S C ∧ ResidualBand C ∧ Priced n C ∧ C<196609*n

theorem source_criteria_iff (rays : List RequestRay) :
    (∀ n, JointBandPrices.PricedSource rays n → HasSmaller n) ↔ ∀ n, PricedSource rays n → HasSmaller n := by
  constructor
  · intro old n new
    obtain ⟨large,C,live,sparse,band,side,tariff⟩ := new
    apply old n ⟨large,C,live,sparse,band,?_,tariff⟩
    rcases side with ⟨tie,first,half,_⟩ | hi
    · exact Or.inl ⟨tie,first,half⟩
    · exact Or.inr hi
  · intro covered n old
    by_contra missing
    obtain ⟨large,C,live,sparse,band,side,tariff⟩ := old
    apply missing (covered n ⟨large,C,live,sparse,band,?_,tariff⟩)
    rcases side with ⟨tie,first,half⟩ | hi
    · exact Or.inl ⟨tie,first,half,fun _ pow => price_at_min
        (OneFamilyComponentMinimum.not_hasSmaller_iff.mp missing) (sparse_profile sparse) pow tie⟩
    · exact Or.inr hi

theorem paper_step_iff_ternary_prices : StepOnS ↔ ∀ n, PricedSource paperRequests n → HasSmaller n :=
  JointBandPrices.paper_step_iff_joint_prices.trans (source_criteria_iff paperRequests)

#print axioms receipt
#print axioms original_wallet
#print axioms original_gate_iff_upper
#print axioms upper_only
#print axioms paper_step_iff_ternary_prices
end CollatzConjecture.TernaryLowerWallet

/-! Given a physical parent, test for a ternary inverse representative whose ordinary
orbit meets the upper arm. Both payments use the original sparse wallet and rank. -/
namespace CollatzConjecture.TernaryMeetWallet
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (Joined joined_label)
open OneFamilyChainEndToEnd (StepOnS V)

/-- Reversing h+d odd shortcut steps from 3^d(C−1)−1 gives candidate C h d. -/
def candidate (C h d : ℕ) : ℕ := 2^(h+d)*((C-1)/3^h)-1

def mate (C d : ℕ) : ℕ := 3^d*(C-1)-1

/-- The tested clocks and exponents are bounded by the binary length of this parent.
An equal-clock meeting persists up to that length. -/
def accepts (C : ℕ) : Bool :=
  decide (3^29 ∣ C-1) && (List.range (C.size+1)).any (fun d =>
    decide (shortcutStep^[C.size] (9*C-1) = shortcutStep^[C.size] (mate C d)) &&
      (List.range (C.size+1)).any (fun h =>
        decide (3^h ∣ C-1 ∧ 0<candidate C h d ∧ 196609*candidate C h d ≤ C)))

theorem accepts_iff (C : ℕ) : accepts C = true ↔
    3^29 ∣ C-1 ∧ ∃ d ≤ C.size,
      shortcutStep^[C.size] (9*C-1) = shortcutStep^[C.size] (mate C d) ∧
      ∃ h ≤ C.size, 3^h ∣ C-1 ∧ 0<candidate C h d ∧ 196609*candidate C h d ≤ C := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]

/-- The price includes a concrete ordinary meeting, with no assumption on earlier comparisons. -/
theorem upper_wallet {C : ℕ} (pc : 1<C) (hit : accepts C = true) :
    ∃ y, 0<y ∧ 196609*y ≤ C ∧ OneFamilyComponentMinimum.Joined (9*C-1) y := by
  obtain ⟨_,d,_,aligned,h,_,power,pos,fee⟩ := (accepts_iff C).mp hit
  obtain ⟨w,scaled⟩ := power
  have pw : 0<w := by
    by_contra! zero
    have z : w=0 := by omega
    rw [z,Nat.mul_zero] at scaled
    omega
  have quotient : (C-1)/3^h=w := by
    rw [scaled,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have run : shortcutStep^[h+d] (candidate C h d) = mate C d := by
    rw [candidate,quotient,mate,(ResistantTwoBlockNative.Price.odd_run_exact (h+d) w pw).2,scaled,pow_add]
    congr 1
    ring
  refine ⟨candidate C h d,pos,fee,C.size,C.size+(h+d),?_⟩
  rw [iterate_add_apply,run]
  exact aligned

theorem original_callback {C : ℕ} (active : S C) (hit : accepts C = true) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P C) : Q P C := by
  have phase := sparse_profile active
  obtain ⟨y,pos,price,peer⟩ := upper_wallet (by omega) hit
  apply (TernaryLowerWallet.original_gate_iff_upper active ((accepts_iff C).mp hit).1 hp below).mpr
  have cash : 196609*y ≤ V C := by rw [show V C=C from rank_at_sparse active]; exact price
  exact (joined_label hp peer).trans (interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below pos cash)

/-- A remaining original callback keeps precisely its original rank V. -/
def Remaining (C : ℕ) : Prop := DirectedClock24.OutsideBoth C ∧ accepts C = false

theorem old_step_iff_remaining : StepOnS ↔ DirectedClock24.OriginalCallbacks Remaining := by
  rw [DirectedClock24.old_step_iff_outside_both]
  constructor
  · exact fun h P hp C pos mem => h P hp C pos mem.1
  · intro residual P hp C pos prev below
    cases hit : accepts C with
    | true => exact original_callback prev.1 hit hp below
    | false => exact residual P hp C pos ⟨prev,hit⟩ below

/-- This narrower version retains the historical full-horizon physical residual. -/
def R4Remaining (C : ℕ) : Prop := S C ∧ TriplingFullHorizonResidual.Residual4 C ∧ accepts C = false

theorem old_step_iff_r4_remaining : StepOnS ↔ DirectedClock24.OriginalCallbacks R4Remaining := by
  constructor
  · exact fun all P hp C pos mem => all P hp C pos mem.1
  · intro selected P hp C pos active below
    by_cases old : TriplingFullHorizonResidual.Residual4 C
    · cases hit : accepts C with
      | true => exact original_callback active hit hp below
      | false => exact selected P hp C pos ⟨active,old,hit⟩ below
    · exact TriplingFullHorizonResidual.outside_r4_step P hp C pos active old below

/-- At depth 20 the shifted representative and the upper arm have exactly
    the same affine endpoint, with slopes 59049 and 531441 before reindexing. -/
theorem aligned20 {C : ℕ} (phase : C%1048576=367962) :
    shortcutStep^[20] (9*C-1) = shortcutStep^[20] (mate C 4) := by
  obtain ⟨u,rfl⟩ : ∃ u,C=367962+1048576*u := ⟨C/1048576,by omega⟩
  have a : 9*(367962+1048576*u)-1 = 3311657+9437184*u := by omega
  have b : mate (367962+1048576*u) 4 = 29804840+84934656*u := by
    change 81*(367962+1048576*u-1)-1 = 29804840+84934656*u
    omega
  rw [a,b,ForwardSourceReduction.iterate_on_ray (by decide : 2^20 ∣ 9437184),
    ForwardSourceReduction.iterate_on_ray (by decide : 2^20 ∣ 84934656)]
  rfl

private theorem extend_equal {f : ℕ → ℕ} {a b i j : ℕ} (earlier : i ≤ j)
    (same : f^[i] a = f^[i] b) : f^[j] a = f^[j] b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le earlier
  rw [Nat.add_comm,iterate_add_apply,iterate_add_apply,same]

/-- A concrete equal-clock receipt certifies the finite test at this parent. -/
theorem accepts_of_match {C h d j : ℕ} (deep : 3^29 ∣ C-1) (bin_h : h ≤ C.size)
    (bin_d : d ≤ C.size) (bin_j : j ≤ C.size) (power : 3^h ∣ C-1)
    (positive : 0<candidate C h d) (fee : 196609*candidate C h d ≤ C)
    (matchAt : shortcutStep^[j] (9*C-1) = shortcutStep^[j] (mate C d)) : accepts C = true :=
  (accepts_iff C).mpr ⟨deep,d,bin_d,extend_equal bin_j matchAt,h,bin_h,power,positive,fee⟩

set_option maxHeartbeats 1200000 in
/-- A given-parent test succeeds on this entire simultaneous dyadic/ternary sector. -/
theorem accepts_sector {C : ℕ} (dyadic : C%2^20=367962) (ternary : C%3^37=1) :
    accepts C = true := by
  let w := C/3^37
  have repr : C=1+3^37*w := (Nat.mod_add_div C (3^37)).symm.trans (congrArg (· + 3^37*w) ternary)
  have pw : 0<w := by
    by_contra! no
    have zero : w=0 := by omega
    rw [zero,Nat.mul_zero,Nat.add_zero] at repr
    subst C
    revert dyadic
    decide
  have low : 2^37 ≤ C := calc
    _ ≤ 3^37 := by decide
    _ ≤ 3^37*w := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3^37) pw
    _ ≤ C := by omega
  have long : 37<C.size := Nat.lt_size.mpr low
  have aligned := aligned20 dyadic
  have clock : shortcutStep^[C.size] (9*C-1) = shortcutStep^[C.size] (mate C 4) :=
    extend_equal (by omega : 20 ≤ C.size) aligned
  have fact : C-1=3^37*w := by
    exact (congrArg (fun a : ℕ => a-1) repr).trans (Nat.add_sub_cancel_left 1 _)
  have power : 3^37 ∣ C-1 := ⟨w,fact⟩
  have deep : 3^29 ∣ C-1 := dvd_trans (pow_dvd_pow (3:ℕ) (by decide : 29 ≤ 37)) power
  apply (accepts_iff C).mpr
  refine ⟨deep,4,by omega,clock,37,by omega,power,?_,?_⟩
  all_goals rw [candidate,fact,Nat.mul_div_cancel_left _ (by decide : 0<(3:ℕ)^37)]
  · change 0 < 2199023255552*w-1
    omega
  · have price := Nat.mul_le_mul_right w (by decide +kernel : 196609*(2:ℕ)^41 ≤ 3^37)
    change 196609*(2199023255552*w-1) ≤ C
    change 432347763250823168*w ≤ 450283905890997363*w at price
    omega

private def base (i : ℕ) := 367962+1048576*i

private theorem clock_order : ∀ i : Fin 16,
    shortcutStep^[24] (base i) < shortcutStep^[24] (9*base i-1) ∧
    shortcutSlope 24 (base i) ≤ 9*shortcutSlope 24 (9*base i-1) := by decide +kernel

theorem sector_misses24 {C : ℕ} (phase : C%1048576=367962) : ¬DirectedClock24.Hit C := by
  let k := C/1048576
  let i : Fin 16 := ⟨k%16,Nat.mod_lt _ (by decide)⟩
  let t := k/16
  have pieces : C=base i+2^24*t := by dsimp [base,i,k,t]; omega
  have positive : 0<base i := by dsimp [base]; omega
  have up : 9*C-1=(9*base i-1)+2^24*(9*t) := by omega
  obtain ⟨strict,slopes⟩ := clock_order i
  have slope := Nat.mul_le_mul_right t slopes
  rw [Nat.mul_comm 9 _,Nat.mul_assoc] at slope
  intro hit
  change shortcutStep^[24] C=shortcutStep^[24] (9*C-1) at hit
  rw [up,pieces,shortcutIterate_add_pow,shortcutIterate_add_pow] at hit
  omega

theorem sector_misses117 {C : ℕ} (phase : C%1048576=367962) : ¬SourcePriceOriginalWallet.PaidCylinder C := by
  intro paid
  have old : C ≡ 10 [MOD 32] :=
    (paid.of_dvd (by decide : 32 ∣ SourcePriceOriginalWallet.modulus)).trans (by decide)
  change C%32=10%32 at old
  omega

#print axioms original_callback
#print axioms old_step_iff_remaining
#print axioms accepts_sector
#print axioms sector_misses24
end CollatzConjecture.TernaryMeetWallet
