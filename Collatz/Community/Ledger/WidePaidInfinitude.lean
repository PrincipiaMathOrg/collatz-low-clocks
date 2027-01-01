import Mathlib
import Collatz.Community.Ledger.CZRational23
import Collatz.Community.Ledger.WidePaidAffordableMisses
import Collatz.Community.Ledger.WidePaidReduction
import Collatz.Community.Ledger.WidePaidVanishing

/-! Delayed-paid parents that escape the published four-recognizer test. -/
namespace CollatzConjecture.WidePaidInfinitude
open Finset WidePaidProgression WidePaidEnumeration WidePaidClockCover WidePaidDiophantine

private theorem clear_estimate {H h g D : ℕ} (Hp : 0 < H) (hp : 0 < h) (Dp : 0 < D)
    (bound : (H:ℝ)^(-(1/100:ℝ)) * (h:ℝ)^(-1-(1/100:ℝ)) ≤ (g:ℝ)/D) :
    D^100 ≤ H*h^101*g^100 := by
  have Hr : (0:ℝ) < H := by exact_mod_cast Hp
  have hr : (0:ℝ) < h := by exact_mod_cast hp
  have Dr : (0:ℝ) < D := by exact_mod_cast Dp
  have raised := pow_le_pow_left₀ (by positivity) bound 100
  rw [mul_pow,div_pow,←Real.rpow_mul_natCast Hr.le,←Real.rpow_mul_natCast hr.le] at raised
  norm_num at raised
  have rescaled : (1:ℝ)/((H:ℝ)*h^101) ≤ (g:ℝ)^100/(D:ℝ)^100 := by
    simpa only [one_div,mul_inv_rev,Real.rpow_neg_one,zpow_neg_one,mul_comm ((h:ℝ)^101)⁻¹] using raised
  have exact_bound := (div_le_div_iff₀ (by positivity) (by positivity)).mp rescaled
  exact_mod_cast (by linarith only [exact_bound] : (D:ℝ)^100 ≤ (H:ℝ)*(h:ℝ)^101*(g:ℝ)^100)

/-- The standard rational Corvaja–Zannier hypothesis supplies the integer inequality
used to exclude small denominators in the rotation count. -/
theorem integer_estimate_of_CZ (cz : CorvajaZannier.CZRational23) :
    WidePaidDiophantine.CZRational23 := by
  classical
  have fin : {p : ℚ × ℕ | CorvajaZannier.Exception (1/100) p}.Finite := cz
  let encode (p : ℚ × ℕ) : ℕ × ℕ × ℕ := (p.1.num.natAbs,p.1.den,p.2)
  refine ⟨fin.toFinset.image encode,?_⟩
  intro A D h good cop dp hp uA uD large nd
  let α : ℚ := ⟨(A:ℤ),D,dp.ne',cop⟩
  have num : α.num.natAbs = A := rfl
  have den : α.den = D := rfl
  have valQ : α = (A:ℚ)/D := by simpa only [α,Int.cast_natCast] using α.num_div_den.symm
  have ap : 0 < A := by rcases uA with ⟨i,j,eq⟩; rw [eq]; positivity
  have unit : CorvajaZannier.IsRational23 α := ⟨by rw [valQ]; positivity,uA,uD⟩
  have hq : (h:ℚ)*α = ((h*A:ℕ):ℚ)/D := by rw [valQ,Nat.cast_mul,mul_div_assoc]
  have size : (1:ℚ) < h*α := by rw [hq]; apply (lt_div_iff₀ (by positivity)).mpr; simpa using (show (D:ℚ) < ((h*A:ℕ):ℚ) by exact_mod_cast large)
  have notint : ((h:ℚ)*α).den ≠ 1 := by rw [hq]; exact fun he => nd ((Rat.den_div_natCast_eq_one_iff _ _ dp.ne').mp he)
  have exc : ¬ CorvajaZannier.Exception (1/100) (α,h) := by
    intro bad
    exact good (mem_image.mpr ⟨(α,h),fin.mem_toFinset.mpr bad,rfl⟩)
  have lower : (CorvajaZannier.height α:ℝ)^(-(1/100:ℝ))*(h:ℝ)^(-1-(1/100:ℝ)) ≤ CorvajaZannier.distNearestInt ((h:ℝ)*(α:ℝ)) :=
    le_of_not_gt fun small => exc ⟨unit,hp,size,notint,small⟩
  have xr : (h:ℝ)*(α:ℝ) = ((h*A:ℕ):ℝ)/D := by
    simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_div] using congrArg (fun q : ℚ => (q:ℝ)) hq
  have distance : CorvajaZannier.distNearestInt ((h:ℝ)*(α:ℝ)) = (gap A D h:ℝ)/D := by
    rw [xr]; exact abs_sub_round_div_natCast_eq
  rw [distance] at lower
  exact clear_estimate (dp.trans_le (le_max_right _ _)) hp dp lower

/-- The sparse family, the delayed payment, and failure of the full original test. -/
def Qualifies (B : ℕ) : Prop :=
  TriplingMersenneSupport.S B ∧ DelayedTwentyOneVisitor.Paid (B/144) ∧
    TriplingFullHorizonResidual.Residual4 B

noncomputable def population (m : ℕ) : Finset ℕ :=
  (range (count m)).image (fun t => parent m (term m t))

noncomputable def paidMisses (m : ℕ) : Finset ℕ := by
  classical
  exact (population m).filter Qualifies

theorem remaining_qualifies {m t : ℕ} (hm : 1000 ≤ m) (good : t ∈ remaining m) :
    Qualifies (parent m (term m t)) := by
  have ht := mem_range.mp (mem_sdiff.mp good).1
  obtain ⟨lower,bound,phase⟩ := (member_iff (by omega : 4 ≤ m)).mpr ⟨t,ht,rfl⟩
  have wp : 0 < term m t :=
    (by unfold firstBound; positivity : 0 < firstBound m).trans_le lower
  let j := index m (term m t)
  let B := parent m (term m t)
  have eqB : 10+144*(2*j) = B := by dsimp [B,parent,j]; omega
  have quotient : B/144 = 2*j := by omega
  have red := WidePaidReduction.test_at_parent hm wp bound phase
    (address (by omega : 1 ≤ m) phase).1.symm
  change TriplingMersenneSupport.S (10+144*(2*j)) ∧ DelayedTwentyOneVisitor.Paid (2*j) ∧
    TriplingExactWordDecision.improved (2*j) = false ∧
    (TriplingFullHorizonResidual.test4 (2*j) = true ↔
      WidePaidAffordableMisses.HasUpperPath (10+144*(2*j))) at red
  rw [eqB] at red
  obtain ⟨sparse,paid,_,decision⟩ := red
  change TriplingMersenneSupport.S B ∧ DelayedTwentyOneVisitor.Paid (B/144) ∧
    TriplingFullHorizonResidual.test4 (B/144) = false
  rw [quotient]
  refine ⟨sparse,paid,?_⟩
  cases pass : TriplingFullHorizonResidual.test4 (2*j) with
  | false => rfl
  | true => exact (WidePaidAffordableMisses.path_free (by omega) good (decision.mp pass)).elim

/-- Under the rational 2,3-unit estimate, over 98% of the distinct parents in every
sufficiently large full block are genuine delayed-paid misses. -/
theorem full_clock_share (cz : CorvajaZannier.CZRational23) : ∃ m₀ : ℕ, ∀ m ≥ m₀,
    (population m).card = count m ∧ 2^(200*m) ≤ (population m).card ∧
    98*(population m).card < 100*(paidMisses m).card := by
  classical
  obtain ⟨start,bound⟩ := remaining_count (integer_estimate_of_CZ cz)
  refine ⟨max 1000 start,?_⟩
  intro m hm
  have large : 1000 ≤ m := (Nat.le_max_left ..).trans hm
  have share := count_parents (by omega : 1 ≤ m) Qualifies
    (fun _ ht => remaining_qualifies large ht) (bound m ((Nat.le_max_right ..).trans hm))
  change (population m).card = count m ∧
    98*(population m).card < 100*(paidMisses m).card at share
  exact ⟨share.1,share.1.symm ▸ count_lower (by omega),share.2⟩

/-- There are qualifying actual parents beyond every prescribed starting number. -/
theorem cofinal_paid_misses (cz : CorvajaZannier.CZRational23) : ∀ M : ℕ, ∃ B > M,
    TriplingMersenneSupport.S B ∧ DelayedTwentyOneVisitor.Paid (B/144) ∧
    TriplingFullHorizonResidual.Residual4 B :=
  cofinal_of_remaining (integer_estimate_of_CZ cz) Qualifies (cut := 1000)
    (fun _ hm _ ht => remaining_qualifies hm ht)

/-- Cofinal differences between the old and new residuals carry the original comparison
for every label invariant under the shortcut step. -/
theorem cofinal_residual_difference (cz : CorvajaZannier.CZRational23) : ∀ M : ℕ, ∃ B > M,
    TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
    ¬DelayedUpperEscape.R B ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → OneFamilyBoundedRank.Step P (B/144) := by
  intro M
  obtain ⟨B,hB,sparse,paid,miss⟩ := cofinal_paid_misses cz M
  exact ⟨B,hB,sparse,miss,fun left => left.2 paid,
    fun _ invariant => DelayedTwentyOneVisitor.original_step paid invariant⟩

/-- The fraction of the complete block that is sparse, paid and in the original residual
tends to one as the block parameter grows. -/
theorem paid_share_tends_one (cz : CorvajaZannier.CZRational23) :
    Filter.Tendsto (fun m => ((paidMisses m).card:ℝ)/(population m).card)
      Filter.atTop (nhds 1) := by
  classical
  have size (m : ℕ) (hm : 1000 ≤ m) : (population m).card = count m :=
    (Finset.card_image_of_injective _ (distinct_parents (by omega : 1 ≤ m))).trans (card_range _)
  apply WidePaidVanishing.fraction_tends_one (fun m => Finset.card_filter_le ..)
  · filter_upwards [Filter.eventually_ge_atTop 1000] with m hm
    rw [size m hm]
    exact (by positivity : 0 < 2^(200*m)).trans_le (count_lower (by omega))
  intro K
  filter_upwards [Filter.eventually_ge_atTop 1000,
    WidePaidVanishing.remaining_scaled (integer_estimate_of_CZ cz) K] with m hm bound
  let f (t : ℕ) := parent m (term m t)
  have inside : (remaining m).image f ⊆ paidMisses m := by
    intro B hB
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hB
    exact mem_filter.mpr ⟨mem_image.mpr ⟨t,(mem_sdiff.mp ht).1,rfl⟩,remaining_qualifies hm ht⟩
  have card := card_le_card inside
  rw [Finset.card_image_of_injective _ (distinct_parents (by omega : 1 ≤ m))] at card
  rw [size m hm]
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left card _)).trans bound

#print axioms integer_estimate_of_CZ
#print axioms paid_share_tends_one
#print axioms remaining_qualifies
#print axioms full_clock_share
#print axioms cofinal_paid_misses
#print axioms cofinal_residual_difference
end CollatzConjecture.WidePaidInfinitude
