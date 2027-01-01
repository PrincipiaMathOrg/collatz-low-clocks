import Collatz.Community.Ledger.DirectedPrefixEquivalence
import Collatz.Community.Ledger.DirectedPrefixStrictShare
import Collatz.Community.Ledger.AdaptiveMixedSourceRule
import Collatz.Community.Ledger.AffinePhysicalShare
import Collatz.Community.Ledger.CombinedSourceDeletion

/-! A physical clock-24 filter on the directed sparse support. Kelvin Leung's
    row-1398 cofactor branch supplies the coincident family. A row-zero family
    with separated endpoints supplies a lower bound for the surviving set. -/

namespace CollatzConjecture.DirectedClock24

open Function TriplingOneFamilySparseRequests FullHorizonOccupancy
open TriplingUnpaidSparseResidual (Meet meet_sound)
open AffinePhysicalShare (upTo)

def Hit (B : ℕ) : Prop := shortcutStep^[24] B = shortcutStep^[24] (9*B-1)
def Removed (B : ℕ) : Prop := DirectedPrefixSourceRule.Support B ∧ Hit B
def Remaining (B : ℕ) : Prop := DirectedPrefixSourceRule.Support B ∧ ¬Hit B

theorem meet_of_hit {B : ℕ} (hit : Hit B) : Meet B := ⟨24,24,hit⟩

/-- This label comparison is independent of the source, the rank and Below. -/
theorem label_of_hit {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hit : Hit B) : Q P B := meet_sound hp (meet_of_hit hit)

/-- The wallet remains the original paper rank at every helper and every parent. -/
def OriginalCallbacks (eligible : ℕ → Prop) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → eligible B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B → Q P B

theorem original_callbacks_iff_misses (eligible : ℕ → Prop) :
    OriginalCallbacks eligible ↔ OriginalCallbacks (fun B => eligible B ∧ ¬Hit B) := by
  constructor
  · exact fun all P hp B pos mem => all P hp B pos mem.1
  · intro residual P hp B pos mem below
    by_cases hit : Hit B
    · exact label_of_hit hp hit
    · exact residual P hp B pos ⟨mem,hit⟩ below

theorem old_step_iff_original_misses : OneFamilyChainEndToEnd.StepOnS ↔
    OriginalCallbacks (fun B => TriplingMersenneSupport.S B ∧ ¬Hit B) :=
  original_callbacks_iff_misses _

theorem old_step_iff_previous_misses : OneFamilyChainEndToEnd.StepOnS ↔
    OriginalCallbacks (fun B => SourcePriceOriginalWallet.Remaining B ∧ ¬Hit B) :=
  CombinedSourceDeletion.original_step_iff_remaining_old.trans (original_callbacks_iff_misses _)

/-- Eligibility after removing every clock-117 cylinder member and every clock-24 hit. -/
def OutsideBoth (B : ℕ) : Prop :=
  TriplingMersenneSupport.S B ∧ ¬SourcePriceOriginalWallet.PaidCylinder B ∧ ¬Hit B

theorem old_step_iff_outside_both : OneFamilyChainEndToEnd.StepOnS ↔ OriginalCallbacks OutsideBoth := by
  constructor
  · exact fun all P hp B pos mem => all P hp B pos mem.1
  · intro residual P hp B pos original below
    by_cases hit : Hit B
    · exact label_of_hit hp hit
    · by_cases paid : SourcePriceOriginalWallet.PaidCylinder B
      · exact SourcePriceOriginalWallet.original_callback original paid hp below
      · exact residual P hp B pos ⟨original,paid,hit⟩ below

/-- Every parent paid by the entire 117-cylinder misses the clock-24 meeting. -/
theorem cylinder117_misses {B : ℕ} (paid : SourcePriceOriginalWallet.PaidCylinder B) : ¬Hit B := by
  have small : B ≡ 3121066 [MOD 16777216] :=
    (paid.of_dvd (by decide : 16777216 ∣ SourcePriceOriginalWallet.modulus)).trans (by decide)
  have cofactor : B = 3121066+16777216*(B/16777216) :=
    (Nat.mod_add_div B 16777216).symm.trans (congrArg (· + 16777216*(B/16777216)) small)
  generalize B/16777216 = t at cofactor
  subst B
  have hi : 9*(3121066+16777216*t)-1=28089593+150994944*t := by omega
  have lower : shortcutStep^[24] (3121066+16777216*t)=32957+177147*t := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^24 ∣ 16777216)]
    rfl
  have upper : shortcutStep^[24] (28089593+150994944*t)=8007986+43046721*t := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^24 ∣ 150994944)]
    rfl
  unfold Hit
  rw [hi,lower,upper]
  omega

/-- Every physical policy backed by ordinary meetings discharges its occurrences
    independently of the original source, cofactor and rank. -/
theorem source_descent_of_meets {rays : List RequestRay} (raw : SourceRule rays)
    {paid : ℕ → Prop} (meets : ∀ B, paid B → Meet B)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ} (hn : 1 < n)
    (others : ∀ r ∈ rays, ∀ t, source r t=n → ¬paid (parent r t) → Q P (parent r t)) :
    ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y) := by
  apply raw P hp n hn
  intro r mem t src
  by_cases hit : paid (parent r t)
  · exact meet_sound hp (meets _ hit)
  · exact others r mem t src hit

/-- The Clock-24 case retains each original request's source and cofactor. -/
theorem source_descent {rays : List RequestRay} (raw : SourceRule rays)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ} (hn : 1 < n)
    (others : ∀ r ∈ rays, ∀ t, source r t=n → ¬Hit (parent r t) → Q P (parent r t)) :
    ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y) :=
  source_descent_of_meets raw (fun _ => meet_of_hit) hp hn others

theorem old_step_iff_remaining_meet :
    OneFamilyChainEndToEnd.StepOnS ↔ ∀ B, 0 < B → Remaining B → Meet B := by
  rw [DirectedPrefixEquivalence.old_step_iff_directed_meet]
  constructor
  · exact fun all B pos live => all B pos live.1
  · intro left B pos live
    by_cases hit : Hit B
    · exact meet_of_hit hit
    · exact left B pos ⟨live,hit⟩

abbrev row1398 : RequestRay := ⟨555099,497664,126316090,113246208⟩
abbrev source1398 (u : ℕ) := 3043419+5971968*u
abbrev parent1398 (u : ℕ) := 692547130+1358954496*u

/-- Kelvin Leung proved that this occurrence survives the mixed filter.
It also survives the 26 directed source-word cuts. -/
theorem row1398_directed : row1398 ∈ DirectedPrefixSourceRule.remaining := by
  apply List.mem_filter.mpr
  exact ⟨AdaptiveMixedSourceRule.Row1398.retained,by decide +kernel⟩

/-- Kelvin Leung's cofactor class 5+12u has a direct ordinary meeting.
    Both clock-24 endpoints are 7312457+14348907u. -/
theorem row1398_hit (u : ℕ) : Hit (parent1398 u) := by
  have upper : 9*parent1398 u-1 = 6232924169+12230590464*u := by unfold parent1398; omega
  unfold Hit
  rw [upper]
  unfold parent1398
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^24 ∣ 1358954496),
    ForwardSourceReduction.iterate_on_ray (by decide : 2^24 ∣ 12230590464)]
  rfl

private theorem no_source_drop {n : ℕ} (alive : Live n) : drops n n.size n = false := by
  have bits : n.size = n.log2+1 := Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le alive.1.ne'))
  rw [bits]
  exact (live_iff_drops alive.1).mp alive

/-- A single occurrence suffices in any request list containing row 1398. -/
theorem row1398_active {rays : List RequestRay} (mem : row1398 ∈ rays) {u : ℕ}
    (alive : Live (source1398 u)) : sparse Nat.size rays (parent1398 u) = true := by
  apply sparse_iff.mpr
  refine ⟨row1398,mem,5+12*u,by decide,?_,?_,?_⟩
  · change 126316090+113246208*(5+12*u) = 692547130+1358954496*u
    omega
  · change (692547130+1358954496*u)%144=10
    omega
  · have src : source row1398 (5+12*u) = source1398 u := by
      change 555099+497664*(5+12*u) = 3043419+5971968*u
      omega
    exact src ▸ no_source_drop alive

theorem row1398_removed {u : ℕ} (alive : Live (source1398 u)) : Removed (parent1398 u) :=
  ⟨row1398_active row1398_directed alive,row1398_hit u⟩

theorem removed_positive_share (X : ℕ) (large : 2^51 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^56*(upTo Removed X).card :=
  AffinePhysicalShare.row1398_share Removed (fun _ live => row1398_removed live) X large

/-- Four unconstrained steps preserve a sufficiently large separation. -/
private theorem ordered_iterates (j : ℕ) {x y : ℕ} (gap : 3^j*(x+1) ≤ y) :
    shortcutStep^[j] x < shortcutStep^[j] y := by
  induction j generalizing x y with
  | zero =>
    change x < y
    simp only [pow_zero, one_mul] at gap
    omega
  | succ j ih =>
    rw [iterate_succ_apply,iterate_succ_apply]
    apply ih
    have upper : 2*(shortcutStep x+1) ≤ 3*(x+1) := by rw [shortcutStep]; split <;> omega
    have lower : y ≤ 2*shortcutStep y := by
      rw [shortcutStep]
      split
      · rename_i even
        rw [Nat.even_iff] at even
        omega
      · omega
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    calc
      _ = 3^j*(2*(shortcutStep x+1)) := by ring
      _ ≤ 3^j*(3*(x+1)) := Nat.mul_le_mul_left _ upper
      _ = 3^(j+1)*(x+1) := by ring
      _ ≤ y := gap
      _ ≤ 2*shortcutStep y := lower

abbrev sourceZero (u : ℕ) := 7527+37748736*u
abbrev parentZero (u : ℕ) := 1882+9437184*u

/-- Only the first twenty steps on these parents need a fixed parity word. -/
theorem rowZero_misses (u : ℕ) : ¬Hit (parentZero u) := by
  have physical : 9*parentZero u-1 = 16937+84934656*u := by unfold parentZero; omega
  have lo : shortcutStep^[20] (parentZero u) = 323+1594323*u := by
    unfold parentZero
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^20 ∣ 9437184)]
    rfl
  have hi : shortcutStep^[20] (9*parentZero u-1) = 77267+387420489*u := by
    rw [physical,ForwardSourceReduction.iterate_on_ray (by decide : 2^20 ∣ 84934656)]
    rfl
  have gap : 3^4*((323+1594323*u)+1) ≤ 77267+387420489*u := by omega
  have away := ordered_iterates 4 gap
  intro yes
  change shortcutStep^[4+20] (parentZero u) = shortcutStep^[4+20] (9*parentZero u-1) at yes
  rw [iterate_add_apply,iterate_add_apply,lo,hi] at yes
  exact (Nat.ne_of_lt away) yes

/-- A single occurrence suffices in any request list containing row zero. -/
theorem rowZero_active {rays : List RequestRay} (mem : DirectedSurvivorShare.rowZero ∈ rays) {u : ℕ}
    (alive : Live (sourceZero u)) : sparse Nat.size rays (parentZero u) = true := by
  apply sparse_iff.mpr
  refine ⟨DirectedSurvivorShare.rowZero,mem,12+65536*u,by decide,?_,?_,?_⟩
  · change 154+144*(12+65536*u)=1882+9437184*u
    omega
  · change (1882+9437184*u)%144=10
    omega
  · have src : source DirectedSurvivorShare.rowZero (12+65536*u) = sourceZero u := by
      change 615+576*(12+65536*u)=7527+37748736*u
      omega
    exact src ▸ no_source_drop alive

theorem rowZero_remaining {u : ℕ} (alive : Live (sourceZero u)) : Remaining (parentZero u) :=
  ⟨rowZero_active DirectedSurvivorShare.rowZero_mem alive,rowZero_misses u⟩

theorem concrete_examples : Removed 692547130 ∧ Remaining 1882 := by
  constructor
  · apply row1398_removed (u := 0)
    apply (live_iff_drops (by decide)).mpr
    decide +kernel
  · apply rowZero_remaining (u := 0)
    apply (live_iff_drops (by decide)).mpr
    decide +kernel

theorem survivor_bounds : AffinePhysicalShare.Bounds 7527 22 9 5 8 1882 9437184 34 := by
  refine ⟨⟨4,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have finite : ∀ i : Fin 23, 2^i.val ≤ shortcutSlope i.val 7527 := by decide +kernel
  exact fun i hi => finite ⟨i,by omega⟩

theorem remaining_positive_share (X : ℕ) (large : 51208120046 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^39*(upTo Remaining X).card :=
  AffinePhysicalShare.sparse_share survivor_bounds Remaining (fun _ live => rowZero_remaining live)
    ((by decide : 2^34 ≤ 51208120046).trans large) large

/-- A genuine directed occurrence survives the previous literal 117-step reduction. -/
theorem previous_of_directed {B : ℕ} (live : DirectedPrefixSourceRule.Support B) :
    SourcePriceOriginalWallet.Remaining B := by
  have price := ForwardSourceEquivalence.support_sub (limit := 30)
    (MixedAffineSourceRule.support_sub (DirectedPrefixSourceRule.support_sub live))
  exact ⟨SourcePriceReduction.support_sub price,Or.inl price⟩

theorem rowZero_outside117 (u : ℕ) : ¬SourcePriceOriginalWallet.PaidCylinder (parentZero u) := by
  intro paid
  have small := paid.of_dvd (by decide : 32 ∣ SourcePriceOriginalWallet.modulus)
  change (1882+9437184*u)%32=10 at small
  omega

/-- Cut the original sparse parent finset at its own cutoff. -/
noncomputable def paperWhere (test : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (SymmetricShare.sparseUpTo X).filter test

theorem mem_paperWhere {B X : ℕ} {test : ℕ → Prop} :
    B ∈ paperWhere test X ↔ B ∈ SymmetricShare.sparseUpTo X ∧ test B := by
  classical
  unfold paperWhere
  exact Finset.mem_filter

private theorem include_in_paper {a p : ℕ → Prop} (X : ℕ)
    (h : ∀ B, a B → TriplingMersenneSupport.S B ∧ p B) : upTo a X ⊆ paperWhere p X := by
  classical
  intro B member
  obtain ⟨cap,active⟩ := Finset.mem_filter.mp member
  obtain ⟨original,yes⟩ := h B active
  exact mem_paperWhere.mpr ⟨Finset.mem_filter.mpr ⟨cap,original⟩,yes⟩

/-- New parents paid after the previous original-wallet restriction, outside the entire
    clock-117 class. The numerator counts distinct original sparse parents. -/
theorem incremental_original_share (X : ℕ) (large : 2^51 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^56*
      (paperWhere (fun B => SourcePriceOriginalWallet.Remaining B ∧
        ¬SourcePriceOriginalWallet.PaidCylinder B ∧ Hit B) X).card := by
  apply (removed_positive_share X large).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card (include_in_paper X _)
  intro B active
  have prev := previous_of_directed active.1
  exact ⟨prev.1,prev,fun paid => cylinder117_misses paid active.2,active.2⟩

theorem original_clock24_share (X : ℕ) (large : 2^51 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^56*(paperWhere Hit X).card := by
  apply (removed_positive_share X large).trans
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (include_in_paper X
    (fun _ active => ⟨(previous_of_directed active.1).1,active.2⟩)))

/-- A positive share of the original S remains after both policies, even if all
    117-cylinder members are removed. -/
theorem original_both_survivor_share (X : ℕ) (large : 51208120046 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^39*
      (paperWhere (fun B => ¬SourcePriceOriginalWallet.PaidCylinder B ∧ ¬Hit B) X).card := by
  classical
  apply AffinePhysicalShare.sparse_share_finset survivor_bounds _ _
    ((by decide : 2^34 ≤ 51208120046).trans large) large
  intro t live pos cap
  have row := rowZero_remaining live
  exact mem_paperWhere.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨pos,cap⟩,(previous_of_directed row.1).1⟩,rowZero_outside117 t,row.2⟩

private theorem original_wallet_member {B X : ℕ}
    (member : B ∈ CombinedSourceDeletion.originalWalletRemoved X) :
    B ∈ SymmetricShare.sparseUpTo X ∧ SourcePriceOriginalWallet.PaidCylinder B := by
  classical
  obtain ⟨inS,gone⟩ := Finset.mem_filter.mp member
  refine ⟨inS,?_⟩
  by_contra outside
  exact gone ⟨(Finset.mem_filter.mp inS).2,Or.inr outside⟩

private theorem combined_count (X : ℕ) : (paperWhere Hit X).card +
    (CombinedSourceDeletion.originalWalletRemoved X).card ≤
      (paperWhere (fun B => SourcePriceOriginalWallet.PaidCylinder B ∨ Hit B) X).card := by
  classical
  have disjoint : Disjoint (paperWhere Hit X) (CombinedSourceDeletion.originalWalletRemoved X) := by
    apply Finset.disjoint_left.mpr
    intro B hit earlier
    exact cylinder117_misses (original_wallet_member earlier).2 (mem_paperWhere.mp hit).2
  rw [← Finset.card_union_of_disjoint disjoint]
  apply Finset.card_le_card
  intro B member
  rcases Finset.mem_union.mp member with hit | earlier
  · exact mem_paperWhere.mpr ⟨(mem_paperWhere.mp hit).1,Or.inr (mem_paperWhere.mp hit).2⟩
  · obtain ⟨inS,paid⟩ := original_wallet_member earlier
    exact mem_paperWhere.mpr ⟨inS,Or.inl paid⟩

/-- Add the two disjoint lower counts at the same original physical cutoff. -/
theorem combined_original_share (X : ℕ) (large : 2^149 ≤ X) :
    (2^98+1)*(SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^154*
      (paperWhere (fun B => SourcePriceOriginalWallet.PaidCylinder B ∨ Hit B) X).card := by
  have recent := original_clock24_share X ((by decide : (2:ℕ)^51 ≤ 2^149).trans large)
  have earlier := CombinedSourceDeletion.original_wallet_removed_share X large
  have bound := Nat.add_le_add (Nat.mul_le_mul_left (2^98) recent) earlier
  calc
    _ = 2^98*(SymmetricShare.sparseUpTo X).card+(SymmetricShare.sparseUpTo X).card := by ring
    _ ≤ _ := bound
    _ = 18822*24*2^154*((paperWhere Hit X).card+
        (CombinedSourceDeletion.originalWalletRemoved X).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (combined_count X)

private theorem cofinal_on_ray {N q A D : ℕ} {target : ℕ → Prop} (period : 0 < q)
    (stride : 0 < D) (pre : ∀ i ≤ q.factorization 2, 2^i ≤ shortcutSlope i N)
    (branch : ∀ t, Live (N+q*t) → target (A+D*t)) (K : ℕ) : ∃ B, K < B ∧ target B := by
  obtain ⟨n,far,same,alive⟩ := (progression_iff N q period).mpr pre (N+q*K)
  let t := (n-N)/q
  have eq : n=N+q*t := AffinePhysicalShare.recover_cofactor (by omega) same
  rw [eq] at far alive
  have bigger : K < t := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left far)
  have scale : t ≤ D*t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t stride
  exact ⟨A+D*t,bigger.trans_le (scale.trans (Nat.le_add_left ..)),branch t alive⟩

theorem cofinal_removed (K : ℕ) : ∃ B, K < B ∧ Removed B := by
  apply cofinal_on_ray (N := 3043419) (q := 5971968) (A := 692547130) (D := 1358954496)
    (by decide) (by decide) _ (fun _ alive => row1398_removed alive)
  simpa only [show (5971968:ℕ).factorization 2 = 13 by decide +kernel] using
    AffinePhysicalShare.row1398_bounds.noncontracting

theorem cofinal_remaining (K : ℕ) : ∃ B, K < B ∧ Remaining B := by
  apply cofinal_on_ray (N := 7527) (q := 37748736) (A := 1882) (D := 9437184)
    (by decide) (by decide) _ (fun _ alive => rowZero_remaining alive)
  simpa only [show (37748736:ℕ).factorization 2 = 22 by decide +kernel] using
    survivor_bounds.noncontracting

theorem cofinal_incremental_original (K : ℕ) : ∃ B, K < B ∧
    SourcePriceOriginalWallet.Remaining B ∧ ¬SourcePriceOriginalWallet.PaidCylinder B ∧ Hit B := by
  obtain ⟨B,large,active,hit⟩ := cofinal_removed K
  exact ⟨B,large,previous_of_directed active,fun paid => cylinder117_misses paid hit,hit⟩

theorem cofinal_outside_both (K : ℕ) : ∃ B, K < B ∧ OutsideBoth B := by
  apply cofinal_on_ray (N := 7527) (q := 37748736) (A := 1882) (D := 9437184)
    (by decide) (by decide) _ (fun t alive =>
      ⟨(previous_of_directed (rowZero_remaining alive).1).1,rowZero_outside117 t,rowZero_misses t⟩)
  simpa only [show (37748736:ℕ).factorization 2 = 22 by decide +kernel] using
    survivor_bounds.noncontracting

#print axioms old_step_iff_remaining_meet
#print axioms source_descent
#print axioms row1398_directed
#print axioms removed_positive_share
#print axioms remaining_positive_share
#print axioms concrete_examples
#print axioms cofinal_removed
#print axioms cofinal_remaining
#print axioms old_step_iff_original_misses
#print axioms old_step_iff_previous_misses
#print axioms old_step_iff_outside_both
#print axioms cylinder117_misses
#print axioms incremental_original_share
#print axioms original_both_survivor_share
#print axioms combined_original_share
#print axioms cofinal_incremental_original
#print axioms cofinal_outside_both
end CollatzConjecture.DirectedClock24
