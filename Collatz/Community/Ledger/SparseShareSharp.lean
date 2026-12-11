import Collatz.Community.Ledger.SparseUpperCount
import Collatz.Community.Ledger.SparseShareDyadicUnion
import Collatz.Community.Ledger.SparseSharePositive

/-!
# The union share of row 248 re-derived against the sharper upper count

`SparseShareDyadicUnion.union_share` prices the share of the sparse set `S` accepted by
`test4` at `1 / (18822 * 24 * 2 ^ 56) = 2 ^ (-74.79)`.  Its only use of an upper count of
`S` is `SymmetricShare.sparse_le_tot`, which evaluates `tot dyadicBarrier` at
`X.log2 + 5`.  `SparseUpperCount.sparse_le_sharp_tern` evaluates it at `X.log2`, five
levels lower, at the same constant.  Since the union bound converts levels to powers of two
with `FullHorizonShare.tot_add_le` at exactly two per level, the share constant drops by
`2 ^ 5`:

`union_share_sharp : 2 ^ 100 ≤ X → #{c ≤ X : S c} ≤ 112933 * 2 ^ 53 * #{c ≤ X : S c ∧ test4 (c / 144) = true}`

with `112933 * 2 ^ 53 = 1017210033435664449536 = 2 ^ 69.785`, against
`18822 * 24 * 2 ^ 56 = 32550432839565110673408 = 2 ^ 74.785`.

The ternary hypothesis of `sparse_le_sharp_tern` is discharged here: every one of the 18,822
source strides of the original request table is divisible by `9` (each stride is `2 ^ a * 3 ^ b`
with `b ≥ 2`).  The check runs in the kernel on the nineteen verified packed groups of
`TriplingPaperPackedTable`, exactly as `SparseShare.paper_rows_ok_all` does for the four row
bounds, so `union_share_sharp` is unconditional.

`stepOn_share` is the composition with `SparseSharePositive.accepted_step`: the counted set
carries `OneFamilyResidual.StepOn`, so this is a priced `StepOn` share of `S`, not only a
share of a congruence class.  Everything here is a lower bound on the share and the
certificates of row 248 are bounded-clock certificates; no open step is closed.
-/

namespace CollatzConjecture.SparseShareSharp

open Finset Function
open CollatzConjecture.FullHorizonOccupancy
open CollatzConjecture.FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus
open CollatzConjecture.SparseShareDyadicUnion

/-! ## Every source stride of the original table is divisible by nine -/

/-- The ternary row test: the source stride of a request ray is divisible by `9`. -/
def rowTern (r : RequestRay) : Bool := decide (9 ∣ r.sourceStride)

private def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
private def groupTern (xs : List PackedChunk) := (xs.flatMap readChunk).all rowTern

private theorem groups_tern (xss : List (List PackedChunk)) :
    (xss.flatten.flatMap readChunk).all rowTern = xss.all groupTern := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.flatMap_append, List.all_append, List.all_cons, ih,
      groupTern]

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
private theorem tk00 : groupTern numericGroup00 = true := by decide +kernel
private theorem tk01 : groupTern numericGroup01 = true := by decide +kernel
private theorem tk02 : groupTern numericGroup02 = true := by decide +kernel
private theorem tk03 : groupTern numericGroup03 = true := by decide +kernel
private theorem tk04 : groupTern numericGroup04 = true := by decide +kernel
private theorem tk05 : groupTern numericGroup05 = true := by decide +kernel
private theorem tk06 : groupTern numericGroup06 = true := by decide +kernel
private theorem tk07 : groupTern numericGroup07 = true := by decide +kernel
private theorem tk08 : groupTern numericGroup08 = true := by decide +kernel
private theorem tk09 : groupTern numericGroup09 = true := by decide +kernel
private theorem tk10 : groupTern numericGroup10 = true := by decide +kernel
private theorem tk11 : groupTern numericGroup11 = true := by decide +kernel
private theorem tk12 : groupTern numericGroup12 = true := by decide +kernel
private theorem tk13 : groupTern numericGroup13 = true := by decide +kernel
private theorem tk14 : groupTern numericGroup14 = true := by decide +kernel
private theorem tk15 : groupTern numericGroup15 = true := by decide +kernel
private theorem tk16 : groupTern numericGroup16 = true := by decide +kernel
private theorem tk17 : groupTern numericGroup17 = true := by decide +kernel
private theorem tk18 : groupTern numericGroup18 = true := by decide +kernel

/-- All 18,822 rows of the original table have a source stride divisible by `9`. -/
theorem paper_rows_tern_all : paperRequests.all rowTern = true := by
  rw [original_numeric_rows, List.all_append]
  change (initialRequests.all rowTern &&
    (verifiedPackedGroups.flatten.flatMap readChunk).all rowTern) = true
  rw [groups_tern]
  have init : initialRequests.all rowTern = true := by decide
  have grp : verifiedPackedGroups.all groupTern = true := by
    delta verifiedPackedGroups
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, tk00, tk01, tk02, tk03,
      tk04, tk05, tk06, tk07, tk08, tk09, tk10, tk11, tk12, tk13, tk14, tk15, tk16, tk17, tk18]
  exact Bool.and_eq_true_iff.mpr ⟨init, grp⟩

/-- The ternary hypothesis of `SparseUpperCount.sparse_le_sharp_tern`, discharged. -/
theorem paper_row_tern {r : RequestRay} (hr : r ∈ paperRequests) : 9 ∣ r.sourceStride :=
  of_decide_eq_true ((List.all_eq_true.mp paper_rows_tern_all) r hr)

/-- **The sharp upper count of `S`, unconditional.**  Five barrier levels below
`SymmetricShare.sparse_le_tot`. -/
theorem sparse_le_tern (X : ℕ) (hX : 2 ^ 100 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 112933 * tot dyadicBarrier X.log2 := by
  classical
  exact SparseUpperCount.sparse_le_sharp_tern X hX (fun r hr => paper_row_tern hr)

/-! ## The counting step of the union bound, restated

`SparseShareDyadicUnion.count` is private, so the four lines that assemble the 256 class
windows into `SparseShareDyadic.acceptedUpTo` are repeated here verbatim.  Every input is a
public declaration of that file (`taus`, `taus_card`, `cert_of_mem`, `parMap`, `sparse_mem`,
`accepted`) together with `FullHorizonShare.class_window_lower`. -/

/-- Live sources of one class in the window `r + 1 = 14` levels above the shell `m`. -/
private noncomputable def window (tau m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (273951 + 165888 * tau + 2 ^ 31 * (81 * 2 ^ (m + 13 + 1)))
             (273951 + 165888 * tau + 2 ^ 31 * (81 * (2 * 2 ^ (m + 13 + 1))))).filter
    (fun n => Nat.ModEq (2 ^ 31 * 81) n (273951 + 165888 * tau) ∧ Live n)

private theorem window_lower {tau : ℕ} (h : tau ∈ taus) (m : ℕ) :
    tot dyadicBarrier m ≤ 4 * (window tau m).card := by
  classical
  obtain ⟨jL, jU, c⟩ := cert_of_mem h
  have hC : 273951 + 165888 * tau + 2 * (2 ^ 31 * 81) ≤ 2 ^ (31 + 8) := by
    have e1 : (2 : ℕ) ^ 31 * 81 = 173946175488 := by norm_num
    have e2 : (2 : ℕ) ^ (31 + 8) = 549755813888 := by norm_num
    have hn := c.nlt
    rw [e1, e2]
    omega
  exact class_window_lower (273951 + 165888 * tau) 31 81 8 13 m ⟨40, by decide⟩ c.pre hC
    (by norm_num)

private theorem mem_fact {tau m n : ℕ} (htau : tau ∈ taus) (hn : n ∈ window tau m) :
    ∃ s, 1 ≤ s ∧ s < 2 * 2 ^ (m + 13 + 1) ∧ n = 273951 + 165888 * tau + 173946175488 * s := by
  classical
  obtain ⟨jL, jU, c⟩ := cert_of_mem htau
  obtain ⟨hIco, hmod, -⟩ := mem_filter.mp hn
  have hb := mem_Ico.mp hIco
  have e1 : (2 : ℕ) ^ 31 * 81 = 173946175488 := by norm_num
  have e2 : (2 : ℕ) ^ 31 * (81 * 2 ^ (m + 13 + 1)) = 173946175488 * 2 ^ (m + 13 + 1) := by
    rw [← Nat.mul_assoc]; norm_num
  have e3 : (2 : ℕ) ^ 31 * (81 * (2 * 2 ^ (m + 13 + 1)))
      = 173946175488 * (2 * 2 ^ (m + 13 + 1)) := by
    rw [← Nat.mul_assoc]; norm_num
  have hA : 1 ≤ (2 : ℕ) ^ (m + 13 + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hres : n % 173946175488 = 273951 + 165888 * tau := by
    have h : n % (2 ^ 31 * 81) = (273951 + 165888 * tau) % (2 ^ 31 * 81) := hmod
    rw [e1] at h
    rw [h, Nat.mod_eq_of_lt c.nlt]
  rw [e2] at hb
  rw [e3] at hb
  refine ⟨(n - (273951 + 165888 * tau)) / 173946175488, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

private theorem parMap_val (tau s : ℕ) :
    parMap (273951 + 165888 * tau + 173946175488 * s)
      = 15584842 + 9437184 * tau + 9895604649984 * s := by
  have e : 273951 + 165888 * tau + 173946175488 * s - 273951 = 165888 * (tau + 1048576 * s) := by
    omega
  rw [parMap, e, Nat.mul_div_cancel_left _ (by norm_num : 0 < 165888)]
  ring

private noncomputable def srcBig (m : ℕ) : Finset ℕ := by
  classical
  exact taus.biUnion (fun tau => window tau m)

private theorem disj (m : ℕ) :
    ∀ x ∈ taus, ∀ y ∈ taus, x ≠ y → Disjoint (window x m) (window y m) := by
  classical
  intro x hx y hy hne
  rw [Finset.disjoint_left]
  intro n h1 h2
  obtain ⟨jL, jU, cx⟩ := cert_of_mem hx
  obtain ⟨jL', jU', cy⟩ := cert_of_mem hy
  have e1 : (2 : ℕ) ^ 31 * 81 = 173946175488 := by norm_num
  have q1 : n % 173946175488 = 273951 + 165888 * x := by
    have h : n % (2 ^ 31 * 81) = (273951 + 165888 * x) % (2 ^ 31 * 81) := (mem_filter.mp h1).2.1
    rw [e1] at h
    rw [h, Nat.mod_eq_of_lt cx.nlt]
  have q2 : n % 173946175488 = 273951 + 165888 * y := by
    have h : n % (2 ^ 31 * 81) = (273951 + 165888 * y) % (2 ^ 31 * 81) := (mem_filter.mp h2).2.1
    rw [e1] at h
    rw [h, Nat.mod_eq_of_lt cy.nlt]
  exact hne (by omega)

/-- The 256 class windows of the shell `m` against the accepted sparse parents up to `X`. -/
private theorem count {m X : ℕ} (bound : 2 ^ (m + 59) ≤ X) :
    256 * tot dyadicBarrier m ≤ 4 * (SparseShareDyadic.acceptedUpTo X).card := by
  classical
  have hA : (2 : ℕ) ^ (m + 59) = 2 ^ (m + 13 + 1) * 35184372088832 := by
    rw [show m + 59 = m + 13 + 1 + 45 by omega, pow_add]
    norm_num
  have step1 : 256 * tot dyadicBarrier m ≤ ∑ tau ∈ taus, 4 * (window tau m).card := by
    have h := Finset.sum_le_sum (fun tau (ht : tau ∈ taus) => window_lower ht m)
    rw [Finset.sum_const, taus_card, smul_eq_mul] at h
    exact h
  have step2 : ∑ tau ∈ taus, 4 * (window tau m).card = 4 * (srcBig m).card := by
    rw [← Finset.mul_sum, srcBig, Finset.card_biUnion (disj m)]
  have step3 : (srcBig m).image parMap ⊆ SparseShareDyadic.acceptedUpTo X := by
    intro B hB
    obtain ⟨n, hn, hBn⟩ := Finset.mem_image.mp hB
    obtain ⟨tau, htau, hnw⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨jL, jU, c⟩ := cert_of_mem htau
    obtain ⟨s, hs1, hs2, hns⟩ := mem_fact htau hnw
    have hlive : Live n := (mem_filter.mp hnw).2.2
    have hA1 : 1 ≤ (2 : ℕ) ^ (m + 13 + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hnlt := c.nlt
    rw [hns] at hlive
    rw [← hBn, hns, parMap_val]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, sparse_mem hlive, accepted c hs1⟩
    omega
  have step4 : ((srcBig m).image parMap).card = (srcBig m).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨tx, htx, hax⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨ty, hty, hby⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨sa, -, -, hsa⟩ := mem_fact htx hax
    obtain ⟨sb, -, -, hsb⟩ := mem_fact hty hby
    rw [hsa, parMap_val] at hab
    rw [hsb, parMap_val] at hab
    rw [hsa, hsb]
    omega
  calc 256 * tot dyadicBarrier m ≤ ∑ tau ∈ taus, 4 * (window tau m).card := step1
    _ = 4 * (srcBig m).card := step2
    _ = 4 * ((srcBig m).image parMap).card := by rw [step4]
    _ ≤ 4 * (SparseShareDyadic.acceptedUpTo X).card :=
        Nat.mul_le_mul_left 4 (Finset.card_le_card step3)

/-! ## The sharper union share -/

/-- **The union bound against the sharp upper count.**  The same 256 disjoint dyadic classes of
row 248, priced against `sparse_le_tern` instead of `SymmetricShare.sparse_le_tot`: the shell
`m = X.log2 - 59` is reached with `tot_add_le` over `59` levels, not `64`. -/
theorem union_share_sharp_mul (X : ℕ) (large : 2 ^ 100 ≤ X) :
    256 * (SymmetricShare.sparseUpTo X).card ≤
      451732 * 2 ^ 59 * (SparseShareDyadic.acceptedUpTo X).card := by
  classical
  have nx : X ≠ 0 := by
    have : (0 : ℕ) < 2 ^ 100 := by positivity
    omega
  have lx : 100 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  obtain ⟨m, em⟩ : ∃ m, m + 59 = X.log2 := ⟨X.log2 - 59, by omega⟩
  have bound : 2 ^ (m + 59) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count bound
  have allS := sparse_le_tern X large
  have growth := tot_add_le dyadicBarrier m 59
  rw [show m + 59 = X.log2 from em] at growth
  calc 256 * (SymmetricShare.sparseUpTo X).card
      ≤ 256 * (112933 * tot dyadicBarrier X.log2) := Nat.mul_le_mul_left _ allS
    _ ≤ 256 * (112933 * (2 ^ 59 * tot dyadicBarrier m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ growth)
    _ = 112933 * 2 ^ 59 * (256 * tot dyadicBarrier m) := by ring
    _ ≤ 112933 * 2 ^ 59 * (4 * (SparseShareDyadic.acceptedUpTo X).card) :=
        Nat.mul_le_mul_left _ w
    _ = 451732 * 2 ^ 59 * (SparseShareDyadic.acceptedUpTo X).card := by ring

/-- **The share, with the constant divided out.**  At least one sparse parent in
`112933 * 2 ^ 53 = 1017210033435664449536 < 2 ^ 69.786` is accepted by `test4`, against
`18822 * 24 * 2 ^ 56 = 32550432839565110673408 > 2 ^ 74.785` in
`SparseShareDyadicUnion.union_share`: a factor `2 ^ 5`. -/
theorem union_share_sharp (X : ℕ) (large : 2 ^ 100 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      1017210033435664449536 * (SparseShareDyadic.acceptedUpTo X).card := by
  have h := union_share_sharp_mul X large
  have hc : 451732 * 2 ^ 59 * (SparseShareDyadic.acceptedUpTo X).card ≤
      256 * (1017210033435664449536 * (SparseShareDyadic.acceptedUpTo X).card) := by
    have hk : 451732 * 2 ^ 59 ≤ 256 * 1017210033435664449536 := by norm_num
    calc 451732 * 2 ^ 59 * (SparseShareDyadic.acceptedUpTo X).card
        ≤ (256 * 1017210033435664449536) * (SparseShareDyadic.acceptedUpTo X).card :=
          Nat.mul_le_mul_right _ hk
      _ = 256 * (1017210033435664449536 * (SparseShareDyadic.acceptedUpTo X).card) := by ring
  exact Nat.le_of_mul_le_mul_left (h.trans hc) (by norm_num)

/-! ## The composed statement -/

/-- **A priced `StepOn` share of `S`.**  For every `X ≥ 2 ^ 100`, the sparse parents `c ≤ X`
number at most `1017210033435664449536` times those that also satisfy
`test4 (c / 144) = true`, and that predicate carries `OneFamilyResidual.StepOn`
(`SparseSharePositive.accepted_step`, from the landed
`TriplingFullHorizonResidual.outside_r4_step`).  By `SparseSharePositive.accepted_iff` the
counted parents are exactly the sparse parents outside `Residual4`. -/
theorem stepOn_share (X : ℕ) (hX : 2 ^ 100 ≤ X) :
    OneFamilyResidual.StepOn (fun B => TriplingFullHorizonResidual.test4 (B / 144) = true) ∧
      ((Finset.Icc 1 X).filter
          (fun c => sparse Nat.size paperRequests c = true)).card ≤
        1017210033435664449536 *
          ((Finset.Icc 1 X).filter
            (fun c => sparse Nat.size paperRequests c = true ∧
              TriplingFullHorizonResidual.test4 (c / 144) = true)).card :=
  ⟨SparseSharePositive.accepted_step, union_share_sharp X hX⟩

#print axioms paper_rows_tern_all
#print axioms sparse_le_tern
#print axioms union_share_sharp
#print axioms stepOn_share

end CollatzConjecture.SparseShareSharp
