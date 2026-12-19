import Collatz.Community.Ledger.RegistryOriginalComparison
import Collatz.Community.Ledger.RowZeroLongRoutesExact
import Collatz.Community.Ledger.RowZeroLongBridge
import Collatz.Community.Ledger.RowZeroBallotLeBand
import Collatz.Community.Ledger.RowZeroLongCertificate
import Collatz.Community.Ledger.RowZeroBallotAllLength
import Collatz.Community.Ledger.RowZeroBankResidual
import Collatz.Community.Ledger.OriginalRowZeroInheritedCallback

/-! All-size lower bounds for the original sparse parents left to StepOn Residual4. -/
namespace CollatzConjecture.RowZeroClockFloor
open Function Finset RegistryRowZeroWordCount RowZeroShortRoutes
open RowZeroSuffixSlack27
open private Route pos_iterate shortened from Collatz.Community.Ledger.RowZeroShortRoutes
open private odd_split from Collatz.Community.Ledger.RowZeroLongRoutes

private theorem low_clock_table : ∀ i : Fin 44,
    1000*3^(if i.val < 5 then i.val else i.val-3) <
      999*9*196609*2^i.val := by decide +kernel

theorem no_early_paid {B j : ℕ} (large : 2^35 ≤ B)
    (profile : B%144=10) (small : j ≤ 43) :
    ¬ ∃ y, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[j] y=9*B-1 := by
  classical
  intro route
  have ex : ∃ i, Route B i := ⟨j,route⟩
  let i := Nat.find ex
  have path : Route B i := Nat.find_spec ex
  have ilim : i ≤ 43 := (Nat.find_min' ex (show Route B j from route)).trans small
  have least : ∀ d < i, ¬ Route B d := fun d hd => Nat.find_min ex hd
  obtain ⟨y,yp,paid,last⟩ := path
  have bpos : 0 < B := by omega
  have ipos : 0 < i := by
    by_contra! h
    have iz : i=0 := by omega
    rw [iz,iterate_zero, id_eq] at last
    omega
  have overBudget (d : ℕ) (dp : 0 < d) (dl : d ≤ i) :
      B < 196609*shortcutStep^[d] y := shortened least (pos_iterate yp d) dl dp last
  have step : B < 196609*shortcutStep y := by simpa using overBudget 1 (by decide) ipos
  have oneBound : 2*shortcutStep y ≤ 3*y+1 := by rw [shortcutStep]; split <;> omega
  have ylarge : 86000 ≤ y := by norm_num at large; omega
  have input (d : ℕ) (hi : d ≤ i) : y ≤ shortcutStep^[d] y := by
    cases d with
    | zero => exact le_rfl
    | succ d => have := overBudget (d+1) (by omega) hi; omega
  have growth := prefix_growth 42 i y (by omega) (fun d hd =>
    (show 2000*(42+1) ≤ y by omega).trans (input d (by omega)))
  rw [last] at growth
  have cmp : (999*9*196609*2^i)*(2000*y) ≤ (1000*3^(shortcutOddCount i y))*(2000*y) := calc
    _ = (999*9*(196609*y)*2000)*2^i := by ring
    _ ≤ (1000*1999*(9*B-1))*2^i := by apply Nat.mul_le_mul_right; omega
    _ = 1000*(1999*2^i*(9*B-1)) := by ring
    _ ≤ _ := by convert Nat.mul_le_mul_left 1000 growth using 1; ring
  have endAt := Nat.le_of_mul_le_mul_right cmp (by omega)
  have odds : shortcutOddCount i y ≤ if i < 5 then i else i-3 := by
    split_ifs with h
    · exact shortcutOddCount_le i y
    · have ie : i-5+5=i := by omega
      have land : shortcutStep^[5] (shortcutStep^[i-5] y)=9*B-1 := by
        rw [← iterate_add_apply,show 5+(i-5)=i by omega,last]
      have endFive := (suffix_odd_bound profile (by decide : 5 ≤ 17) land).1
      have pre := shortcutOddCount_le (i-5) y
      have split := odd_split (i-5) 5 y
      rw [ie] at split
      omega
  have maxpow := Nat.pow_le_pow_right (n:=3) (by decide) odds
  have tab := low_clock_table ⟨i,by omega⟩
  simp only [Fin.val_mk] at tab
  omega

open Classical in
theorem small_band_r4 {L B : ℕ} (hL : L ≤ 42) (mem : B ∈ rowZeroBand L) :
    TriplingFullHorizonResidual.Residual4 B := by
  by_cases h : L ≤ 34
  · exact RowZeroOnset.residual4_of_small_band h mem
  obtain ⟨hIco,h154,hmod,-,hlive⟩ := mem_filter.mp mem
  obtain ⟨lo,hi⟩ := mem_Ico.mp hIco
  have lg := RegistryCensusBelowTwenty.log2_eq lo (by simpa using hi)
  have large : 2^35 ≤ B := (Nat.pow_le_pow_right (by decide) (by omega : 35 ≤ L)).trans lo
  have upper := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega : L+1 ≤ 43))
  have hpos : 0 < 4*B-1 := by omega
  apply RowZeroLiveResidual4.residual_of_upper_misses (t:=(B-154)/144) (by omega)
  · intro i hi'
    rw [RegistryCensusBelowTwenty.size_eq_log2_succ hpos] at hi'
    exact hlive i hi'
  · exact RowZeroOnset.bank_miss_small (upper.trans_le (by decide))
  · cases hs : TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1) with
    | false => rfl
    | true =>
      obtain ⟨y,j,yp,paid,lim,last⟩ := (TriplingShortAncestorResidual.search_iff ..).mp hs
      exact False.elim (no_early_paid large hmod (by omega : j ≤ 43) ⟨y,yp,paid,last⟩)



end CollatzConjecture.RowZeroClockFloor

namespace CollatzConjecture.RowZeroLinearReserve
open FullHorizonOccupancy RowZeroBallotConvolution Finset
open private gateM count from Collatz.Community.Ledger.RowZeroBallotConvolution

private def row : ℕ → Vector ℕ 39
  | 0 => Vector.ofFn (fun k => if k.val = 0 then 1 else 0)
  | n+1 =>
    let prev := row n
    Vector.ofFn (fun k => if gateM (n+1) k.val then
      prev[k] + (if z : k.val=0 then 0 else prev[k.val-1]'(by omega)) else 0)

private theorem row_spec (n : ℕ) (k : Fin 39) :
    (row n)[k] = ballotCount gateM n k.val := by
  induction n generalizing k with
  | zero => simp [row,ballotCount]
  | succ n ih =>
    obtain ⟨k,hk⟩ := k
    cases k with
    | zero => simp [row,ballotCount,ih]
    | succ k =>
      simp only [row,Vector.getElem_ofFn,ballotCount]
      split <;> simp_all
      exact ih ⟨k,by omega⟩

set_option maxHeartbeats 2000000 in
private theorem seed : 4800000 ≤ (row 38)[28] ∧ 200000 ≤ (row 38)[29] := by decide +kernel

private theorem passes (t : ℕ) {k : ℕ} (hk : 28+t ≤ k) :
    gateM (38+t) k = true := by
  have lt : 2^(38+t) < 3^(28+t) := by
    rw [pow_add,pow_add]
    have cmp := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
    have pos : 0 < (2:ℕ)^t := by positivity
    norm_num
    omega
  simp [gateM, lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) hk), show ¬38+t ≤ 6 by omega]

private theorem growth (t : ℕ) :
    200000*(24+t) ≤ ballotCount gateM (38+t) (28+t) ∧
    200000 ≤ ballotCount gateM (38+t) (29+t) := by
  induction t with
  | zero =>
    have a := row_spec 38 ⟨28,by decide⟩
    have b := row_spec 38 ⟨29,by decide⟩
    have s := seed
    change (row 38)[28] = ballotCount gateM 38 28 at a
    change (row 38)[29] = ballotCount gateM 38 29 at b
    rw [a,b] at s
    exact s
  | succ t ih =>
    have x := passes (t+1) (k:=28+t+1) (by omega)
    have y := passes (t+1) (k:=29+t+1) (by omega)
    change gateM ((38+t)+1) ((28+t)+1) = true at x
    change gateM ((38+t)+1) ((29+t)+1) = true at y
    change 200000*(24+(t+1)) ≤ ballotCount gateM ((38+t)+1) ((28+t)+1) ∧
      200000 ≤ ballotCount gateM ((38+t)+1) ((29+t)+1)
    simp only [ballotCount,x,y,ite_true]
    rw [show 28+t+1=29+t by omega]
    omega

theorem bank_reserve {L : ℕ} (hl : 40 ≤ L) : 200000*(L-16) ≤ M L := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  have term : 2^(40+t+3) ≤ 3^(28+t) := by
    rw [show 40+t+3=43+t by omega,pow_add,pow_add]
    have cmp := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
    norm_num
    omega
  have g := (growth t).1
  have ni : 40+t-2=38+t := by omega
  unfold M count
  rw [ni]
  have atK := Finset.single_le_sum (f:=fun k => if 2^(40+t+3) ≤ 3^k then ballotCount gateM (38+t) k else 0)
    (fun a _ => Nat.zero_le _) (show 28+t ∈ Finset.range (38+t+1) by simp)
  rw [if_pos term] at atK
  exact (show 200000*(40+t-16) ≤ ballotCount gateM (38+t) (28+t) by omega).trans atK

theorem comparison {S Z G b : ℕ} (reg : 1000000*S ≤ 131247233*Z)
    (exceptions : Z ≤ 4*G+4*b) (reserve : 200000*b ≤ Z) : S ≤ 525*G := by omega



end CollatzConjecture.RowZeroLinearReserve


namespace CollatzConjecture.RowZeroResidualShare
open Finset RegistryRowZeroWordCount RegistryParentCover FullHorizonOccupancy
open TriplingFullHorizonResidual RowZeroBallotConvolution
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
open Classical

noncomputable def survivors (L : ℕ) := ((rowZeroBand L).filter Residual4).card
private def shortSum (L : ℕ) := ∑ j ∈ range (L-15), A j * W (L-16-j)

private theorem paid_bound {L : ℕ} (hL : 40 ≤ L) :
    ((rowZeroBand L).filter (RowZeroBankResidual.Paid L)).card ≤
      shortSum L + RowZeroLongTail.A17 (L-16) := by
  let short (B : ℕ) := ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L-16 ∧ shortcutStep^[j] y=9*B-1
  let paid := RowZeroBankResidual.Paid L
  let z := rowZeroBand L
  have part : z.filter paid ⊆ z.filter short ∪ z.filter (fun B => paid B ∧ ¬ short B) := by
    intro B h
    obtain ⟨bz,yes⟩ := mem_filter.mp h
    by_cases hs : short B
    · exact mem_union_left _ (mem_filter.mpr ⟨bz,hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨bz,yes,hs⟩)
  have a : (z.filter short).card ≤ shortSum L := RowZeroShortRoutes.short_routes L hL
  have b : (z.filter (fun B => paid B ∧ ¬ short B)).card ≤
      (RowZeroLongRoutes.shiftedSet L).card := RowZeroLongRoutesExact.long_routes L hL
  rw [RowZeroLongBridge.shiftedSet_card] at b
  exact ((card_le_card part).trans (card_union_le ..)).trans (Nat.add_le_add a b)

private theorem finite_long (n : ℕ) : RowZeroLongCertificate.A17c n=RowZeroLongTail.A17 n := by
  rw [RowZeroLongTail.A17_eq_sum,RowZeroLongCertificate.A17c]
  simp [RowZeroLongCertificate.tA17]

private theorem local_balance {L : ℕ} (hL : 40 ≤ L) :
    (rowZeroBand L).card ≤ survivors L + (L-16) + (shortSum L+RowZeroLongTail.A17 (L-16)) := by
  exact (RowZeroBankResidual.exceptions_le_bound L hL).trans
    (Nat.add_le_add_left (paid_bound hL) _)

private theorem tiny_balance {L : ℕ} (hl : L ≤ 42) : (rowZeroBand L).card = survivors L := by
  have same : (rowZeroBand L).filter Residual4 = rowZeroBand L := by
    apply filter_true_of_mem
    intro B mem
    exact RowZeroClockFloor.small_band_r4 hl mem
  exact (congrArg Finset.card same).symm

private theorem finite_balance {L : ℕ} (lo : 40 ≤ L) (hi : L ≤ 3000) :
    (actual L).card ≤ 525*survivors L ∧ (rowZeroBand L).card ≤ 5*survivors L := by
  have ex := local_balance lo
  have g := RowZeroLongCertificate.finite_window L (by omega) hi
  rw [finite_long] at g
  change 4*(shortSum L+2*RowZeroLongTail.A17 (L-16)) ≤ 3*M L at g
  have m := RowZeroBallotLeBand.M_le_rowZero L (by omega)
  have floor := RowZeroLinearReserve.bank_reserve lo
  have reg := RegistryOriginalComparison.unconditional L
  omega

/-- In the analytic tail, the factor-one long-route injection buys a sharper coefficient. -/
theorem analytic {L : ℕ} (h : 3000 < L) :
    (actual L).card ≤ 431*survivors L ∧ (rowZeroBand L).card ≤ 4*survivors L := by
  have lo : 40 ≤ L := by omega
  have ex := local_balance lo
  have a := RowZeroBallotAllLength.ballot_inequality L h
  change 25*shortSum L ≤ 16*M L at a
  have b := RowZeroLongTail.long_tail L h
  have m := RowZeroBallotLeBand.M_le_rowZero L (by omega)
  have floor := RowZeroLinearReserve.bank_reserve lo
  have reg := RegistryOriginalComparison.unconditional L
  omega

/-- Every binary band retains at least a 1/525 share of the original sparse parents
inside the exact row-zero residual. The outstanding obligation is Step on Residual4. -/
theorem all_sizes (L : ℕ) :
    (actual L).card ≤ 525*survivors L ∧ (rowZeroBand L).card ≤ 5*survivors L := by
  by_cases small : L ≤ 42
  · have reg := RegistryOriginalComparison.unconditional L
    have eq := tiny_balance small
    omega
  by_cases big : 3000 < L
  · have ans := analytic big
    omega
  exact finite_balance (by omega) (by omega)

private theorem genuine (L : ℕ) :
    (rowZeroBand L).filter Residual4 ⊆ (actual L).filter Residual4 := by
  intro B h
  obtain ⟨mem,literal⟩ := mem_filter.mp h
  obtain ⟨band,low,profile,live⟩ := mem_filter.mp mem
  have atSource := (live_iff_drops live.1).mp live
  rw [← RegistryCensusBelowTwenty.size_eq_log2_succ live.1] at atSource
  have sparse : TriplingMersenneSupport.S B := membership low profile atSource
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨band,sparse⟩,literal⟩

/-- The fraction 1/525 holds in the literal intersection S ∩ Residual4, with the
canonical request table, inclusive source horizon and unchanged comparison budget. -/
theorem original_residual (L : ℕ) :
    (actual L).card ≤ 525*((actual L).filter Residual4).card :=
  (all_sizes L).1.trans (Nat.mul_le_mul_left _ (card_le_card (genuine L)))

theorem original_tail {L : ℕ} (h : 3000 < L) :
    (actual L).card ≤ 431*((actual L).filter Residual4).card :=
  (analytic h).1.trans (Nat.mul_le_mul_left _ (card_le_card (genuine L)))

#print axioms all_sizes
#print axioms analytic
#print axioms original_residual
#print axioms original_tail
end CollatzConjecture.RowZeroResidualShare
