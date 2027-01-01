import Collatz.Community.Ledger.Ray40ShortReturnCandidateCore
import Collatz.Community.Ledger.Ray40ElevenReturn
import Collatz.Community.Ledger.RayFortyExitG

namespace CollatzConjecture.Ray40ShortReturnCandidate
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old)
open Ray40OddAbsoluteBudget (c)
open Row314CostedPointed (K)
open Row314CertifiedBudgetRank (Supports)
open Ray40ShortReturnCandidateCore (Candidate)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private roof fee_fits bound3485 support_bridge from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private labels_of_iter labels_of_meet from Collatz.Community.Ledger.Ray40PricedSelectorFork

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

/-- The literal row-224 Live bound, for every guarded index. -/
theorem open_row_fee {a : ℕ} (row : a%288=244) (guard : ¬256 ∣ 56+72*(a/288)) :
    old a ≤ K*2^1119*a := by
  classical
  have address : a=244+288*(a/288) := by omega
  have live : ThreeRow224Price.Live a := ⟨Or.inl ⟨a/288,address,guard⟩,Or.inl row⟩
  have off : ¬Mark a := fun hit => by have h := hit.1.1; omega
  have estimate : stock a ≤ 2^1119*a := by
    change ThreeRow224Price.W
      (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
      (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) a ≤ 2^1119*a
    rw [ThreeRow224Price.at_live live]
    change (if a%288=82 then fee a else Row314TariffBottom.ceiling Row314FootRank.high *
      scale^Row224FourHeights.grade a)*a ≤ 2^1119*a
    have other : a%288≠82 := by omega
    rw [if_neg other,←roof]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Row224FourHeights.grade_le a)))
  have eq : old a=K*stock a := Row314CostlyTerminalLift.at_retained off
  rw [eq]
  exact (Nat.mul_le_mul_left _ estimate).trans_eq (by ac_rfl)

private theorem budget {v w u : ℕ} (wp : 0 < w) (addr : terminal v=1+4^4240*w)
    (q : 3^4240*w=1+2048*u) (entry : Candidate u) : old entry.helper < c v := by
  have estimate : old entry.helper ≤ (K*2^1119)*(1+3^4240*w) := by
    rw [q]
    exact (open_row_fee entry.phase entry.guard).trans
      (Nat.mul_le_mul_left (K*2^1119) (by simpa only [←Nat.add_assoc] using entry.size))
  have cap : 9*(K*2^1119)*(3^3485+1) ≤ 32*4^3485 := by
    simpa only [Nat.mul_assoc] using bound3485
  exact fee_fits wp addr estimate
    (Ray40PricedSelectorFork.monotone_pow_bound cap (by decide : 3485 ≤ 4240))

/-- One guarded comparison, at its actual old price, supports the literal fixed wallet. -/
theorem supports_candidate {v w u : ℕ} (wp : 0 < w) (addr : terminal v=1+4^4240*w)
    (q : 3^4240*w=1+2048*u) (entry : Candidate u) : Supports old (c v) (c v) := by
  apply (support_bridge v (c v)).mp
  intro P inv below
  obtain ⟨frontLower,frontUpper⟩ := Ray40IntervalGeometry.deep_endpoints (by decide : 0 < 4240) addr
  have loEq : shortcutStep^[33+2*4240] (buyer v)=2+2048*u := by rw [frontLower,q]; ring
  have hiEq : shortcutStep^[33+2*4240] (9*buyer v-1)=5+6144*u := by
    rw [frontUpper,pow_succ' (3:ℕ) 4240,Nat.mul_assoc,q]
    ring
  obtain ⟨afterLower,afterUpper⟩ := Ray40ElevenReturn.ordinary_return u
  have lo := ((labels_of_meet inv (j:=0) loEq).trans (labels_of_meet inv (j:=0) afterLower)).trans
    (labels_of_meet inv (j:=0) entry.lower)
  have hi := ((labels_of_meet inv (j:=0) hiEq).trans (labels_of_meet inv (j:=0) afterUpper)).trans
    (labels_of_meet inv entry.upper)
  have unit : entry.helper%9=1 := calc
    _ = (entry.helper%288)%9 := (Nat.mod_mod_of_dvd _ (by decide : 9∣288)).symm
    _ = 1 := by rw [entry.phase]
  have bought := below entry.helper entry.helper_pos unit (budget wp addr q entry)
  exact lo.trans (bought.trans hi.symm)

theorem first {v w z : ℕ} (wp : 0 < w) (addr : terminal v=1+4^4240*w)
    (q : 3^4240*w=1+2048*(1+32*z)) (guard : z%32≠3) :
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨candidate⟩ := Ray40ShortReturnCandidateCore.first_candidate z guard
  have receipt := supports_candidate wp addr q candidate
  exact ⟨receipt,(Ray40OddAbsoluteBudget.prepaid_fixed receipt).2.2⟩

theorem second {v w z : ℕ} (wp : 0 < w) (addr : terminal v=1+4^4240*w)
    (q : 3^4240*w=1+2048*(44+128*z)) (guard : z%32≠22) :
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨candidate⟩ := Ray40ShortReturnCandidateCore.second_candidate z guard
  have receipt := supports_candidate wp addr q candidate
  exact ⟨receipt,(Ray40OddAbsoluteBudget.prepaid_fixed receipt).2.2⟩

private abbrev rayStart : ℕ := 8938342108
private abbrev rayStep : ℕ := 31381059609

private theorem odd_of_mul {x y : ℕ} (phase : (x*y)%2=1) : y%2=1 := by
  by_contra no
  have zero : y%2=0 := by omega
  rw [Nat.mul_mod,zero,Nat.mul_zero,Nat.zero_mod] at phase
  omega

private theorem cofinal_dyadic {k m r : ℕ} (mp : 0 < m) (odd : r%2=1) (N : ℕ) :
    ∃ a w : ℕ, N ≤ a ∧ 0 < w ∧ terminal a=1+4^k*w ∧ w%2=1 ∧
      Nat.ModEq (2^m) (3^k*w) r := by
  let M : ℕ := 4^k
  have Mpos : 0 < M := by dsimp only [M]; positivity
  have Mco : Nat.Coprime rayStep M := (by decide : Nat.Coprime rayStep 4).pow_right k
  obtain ⟨a₀,_,start⟩ := RayFortyExitG.affine_refinement Mco Mpos rayStart 1 0
  have source : Nat.ModEq M (terminal a₀) 1 := by
    simpa only [terminal, rayStart, rayStep, Nat.mul_zero, Nat.add_zero] using start 0
  have big : 1 < terminal a₀ :=
    (by decide : 1<(8938342108:ℕ)).trans_le (Nat.le_add_right _ _)
  obtain ⟨w₀,address⟩ := (Nat.modEq_iff_dvd' big.le).mp source.symm
  have chart : terminal a₀=1+M*w₀ := by
    rw [←address]
    exact (Nat.add_sub_of_le big.le).symm
  have w0pos : 0 < w₀ := by
    by_contra zero
    have z : w₀=0 := Nat.eq_zero_of_not_pos zero
    rw [z,Nat.mul_zero,Nat.add_zero] at chart
    exact (Nat.ne_of_gt big) chart
  let factor : ℕ := 3^k
  have stepOdd : Nat.Coprime (factor*rayStep) 2 :=
    ((by decide : Nat.Coprime 3 2).pow_left k).mul_left (by decide)
  obtain ⟨j,lim,phase⟩ := RayFortyExitG.affine_refinement (stepOdd.pow_right m)
    (Nat.two_pow_pos m) (factor*w₀) r N
  let a := a₀+M*j
  let w := w₀+rayStep*j
  have rank : N ≤ a := lim.trans
    ((Nat.le_mul_of_pos_left j Mpos).trans (Nat.le_add_left _ _))
  have wp : 0 < w := Nat.add_pos_left w0pos _
  have addr : terminal a=1+M*w := calc
    _ = terminal a₀+M*(rayStep*j) := by dsimp only [a,terminal,rayStep]; ring
    _ = _ := by rw [chart]; dsimp only [w]; ring
  have qeq : Nat.ModEq (2^m) (factor*w) r := by
    have slide : factor*w=factor*w₀+(factor*rayStep)*j := by dsimp only [w]; ring
    rw [slide]
    simpa only [Nat.mul_zero,Nat.add_zero] using phase 0
  have two : 2∣2^m := by
    simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ m from mp)
  have phaseAtTwo : (factor*w)%2=r%2 := qeq.of_dvd two
  have qodd : (factor*w)%2=1 := phaseAtTwo.trans odd
  have wodd := odd_of_mul qodd
  exact ⟨a,w,rank,wp,addr,wodd,qeq⟩

private theorem first_phase {q r : ℕ} (small : r < 32) (hit : Nat.ModEq 2097152 q (2049+65536*r)) :
    ∃ z : ℕ, z%32=r ∧ q=1+2048*(1+32*z) := by
  change q%2097152=(2049+65536*r)%2097152 at hit
  have value : q%2097152=2049+65536*r := hit.trans (Nat.mod_eq_of_lt (by omega))
  let z := r+32*(q/2097152)
  have zmod : z%32=r := by dsimp only [z]; omega
  refine ⟨z,zmod,?_⟩
  calc
    _ = q%2097152+2097152*(q/2097152) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [value]; dsimp only [z]; ring

private theorem second_phase {q r : ℕ} (small : r < 32) (hit : Nat.ModEq 8388608 q (90113+262144*r)) :
    ∃ z : ℕ, z%32=r ∧ q=1+2048*(44+128*z) := by
  change q%8388608=(90113+262144*r)%8388608 at hit
  have value : q%8388608=90113+262144*r := hit.trans (Nat.mod_eq_of_lt (by omega))
  let z := r+32*(q/8388608)
  have zmod : z%32=r := by dsimp only [z]; omega
  refine ⟨z,zmod,?_⟩
  calc
    _ = q%8388608+8388608*(q/8388608) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [value]; dsimp only [z]; ring

/-- Every retained residue of the first guard is cofinal at exact depth 8480. -/
theorem cofinal_first {r : ℕ} (small : r < 32) (kept : r≠3) (N : ℕ) :
    ∃ a w z : ℕ, N ≤ a ∧ 0 < w ∧ terminal a=1+4^4240*w ∧ w%2=1 ∧ z%32=r ∧
      3^4240*w=1+2048*(1+32*z) ∧ Row314PrepaidFrontier.NewPurchase (buyer a) := by
  obtain ⟨a,w,rank,wp,addr,wodd,hit⟩ :=
    cofinal_dyadic (k:=4240) (m:=21) (r:=2049+65536*r) (by decide) (by omega) N
  obtain ⟨z,zmod,qeq⟩ := first_phase small hit
  exact ⟨a,w,z,rank,wp,addr,wodd,zmod,qeq,(first wp addr qeq (by rwa [zmod])).2⟩

/-- Every retained residue of the second guard is cofinal at exact depth 8480. -/
theorem cofinal_second {r : ℕ} (small : r < 32) (kept : r≠22) (N : ℕ) :
    ∃ a w z : ℕ, N ≤ a ∧ 0 < w ∧ terminal a=1+4^4240*w ∧ w%2=1 ∧ z%32=r ∧
      3^4240*w=1+2048*(44+128*z) ∧ Row314PrepaidFrontier.NewPurchase (buyer a) := by
  obtain ⟨a,w,rank,wp,addr,wodd,hit⟩ :=
    cofinal_dyadic (k:=4240) (m:=23) (r:=90113+262144*r) (by decide) (by omega) N
  obtain ⟨z,zmod,qeq⟩ := second_phase small hit
  exact ⟨a,w,z,rank,wp,addr,wodd,zmod,qeq,(second wp addr qeq (by rwa [zmod])).2⟩

#print axioms open_row_fee
#print axioms supports_candidate
#print axioms first
#print axioms second
#print axioms cofinal_first
#print axioms cofinal_second
end CollatzConjecture.Ray40ShortReturnCandidate
