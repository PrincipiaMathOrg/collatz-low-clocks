import Collatz.Community.Ledger.SparsePhysicalTernary
import Collatz.Community.Ledger.SparseSignedDonorHorizon
import Collatz.Community.Ledger.OneFamilyTowerSupport

/-!
# Odd-step cost of arbitrary affordable donors at the original upper entrance

Above the finite forward closure of 0 through 31, an odd shortcut step
satisfies (2 T(y))^5 ≤ 256 y^5. The even step halves exactly. Consequently
an arbitrary ordinary orbit gaining more than 2^t over j steps uses more
than 5(j+t)/8 odd steps if its endpoint exceeds 4616. At a deep original
sparse residual this applies to every cheap donor at either initial upper
entrance, including mixed words of arbitrary length and order.
-/

namespace CollatzConjecture.SparseMixedDonorFrequency

open Function
open SparsePhysicalBinary (wallet parent)
open TriplingFullHorizonResidual (Residual4)

private def basin : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,
   30,31,32,35,38,40,41,44,46,47,53,61,62,71,80,91,92,103,107,121,122,137,155,161,167,
   175,182,206,233,242,244,251,263,283,319,325,334,350,377,395,425,433,445,479,488,566,577,
   593,638,650,668,719,866,890,911,1079,1154,1367,1619,1822,2051,2308,2429,3077,3644,4616]

private theorem seed : (List.range 32).all (fun y => decide (y∈basin))=true := by decide +kernel
private theorem stable : basin.all (fun y => decide (shortcutStep y∈basin))=true := by decide +kernel
private theorem bounded : basin.all (fun y => decide (y≤4616))=true := by decide +kernel

private theorem stays (j y : ℕ) (mem : y∈basin) : shortcutStep^[j] y∈basin := by
  induction j generalizing y with
  | zero => exact mem
  | succ j ih =>
    rw [iterate_succ_apply]
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp stable _ mem))

private theorem high_start {j y : ℕ} (big : 4616<shortcutStep^[j] y) : 32≤y := by
  by_contra! small
  have mem := of_decide_eq_true (List.all_eq_true.mp seed y (List.mem_range.mpr small))
  have cap := of_decide_eq_true (List.all_eq_true.mp bounded _ (stays j y mem))
  omega

private theorem odd_gain {y : ℕ} (big : 32≤y) (odd : ¬Even y) :
    (2*shortcutStep y)^5 ≤ 256*y^5 := by
  have lin : 32*(2*shortcutStep y)≤97*y := by
    rw [shortcutStep,if_neg odd];omega
  have power : (32:ℕ)^5*(2*shortcutStep y)^5≤97^5*y^5 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left lin 5
  norm_num at power
  omega

theorem powered_growth (j y : ℕ) (big : 4616<shortcutStep^[j] y) :
    (2^j*shortcutStep^[j] y)^5 ≤ 2^(8*shortcutOddCount j y)*y^5 := by
  induction j generalizing y with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    have start := high_start big
    have tail := ih (shortcutStep y) (by simpa only [iterate_succ_apply] using big)
    let b : ℕ := if Even y then 0 else 1
    have count : shortcutOddCount (j+1) y=shortcutOddCount j (shortcutStep y)+b := by
      rfl
    have gain : (2*shortcutStep y)^5≤2^(8*b)*y^5 := by
      by_cases even : Even y
      · have eqn : 2*shortcutStep y=y := by
          rw [shortcutStep,if_pos even];rw [Nat.even_iff] at even;omega
        simp [b,even,eqn]
      · simpa [b,even] using odd_gain start even
    calc (2^(j+1)*shortcutStep^[j+1] y)^5=2^5*(2^j*shortcutStep^[j] (shortcutStep y))^5 := by
            rw [iterate_succ_apply,pow_succ (2:ℕ) j];ring
      _ ≤ 2^5*(2^(8*shortcutOddCount j (shortcutStep y))*(shortcutStep y)^5) :=
          Nat.mul_le_mul_left _ tail
      _ = 2^(8*shortcutOddCount j (shortcutStep y))*(2*shortcutStep y)^5 := by ring
      _ ≤ 2^(8*shortcutOddCount j (shortcutStep y))*(2^(8*b)*y^5) := Nat.mul_le_mul_left _ gain
      _ = 2^(8*shortcutOddCount (j+1) y)*y^5 := by
          rw [count,Nat.mul_add,pow_add];ring

/-- A scale gain and a physical clock give a joint odd-letter lower
bound without any assumption on the ordering of the word. -/
theorem gain_requires {j y x t : ℕ} (big : 4616<x) (gain : 2^t*y<x)
    (arrive : shortcutStep^[j] y=x) : 5*(j+t)<8*shortcutOddCount j y := by
  have bound := powered_growth j y (by rwa [arrive])
  rw [arrive] at bound
  have strict := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left gain (by positivity : 0<2^j))
    (by decide : 5≠0)
  have full : 2^(5*(j+t))*y^5 < 2^(8*shortcutOddCount j y)*y^5 := by
    calc 2^(5*(j+t))*y^5 = (2^j*(2^t*y))^5 := by
           rw [show 5*(j+t)=(j+t)*5 by omega,pow_mul,pow_add];ring
      _ < (2^j*x)^5 := strict
      _ ≤ _ := bound
  have ex : 2^(5*(j+t))<2^(8*shortcutOddCount j y) :=
    lt_of_not_ge (fun le => full.not_ge (Nat.mul_le_mul_right _ le))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp ex

/-- At the raw upper the compulsory gain exceeds nineteen bits, and at
its first iterate it exceeds twenty. The historical residual forces the
respective total clocks to use at least the displayed share of odd steps. -/
theorem original_entrances {L w k j y : ℕ} (deep : 77≤L) (wp : 0<w)
    (row : 243*k+17=2^L*w) (long : 81≤(parent k).log2+1)
    (resid : Residual4 (parent k)) (yp : 0<y) (paid : 196609*y≤parent k) :
    (shortcutStep^[j] y=8*wallet k-1 →
      5*((parent k).log2+1+18)<8*shortcutOddCount j y) ∧
    (shortcutStep^[j] y=12*wallet k-1 →
      5*((parent k).log2+1+20)<8*shortcutOddCount j y) := by
  have phys : parent k=2*wallet k := by unfold parent wallet;omega
  have times := SparsePhysicalTernary.initial_upper_horizon deep wp row long resid yp paid (j:=j)
  constructor
  · intro hit
    have min := times.1 hit
    have freq := gain_requires (t:=19) (by omega : 4616<8*wallet k-1)
      (by norm_num;omega) hit
    omega
  · intro hit
    have min := times.2 hit
    have freq := gain_requires (t:=20) (by omega : 4616<12*wallet k-1)
      (by norm_num;omega) hit
    omega

#print axioms powered_growth
#print axioms gain_requires
#print axioms original_entrances

/-! An actual depth-77 original residual validates the premises of the
arbitrary-word estimates. Its two original orbits meet at 11 with distinct
predecessors, far beyond the historical 86-step budget. -/

def exampleIndex : ℕ := 284197067676895850226709

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem deep_site :
    243*exampleIndex+17=2^77*457 ∧ (parent exampleIndex).log2+1=86 ∧
    TriplingMersenneSupport.S (parent exampleIndex) ∧ Residual4 (parent exampleIndex) ∧
    shortcutStep^[348] (parent exampleIndex)=11 ∧ shortcutStep^[741] (9*parent exampleIndex-1)=11 ∧
    shortcutStep^[347] (parent exampleIndex)≠shortcutStep^[740] (9*parent exampleIndex-1) := by
  let k:=exampleIndex
  let B:=parent k
  have live : TriplingMersenneSupport.S (parent k) :=
    (OneFamilyTowerSupport.sparse_iff_three_sources k (by decide +kernel)).mpr (Or.inl (by decide +kernel))
  have forward : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false := by decide +kernel
  have bank : TriplingExactWordDecision.bank B (6*B-1)=false := by decide +kernel
  have miss : TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1)=false := by
    rw [←TriplingResidual4Witness.prunedSearch_eq]
    decide +kernel
  have flag := MixedBudgetWitness.test4_of_upper_misses (show 10+144*k=B from rfl)
    (by decide +kernel) forward bank miss
  have residual : Residual4 B := by
    unfold Residual4
    rw [show B/144=k by decide +kernel,flag]
  exact ⟨by decide +kernel,by decide +kernel,live,residual,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

/-- The sharp generic bounds have concrete content on the original
historical residual. Any affordable donor at these entrances needs
at least 66 or 67 odd moves, respectively. -/
theorem deep_site_cost {j y : ℕ} (yp : 0<y) (pay : 196609*y≤parent exampleIndex) :
    (shortcutStep^[j] y=8*wallet exampleIndex-1 → 66 ≤ shortcutOddCount j y) ∧
    (shortcutStep^[j] y=12*wallet exampleIndex-1 → 67 ≤ shortcutOddCount j y) := by
  obtain ⟨row,clock,_,res,_,_,_⟩ := deep_site
  obtain ⟨first,second⟩ := original_entrances (L:=77) (w:=457) (by decide) (by decide) row
    (by omega) res yp pay (j:=j)
  constructor
  · intro hit;have bound:=first hit;omega
  · intro hit;have bound:=second hit;omega

theorem deep_site_signed {p f y d : ℕ} (yp : 0<y) (pay : 196609*y≤parent exampleIndex)
    (dp : 0<d) (cheap : 393218*d≤parent exampleIndex) (share : 2^p∣y+d) :
    (shortcutStep^[p+f] y=8*wallet exampleIndex-1 → 17≤f) ∧
    (shortcutStep^[p+f] y=12*wallet exampleIndex-1 → 18≤f) := by
  obtain ⟨row,clock,_,res,_,_,_⟩ := deep_site
  exact SparseSignedDonorHorizon.required_tail_half (L:=77) (w:=457) (by decide) (by decide) row
    (by omega) res yp pay dp cheap share

#print axioms deep_site
#print axioms deep_site_cost
#print axioms deep_site_signed

end CollatzConjecture.SparseMixedDonorFrequency
