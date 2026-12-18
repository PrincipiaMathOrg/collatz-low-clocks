import Collatz.Community.Ledger.AdjacentMergeRow18717
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice
import Collatz.Community.Ledger.AffinePhysicalShare

/-! At the original sparse rank, two dyadic receipts for phase-zero
merged exits of row 18717. The paid-side pair can be reduced repeatedly
before taking a six-step merge, or the upper orbit can meet a one-step
donor. The latter gives a positive share of actual S already at k = 2. -/

namespace CollatzConjecture.OriginalSparseRow18717Dyadic

open Function OriginalSparseSourceWallet OriginalSparseSharpSourcePrice
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingOneFamilySparseRequests (Q source parent)

set_option maxHeartbeats 1200000

private abbrev n (t : ℕ) : ℕ := 113994523 + 107495424*t
private abbrev b (t : ℕ) : ℕ := 196608*n t + 212362
private abbrev g (t : ℕ) : ℕ := 410843669 + 387420489*t

private theorem comp {i j x y z : ℕ}
    (h : shortcutStep^[i] x = y) (h' : shortcutStep^[j] y = z) :
    shortcutStep^[i+j] x = z := by
  rw [Nat.add_comm i j, iterate_add_apply, h, h']

private theorem half (x : ℕ) : shortcutStep^[1] (2*x) = x := by
  rw [iterate_one, shortcutStep, ite_eq_left ⟨x, by ring⟩]
  omega

private theorem odd (x : ℕ) : shortcutStep^[1] (2*x+1) = 3*x+2 := by
  rw [iterate_one, shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

private theorem tower (j q : ℕ) (pq : 0 < q) :
    shortcutStep^[j] (2^j*q-1) = 3^j*q-1 :=
  (ResistantTwoBlockNative.Price.odd_run_exact j q pq).2

/-- Astra's six-step merge at the paid-side pair. -/
theorem six (a : ℕ) :
    shortcutStep^[6] (64*a+46) = 27*a+20 ∧
      shortcutStep^[6] (9*(64*a+46)+2) = 27*a+20 := by
  have h₁ : shortcutStep^[6] 46 = 20 := by decide +kernel
  have h₂ : shortcutStep^[6] 416 = 20 := by decide +kernel
  have p₁ : shortcutSlope 6 46 = 27 := by decide +kernel
  have p₂ : shortcutSlope 6 416 = 3 := by decide +kernel
  constructor
  · rw [show 64*a+46 = 46+2^6*a by ring, shortcutIterate_add_pow, h₁, p₁]
    omega
  · rw [show 9*(64*a+46)+2 = 416+2^6*(9*a) by ring,
      shortcutIterate_add_pow, h₂, p₂]
    omega

/-- An entire twelve-step reduction to the same pair at a smaller argument. -/
theorem twelve (a : ℕ) :
    shortcutStep^[12] (4096*a+2830) = 81*a+56 ∧
      shortcutStep^[12] (9*(4096*a+2830)+2) = 9*(81*a+56)+2 := by
  have h₁ : shortcutStep^[12] 2830 = 56 := by decide +kernel
  have h₂ : shortcutStep^[12] 25472 = 506 := by decide +kernel
  have p₁ : shortcutSlope 12 2830 = 81 := by decide +kernel
  have p₂ : shortcutSlope 12 25472 = 81 := by decide +kernel
  constructor
  · rw [show 4096*a+2830 = 2830+2^12*a by ring, shortcutIterate_add_pow, h₁, p₁]
    omega
  · rw [show 9*(4096*a+2830)+2 = 25472+2^12*(9*a) by ring,
      shortcutIterate_add_pow, h₂, p₂]
    omega

/-- The reduction preserves the comparison regardless of the final test. -/
theorem reduce_pair {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (a : ℕ) :
    (P (4096*a+2830) ↔ P (9*(4096*a+2830)+2)) ↔
      (P (81*a+56) ↔ P (9*(81*a+56)+2)) := by
  have low := OneFamilyChainEndToEnd.label_iterate hp 12 (4096*a+2830)
  have high := OneFamilyChainEndToEnd.label_iterate hp 12 (9*(4096*a+2830)+2)
  rw [(twelve a).1] at low
  rw [(twelve a).2] at high
  exact ⟨fun h => (low.symm.trans h).trans high, fun h => (low.trans h).trans high.symm⟩

/-- The given argument takes exactly r twelve-step reductions before the six-step test. -/
def Dyadic : ℕ → ℕ → Prop
  | 0, s => s%64 = 46
  | r+1, s => s%4096 = 2830 ∧ Dyadic r (81*(s/4096)+56)

theorem dyadic_meeting {r s : ℕ} (hit : Dyadic r s) :
    shortcutStep^[12*r+6] s = shortcutStep^[12*r+6] (9*s+2) := by
  induction r generalizing s with
  | zero =>
    have hh : s = 64*(s/64)+46 := by
      have hd : s%64=46 := hit
      omega
    simpa only [Nat.mul_zero, Nat.zero_add, ← hh] using
      (six (s/64)).1.trans (six (s/64)).2.symm
  | succ r ih =>
    obtain ⟨hm, tail⟩ := hit
    have hh : s = 4096*(s/4096)+2830 := by omega
    have low := (twelve (s/4096)).1
    have high := (twelve (s/4096)).2
    rw [← hh] at low high
    simp only [show 12*(r+1)+6 = (12*r+6)+12 by omega, iterate_add_apply, low, high]
    exact ih tail

/-- Astra's one-step donor. Its first shortcut meets three shortcuts from 4y+1. -/
theorem one_step_donor {y : ℕ} (hy : y%2=1) :
    shortcutStep^[3] (4*y+1) = shortcutStep^[1] y := by
  have h₁ := odd (2*y)
  rw [show 2*(2*y)+1=4*y+1 by ring, show 3*(2*y)+2=6*y+2 by ring] at h₁
  have h₂ := half (3*y+1)
  rw [show 2*(3*y+1)=6*y+2 by ring] at h₂
  have h₃ : shortcutStep^[1] (3*y+1) = shortcutStep^[1] y := by
    have even₃ : Even (3*y+1) := by rw [Nat.even_iff]; omega
    have odd₁ : ¬ Even y := by rw [Nat.even_iff]; omega
    simp only [iterate_one, shortcutStep, ite_eq_left even₃, ite_eq_right odd₁]
  exact comp (comp h₁ h₂) h₃

private theorem upper_thirty (t : ℕ) :
    shortcutStep^[30] (upper (b t)) = g t-1 := by
  have h := AdjacentMergeRow18717.upper_thirty t
  change shortcutStep^[30] (upper (b t)) = 410843668+3^18*t at h
  rw [h]
  dsimp [g]
  omega

private theorem fee_of_pair {t w : ℕ} (shape : 6*(w+1)=g t+1) : 196609*w ≤ b t := by
  have slope : 4*g t ≤ 15*n t := by dsimp [g,n]; omega
  have small : 8*w ≤ 5*n t := by omega
  change 196609*w ≤ 196608*n t+212362
  omega

private theorem sharp_pair (t k q s : ℕ) (hk : 2 ≤ k) (pq : 0 < q)
    (hg : g t+1 = 3*2^k*q) (hs : 3^(k-1)*q = 4*s+1) :
    ∃ w, 0 < w ∧ 196609*w ≤ b t ∧
      shortcutStep^[k+1] w = s ∧ shortcutStep^[32+k] (upper (b t)) = 9*s+2 := by
  let w := 2^(k-1)*q-1
  have htwo : 2 ≤ (2:ℕ)^(k-1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ k-1)
  have hp : 2 ≤ 2^(k-1)*q :=
    htwo.trans (Nat.le_mul_of_pos_right _ pq)
  have pe : (2:ℕ)^k = 2^(k-1)*2 := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
  have he : g t+1 = 6*(2^(k-1)*q) := by rw [hg, pe]; ring
  have hw : 6*(w+1) = g t+1 := by dsimp [w]; omega
  have fee : 196609*w ≤ b t := fee_of_pair hw
  refine ⟨w, by dsimp [w]; omega, fee, ?_, ?_⟩
  · have tow : shortcutStep^[k-1] w = 4*s := by
      change shortcutStep^[k-1] (2^(k-1)*q-1) = 4*s
      rw [tower (k-1) q pq, hs]
      omega
    have next : shortcutStep^[1] (4*s) = 2*s := by
      rw [show 4*s=2*(2*s) by ring, half]
    have out := comp (comp tow next) (half s)
    rw [show k-1+1+1 = k+1 by omega] at out
    exact out
  · let a := 2^(k-1)*(3*q)
    have ea : a = 3*(2^(k-1)*q) := by dsimp [a]; ring
    have red : shortcutStep^[1] (g t-1) = a-1 := by
      rw [show g t-1 = 2*(a-1) by omega, half]
    have oddrun : shortcutStep^[k-1] (a-1) = 12*s+2 := by
      change shortcutStep^[k-1] (2^(k-1)*(3*q)-1) = 12*s+2
      rw [tower (k-1) (3*q) (by omega : 0 < 3*q),
        show 3^(k-1)*(3*q)=3*(3^(k-1)*q) by ring, hs]
      omega
    have next : shortcutStep^[1] (12*s+2) = 6*s+1 := by
      rw [show 12*s+2=2*(6*s+1) by ring, half]
    have last := odd (3*s)
    rw [show 2*(3*s)+1=6*s+1 by ring, show 3*(3*s)+2=9*s+2 by ring] at last
    have out := comp (comp (comp (comp (upper_thirty t) red) oddrun) next) last
    rw [show 30+1+(k-1)+1+1 = 32+k by omega] at out
    exact out

/-- The input is already in the merged phase when the exact shape hypotheses hold. -/
def LoopPaid (B : ℕ) : Prop :=
  ∃ t k q s r, B = b t ∧ 2 ≤ k ∧ 0 < q ∧ g t+1 = 3*2^k*q ∧
    3^(k-1)*q = 4*s+1 ∧ Dyadic r s

def DonorPaid (B : ℕ) : Prop :=
  ∃ t j y, B = b t ∧ j ≤ 35+2*B.size ∧ 0 < y ∧ y%2=1 ∧
    shortcutStep^[j] (upper B) = 4*y+1 ∧ 196609*y ≤ B

def Paid (B : ℕ) : Prop := LoopPaid B ∨ DonorPaid B

private theorem label_meeting {B x y i j : ℕ} {P : ℕ → Prop}
    (hp : ∀ u, P u ↔ P (shortcutStep u)) (sB : Sparse B)
    (below : TriplingAgreementBelowWith V P B) (py : 0 < y) (fee : 196609*y ≤ B)
    (meet : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P 1 := by
  have lx := OneFamilyChainEndToEnd.label_iterate hp i x
  have ly := OneFamilyChainEndToEnd.label_iterate hp j y
  rw [meet] at lx
  exact (lx.trans ly.symm).trans
    (label_of_sourceWallet hp sB below py (sourceWallet_of_fee fee))

private theorem lower_label {t : ℕ} {P : ℕ → Prop}
    (hp : ∀ u, P u ↔ P (shortcutStep u)) (sB : Sparse (b t))
    (below : TriplingAgreementBelowWith V P (b t)) : P (b t) ↔ P 1 := by
  exact label_meeting hp sB below (by omega) (by dsimp [b,n]; omega)
    (show shortcutStep^[29] (b t) = shortcutStep^[0] (91298593+86093442*t) by
      simpa only [iterate_zero, id_eq] using AdjacentMergeRow18717.lower_twentynine t)

theorem stepOn_paid : StepOn Paid := by
  intro P hp B _ sB accept below
  rcases accept with hl | hd
  · obtain ⟨t,k,q,s,r,rfl,hk,pq,hg,hs,hit⟩ := hl
    obtain ⟨w,pw,fee,low,high⟩ := sharp_pair t k q s hk pq hg hs
    have eq := dyadic_meeting hit
    have u := comp high eq.symm
    have v := comp low (rfl : shortcutStep^[12*r+6] s = shortcutStep^[12*r+6] s)
    exact (lower_label hp sB below).trans ((label_meeting hp sB below pw fee (u.trans v.symm)).symm)
  · obtain ⟨t,j,y,rfl,_,py,hy,hit,fee⟩ := hd
    have eq := comp hit (one_step_donor hy)
    exact (lower_label hp sB below).trans ((label_meeting hp sB below py fee eq).symm)

theorem collatz_iff_remaining :
    (∀ n, 0 < n → ReachesOne n) ↔
      StepOn (fun B => TriplingForwardBandResidual.ResidualBand B ∧ ¬ Paid B) :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn_paid

theorem noDivergentOrbit_iff_remaining :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → TriplingForwardBandResidual.ResidualBand B → ¬ Paid B →
        Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except stepOn_paid

theorem collatz_iff_remaining_r4 :
    (∀ n, 0 < n → ReachesOne n) ↔
      StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ¬ Paid B) := by
  classical
  rw [TriplingFullHorizonResidual.r4_iff_collatz]
  constructor
  · intro h P hp B pB sB hr below
    exact h P hp B pB sB hr.1 below
  · intro h P hp B pB sB hr below
    by_cases paid : Paid B
    · exact stepOn_paid P hp B pB sB paid below
    · exact h P hp B pB sB ⟨hr,paid⟩ below

/-- A named progression at k=2, disjoint from the anchored source refinement. -/
theorem k2_donor (u : ℕ) : DonorPaid (b (142+2304*u)) := by
  let y := 11691116671+188286357654*u
  have hh : shortcutStep^[35] 27211550409763289 = 46764466685 := by decide +kernel
  have pp : shortcutSlope 35 27211550409763289 = 59049 := by decide +kernel
  refine ⟨142+2304*u,35,y,rfl,by omega,by dsimp [y]; omega, by dsimp [y]; omega,?_,by dsimp [y,b,n]; omega⟩
  rw [show upper (b (142+2304*u)) = 27211550409763289+2^35*(12754584*u) by
    change 9*(196608*n (142+2304*u)+212362)-1 = _
    rw [show (2:ℕ)^35 = 34359738368 by decide]
    dsimp [n]
    omega, shortcutIterate_add_pow, hh, pp]
  dsimp [y]
  omega

theorem k2_phase (u : ℕ) :
    ∃ q, q%2=1 ∧ q%4=3 ∧ g (142+2304*u)+1=3*2^2*q := by
  refine ⟨4618712759+74384733888*u, by omega, by omega, ?_⟩
  dsimp [g]
  ring

private theorem k2_bounds :
    AffinePhysicalShare.Bounds 15378344731 22 59049 17 29
      3023505601084810 48693796581408768 87 := by
  refine ⟨⟨29524, by decide⟩, ?_, by decide, by decide, by decide, by decide⟩
  have h : ∀ i : Fin 23, 2^i.val ≤ shortcutSlope i.val 15378344731 := by decide +kernel
  exact fun i hi => h ⟨i, by omega⟩

theorem positive_share_k2 {X : ℕ} (large : 2^87 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(87+5)*
      (AffinePhysicalShare.upTo (fun B =>
        AffinePhysicalShare.LiveParent 15378344731 (2^22*59049)
          3023505601084810 48693796581408768 B ∧ (Sparse B ∧ Paid B)) X).card := by
  apply AffinePhysicalShare.sparse_family_share k2_bounds _ _ large
    ((by decide : 51208120046 ≤ 2^87).trans large)
  intro u live
  have hs : source row18717 (142+2304*u) = 15378344731+(2^22*59049)*u := by
    change 113994523+107495424*(142+2304*u) = _
    ring
  have hb : parent row18717 (142+2304*u) = 3023505601084810+48693796581408768*u := by
    change 22412235390346+21134460321792*(142+2304*u) = _
    ring
  have he : b (142+2304*u) = 3023505601084810+48693796581408768*u := by ring
  have alive : FullHorizonOccupancy.Live (source row18717 (142+2304*u)) := by
    simpa only [hs] using live
  have sB := (row18717_exact alive).2.1
  exact ⟨hb ▸ sB, he ▸ Or.inr (k2_donor u)⟩

#print axioms six
#print axioms twelve
#print axioms reduce_pair
#print axioms dyadic_meeting
#print axioms one_step_donor
#print axioms stepOn_paid
#print axioms collatz_iff_remaining
#print axioms noDivergentOrbit_iff_remaining
#print axioms collatz_iff_remaining_r4
#print axioms positive_share_k2

end CollatzConjecture.OriginalSparseRow18717Dyadic

/-! The k=2 one-step receipt meets the exact historical R4 residual. -/
namespace CollatzConjecture.OriginalSparseRow18717Dyadic.Historical

open Function
open OriginalSparseRow18717Dyadic
open OriginalSparseSharpSourcePrice
open OriginalSparseFirstFailure (Sparse)
open TriplingOneFamilySparseRequests (source)
open FullHorizonOccupancy (Live)
open TriplingFullHorizonResidual (Residual4 test4 fullPair)
open TriplingShortAncestorResidual (search shortAncestor reverse_search_eq)
open TriplingExactWordDecision (bank)
open ResistantTwoBlockNative (forwardCheck)

abbrev B : ℕ := 3023505601084810

theorem live_witness : Live (source row18717 142) := by
  change Live 15378344731
  refine ⟨by decide, ?_⟩
  have h : ∀ i : Fin 35, 15378344731 ≤ shortcutStep^[i.val] 15378344731 := by
    decide +kernel
  intro j hj
  have length : (15378344731 : ℕ).log2+1=34 := by decide
  exact h ⟨j, by omega⟩

theorem sparse_witness : Sparse B := (row18717_exact live_witness).2.1

theorem paid_witness : Paid B := Or.inr (k2_donor 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem historical_witness : Residual4 B := by
  have shape : 10+144*(B/144)=B := by decide
  have clock : TriplingSymmetricResidual.clock B = B.log2+1 := by decide
  have fw : forwardCheck B (9*B-1)=false := by decide +kernel
  have oldBank : bank B (6*B-1)=false := by decide +kernel
  have inv : search B (B.log2+1) (9*B-1)=false := by
    rw [← TriplingResidual4Witness.prunedSearch_eq]
    decide +kernel
  have short : shortAncestor B (9*B-1)=false := (reverse_search_eq B (9*B-1)).symm.trans inv
  unfold Residual4 test4 TriplingSymmetricResidual.test
  unfold TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch fullPair
  dsimp only
  simp only [shape, clock, fw, oldBank, short, inv, Bool.false_or, Bool.and_false, Bool.or_false]

theorem strict_historical_deletion :
    ∃ b, 0<b ∧ Sparse b ∧ Residual4 b ∧ Paid b :=
  ⟨B, by decide, sparse_witness, historical_witness, paid_witness⟩

#print axioms live_witness
#print axioms historical_witness
#print axioms strict_historical_deletion

end CollatzConjecture.OriginalSparseRow18717Dyadic.Historical
