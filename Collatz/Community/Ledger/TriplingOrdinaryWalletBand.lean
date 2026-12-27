import Collatz.Community.Ledger.BandCeiling
import Collatz.Community.Ledger.TriplingOrbitComponentResidual
import Collatz.Community.Ledger.VariablePrefixWallet

/-! # Ordinary wallet payments and the forward band

The two ordinary prefixes end at a common point. The old forward test can
use a wallet hit on the arm's own prefix or on the shared suffix. A wallet
at the start of the donor prefix suffices for the original callback. -/

namespace CollatzConjecture.TriplingOrdinaryWalletBand
open Function TriplingForwardBandResidual TriplingOrbitComponentResidual

abbrev Within (M x k : ℕ) : Prop := ∀ i ≤ k, shortcutStep^[i] x ≤ M

abbrev Paid (C y : ℕ) : Prop := 0 < y ∧ 196609*y ≤ C

def CappedMeet (M x y : ℕ) : Prop :=
  ∃ i j, Within M x i ∧ Within M y j ∧ shortcutStep^[i] x = shortcutStep^[j] y

private theorem within_append {M x i j : ℕ} (pre : Within M x i)
    (tail : Within M (shortcutStep^[i] x) j) : Within M x (j+i) := by
  intro k hk
  by_cases h : k ≤ i
  · exact pre k h
  · have eq : k-i+i = k := Nat.sub_add_cancel (by omega)
    rw [← eq, iterate_add_apply]
    exact tail (k-i) (by omega)

private theorem within_suffix {M x i j : ℕ} (h : Within M x (j+i)) :
    Within M (shortcutStep^[i] x) j := by
  intro k hk
  rw [← iterate_add_apply]
  exact h (k+i) (Nat.add_le_add_right hk i)

private theorem capped_symm {M x y : ℕ} (h : CappedMeet M x y) : CappedMeet M y x := by
  obtain ⟨i,j,hx,hy,eq⟩ := h
  exact ⟨j,i,hy,hx,eq.symm⟩

private theorem capped_trans {M x y z : ℕ} (hxy : CappedMeet M x y)
    (hyz : CappedMeet M y z) : CappedMeet M x z := by
  have align {a b c i j k l : ℕ} (hj : j ≤ k) (ha : Within M a i)
      (hb : Within M b k) (hc : Within M c l)
      (ab : shortcutStep^[i] a = shortcutStep^[j] b)
      (bc : shortcutStep^[k] b = shortcutStep^[l] c) : CappedMeet M a c := by
    have ht : Within M (shortcutStep^[j] b) (k-j) :=
      within_suffix (by simpa only [Nat.sub_add_cancel hj] using hb)
    refine ⟨(k-j)+i,l,within_append ha (ab.symm ▸ ht),hc,?_⟩
    rw [iterate_add_apply,ab,← iterate_add_apply,Nat.sub_add_cancel hj,bc]
  obtain ⟨i,j,hx,hy,xy⟩ := hxy
  obtain ⟨k,l,hy',hz,yz⟩ := hyz
  by_cases h : j ≤ k
  · exact align h hx hy' hz xy yz
  · exact capped_symm (align (by omega : k ≤ j) hz hy hx yz.symm xy.symm)

private theorem capped_edge {M : ℕ} {a b : Fin M} (h : Ordinary a b) :
    CappedMeet M (value a) (value b) := by
  change shortcutStep (value a) = value b at h
  refine ⟨1,0,?_,?_,by simpa using h⟩
  · intro i hi
    interval_cases i
    · simpa using value_le a
    · simpa [h] using value_le b
  · intro i hi
    obtain rfl : i = 0 := by omega
    simpa using value_le b

/-- Every ordinary graph walk below the cap can be replaced by two actual
forward prefixes within that cap. -/
theorem cappedMeet_iff_graph {M : ℕ} (a b : Fin M) :
    CappedMeet M (value a) (value b) ↔ (ordinaryGraph M).Reachable a b := by
  constructor
  · rintro ⟨i,j,ha,hb,meet⟩
    have eq := value_injective ((value_iterate_stopped a i ha).trans
      (meet.trans (value_iterate_stopped b j hb).symm))
    exact (reaches_iterate_stopped a i).trans (eq.symm ▸ (reaches_iterate_stopped b j).symm)
  · rintro ⟨walk⟩
    induction walk with
    | nil => exact ⟨0,0,fun i h => by simpa [show i = 0 by omega] using value_le _,
        fun i h => by simpa [show i = 0 by omega] using value_le _,rfl⟩
    | cons e _ ih =>
      rcases e.2 with f | r
      · exact capped_trans (capped_edge f) ih
      · exact capped_trans (capped_symm (capped_edge r)) ih

def CappedPays (C M x : ℕ) : Prop := ∃ y, Paid C y ∧ CappedMeet M x y

def CappedPair (M : ℕ → ℕ) (C : ℕ) : Prop :=
  CappedPays C (M C) C ∧ CappedPays C (M C) (9*C-1)

/-- Exact split at any in-band clock on the arm. -/
theorem forwardBand_iff_at_meeting {C M x y i j : ℕ} (hx : Within M x i)
    (meet : shortcutStep^[i] x = shortcutStep^[j] y) :
    forwardBand C M x = true ↔
      (∃ k ≤ i, Paid C (shortcutStep^[k] x)) ∨
      forwardBand C M (shortcutStep^[j] y) = true := by
  rw [forwardBand_iff C M x]
  constructor
  · rintro ⟨k,hk,hpay⟩
    by_cases early : k ≤ i
    · exact Or.inl ⟨k,early,hpay⟩
    · have eq : k-i+i = k := Nat.sub_add_cancel (by omega)
      have tail : Within M (shortcutStep^[i] x) (k-i) :=
        within_suffix (by rw [eq]; exact hk)
      right
      apply (forwardBand_iff ..).mpr
      refine ⟨k-i,meet ▸ tail,?_⟩
      rw [← meet,← iterate_add_apply,eq]
      exact hpay
  · rintro (⟨k,ki,hpay⟩ | tail)
    · exact ⟨k,fun u hu => hx u (hu.trans ki),hpay⟩
    · obtain ⟨k,hk,hpay⟩ := (forwardBand_iff ..).mp tail
      refine ⟨k+i,within_append hx (meet.symm ▸ hk),?_⟩
      rwa [iterate_add_apply,meet]

/-- A wallet return on the donor after the meeting pays the arm forward. -/
theorem forward_of_donor_return {C M x y i j k : ℕ} (hx : Within M x i)
    (meet : shortcutStep^[i] x = shortcutStep^[j] y) (later : j ≤ k)
    (hy : Within M y k) (paid : Paid C (shortcutStep^[k] y)) :
    forwardBand C M x = true := by
  have eq : k-j+j = k := Nat.sub_add_cancel later
  apply (forwardBand_iff_at_meeting hx meet).mpr
  right
  apply (forwardBand_iff ..).mpr
  refine ⟨k-j,within_suffix (by rw [eq]; exact hy),?_⟩
  rwa [← iterate_add_apply,eq]

/-- For a paid donor, a failed quadratic band at an in-band meeting forces
a later height above the square of the donor's price, or a trapped suffix. -/
theorem donor_obstruction {C x y i j : ℕ} (hx : Within (C^2) x i)
    (meet : shortcutStep^[i] x = shortcutStep^[j] y) (paid : Paid C y)
    (miss : forwardBand C (C^2) x = false) :
    (∃ k, j ≤ k ∧ C^2 < shortcutStep^[k] y ∧
      (196609*y)^2 < shortcutStep^[k] y) ∨
    BandCycleDichotomy.Trapped C (shortcutStep^[j] y) := by
  have hmiss : forwardBand C (C^2) (shortcutStep^[j] y) = false := by
    cases h : forwardBand C (C^2) (shortcutStep^[j] y)
    · rfl
    · have ht := (forwardBand_iff_at_meeting hx meet).mpr (Or.inr h)
      simp [miss] at ht
  rcases BandCycleDichotomy.band_fail_dichotomy C _
      (BandCycleDichotomy.sc_iter_pos paid.1 j) hmiss with ⟨k,high,_⟩ | trap
  · left
    rw [← iterate_add_apply] at high
    exact ⟨k+j,by omega,high,(Nat.pow_le_pow_left paid.2 2).trans_lt high⟩
  · exact Or.inr trap

private theorem within_all_odd {M y d : ℕ} (odd : AllOddShortcutPrefix d y)
    (cap : shortcutStep^[d] y ≤ M) : Within M y d := by
  induction d with
  | zero =>
    intro i hi
    simpa [show i = 0 by omega] using cap
  | succ d ih =>
    have le : shortcutStep^[d] y ≤ shortcutStep^[d+1] y := by
      rw [iterate_succ_apply',shortcutStep,ite_eq_right (odd d (by omega))]
      omega
    intro i hi
    rcases lt_or_eq_of_le hi with hi | rfl
    · exact ih (fun k hk => odd k (by omega)) (le.trans cap) i (by omega)
    · exact cap

/-- Appending the maximal odd inverse run requires no extra height. -/
theorem cappedPay_of_mate {C M x z i j : ℕ} (zpos : 0 < z)
    (hx : Within M x i) (hz : Within M z j)
    (meet : shortcutStep^[i] x = shortcutStep^[j] z)
    (fee : 196609 * VariablePrefixWallet.donor z ≤ C) : CappedPays C M x := by
  have p := VariablePrefixWallet.donor_positive zpos
  have reach := VariablePrefixWallet.donor_reaches z
  have hdiv : 2^VariablePrefixWallet.depth z ∣ VariablePrefixWallet.donor z+1 := by
    have shape : VariablePrefixWallet.donor z + 1 =
        2^VariablePrefixWallet.depth z * VariablePrefixWallet.cofactor z := by
      unfold VariablePrefixWallet.donor at p ⊢
      omega
    rw [shape]
    exact dvd_mul_right _ _
  have odd := allOddShortcutPrefix_of_dvd_add_one hdiv
  have trace := within_all_odd odd (reach.symm ▸ hz 0 (Nat.zero_le j))
  refine ⟨VariablePrefixWallet.donor z,⟨p,fee⟩,i,j+VariablePrefixWallet.depth z,
      hx,within_append trace (reach.symm ▸ hz),?_⟩
  rwa [iterate_add_apply,reach]

private theorem fifth_step (x : ℕ) : (shortcutStep x+1)^5 ≤ 8*(x+1)^5 := by
  have bound : 2*(shortcutStep x+1) ≤ 3*(x+1) := by
    unfold shortcutStep
    split <;> omega
  have h := Nat.pow_le_pow_left bound 5
  simp only [mul_pow] at h
  norm_num at h
  omega

private theorem fifth_iterate (j x : ℕ) :
    (shortcutStep^[j] x+1)^5 ≤ (2^j)^3*(x+1)^5 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    calc
      _ ≤ 8*(shortcutStep^[j] x+1)^5 := fifth_step _
      _ ≤ 8*((2^j)^3*(x+1)^5) := Nat.mul_le_mul_left 8 ih
      _ = _ := by rw [pow_succ (2:ℕ) j,mul_pow]; ring

private theorem le_from_later (j x : ℕ) : x+1 ≤ 2^j*(shortcutStep^[j] x+1) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h : x+1 ≤ 2*(shortcutStep x+1) := by
      unfold shortcutStep
      split <;> omega
    calc
      _ ≤ 2*(shortcutStep x+1) := h
      _ ≤ 2*(2^j*(shortcutStep^[j] (shortcutStep x)+1)) := Nat.mul_le_mul_left 2 (ih _)
      _ = _ := by rw [pow_succ,iterate_succ_apply]; ring

private theorem square_prefixes {C H x y i s : ℕ}
    (clock : 2^H ≤ 2*C) (hi : i ≤ H) (hx : x+1 ≤ 9*C)
    (length : 2^s ≤ 2*C*(y+1)) (paid : Paid C y)
    (meet : shortcutStep^[i] x = shortcutStep^[s] y) :
    Within (C^2) x i ∧ Within (C^2) y s := by
  have ypos := paid.1
  have fee := paid.2
  have large : 196609 ≤ C := by omega
  have room : 4*(y+1) ≤ C := by omega
  have arm {k : ℕ} (hk : k ≤ H) :
      (shortcutStep^[k] x+1)^5 ≤ (2*C)^3*(9*C)^5 := by
    have base : 2^k ≤ 2*C :=
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk).trans clock
    exact (fifth_iterate k x).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left base 3) (Nat.pow_le_pow_left hx 5))
  constructor
  · intro k hk
    have coeff : (2^3*9^5 : ℕ) ≤ C^2 :=
      (by decide : (2^3*9^5 : ℕ) ≤ 196609^2).trans (Nat.pow_le_pow_left large 2)
    have bound : (shortcutStep^[k] x+1)^5 ≤ (C^2)^5 := calc
      _ ≤ (2*C)^3*(9*C)^5 := arm (hk.trans hi)
      _ = (2^3*9^5)*C^8 := by ring
      _ ≤ C^2*C^8 := Nat.mul_le_mul_right _ coeff
      _ = _ := by ring
    have le := le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le _) bound
    omega
  · intro k hk
    let u := shortcutStep^[k] y
    let m := shortcutStep^[i] x
    have endEq : s-k+k=s := Nat.sub_add_cancel hk
    have late : u+1 ≤ 2^(s-k)*(m+1) := by
      have h := le_from_later (s-k) u
      dsimp [u,m] at h ⊢
      simpa only [← iterate_add_apply,endEq,← meet] using h
    have late3 := Nat.pow_le_pow_left late 3
    simp only [mul_pow] at late3
    have combine : 2^k*2^(s-k) = 2^s := by rw [← pow_add,Nat.add_comm k,endEq]
    have eight : (u+1)^8 ≤ (2^s)^3*(y+1)^5*(m+1)^3 := calc
      _ = (u+1)^5*(u+1)^3 := by ring
      _ ≤ ((2^k)^3*(y+1)^5)*((2^(s-k))^3*(m+1)^3) :=
        Nat.mul_le_mul (fifth_iterate k y) late3
      _ = (2^k*2^(s-k))^3*(y+1)^5*(m+1)^3 := by rw [mul_pow]; ring
      _ = _ := by rw [combine]
    have bound : (u+1)^40 ≤ (C^2)^40 := calc
      _ = ((u+1)^8)^5 := by ring
      _ ≤ ((2^s)^3*(y+1)^5*(m+1)^3)^5 := Nat.pow_le_pow_left eight 5
      _ = (2^s)^15*(y+1)^25*((m+1)^5)^3 := by ring
      _ ≤ (2*C*(y+1))^15*(y+1)^25*((2*C)^3*(9*C)^5)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left length 15))
          (Nat.pow_le_pow_left (arm hi) 3)
      _ = C^39*((2^24*9^15)*(y+1)^40) := by ring
      _ ≤ C^39*(4*(y+1))^40 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ C^39*C^40 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 40)
      _ ≤ _ := by rw [← pow_add,← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by decide)
    have le := le_of_pow_le_pow_left₀ (by decide : 40 ≠ 0) (Nat.zero_le _) bound
    exact (Nat.le_add_right u 1).trans le

/-- The two bounded prefix clocks control the height even after the
valuation-sized inverse run is appended. -/
theorem cappedPair_of_binary_accepts {C H : ℕ} (clock : 2^H ≤ 2*C)
    (hit : VariablePrefixWallet.accepts C H = true) : CappedPair (fun C => C^2) C := by
  have arm {x : ℕ} (hx : x+1 ≤ 9*C) (ok : VariablePrefixWallet.arm C H x = true) :
      CappedPays C (C^2) x := by
    obtain ⟨i,hi,z,r,zpos,hr,eq,fee⟩ := (VariablePrefixWallet.arm_iff C H x).mp ok
    let y := VariablePrefixWallet.donor z
    let d := VariablePrefixWallet.depth z
    have paid : Paid C y := ⟨VariablePrefixWallet.donor_positive zpos,fee⟩
    have ysize : (2:ℕ)^d ≤ y+1 := by
      have ypos := paid.1
      change 0 < 2^d*VariablePrefixWallet.cofactor z-1 at ypos
      change 2^d ≤ (2^d*VariablePrefixWallet.cofactor z-1)+1
      have cof : 1 ≤ VariablePrefixWallet.cofactor z := by
        by_contra! h
        have zero : VariablePrefixWallet.cofactor z = 0 := by omega
        simp [zero] at ypos
      have mul := Nat.mul_le_mul_left (2^d) cof
      omega
    have length : (2:ℕ)^(r+d) ≤ 2*C*(y+1) := by
      rw [pow_add]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) hr).trans clock) ysize
    have meet : shortcutStep^[i] x = shortcutStep^[r+d] y := by
      rw [iterate_add_apply,show shortcutStep^[d] y=z from VariablePrefixWallet.donor_reaches z]
      exact eq.symm
    obtain ⟨a,b⟩ := square_prefixes clock hi hx length paid meet
    exact ⟨y,paid,i,r+d,a,b,meet⟩
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp hit
  have hpow : 0 < (2:ℕ)^H := Nat.pow_pos (by decide)
  exact ⟨arm (by omega) lo,arm (by omega) hi⟩

theorem cappedPair_of_size_accepts {C : ℕ} (pos : 0 < C)
    (hit : VariablePrefixWallet.accepts C C.size = true) : CappedPair (fun C => C^2) C := by
  apply cappedPair_of_binary_accepts _ hit
  cases h : C.size with
  | zero => have := Nat.size_pos.mpr pos; omega
  | succ j =>
    have le := Nat.lt_size.mp (show j < C.size by omega)
    rw [pow_succ]
    omega

#print axioms cappedPair_of_binary_accepts
#print axioms cappedPair_of_size_accepts

theorem stepOn_cappedPair (M : ℕ → ℕ) : OneFamilyResidual.StepOn (CappedPair M) := by
  intro P hp C _ hS pair below
  have label {x : ℕ} (h : CappedPays C (M C) x) : P x ↔ P 1 := by
    obtain ⟨y,⟨yp,yfee⟩,i,j,_,_,same⟩ := h
    have tied := OneFamilyComponentMinimum.joined_label hp ⟨i,j,same⟩
    have price : 196609*y ≤ OneFamilyChainEndToEnd.V C := by
      rw [show OneFamilyChainEndToEnd.V C = C from TriplingOneFamilySparseRequests.rank_at_sparse hS]
      exact yfee
    exact tied.trans (TriplingOneFamilySparseRequests.interval
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below yp price)
  exact (label pair.1).trans (label pair.2).symm

/-- Original quadratic band, with the parents paid by both capped ordinary
receipts removed. The receipt ceiling is a parameter. -/
def OrdinaryWalletResidual (M : ℕ → ℕ) (C : ℕ) : Prop :=
  ResidualBand C ∧ ¬ CappedPair M C

theorem collatz_iff_ordinaryWalletResidual (M : ℕ → ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn (OrdinaryWalletResidual M) :=
  OriginalSparsePaidUpper.collatz_iff_band_except (stepOn_cappedPair M)

theorem noDivergentOrbit_iff_ordinaryWalletResidual (M : ℕ → ℕ) :
    NoDivergentOrbit ↔ ∀ C, 0 < C → TriplingMersenneSupport.S C →
      OrdinaryWalletResidual M C → TriplingOneFamilySparseRequests.Q HasBoundedOrbit C := by
  rw [OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except (stepOn_cappedPair M)]
  unfold OrdinaryWalletResidual
  exact ⟨fun h C p s r => h C p s r.1 r.2,fun h C p s r miss => h C p s ⟨r,miss⟩⟩

#print axioms cappedMeet_iff_graph
#print axioms forwardBand_iff_at_meeting
#print axioms forward_of_donor_return
#print axioms donor_obstruction
#print axioms cappedPay_of_mate
#print axioms collatz_iff_ordinaryWalletResidual
#print axioms noDivergentOrbit_iff_ordinaryWalletResidual


private def prefixPeak (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => max x (prefixPeak (shortcutStep x) j)

private theorem within_of_peak {M x j : ℕ} (h : prefixPeak x j ≤ M) :
    Within M x j := by
  induction j generalizing x with
  | zero =>
    intro i hi
    simpa [show i = 0 by omega, prefixPeak] using h
  | succ j ih =>
    have bounds : x ≤ M ∧ prefixPeak (shortcutStep x) j ≤ M := max_le_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using bounds.1
    | succ i =>
      rw [iterate_succ_apply]
      exact ih bounds.2 i (by omega)

private theorem forward_of_search {C M x j : ℕ}
    (h : bandSearch C M shortcutStep j x = true) : forwardBand C M x = true := by
  obtain ⟨i,_,hi⟩ := (bandSearch_iff C M shortcutStep j x).mp h
  exact (forwardBand_iff ..).mpr ⟨i,hi⟩

private theorem cappedPay_of_forward {C M x : ℕ} (h : forwardBand C M x = true) :
    CappedPays C M x := by
  obtain ⟨i,hi,paid⟩ := (forwardBand_iff ..).mp h
  exact ⟨_,paid,i,0,hi,fun j hj => by simpa [show j = 0 by omega] using hi i le_rfl,rfl⟩

private theorem forward_miss_of_exit {C M x j : ℕ} (high : M < shortcutStep^[j] x)
    (unpaid : ∀ i < j, C < 196609 * shortcutStep^[i] x) :
    forwardBand C M x = false := by
  cases h : forwardBand C M x with
  | false => rfl
  | true =>
    obtain ⟨k,hk,_,fee⟩ := (forwardBand_iff ..).mp h
    by_cases early : k < j
    · exact ((not_lt_of_ge fee) (unpaid k early)).elim
    · exact ((not_lt_of_ge (hk j (by omega))) high).elim

private abbrev rowZeroParent : ℕ := 159832313212120392674224810

private abbrev linearCap (C : ℕ) : ℕ := 48*C-4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- A real sparse parent has both receipts at the same linear cap at which
its upper forward band fails. -/
theorem strict_at_linear_cap :
    TriplingMersenneSupport.S rowZeroParent ∧
    CappedPair linearCap rowZeroParent ∧
    forwardBand rowZeroParent (linearCap rowZeroParent) (9*rowZeroParent-1) = false := by
  refine ⟨TriplingMersenneSupport.sparse_of_row_zero _ (by decide) (by decide)
      (by decide +kernel), ⟨?_,?_⟩,?_⟩
  · exact cappedPay_of_forward (forward_of_search (j:=20) (by decide +kernel))
  · refine cappedPay_of_mate (z:=598695157674298242701074367) (i:=3) (j:=16)
      (by decide) (within_of_peak (by decide +kernel)) (within_of_peak (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · apply forward_miss_of_exit (j:=26) (by decide +kernel)
    have pre : ∀ i : Fin 26, rowZeroParent < 196609 * shortcutStep^[i.val] (9*rowZeroParent-1) := by
      decide +kernel
    exact fun i hi => pre ⟨i,hi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem given_parents_forward_in_square :
    bandPair 159832313212120392674224810 = true ∧
    bandPair 5363557847567627456219914 = true := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · exact forward_of_search (j:=20) (by decide +kernel)
  · exact forward_of_search (j:=200) (by decide +kernel)
  · exact forward_of_search (j:=97) (by decide +kernel)
  · exact forward_of_search (j:=151) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Both receipts use a nonzero maximal odd inverse run from an unpaid mate.
The upper prefix crosses the old square, within the larger receipt ceiling. -/
theorem excursion_inverse_receipts :
    CappedPair (fun C => 121*C^2) BandCeiling.bigParent := by
  constructor
  · refine cappedPay_of_mate (z:=10533806) (i:=167) (j:=0)
      (by decide) (within_of_peak (by decide +kernel)) (within_of_peak (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · refine cappedPay_of_mate (z:=5372336) (i:=443) (j:=4)
      (by decide) (within_of_peak (by decide +kernel)) (within_of_peak (by decide +kernel))
      (by decide +kernel) (by decide +kernel)

theorem strict_on_sparse_at_larger_cap :
    ∃ C, TriplingMersenneSupport.S C ∧ 196609 ≤ C ∧ ResidualBand C ∧
      ¬ OrdinaryWalletResidual (fun C => 121*C^2) C :=
  ⟨BandCeiling.bigParent,BandCeiling.big_sparse,by decide,BandCeiling.big_band,
    fun h => h.2 excursion_inverse_receipts⟩

#print axioms strict_at_linear_cap
#print axioms given_parents_forward_in_square
#print axioms excursion_inverse_receipts
#print axioms strict_on_sparse_at_larger_cap

end CollatzConjecture.TriplingOrdinaryWalletBand
