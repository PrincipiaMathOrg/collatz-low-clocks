import Collatz.Community.Ledger.TriplingBandCapacity
import Collatz.Community.Ledger.HardSquareReceiptFamily
import Collatz.Community.Ledger.HardSquareOrbitReceipt

namespace CollatzConjecture.TriplingSquareCoversR4

open Function TriplingOrbitComponentResidual
open OriginalFinitePathCompleteness (Path)

private theorem step_bounds (x : ℕ) : x ≤ 2 * shortcutStep x ∧ shortcutStep x ≤ 2 * x := by
  rw [shortcutStep]
  split
  next e => rw [Nat.even_iff] at e; omega
  next e => by_cases p : 0 < x <;> omega

private theorem iterate_bounds (x j : ℕ) :
    x ≤ 2 ^ j * shortcutStep^[j] x ∧ shortcutStep^[j] x ≤ 2 ^ j * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', pow_succ]
    constructor
    · rw [mul_assoc]
      exact ih.1.trans (Nat.mul_le_mul_left _ (step_bounds _).1)
    · calc
        _ ≤ 2 * shortcutStep^[j] x := (step_bounds _).2
        _ ≤ 2 * (2 ^ j * x) := Nat.mul_le_mul_left 2 ih.2
        _ = 2 ^ j * 2 * x := by ring

private theorem prefix_le_of_end_le (x i j : ℕ) (h : i ≤ j) :
    shortcutStep^[i] x ≤ 2 ^ (j-i) * shortcutStep^[j] x := by
  have b := (iterate_bounds (shortcutStep^[i] x) (j-i)).1
  rwa [← iterate_add_apply, Nat.sub_add_cancel h] at b

private theorem prefix_path {B M x : ℕ} (pos : 0 < x) (j : ℕ)
    (cap : ∀ i ≤ j, shortcutStep^[i] x ≤ M) : Path B M x (shortcutStep^[j] x) := by
  induction j with
  | zero => exact .refl x pos (cap 0 le_rfl)
  | succ j ih =>
    have before := ih (fun i hi => cap i (by omega))
    have endpos : 0 < shortcutStep^[j] x := by
      by_contra! z
      have bad : shortcutStep^[j] x = 0 := by omega
      have h := (iterate_bounds x j).1
      rw [bad, mul_zero] at h
      omega
    have after : shortcutStep (shortcutStep^[j] x) ≤ M := by
      simpa only [iterate_succ_apply'] using cap (j+1) le_rfl
    rw [iterate_succ_apply']
    exact before.trans (.ordinary _ endpos (cap j (by omega)) after)

private theorem paid_size_bound {B y j : ℕ} (pos : 0 < y) (fee : 196609*y ≤ B)
    (time : j ≤ B.log2+1) : 2^j*y ≤ B^2 := by
  have bp : 0 < B := by omega
  have dy : 2^j ≤ 2*B := calc
    _ ≤ 2^(B.log2+1) := Nat.pow_le_pow_right (by decide) time
    _ ≤ 2*B := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.log2_self_le bp.ne')
  calc
    _ ≤ (2*B)*y := Nat.mul_le_mul_right y dy
    _ = B*(2*y) := by ring
    _ ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul_left B (by omega)

private theorem path_of_forward {B x : ℕ} (pos : 0 < x)
    (hit : ResistantTwoBlockNative.forwardCheck B x = true) : Path B (B^2) 1 x := by
  obtain ⟨j,time,yp,fee⟩ := (ResistantTwoBlockNative.forwardCheck_true ..).mp hit
  have cap (i : ℕ) (hi : i ≤ j) : shortcutStep^[i] x ≤ B^2 :=
    (prefix_le_of_end_le x i j hi).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (Nat.sub_le j i))).trans
      (paid_size_bound yp fee time))
  have one : 1 ≤ B^2 := yp.trans_le (cap j le_rfl)
  exact (Path.wallet _ yp fee one (cap j le_rfl)).trans (prefix_path pos j cap).symm

private theorem path_of_search {B x t : ℕ} (time : t ≤ B.log2+1)
    (hit : TriplingShortAncestorResidual.search B t x = true) : Path B (B^2) 1 x := by
  obtain ⟨y,j,yp,fee,hj,eq⟩ := (TriplingShortAncestorResidual.search_iff ..).mp hit
  have cap (i : ℕ) (hi : i ≤ j) : shortcutStep^[i] y ≤ B^2 :=
    (iterate_bounds y i).2.trans (paid_size_bound yp fee (hi.trans (hj.trans time)))
  have yc : y ≤ B^2 := cap 0 (Nat.zero_le _)
  exact (Path.wallet _ yp fee (yp.trans_le yc) yc).trans (eq ▸ prefix_path yp j cap)

open private halves from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual

private theorem path_of_bank {B Z : ℕ} (lo : B ≤ Z) (hi : Z ≤ 9*B)
    (hit : TriplingExactWordDecision.bank B Z = true) : Path B (B^2) 1 Z := by
  obtain ⟨d,h,u,y,up,yp,dy,ter,fee⟩ := (TriplingExactWordDecision.bank_iff lo).mp hit
  have dh := (TriplingExactWordDecision.bounds lo up yp dy ter fee).1
  have pow_le : 2^h ≤ y+1 := by
    rw [dy]
    exact Nat.le_mul_of_pos_right _ up
  have arrives : shortcutStep^[d+h] y = Z := by
    have run := (ResistantTwoBlockNative.Price.odd_run_exact h u up).2
    rw [show 2^h*u-1=y by omega, ter, Nat.add_sub_cancel] at run
    rw [iterate_add_apply, run, halves]
  have db : 9*(y+1) ≤ B := by omega
  have enough : (y+1)*(9*B) ≤ B^2 := by
    rw [pow_two, ←mul_assoc, mul_comm (y+1) 9]
    exact Nat.mul_le_mul_right B db
  have cap (i : ℕ) (i_le : i ≤ d+h) : shortcutStep^[i] y ≤ B^2 := by
    by_cases small : i ≤ h
    · exact (iterate_bounds y i).2.trans ((Nat.mul_le_mul
        ((Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) small).trans pow_le)
        (by omega : y ≤ 9*B)).trans enough)
    · have p := prefix_le_of_end_le y i (d+h) i_le
      rw [arrives] at p
      exact p.trans ((Nat.mul_le_mul
        ((Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (by omega : d+h-i ≤ h)).trans pow_le)
        hi).trans enough)
  have yc : y ≤ B^2 := cap 0 (Nat.zero_le _)
  exact (Path.wallet _ yp fee (yp.trans_le yc) yc).trans (arrives ▸ prefix_path yp _ cap)

/-- Every acceptance in the full-horizon test already gives a path at the square. -/
theorem join_of_not_residual4 {B : ℕ} (phase : B % 144 = 10)
    (outside : ¬ TriplingFullHorizonResidual.Residual4 B) : Join B (B^2) := by
  obtain ⟨k,rfl⟩ : ∃ k, B=10+144*k := ⟨B/144,by omega⟩
  let B := 10+144*k
  have bp : 0 < B := by dsimp [B]; omega
  have up : 0 < upper B := by dsimp [upper, B]; omega
  have index : B/144=k := by dsimp [B]; omega
  have hit : TriplingFullHorizonResidual.test4 k = true := by
    change ¬ TriplingFullHorizonResidual.test4 (B/144) = false at outside
    rw [index] at outside
    cases e : TriplingFullHorizonResidual.test4 k with
    | false => exact False.elim (outside e)
    | true => rfl
  have both {t : ℕ} (time : t ≤ B.log2+1)
      (a : TriplingShortAncestorResidual.search B t B=true)
      (b : TriplingShortAncestorResidual.search B t (upper B)=true) :
      Join B (B^2) :=
    (TriplingBandCapacity.join_iff_path ..).mpr
      ((path_of_search time a).symm.trans (path_of_search time b))
  rcases Bool.or_eq_true_iff.mp hit with old | full
  · rcases Bool.or_eq_true_iff.mp old with ext | pair
    · rcases Bool.or_eq_true_iff.mp ext with bank | extra
      · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp bank
        have l : Path B (B^2) 1 B := (Bool.or_eq_true_iff.mp lo).elim
          (path_of_forward bp) (path_of_bank le_rfl (by omega))
        have r : Path B (B^2) 1 (upper B) := by
          rcases Bool.or_eq_true_iff.mp hi with fw | bw
          · exact path_of_forward up fw
          · have via := path_of_bank (Z:=6*B-1) (by omega) (by omega) bw
            have wallet : 196609 ≤ B := by
              obtain ⟨_,_,_,y,_,yp,_,_,fee⟩ :=
                (TriplingExactWordDecision.bank_iff (show B≤6*B-1 by omega)).mp bw
              exact (by simpa using Nat.mul_le_mul_left 196609 yp : 196609 ≤ 196609*y).trans fee
            have cap : 9*B ≤ B^2 := by
              rw [pow_two]
              exact Nat.mul_le_mul_right B (by omega)
            have step : shortcutStep (6*B-1)=upper B := by
              rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
              change (3*(6*B-1)+1)/2=9*B-1
              omega
            have cap6 : 6*B-1 ≤ B^2 := (by omega : 6*B-1 ≤ 9*B).trans cap
            have cap9 : upper B ≤ B^2 := (Nat.sub_le (9*B) 1).trans cap
            have last : Path B (B^2) (6*B-1) (shortcutStep (6*B-1)) :=
              .ordinary _ (by omega) cap6 (by simpa only [step] using cap9)
            exact via.trans (by simpa only [step] using last)
        exact (TriplingBandCapacity.join_iff_path ..).mpr (l.symm.trans r)
      · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp extra
        have search : TriplingShortAncestorResidual.search B (B.log2+1) (upper B)=true :=
          (TriplingShortAncestorResidual.reverse_search_eq ..).trans hi
        exact (TriplingBandCapacity.join_iff_path ..).mpr
          ((path_of_forward bp lo).symm.trans (path_of_search le_rfl search))
    · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp pair
      exact both (min_le_left ..) lo hi
  · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp full
    exact both le_rfl lo hi

theorem residual_iff_no_square_join {B : ℕ} (phase : B % 144=10) :
    ResidualOrbitComponents B ↔ ¬ Join B (B^2) :=
  ⟨And.right, fun h => ⟨by
    by_contra r
    exact h (join_of_not_residual4 phase r), h⟩⟩

#print axioms join_of_not_residual4
#print axioms residual_iff_no_square_join

end CollatzConjecture.TriplingSquareCoversR4

namespace CollatzConjecture.TriplingSquareCoversR4

open Function TriplingOrbitComponentResidual
open OriginalFinitePathCompleteness (Path)
open HardSquareReceiptFamily FullHorizonOccupancy TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S)
open private halves from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual

abbrev param (t : ℕ) : ℕ := 195858442368754417607 + 1092955779869348265984 * t

private theorem lower_clock (s : ℕ) :
    shortcutStep^[4] (parentAt s) = 13529 + 6561*s := by
  unfold parentAt
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^4 ∣ 34992)]
  rfl

/-- A wallet path at the old rank for every point in this simultaneous binary and ternary class. -/
theorem join_on_crt (t : ℕ) : Join (parentAt (param t)) (parentAt (param t)^2) := by
  let s := param t
  let C := parentAt s
  let low := 19607959600546230071 + 109418989131512359209*t
  let q := 1539322304 + 8589934592*t
  let seed := 2^34*q-1
  have large : 2^34 ≤ C := by
    change 17179869184 ≤ 72154+34992*(195858442368754417607+1092955779869348265984*t)
    omega
  have paid_l : 196609*low ≤ C := by dsimp only [low,C,s,param,parentAt]; omega
  have paid_h : 196609*seed ≤ C := by
    change 196609*(17179869184*(1539322304+8589934592*t)-1) ≤
      72154+34992*(195858442368754417607+1092955779869348265984*t)
    omega
  have block : shortcutStep^[4] C = 2^16*low := by
    rw [lower_clock]
    change 13529+6561*(195858442368754417607+1092955779869348265984*t) =
      65536*(19607959600546230071+109418989131512359209*t)
    omega
  have y_eq : 3^34*q-1=small s := by
    change 16677181699666569*(1539322304+8589934592*t)-1 =
      270271+131072*(195858442368754417607+1092955779869348265984*t)
    omega
  have hy : shortcutStep^[34] seed = small s := by
    exact (ResistantTwoBlockNative.Price.odd_run_exact 34 q (by dsimp [q]; omega)).2.trans y_eq
  have square {a : ℕ} (h : a ≤ 2^34*C) : a ≤ C^2 := by
    rw [pow_two]
    exact h.trans (Nat.mul_le_mul_right C large)
  have time_cap {x i : ℕ} (x_le : x ≤ C) (i_le : i ≤ 34) :
      shortcutStep^[i] x ≤ C^2 :=
    square ((iterate_bounds x i).2.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) i_le) x_le))
  have one : 1 ≤ C^2 := by
    change 0 < C^2
    positivity
  have lo_pos : 0 < low := by dsimp [low]; omega
  have se_pos : 0 < seed := by
    change 0 < 17179869184*(1539322304+8589934592*t)-1
    omega
  have low_path : Path C (C^2) C low := by
    have p : Path C (C^2) C (shortcutStep^[4] C) :=
      prefix_path (by positivity) 4 (fun _ hi => time_cap le_rfl (by omega))
    rw [block] at p
    have hstart : 2^16*low ≤ C := by omega
    have next : Path C (C^2) (2^16*low) (shortcutStep^[16] (2^16*low)) :=
      prefix_path (by positivity) 16 (fun _ hi => time_cap hstart (by omega))
    rw [halves] at next
    exact p.trans next
  have to_y : Path C (C^2) seed (small s) := by
    rw [←hy]
    exact prefix_path se_pos 34 (fun _ hi => time_cap (by omega) hi)
  have cap : 48*C-4 ≤ C^2 := square ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right C (by decide)))
  obtain ⟨u_cap, y_cap⟩ := (receipt_fits_iff s (C^2)).mpr cap
  have to_right : Path C (C^2) (small s) (upper C) := by
    have a : Path C (C^2) (small s) (common s) := by
      rw [← (clocks s).2.1]
      exact prefix_path (by unfold small; omega) 16 y_cap
    have b : Path C (C^2) (upper C) (common s) := by
      rw [← (clocks s).1]
      exact prefix_path (by change 0 < 9*(72154+34992*s)-1; omega) 3 u_cap
    exact a.trans b.symm
  apply (TriplingBandCapacity.join_iff_path C (C^2)).mpr
  have left : Path C (C^2) C 1 :=
    low_path.trans (Path.wallet _ lo_pos paid_l one (by
      exact square (by
        have := Nat.le_mul_of_pos_left C (by decide : 0 < (2:ℕ)^34)
        omega))).symm
  have right : Path C (C^2) 1 seed :=
    Path.wallet _ se_pos paid_h one (by
      exact square (by
        have := Nat.le_mul_of_pos_left C (by decide : 0 < (2:ℕ)^34)
        omega))
  exact left.trans (right.trans (to_y.trans to_right))

private abbrev baseSource : ℕ := 27413914461469818323905191
private abbrev sourcePeriod : ℕ := 152978834596752938093248512

/-- Live sources that already join in the old graph are cofinal on the specified progression. -/
theorem cofinal_old_join (K : ℕ) : ∃ s > K,
    drops (origin s) (origin s).size (origin s)=false ∧
      S (parentAt s) ∧ Join (parentAt s) (parentAt s^2) := by
  have facts : ∀ i : Fin 23, 2 ^ i.val ≤ shortcutSlope i.val baseSource := by decide +kernel
  have pre : ∀ i ≤ sourcePeriod.factorization 2, 2^i ≤ shortcutSlope i baseSource := by
    rw [show sourcePeriod.factorization 2=22 by decide +kernel]
    intro i hi
    exact facts ⟨i,by omega⟩
  obtain ⟨n,far,phase,alive⟩ :=
    (progression_iff baseSource sourcePeriod (by decide)).mpr pre (baseSource+sourcePeriod*K)
  let t := (n-baseSource)/sourcePeriod
  have lower : baseSource ≤ n := (Nat.le_add_right _ _).trans far.le
  have prod := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' lower).mp phase.symm)
  have eq : n = origin (param t) := by
    dsimp only [origin,param,t,baseSource,sourcePeriod] at lower prod ⊢
    omega
  have large : K < param t := by
    rw [eq] at far
    dsimp only [origin,param,baseSource,sourcePeriod] at far ⊢
    omega
  rw [eq] at alive
  have size : (origin (param t)).size = (origin (param t)).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le alive.1.ne'))
  have stays : drops (origin (param t)) (origin (param t)).size (origin (param t))=false := by
    rw [size]
    exact (live_iff_drops alive.1).mp alive
  have coordinates := paper_coordinates (param t)
  refine ⟨param t,large,stays,TriplingMersenneSupport.sparse_of_row_zero _ ?_ ?_ ?_,join_on_crt t⟩
  · unfold parentAt
    omega
  · unfold parentAt
    omega
  · rwa [coordinates.2.2] at stays

/-- Keep the old marked strip sources except the ones with the exact affine receipt. -/
def Remaining (n : ℕ) : Prop :=
  OrbitStripSources.PricedSource TriplingMersenneSupport.paperRequests n ∧
    ∀ s, n ≠ origin s

theorem step_iff_remaining : OneFamilyChainEndToEnd.StepOnS ↔
    ∀ n, Remaining n → OneFamilyComponentMinimum.HasSmaller n := by
  rw [OrbitStripSources.paper_step_iff_strip]
  constructor
  · exact fun all n hit => all n hit.1
  · intro rest n hit
    by_cases paid : ∃ s, n=origin s
    · obtain ⟨s,rfl⟩ := paid
      exact smaller_source s
    · exact rest n ⟨hit, fun s h => paid ⟨s,h⟩⟩

theorem strict_at_288615 :
    OrbitStripSources.PricedSource TriplingMersenneSupport.paperRequests 288615 ∧
    ¬ Remaining 288615 :=
  ⟨(OrbitStripSources.first_row_iff 500).mpr
    ⟨HardSquareOrbitReceipt.live, HardSquareOrbitReceipt.physical_residual.2, by decide⟩,
    fun hit => hit.2 0 rfl⟩

#print axioms join_on_crt
#print axioms cofinal_old_join
#print axioms step_iff_remaining
#print axioms strict_at_288615

end CollatzConjecture.TriplingSquareCoversR4
