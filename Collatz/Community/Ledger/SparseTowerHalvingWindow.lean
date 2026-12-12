import Collatz.Community.Ledger.TowerSecondWindowSupport
import Collatz.Community.Ledger.OneFamilyTowerSlicePaid
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Ledger.ShortcutForkFirstContact

/-!
# Secondary halving windows on the sparse tower slice

At depth `d` write `243 k + 17 = 2^d w` and `B = 10 + 144 k`.
A funded secondary window halves `3^(d+2) w - 1` down to a positive
integer `a` with `196609 a ≤ B`. It settles the original rank comparison
at a sparse parent. For any fixed `d ≥ 77`, at most one funded parent can
escape the published full binary-length test. Its cofactor is in an explicit
interval and satisfies two coprime congruences. Every depth at least 130
has a funded parent of exact primary depth on the actual sparse set. The
comparison outside these halving windows is still open.
-/

namespace CollatzConjecture.SparseTowerHalvingWindow

/-- The binary price scale at primary depth `d`. -/
def scale (d : ℕ) : ℕ := (196609 * 3 ^ (d + 2)).log2 - d

theorem scale_bounds (d : ℕ) :
    2 ^ (d + scale d) ≤ 196609 * 3 ^ (d + 2) ∧
    196609 * 3 ^ (d + 2) < 2 ^ (d + scale d + 1) := by
  have h0 : (196609 * 3 ^ (d + 2) : ℕ) ≠ 0 := by positivity
  have hl : 2 ^ d ≤ 196609 * 3 ^ (d + 2) := by
    calc
      (2 : ℕ) ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
      _ ≤ 196609 * 3 ^ (d + 2) := by rw [pow_add]; omega
  have hd := (Nat.le_log2 h0).mpr hl
  have he : d + scale d = (196609 * 3 ^ (d + 2)).log2 := by unfold scale; omega
  rw [he]
  exact ⟨Nat.log2_self_le h0, (Nat.log2_lt h0).mp (by omega)⟩

/-- A secondary halving window ends at a positive label within the original price. -/
def Funded (d w B : ℕ) : Prop :=
  ∃ K a : ℕ, 0 < a ∧ 3 ^ (d + 2) * w = 1 + 2 ^ K * a ∧ 196609 * a ≤ B

private theorem truncated_window {d w B K a : ℕ}
    (hw : 0 < w) (shape : 27 * B + 2 = 16 * (2 ^ d * w))
    (ha : 0 < a) (halves : 3 ^ (d + 2) * w = 1 + 2 ^ K * a) (paid : 196609 * a ≤ B) :
    scale d ≤ K ∧ ∃ H y : ℕ, H ≤ scale d + 2 ∧ 0 < y ∧
      3 ^ (d + 2) * w = 1 + 2 ^ H * y ∧ 196609 * y ≤ B := by
  let X := 2 ^ d * w
  change 27 * B + 2 = 16 * X at shape
  have hBX : B < X := by omega
  have hXB : X ≤ 2 * B := by omega
  obtain ⟨lo, hi⟩ := scale_bounds d
  have low : 2 ^ (scale d) * X ≤ 196609 * (3 ^ (d + 2) * w) := by
    simpa only [X, pow_add, mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_right w lo
  have high : 196609 * (3 ^ (d + 2) * w) < 2 ^ (scale d + 1) * X := by
    rw [show d + scale d + 1 = (scale d + 1) + d by omega, pow_add 2 (scale d + 1) d] at hi
    simpa only [X, mul_assoc] using Nat.mul_lt_mul_of_pos_right hi hw
  constructor
  · by_contra! hk
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show K + 1 ≤ scale d by omega)
    have q := Nat.mul_le_mul_right X p
    have b := Nat.mul_le_mul_left (2 ^ K) paid
    have sc : 196609 ≤ 2 ^ K * (196609 * a) := by
      have aa : 1 ≤ 2 ^ K * a := Nat.mul_pos (by positivity) ha
      simpa only [mul_assoc, mul_left_comm, mul_comm, mul_one, one_mul] using Nat.mul_le_mul_left 196609 aa
    have lt := Nat.mul_lt_mul_of_pos_left hBX (show 0 < 2 ^ (K+1) by positivity)
    rw [halves] at low
    rw [pow_succ] at q lt
    nlinarith only [q, low, b, sc, lt]
  · by_cases hk : K ≤ scale d + 2
    · exact ⟨K, a, hk, ha, halves, paid⟩
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show scale d + 2 ≤ K by omega)
      let y := 2 ^ r * a
      have half : 3 ^ (d + 2) * w = 1 + 2 ^ (scale d + 2) * y := by
        rw [halves, hr, pow_add]; dsimp [y]; ring
      have ub := Nat.mul_le_mul_left (2 ^ (scale d + 1)) hXB
      have hi' : 196609 * (1 + 2 ^ (scale d + 2) * y) < 2 ^ (scale d + 2) * B := by
        rw [half] at high
        calc
          _ < _ := high
          _ ≤ _ := by convert ub using 1; ring
      have cost : 196609 * y ≤ B := by
        apply Nat.le_of_mul_le_mul_left (c := 2 ^ (scale d + 2)) _ (by positivity)
        nlinarith only [hi']
      exact ⟨_, y, le_rfl, Nat.mul_pos (by positivity) ha, half, cost⟩

private theorem residue_pair {d w k B : ℕ} (hw : 0 < w)
    (h : 243 * k + 17 = 2 ^ d * w) (hB : B = 10 + 144 * k) (pay : Funded d w B) :
    2 ^ d * w ≡ 17 [MOD 243] ∧ 3 ^ (d + 2) * w ≡ 1 [MOD 2 ^ scale d] := by
  obtain ⟨K, a, ha, half, cost⟩ := pay
  have shape : 27 * B + 2 = 16 * (2 ^ d * w) := by rw [← h, hB]; ring
  obtain ⟨bound, _⟩ := truncated_window hw shape ha half cost
  constructor
  · rw [← h]; change (243 * k + 17) % 243 = 17 % 243; omega
  · apply Nat.ModEq.of_dvd (pow_dvd_pow 2 bound)
    rw [half]; change (1 + 2 ^ K * a) % (2 ^ K) = 1 % (2 ^ K)
    exact Nat.add_mul_mod_self_left _ _ _

private theorem cofactor_eq {d w z : ℕ}
    (w3 : 2 ^ d * w ≡ 17 [MOD 243]) (z3 : 2 ^ d * z ≡ 17 [MOD 243])
    (w2 : 3 ^ (d + 2) * w ≡ 1 [MOD 2 ^ scale d])
    (z2 : 3 ^ (d + 2) * z ≡ 1 [MOD 2 ^ scale d])
    (wc : w < 54 * 2 ^ scale d) (zc : z < 54 * 2 ^ scale d) : w = z := by
  have c3 := ((by decide : Nat.Coprime 243 2).pow_right d).gcd_eq_one
  have c2 := (((by decide : Nat.Coprime 2 3).pow_left (scale d)).pow_right (d+2)).gcd_eq_one
  have a := Nat.ModEq.cancel_left_of_coprime c3 (w3.trans z3.symm)
  have b := Nat.ModEq.cancel_left_of_coprime c2 (w2.trans z2.symm)
  have combined := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 243 2).pow_right (scale d))).mp ⟨a, b⟩
  exact combined.eq_of_lt_of_lt (by omega) (by omega)

/-- The original sparse rank hypothesis pays both endpoints after the secondary halving run. -/
theorem funded_sparse_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d w k : ℕ} (hd : 77 ≤ d) (hw : 0 < w) (h : 243 * k + 17 = 2 ^ d * w)
    (hS : TriplingMersenneSupport.S (10 + 144 * k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144 * k))
    (pay : Funded d w (10 + 144 * k)) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨K, a, ha, half, cost⟩ := pay
  have key := OneFamilyTowerSlicePaid.tower_slice_sparse hp 37 e w k (by decide) hw h hS below
  apply key.mpr
  have heq : 3 ^ (5 + 2 * 37 + e) * w - 1 = 2 ^ K * a := by
    rw [show 5 + 2 * 37 + e = 77 + e + 2 by omega, half]; omega
  have ht := TrivialCycleLadder.label_iterate hp K (2 ^ K * a)
  rw [heq]
  rw [shortcutFork_halvings] at ht
  exact ht.trans (OneFamilyStepBridge.labels_of_sparse_below hp hS below ha cost)

private theorem forward_pair {k : ℕ}
    (lo : ResistantTwoBlockNative.forwardCheck (10 + 144*k) (10 + 144*k) = true)
    (hi : ResistantTwoBlockNative.forwardCheck (10 + 144*k) (9*(10 + 144*k)-1) = true) :
    TriplingFullHorizonResidual.test4 k = true := by
  unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
  simp only [lo, hi, Bool.true_or, Bool.and_self]

private theorem accepted_of_clock {d w k H y : ℕ} (hd : 77 ≤ d) (hw : 0 < w)
    (h : 243 * k + 17 = 2 ^ d * w) (hy : 0 < y)
    (half : 3 ^ (d + 2) * w = 1 + 2 ^ H * y) (cost : 196609 * y ≤ 10 + 144 * k)
    (clock : d + 4 + H ≤ (10 + 144*k).log2 + 1) :
    TriplingFullHorizonResidual.test4 k = true := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  apply forward_pair
  · apply (ResistantTwoBlockNative.forwardCheck_true ..).mpr
    refine ⟨81, by omega, ?_⟩
    rw [show 81 = 7 + 2 * 37 by decide, TriplingProfile214TowerSlice.parent_exit 37 e w k h]
    exact ⟨by positivity, OneFamilyTowerSlicePaid.paid_of_height 37 e w k (by decide) hw h⟩
  · apply (ResistantTwoBlockNative.forwardCheck_true ..).mpr
    refine ⟨77 + e + 4 + H, clock, ?_⟩
    have ix : 77 + e + 4 + H = H + (7 + 2 * 37 + e) := by omega
    have bx : 9 * (10 + 144*k) - 1 = 89 + 1296 * k := by omega
    have ht : shortcutStep^[77 + e + 4 + H] (9 * (10 + 144*k) - 1) = y := by
      rw [ix, Function.iterate_add_apply, bx, TriplingProfile214TowerSlice.child_exit 37 e w k h,
        show 5 + 2 * 37 + e = 77 + e + 2 by omega, half,
        show 1 + 2 ^ H * y - 1 = 2 ^ H * y by omega, shortcutFork_halvings]
    rw [ht]
    exact ⟨hy, cost⟩

/-- Every funded window outside the old two-sided test lies below this explicit cofactor bound
and satisfies two coprime congruences. The statement applies before imposing sparse membership. -/
theorem necessary_on_residual {d w k : ℕ} (hd : 77 ≤ d) (hw : 0 < w)
    (h : 243 * k + 17 = 2 ^ d * w) (pay : Funded d w (10 + 144*k))
    (miss : TriplingFullHorizonResidual.Residual4 (10 + 144*k)) :
    w < 54 * 2 ^ scale d ∧ 2 ^ d * w ≡ 17 [MOD 243] ∧
      3 ^ (d + 2) * w ≡ 1 [MOD 2 ^ scale d] := by
  refine ⟨?_, residue_pair hw h rfl pay⟩
  let B := 10 + 144*k
  have shape : 27 * B + 2 = 16 * (2 ^ d * w) := by rw [← h]; dsimp [B]; ring
  obtain ⟨K, a, ha, half, cost⟩ := pay
  obtain ⟨_, H, y, Hcap, hy, hyhalf, hycost⟩ := truncated_window hw shape ha half cost
  have short : B.log2 + 1 < d + 4 + H := by
    by_contra! fits
    have ok := accepted_of_clock hd hw h hy hyhalf hycost fits
    unfold TriplingFullHorizonResidual.Residual4 at miss
    rw [show (10 + 144*k)/144 = k by omega, ok] at miss
    contradiction
  have cap := (Nat.log2_lt (show B ≠ 0 by dsimp [B]; omega)).mp
    (show B.log2 < d + (scale d + 5) by omega)
  rw [pow_add, pow_add, show (2 : ℕ)^5 = 32 by decide] at cap
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ d)
  have p : 0 < 2 ^ d := by positivity
  have cap' : B + 1 ≤ 2 ^ d * (2 ^ scale d * 32) := cap
  nlinarith only [shape, cap', p]

/-- At fixed depth all funded parents that escape the published full-horizon test coincide.
In particular this holds after restricting to the project's original sparse callback. -/
theorem unique_funded_residual {d w z k l : ℕ} (hd : 77 ≤ d) (hw : 0 < w) (hz : 0 < z)
    (wh : 243 * k + 17 = 2 ^ d * w) (zh : 243 * l + 17 = 2 ^ d * z)
    (wp : Funded d w (10 + 144*k)) (zp : Funded d z (10 + 144*l))
    (wr : TriplingFullHorizonResidual.Residual4 (10 + 144*k))
    (zr : TriplingFullHorizonResidual.Residual4 (10 + 144*l)) : w = z ∧ k = l := by
  obtain ⟨wc, w3, w2⟩ := necessary_on_residual hd hw wh wp wr
  obtain ⟨zc, z3, z2⟩ := necessary_on_residual hd hz zh zp zr
  have e := cofactor_eq w3 z3 w2 z2 wc zc
  exact ⟨e, by rw [e] at wh; omega⟩

private theorem scale_large {d : ℕ} (hd : 130 ≤ d) : 64 ≤ scale d := by
  have lo : 2 ^ (d + 64) ≤ 196609 * 3 ^ (d + 2) := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 130 + v + 64 = 194 + v by omega, show 130 + v + 2 = 132 + v by omega,
      pow_add, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) v)
  have h := (Nat.le_log2 (show (196609*3^(d+2) : ℕ) ≠ 0 by positivity)).mpr lo
  unfold scale
  omega

/-- On the remaining funded candidates, membership in the actual 18,822-request sparse set
is automatic from depth 130 onwards. -/
theorem residual_funded_sparse {d w k : ℕ} (hd : 130 ≤ d) (hw : 0 < w)
    (h : 243*k+17 = 2^d*w) (pay : Funded d w (10+144*k))
    (miss : TriplingFullHorizonResidual.Residual4 (10+144*k)) :
    TriplingMersenneSupport.S (10+144*k) := by
  obtain ⟨small, _, phase⟩ := necessary_on_residual (by omega) hw h pay miss
  have lo := (scale_bounds d).1
  exact TowerSecondWindowSupport.short_second_window_sparse hd (scale_large hd) hw (by omega)
    (by omega) h phase

private theorem funded_of_phase {d k w : ℕ} (hw : 0 < w) (h : 243*k+17 = 2^d*w)
    (phase : 3 ^ (d+2) * w ≡ 1 [MOD 2 ^ (scale d + 2)]) : Funded d w (10+144*k) := by
  let q := 2 ^ (scale d + 2)
  have q1 : 1 < q := Nat.one_lt_pow (by omega) (by decide)
  let n := 3 ^ (d+2) * w
  have nr : n % q = 1 := Eq.trans (show n % q = 1 % q from phase) (Nat.mod_eq_of_lt q1)
  have form : n = 1 + q * (n / q) := by rw [← nr, Nat.mod_add_div]
  have np : 1 < n :=
    (Nat.one_lt_pow (by omega) (by decide : 1 < 3)).trans_le (Nat.le_mul_of_pos_right _ hw)
  have ap : 0 < n/q := by by_contra! z; rw [Nat.eq_zero_of_le_zero z, Nat.mul_zero] at form; omega
  refine ⟨scale d+2, n/q, ap, form, ?_⟩
  have shape : 27 * (10+144*k) + 2 = 16*(2^d*w) := by rw [← h]; ring
  have xcap : 2^d*w ≤ 2*(10+144*k) := by omega
  have upper := (scale_bounds d).2
  rw [show d + scale d + 1 = (scale d + 1) + d by omega, pow_add 2 (scale d + 1) d] at upper
  have u : 196609 * n < 2 ^ (scale d+1)*(2^d*w) := by
    simpa only [n, mul_assoc] using Nat.mul_lt_mul_of_pos_right upper hw
  have top : 196609*n < q*(10+144*k) := calc
    _ < _ := u
    _ ≤ 2 ^ (scale d+1)*(2*(10+144*k)) := Nat.mul_le_mul_left _ xcap
    _ = _ := by dsimp [q]; rw [show scale d + 2 = (scale d+1)+1 by omega, pow_succ]; ring
  have useform := congrArg (fun t : ℕ => 196609*t) form
  apply Nat.le_of_mul_le_mul_left (c:=q) _ (by omega)
  nlinarith only [top, useform]

/-- Every primary depth from 130 has an actual funded sparse parent. The cofactor is in
the first joint congruence period at the sufficient secondary depth `scale d + 2`. -/
theorem funded_sparse_every_depth {d : ℕ} (hd : 130 ≤ d) :
    ∃ k w : ℕ, 0 < w ∧ Odd w ∧ w < 243 * 2 ^ (scale d+2) ∧ 243*k+17=2^d*w ∧
      3^(d+2)*w ≡ 1 [MOD 2^(scale d+2)] ∧
      TriplingMersenneSupport.S (10+144*k) ∧ Funded d w (10+144*k) := by
  have hl := scale_large hd
  have low := (scale_bounds d).1
  have limit : 2^(d+(scale d+2)) ≤ 8*196609*3^(d+2) := by
    rw [show d+(scale d+2) = (d+scale d)+2 by omega, pow_add, show (2:ℕ)^2=4 by decide]
    omega
  obtain ⟨k,w,hw,cap,h,ph,hit⟩ :=
    TowerSecondWindowSupport.short_second_window_exists hd (by omega) limit
  have p2 : (3^(d+2)*w) % 2 = 1 % 2 :=
    ph.of_dvd (dvd_pow_self 2 (by omega : scale d + 2 ≠ 0))
  have odd : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra no
    have ev : w % 2 = 0 := by omega
    rw [Nat.mul_mod, ev] at p2
    simp at p2
  exact ⟨k,w,hw,odd,cap,h,ph,hit,funded_of_phase hw h ph⟩

/-- A funded window at a parent of the original sparse row. -/
def HasFundedWindow (B : ℕ) : Prop :=
  ∃ d k w : ℕ, 77 ≤ d ∧ 0 < w ∧ B = 10+144*k ∧ 243*k+17=2^d*w ∧ Funded d w B

/-- The Collatz target after removing all the funded windows from the full-horizon residual. -/
theorem collatz_iff_remaining : (∀ n, 0 < n → ReachesOne n) ↔
    OneFamilyResidual.StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ¬ HasFundedWindow B) := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp B hB hS outside below
  by_cases miss : TriplingFullHorizonResidual.Residual4 B
  · have funded : HasFundedWindow B := by by_contra no; exact outside ⟨miss, no⟩
    obtain ⟨d,k,w,hd,hw,rfl,h,pay⟩ := funded
    exact funded_sparse_step hp hd hw h hS below pay
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B hB hS miss below

end CollatzConjecture.SparseTowerHalvingWindow
