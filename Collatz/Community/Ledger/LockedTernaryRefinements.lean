import Collatz.Community.Ledger.LockedTernaryCore
import Collatz.Community.Ledger.Ray40IntervalOriginalCore

namespace CollatzConjecture.LockedTernaryWallet
open LockedTernaryCore (buyer firstCore secondCore OrdinaryInterval)
open Ray40IntervalCorePrice (old A row_fee coefficient_pos)
open Row314CostedPointed (K)
open Row314CommonRank (Below)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option exponentiation.threshold 50000
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra

private theorem physical (q : ℕ) : buyer q ≤ old (buyer q) := by
  classical
  by_cases marked : Mark (buyer q)
  · exact (show old (buyer q)=buyer q from Row314CostlyTerminalLift.at_discount marked).ge
  have oldPrice : old (buyer q) =
      K*ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high) (buyer q) :=
    Row314CostlyTerminalLift.at_retained marked
  have live : ThreeRow224Price.Live (buyer q) := Original54HeightOneRank.live q
  have row : buyer q%288=82 := by unfold buyer; omega
  have stockPrice := ThreeRow314Price.at_open314 (L:=scale) (price:=fee)
    (multiplier:=Row314TariffBottom.ceiling Row314FootRank.high) live row
  have fee_pos : 0<fee (buyer q) :=
    Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade (buyer q)
  calc
    buyer q ≤ fee (buyer q)*buyer q := Nat.le_mul_of_pos_left _ fee_pos
    _ ≤ K*(fee (buyer q)*buyer q) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    _ = old (buyer q) := by rw [oldPrice,stockPrice]

private theorem of_interval {q : ℕ} {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (fit : OrdinaryInterval (K*A*196609) q)
    (below : Below old P (buyer q)) : Q P (buyer q) := by
  obtain ⟨a,b,lo,hi,ap,bp,room⟩ := fit
  have fits : K*A*(196609*max a b) ≤ old (buyer q) := by
    rw [←Nat.mul_assoc]
    exact room.trans (physical q)
  have bridge := EvenCoverCert.invariant_below_of_low0 inv (max a b) (fun j address =>
    below _ (by omega) (by omega) (by
      rw [row_fee]
      exact (Nat.mul_lt_mul_of_pos_left address coefficient_pos).trans_le fits))
  exact (meet_labels inv lo).trans ((bridge a ap (le_max_left _ _)).trans
    ((bridge b bp (le_max_right _ _)).symm.trans (meet_labels inv hi).symm))

/-- The actual original wallet funds the first branch already at depth 3653. -/
theorem pay_first {q : ℕ} {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (hit : 3^3653∣firstCore q) (below : Below old P (buyer q)) : Q P (buyer q) :=
  of_interval inv (LockedTernaryCore.first_interval (by decide) (by decide +kernel) hit) below

/-- The actual original wallet funds the second branch already at depth 3655. -/
theorem pay_second {q : ℕ} {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (hit : 3^3655∣secondCore q) (below : Below old P (buyer q)) : Q P (buyer q) :=
  of_interval inv (LockedTernaryCore.second_interval (by decide) (by decide +kernel) hit) below

#print axioms pay_first
#print axioms pay_second
end CollatzConjecture.LockedTernaryWallet

namespace CollatzConjecture.LockedTernaryCongruences
open LockedTernaryCore (firstCore secondCore)

set_option exponentiation.threshold 50000

private theorem soluble {s d m : ℕ} (cop : Nat.Coprime s m) (mp : 0 < m) :
    ∃ z : ℕ, m∣d+s*z := by
  letI : NeZero m := ⟨Nat.ne_of_gt mp⟩
  let unit := ZMod.unitOfCoprime s cop
  let solution : ZMod m := (-(d : ZMod m)) * ((unit⁻¹ : (ZMod m)ˣ) : ZMod m)
  refine ⟨solution.val,?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have unity : (s : ZMod m) * ((unit⁻¹ : (ZMod m)ˣ) : ZMod m)=1 := by
    rw [←ZMod.coe_unitOfCoprime s cop]
    exact Units.mul_inv unit
  unfold solution
  calc
    _ = (d : ZMod m) + (-(d : ZMod m)) * ((s : ZMod m) * ((unit⁻¹ : (ZMod m)ˣ) : ZMod m)) := by ring
    _ = 0 := by rw [unity,mul_one,add_neg_cancel]

/-- The ternary condition is compatible with every residue of every dyadic depth. -/
private theorem synchronize {s d r : ℕ} (cop : Nat.Coprime s 3) (n residue : ℕ) :
    ∃ q₀, ∀ t, let q := q₀+2^(3*n)*3^r*t
      q ≡ residue [MOD 2^(3*n)] ∧ 3^r∣d+s*q := by
  let N := 2^(3*n)
  let M := 3^r
  obtain ⟨z,hz⟩ : ∃ z : ℕ, M∣d+s*z := soluble (cop.pow_right _) (Nat.pow_pos (by decide))
  have coprime : Nat.Coprime N M := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let root := Nat.chineseRemainder coprime residue z
  refine ⟨root.val,fun t => ?_⟩
  change Nat.ModEq N (root.val+N*M*t) residue ∧ M∣d+s*(root.val+N*M*t)
  have p : Nat.ModEq N (root.val+N*M*t) root.val := by
    unfold Nat.ModEq
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have q : Nat.ModEq M (root.val+N*M*t) root.val := by
    unfold Nat.ModEq
    rw [show N*M*t=M*(N*t) by ring,Nat.add_mul_mod_self_left]
  have moved : Nat.ModEq M (root.val+N*M*t) z := q.trans root.prop.2
  exact ⟨p.trans root.prop.1, Nat.modEq_zero_iff_dvd.mp
    (((Nat.ModEq.refl d).add (moved.mul_left s)).trans hz.modEq_zero_nat)⟩

theorem first_every_dyadic (n residue : ℕ) :
    ∃ q₀, ∀ t, let q := q₀+2^(3*n)*3^7043*t
      q ≡ residue [MOD 2^(3*n)] ∧ 3^7043∣firstCore q :=
  synchronize (by decide : Nat.Coprime 8192 3) n residue

theorem second_every_dyadic (n residue : ℕ) :
    ∃ q₀, ∀ t, let q := q₀+2^(3*n)*3^7044*t
      q ≡ residue [MOD 2^(3*n)] ∧ 3^7044∣secondCore q :=
  synchronize (by decide : Nat.Coprime 16384 3) n residue


private theorem with_lock (n a b period : ℕ) {T : ℕ → Prop} (cop : Nat.Coprime b 2)
    (select : ∀ residue, ∃ q₀, ∀ t, let q := q₀+period*t
      q ≡ residue [MOD 2^(3*n)] ∧ T q) :
    ∃ q₀, ∀ t, let q := q₀+period*t
      2^(3*n)∣a+b*q ∧ T q := by
  obtain ⟨z,lock⟩ : ∃ z : ℕ, 2^(3*n)∣a+b*z := soluble (cop.pow_right _) (Nat.two_pow_pos _)
  obtain ⟨q₀,every⟩ := select z
  refine ⟨q₀,fun t => ?_⟩
  obtain ⟨move,hit⟩ := every t
  exact ⟨Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl a).add (move.mul_left b)).trans
    lock.modEq_zero_nat),hit⟩

/-- Both new ternary branches meet either locked arm at every depth. Apply
with (a,b) = (112,729) for the lower arm or (940,6561) for the upper arm. -/
theorem both_locked (n a b : ℕ) (cop : Nat.Coprime b 2) :
    (∃ q₀, ∀ t, let q := q₀+2^(3*n)*3^7043*t
      2^(3*n)∣a+b*q ∧ 3^7043∣firstCore q) ∧
    (∃ q₀, ∀ t, let q := q₀+2^(3*n)*3^7044*t
      2^(3*n)∣a+b*q ∧ 3^7044∣secondCore q) :=
  ⟨with_lock (T:=fun q => 3^7043∣firstCore q)
      n a b (2^(3*n)*3^7043) cop (first_every_dyadic n),
   with_lock (T:=fun q => 3^7044∣secondCore q)
      n a b (2^(3*n)*3^7044) cop (second_every_dyadic n)⟩

#print axioms first_every_dyadic
#print axioms second_every_dyadic
#print axioms both_locked
end CollatzConjecture.LockedTernaryCongruences
