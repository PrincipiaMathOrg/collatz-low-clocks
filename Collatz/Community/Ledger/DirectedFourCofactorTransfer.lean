import Collatz.Community.Ledger.DirectedFourTowerGap
import Collatz.Community.Ledger.CarryFreeShortcut
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Two affine consequences of the directed binary gap-four hypothesis.
The descent holds for all positive ternary units. The ascent at ternary
address 820 mod 2187 uses the same literal 3x+1 rule. -/

namespace CollatzConjecture.DirectedFourCofactorTransfer

open DirectedFourTowerGap (Forward all_high)
open private swapFactors from Collatz.Community.Ledger.DeepTowerJumpTwo

private theorem even_iter (a k : ℕ) : shortcutStep^[k] (2^k*a)=a :=
  (CarryFreeShortcut.iterate_on_two_pow_mul a k).1

private theorem lower216 (t : ℕ) :
    shortcutStep^[15] (4*(2^210*t+752402632519984472864640687040398036114648315333141226954089)-1)
      = 2^197*(2187*t+1)-1 := by
  rw [show 4*(2^210*t+752402632519984472864640687040398036114648315333141226954089)-1
      = 3009610530079937891458562748161592144458593261332564907816355+2^15*(2^197*t) by
        norm_num
        omega,
    shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 3009610530079937891458562748161592144458593261332564907816355
        = 2^197-1 by decide +kernel,
      show shortcutSlope 15 3009610530079937891458562748161592144458593261332564907816355
        = 2187 by decide +kernel]
  norm_num
  omega

private theorem upper216 (t : ℕ) :
    shortcutStep^[216] (64*(2^210*t+752402632519984472864640687040398036114648315333141226954089)-1)
      = 2187*t+1 := by
  have pre :
      shortcutStep^[21] (64*(2^210*t+752402632519984472864640687040398036114648315333141226954089)-1)
        = 2^195*(2187*t+1) := by
    rw [show 64*(2^210*t+752402632519984472864640687040398036114648315333141226954089)-1
        = 48153768481279006263337003970585474311337492181321038525061695+2^21*(2^195*t) by
          norm_num
          omega,
        shortcutIterate_add_pow]
    rw [show shortcutStep^[21] 48153768481279006263337003970585474311337492181321038525061695
          = 2^195 by decide +kernel,
        show shortcutSlope 21 48153768481279006263337003970585474311337492181321038525061695
          = 2187 by decide +kernel]
    norm_num
    omega
  rw [show 216=195+21 by decide, Function.iterate_add_apply, pre, even_iter]

private theorem order_two :
    orderOf (ZMod.unitOfCoprime (n := 2187) 2 (by decide)) = 1458 := by
  let a := ZMod.unitOfCoprime (n := 2187) 2 (by decide)
  have card : Nat.card (ZMod 2187)ˣ = 1458 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide +kernel
  have dvd : orderOf a ∣ 1458 := card ▸ orderOf_dvd_natCard a
  have le : orderOf a ≤ 1458 := Nat.le_of_dvd (by decide) dvd
  have cases : ∀ n : Fin 1459, n.val ∣ 1458 → n.val = 1458 ∨ n.val ∣ 729 ∨ n.val ∣ 486 := by
    decide +kernel
  rcases cases ⟨orderOf a, by omega⟩ dvd with eq | d729 | d486
  · exact eq
  · have eq := orderOf_dvd_iff_pow_eq_one.mp d729
    have val := congrArg (fun v : (ZMod 2187)ˣ => v.val) eq
    change (2 : ZMod 2187)^729 = 1 at val
    exact False.elim ((by decide +kernel : (2 : ZMod 2187)^729 ≠ 1) val)
  · have eq := orderOf_dvd_iff_pow_eq_one.mp d486
    have val := congrArg (fun v : (ZMod 2187)ˣ => v.val) eq
    change (2 : ZMod 2187)^486 = 1 at val
    exact False.elim ((by decide +kernel : (2 : ZMod 2187)^486 ≠ 1) val)

private theorem mul_pow_two_mod {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ j : ℕ, (2^j*x)%2187 = 1 := by
  let a := ZMod.unitOfCoprime (n := 2187) 2 (by decide)
  have cop : x.Coprime 2187 := by
    rw [show 2187=3^7 by decide]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun d => hx (Nat.mod_eq_zero_of_dvd d)) |>.symm.pow_right 7
  let b := ZMod.unitOfCoprime (n := 2187) x cop
  have card : Nat.card (ZMod 2187)ˣ = 1458 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide +kernel
  have all : Subgroup.zpowers a = ⊤ := Subgroup.eq_top_of_card_eq (Subgroup.zpowers a)
    ((Nat.card_zpowers a).trans (order_two.trans card.symm))
  have mem : b⁻¹ ∈ Subgroup.zpowers a := by rw [all]; trivial
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp ((mem_powers_iff_mem_zpowers (x := a)).mpr mem)
  refine ⟨j, ?_⟩
  have assign : a^j*b = 1 := by rw [hj, inv_mul_cancel]
  have val := congrArg (fun v : (ZMod 2187)ˣ => v.val) assign
  have cast : ((2^j*x : ℕ) : ZMod 2187) = 1 := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, a, b,
      ZMod.coe_unitOfCoprime, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using val
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using congrArg ZMod.val cast

private theorem rise {P : ℕ → Prop} (fwd : Forward P) {x h : ℕ}
    (xp : 0 < x) (hh : 2 ≤ h) (k : ℕ) :
    P (2^h*x-1) → P (2^(h+4*k)*x-1) := by
  intro good
  induction k with
  | zero => simpa using good
  | succ k ih =>
    let j := h+4*k-2
    have hj : j+2=h+4*k := by dsimp [j]; omega
    have hj' : j+6=h+4*(k+1) := by omega
    have r := fwd (2^j*x) (by positivity)
    have scaled (a : ℕ) : 2^a*(2^j*x)=2^(j+a)*x := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_comm a j]
    have lo : 4*(2^j*x)=2^(h+4*k)*x := (scaled 2).trans (by rw [hj])
    have hi : 64*(2^j*x)=2^(h+4*(k+1))*x := (scaled 6).trans (by rw [hj'])
    rw [lo, hi] at r
    exact r ih

/-- The forward four-grade rule gives descent from any binary tower of
height at least two with a positive ternary-unit cofactor to that cofactor. -/
theorem down_unit {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {x h : ℕ} (xp : 0 < x) (unit : x%3 ≠ 0) (hh : 2 ≤ h) :
    P (2^h*x-1) → P x := by
  intro good
  obtain ⟨j, hj⟩ := mul_pow_two_mod unit
  let y := 2^j*x
  have yform : y=2187*(y/2187)+1 := by change y%2187=1 at hj; omega
  let t := y/2187
  let v := 2^210*t+752402632519984472864640687040398036114648315333141226954089
  have label := OneFamilyChainEndToEnd.label_iterate inv
  have up := rise fwd xp hh (197+j) good
  have d : 197+j ≤ h+4*(197+j) := by omega
  have hi := all_high inv fwd (w := x) (h := 197+j) xp (by omega)
    (h+4*(197+j)-(197+j))
  rw [show 197+j+(h+4*(197+j)-(197+j))=h+4*(197+j) by omega] at hi
  have lower : P (2^197*y-1) := by
    change P (2^197*(2^j*x)-1)
    rw [← Nat.mul_assoc, ← pow_add]
    exact hi.mpr up
  have left : P (4*v-1) ↔ P (2^197*y-1) := by
    have e := label 15 (4*v-1)
    change P (4*v-1) ↔ P (shortcutStep^[15] (4*(2^210*t+752402632519984472864640687040398036114648315333141226954089)-1)) at e
    rwa [lower216, ← yform] at e
  have right : P (64*v-1) ↔ P y := by
    have e := label 216 (64*v-1)
    change P (64*v-1) ↔ P (shortcutStep^[216] (64*(2^210*t+752402632519984472864640687040398036114648315333141226954089)-1)) at e
    rwa [upper216, ← yform] at e
  have hy := right.mp (fwd v (by dsimp [v]; positivity) (left.mpr lower))
  have finish := label j y
  rw [show shortcutStep^[j] y=x from even_iter x j] at finish
  exact finish.mp hy

/-- In particular, the reverse comparison at every admitted parent follows
from the forward four-grade rule alone. -/
theorem reverse_gate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {x : ℕ} (xp : 0 < x) (unit : x%3 ≠ 0) : P (9*x-1) → P x := by
  exact fun h => down_unit inv fwd xp unit (h := 2) (by decide) ((swapFactors inv 2 x xp).mpr h)

private theorem left820 (t : ℕ) : shortcutStep^[17] (4*(262144*t+98269)-1)=8*(2187*t+820) := by
  rw [show 4*(262144*t+98269)-1=393075+2^17*(8*t) by norm_num; omega,
    shortcutIterate_add_pow,
    show shortcutStep^[17] 393075=6560 by decide +kernel,
    show shortcutSlope 17 393075=2187 by decide +kernel]
  omega

private theorem right820 (t : ℕ) : shortcutStep^[23] (64*(262144*t+98269)-1)=6*(2187*t+820)-1 := by
  rw [show 64*(262144*t+98269)-1=6289215+2^23*(2*t) by norm_num; omega,
    shortcutIterate_add_pow,
    show shortcutStep^[23] 6289215=4919 by decide +kernel,
    show shortcutSlope 23 6289215=6561 by decide +kernel]
  omega

/-- The complementary original gate direction holds on the entire address
820 mod 2187, so both directions hold there from the directed tower rule. -/
theorem gate820 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    (t : ℕ) : P (2187*t+820) ↔ P (9*(2187*t+820)-1) := by
  let x := 2187*t+820
  let v := 262144*t+98269
  change P x ↔ P (9*x-1)
  have left := OneFamilyChainEndToEnd.label_iterate inv 17 (4*v-1)
  have right := OneFamilyChainEndToEnd.label_iterate inv 23 (64*v-1)
  change P (4*v-1) ↔ P (shortcutStep^[17] (4*(262144*t+98269)-1)) at left
  change P (64*v-1) ↔ P (shortcutStep^[23] (64*(262144*t+98269)-1)) at right
  rw [left820] at left
  rw [right820] at right
  have e : shortcutStep (6*x-1)=9*x-1 := by
    have odd : ¬ Even (6*x-1) := by rw [Nat.even_iff]; dsimp [x]; omega
    rw [shortcutStep, ite_eq_right odd]
    dsimp [x]
    omega
  have h := inv (6*x-1)
  rw [e] at h
  have half := OneFamilyChainEndToEnd.label_iterate inv 3 (8*x)
  rw [show shortcutStep^[3] (8*x)=x from even_iter x 3] at half
  exact ⟨fun p => h.mp (right.mp (fwd v (by dsimp [v]; omega) (left.mpr (half.mpr p)))),
    reverse_gate inv fwd (by dsimp [x]; omega) (by dsimp [x]; omega)⟩

/-- With the directed four-grade rule, only the upward comparison is queried
on the literal original-rank residual, with the entire address 820 removed. -/
def UpResidual (P : ℕ → Prop) : Prop :=
  ∀ b, 0 < b → TriplingMersenneSupport.S b → TriplingFullHorizonResidual.Residual4 b →
    b%2187 ≠ 820 → TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b →
    P b → P (9*b-1)

theorem sparse_agreement_of_up_residual {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P) (up : UpResidual P) :
    ∀ b, 0 < b → TriplingMersenneSupport.S b → (P b ↔ P (9*b-1)) := by
  have all : ∀ k, TriplingMersenneSupport.S (TriplingRankedPivotCore.B k) →
      (P (TriplingRankedPivotCore.B k) ↔ P (TriplingRankedPivotCore.U k)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro sp
      let b := TriplingRankedPivotCore.B k
      have pb : 0 < b := by dsimp [b, TriplingRankedPivotCore.B]; omega
      have adm := OneFamilyChainEndToEnd.S_mod_nine sp
      have below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b :=
        (TriplingSparsePivotWallet.below_iff_prior OneFamilyPaperSourceRule.sourceRule_paperRequests
          OneFamilyPaperRequestBounds.paper_ray_bounds inv sp).mpr ih
      change P b ↔ P (9*b-1)
      by_cases residual : TriplingFullHorizonResidual.Residual4 b
      · by_cases address : b%2187=820
        · have form : b=2187*(b/2187)+820 := by omega
          simpa only [← form] using gate820 inv fwd (b/2187)
        · exact ⟨up b pb sp residual address below, reverse_gate inv fwd pb (by change b%9=1 at adm; omega)⟩
      · exact TriplingFullHorizonResidual.outside_r4_step P inv b pb sp residual below
  intro b _ sp
  have eq := TriplingSparsePivotWallet.sparse_index sp
  simpa only [TriplingRankedPivotCore.U, ← eq] using all (b/144) (eq ▸ sp)

/-- An exact original-rank criterion. The forward tower premise and the
restricted upward callbacks are both explicit. -/
theorem collatz_iff_directed_up_residual :
    (∀ n, 0 < n → ReachesOne n) ↔ Forward ReachesOne ∧ UpResidual ReachesOne := by
  constructor
  · intro h
    exact ⟨fun u hu _ => h _ (by omega), fun b pb _ _ _ _ _ => h _ (by omega)⟩
  · rintro ⟨fwd, up⟩
    exact OneFamilyPaperSourceRule.reachesOne_of_S
      (sparse_agreement_of_up_residual OneFamilyChainEndToEnd.reachesOne_shortcut_invariant fwd up)

#print axioms down_unit
#print axioms reverse_gate
#print axioms gate820
#print axioms sparse_agreement_of_up_residual
#print axioms collatz_iff_directed_up_residual
end CollatzConjecture.DirectedFourCofactorTransfer
