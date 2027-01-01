import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! Both ports of an original Sparse buyer are purchased by one off-support
ray-29 donor. All clock identities hold at every natural cofactor. -/
namespace CollatzConjecture.OneFamilySparsePositiveClock

open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (Q)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def parameter (t : ℕ) := 144332552011989380689085012399465558762046112928614 + 3^108 * t
def index (t : ℕ) := 3546077949256941060454201257694105 + 2^116 * t
def buyer (t : ℕ) := 10 + 144 * parameter t
def donor (t : ℕ) := 5004055690642 + 2972033482752 * index t

private theorem affine (h a s w : ℕ) (dvd : 2^h ∣ s) :
    shortcutStep^[h] (a+s*w) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*w := by
  obtain ⟨r,rfl⟩ := dvd
  rw [Nat.mul_assoc,shortcutIterate_add_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
  simp only [Nat.mul_assoc]

private theorem same (h k a b s d w : ℕ) (hs : 2^h ∣ s) (hd : 2^k ∣ d)
    (check : (shortcutStep^[h] a, shortcutSlope h a*(s/2^h)) =
      (shortcutStep^[k] b, shortcutSlope k b*(d/2^k))) :
    shortcutStep^[h] (a+s*w) = shortcutStep^[k] (b+d*w) := by
  rw [affine _ _ _ _ hs, affine _ _ _ _ hd]
  exact congrArg (fun p : ℕ × ℕ => p.1+p.2*w) check


theorem contacts (t : ℕ) :
    shortcutStep^[136] (9 * donor t - 1) = buyer t ∧
    shortcutStep^[139] (donor t) = shortcutStep^[3] (9 * buyer t - 1) := by
  have gu : 9 * donor t - 1 = 94851561578761588233705227486054590714787408417 + 2222161936697308667430165685225222103831200923648 * t := by
    unfold donor index
    omega
  have cl : buyer t = 20783887489726470819228241785523040461734640261720426 + 486920435547272593381951892024482728508587953066192784 * t := by
    unfold buyer parameter
    omega
  have dl : donor t = 10539062397640176470411691942894954523865267602 + 246906881855256518603351742802802455981244547072 * t := by
    unfold donor index
    omega
  have cu : 9 * buyer t - 1 = 187054987407538237373054176069707364155611762355483833 + 4382283919925453340437567028220344556577291577595735056 * t := by
    unfold buyer parameter
    omega
  constructor
  · rw [gu, cl]
    exact same 136 0 94851561578761588233705227486054590714787408417 20783887489726470819228241785523040461734640261720426 2222161936697308667430165685225222103831200923648 486920435547272593381951892024482728508587953066192784 t (by decide) (by decide) (by decide +kernel)
  · rw [dl, cu]
    exact same 139 3 10539062397640176470411691942894954523865267602 187054987407538237373054176069707364155611762355483833 246906881855256518603351742802802455981244547072 4382283919925453340437567028220344556577291577595735056 t (by decide) (by decide) (by decide +kernel)

theorem donor_outside (t : ℕ) : ¬ S (donor t) := by
  have hd : donor t % 144 = 82 := by unfold donor index; omega
  intro hit
  have profile := TriplingOneFamilySparseRequests.sparse_profile hit
  omega

theorem donor_price (t : ℕ) : V (donor t) = 9 * 196609 * donor t := by
  have h : ¬ TriplingOneFamilySparseRequests.sparse Nat.size paperRequests (donor t) = true :=
    donor_outside t
  simp only [V, TriplingOneFamilySparseRequests.rank, ite_eq_right h]

theorem prices (t : ℕ) (retained : S (buyer t)) :
    V (buyer t) = buyer t ∧ V (donor t) = 9 * 196609 * donor t ∧
    10000 * V (donor t) < 8973 * V (buyer t) := by
  have src : V (buyer t) = buyer t := TriplingOneFamilySparseRequests.rank_at_sparse retained
  refine ⟨src, donor_price t, ?_⟩
  rw [src, donor_price]
  unfold buyer parameter donor index
  omega

theorem strict_price (t : ℕ) (retained : S (buyer t)) :
    V (donor t) < V (buyer t) := by
  have gap := (prices t retained).2.2
  omega

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (labels inv h (shortcutStep n))

theorem comparison_iff (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P (buyer t) ↔ Q P (donor t) := by
  obtain ⟨lo, hi⟩ := contacts t
  have l := labels inv 136 (9 * donor t - 1)
  rw [lo] at l
  have u := labels inv 139 (donor t)
  rw [hi] at u
  have g := u.trans (labels inv 3 (9 * buyer t - 1)).symm
  exact ⟨fun here => g.trans (here.symm.trans l.symm), fun paid => l.symm.trans (paid.symm.trans g)⟩

theorem purchase (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (retained : S (buyer t))
    (below : TriplingAgreementBelowWith V P (buyer t)) : Q P (buyer t) := by
  apply (comparison_iff t inv).mpr
  exact below (donor t) (by unfold donor; omega) (by unfold donor; omega) (strict_price t retained)

theorem residual_step : OneFamilyResidual.StepOn
    (fun c => TriplingFullHorizonResidual.Residual4 c ∧ ∃ t, c = buyer t) := by
  intro P inv c _ retained h below
  obtain ⟨t, rfl⟩ := h.2
  exact purchase t inv retained below

end CollatzConjecture.OneFamilySparsePositiveClock
