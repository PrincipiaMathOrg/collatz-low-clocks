import Collatz.Community.Ledger.StrictRivalClock
import Collatz.Community.Ledger.ShortRivalExclusion
import Collatz.Community.Ledger.PairedTerminalWindow

/-! A strict gain improvement at a binary node rules out every lift.
The incoming clock, source and exponent are checked from scratch. -/
namespace CollatzConjecture.LiftedRivalWitness
open Function CommonContinuation ExactArrival BinaryRivalCertificate
open PairedTerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

def run : ℕ → ℕ → ℕ × ℕ
  | 0,z => (z,1)
  | j+1,z =>
    let p := run j (step z)
    (p.1, (if z%2=0 then 1 else 3)*p.2)

theorem run_eq (j z : ℕ) :
    run j z = (shortcutStep^[j] z,shortcutSlope j z) := by
  induction j generalizing z with
  | zero => simp [run,shortcutSlope]
  | succ j ih =>
    have eq : step z = shortcutStep z := by simp [step,shortcutStep,Nat.even_iff]
    rw [run,ih,eq,iterate_succ_apply,shortcutSlope]
    by_cases he : Even z
    · simp [he,Nat.even_iff.mp he]
    · simp [he,show ¬z%2=0 from fun h => he (Nat.even_iff.mpr h),Nat.mul_comm]

def proofAt (i x a j z k : ℕ) : Bool :=
  decide (0 < z ∧ j ≤ i ∧ k ≤ a ∧ 3^a*2^j < 3^k*2^i ∧ run j z = (x,3^k))

def Secure (n h : ℕ) : Prop :=
  ∀ i ≤ h, ∀ z j, 0 < z → j ≤ i → shortcutStep^[i] n = shortcutStep^[j] z →
    gain j z ≤ gain i n

theorem blocks {n h i x a t j z k : ℕ}
    (hs : Secure n h) (hi : i ≤ h) (hp : Path n i x a t) :
    proofAt i x a j z k ≠ true := by
  intro ha
  unfold proofAt at ha
  obtain ⟨hz,hj,hk,hl,he⟩ := of_decide_eq_true ha
  rw [run_eq,Prod.mk.injEq] at he
  let v := 3^(a-k)*t
  have hy : shortcutStep^[i] n = shortcutStep^[j] (z+2^j*v) := by
    rw [hp.value,shortcutIterate_add_pow,he.1,he.2]
    unfold v
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  have hu := hs i hi _ j (by omega) hj hy
  have hw : shortcutSlope j (z+2^j*v) = 3^k := by
    rw [slope_count,odds_periodic _ _ _ _ le_rfl,← slope_count,he.2]
  rw [gain,gain,hp.slope,hw,div_le_div_iff₀ (by positivity) (by positivity)] at hu
  exact not_lt_of_ge (show 3^k*2^i ≤ 3^a*2^j by exact_mod_cast hu) hl

theorem safe {n h m j : ℕ} (hn : 2^20 ≤ n) (hu : h ≤ 101) (hm : n ≤ m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    Secure n h := by
  intro i hi z r hz hr eq
  exact ShortRivalExclusion.no_short hn hu hm he hw hz hi (by omega) eq

theorem protected_path {j m h : ℕ} (hw : Wins m j) (hj : h ≤ j) : Secure m h := by
  intro i hi z r hz _ he
  exact (hw i (hi.trans hj) z r hz he).1

/-- A few optional hints. Each must pass proofAt for the current node. -/
def hint (i x a : ℕ) : Bool :=
  if i=12 then proofAt i x a 4 3003 3 else
  if i=14 then proofAt i x a 9 6783 8 else
  if i=15 then proofAt i x a 5 20295 4 || proofAt i x a 10 17151 9 ||
    proofAt i x a 13 18431 12 else
  if i=26 then proofAt i x a 5 12182279 4 || proofAt i x a 5 18080807 4 else false

def veto (i x a : ℕ) : Bool :=
  (decide (0 < a ∧ x%3=2 ∧ 2*3^a < 3*2^i) && proofAt i x a 1 ((2*x-1)/3) 1) ||
    (decide (i≤26) && hint i x a)

theorem secure_veto {n h i x a t : ℕ} (hs : Secure n h) (hi : i ≤ h)
    (hp : Path n i x a t) : veto i x a ≠ true := by
  have h0 : ∀ j z k, proofAt i x a j z k = false := by
    intro j z k
    exact Bool.eq_false_iff.mpr (blocks hs hi hp)
  simp [veto,hint,h0]

#print axioms blocks
#print axioms secure_veto
end
end CollatzConjecture.LiftedRivalWitness
