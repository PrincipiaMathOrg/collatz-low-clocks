import Collatz.Community.Ledger.OneFamilyResidual
import Mathlib.Data.Nat.Size
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! A native one-gate callback using request ray 3447, at the original one-family wallet.
Mali supplied the crossed affine paths and the liveness argument in n-9f348acc42,
using Joao Basso's graph. Three gpt-6.2-sol collaborators formalized the exact
affine orbits, the transport of surviving prefixes, and the sparse request assembly.
gpt-6.2-astra integrated the proofs and the explicit residual comparison. -/
namespace CollatzConjecture.Ray3447
open TriplingOneFamilySparseRequests
def a (u : ℕ) := 102080177 + 3^25*u
def B (u : ℕ) := 10+144*a u
def j (u : ℕ) := 79570343 + 2^25*3^9*u
def c (u : ℕ) := 10+144*j u
def ray : RequestRay := ⟨645031,497664,7347322,5668704⟩
def parameter (u : ℕ) := 2020 + 16777216*u
def sigma (u : ℕ) := TriplingOneFamilySparseRequests.source ray (parameter u)
end CollatzConjecture.Ray3447

namespace CollatzConjecture.Ray3447

open Function TriplingOneFamilySparseRequests

private abbrev AffineForm := Nat × Nat

private def evalAffine (p : AffineForm) (u : Nat) : Nat := p.1 + p.2 * u

private def nextAffine (p : AffineForm) : AffineForm :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2)
  else ((3 * p.1 + 1) / 2, 3 * p.2 / 2)

private def traceAffine (p : AffineForm) : Nat → AffineForm
  | 0 => p
  | n + 1 => nextAffine (traceAffine p n)

private theorem nextAffine_sound (p : AffineForm) (h : p.2 % 2 = 0) (u : Nat) :
    shortcutStep (evalAffine p u) = evalAffine (nextAffine p) u := by
  rcases p with ⟨x, d⟩
  have hd : d = 2 * (d / 2) := by change d % 2 = 0 at h; omega
  generalize d / 2 = k at hd
  subst d
  have mul_even : 2 * k * u = 2 * (k * u) := Nat.mul_assoc ..
  have mul_odd : (3 * (2 * k) / 2) * u = 3 * (k * u) := by
    have hk : 3 * (2 * k) / 2 = 3 * k := by omega
    rw [hk, Nat.mul_assoc]
  simp only [shortcutStep, Nat.even_iff, evalAffine, nextAffine, mul_even]
  split <;> split <;> simp only [mul_odd] <;>
    first
    | have hdiv : 2 * k / 2 = k := by omega
      rw [hdiv]
      omega
    | omega

private def evenTrace (p : AffineForm) (n : Nat) : Bool :=
  (List.range n).all (fun i => decide ((traceAffine p i).2 % 2 = 0))

private theorem traceAffine_sound (p : AffineForm) (u n : Nat)
    (h : evenTrace p n = true) :
    shortcutStep^[n] (evalAffine p u) = evalAffine (traceAffine p n) u := by
  have hev : ∀ i, i < n → (traceAffine p i).2 % 2 = 0 := by
    intro i hi
    exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => hev i (by omega))]
    exact nextAffine_sound _ (hev n (by omega)) u

private def cForm : AffineForm := (11458129402, 95105071448064)
private def upperCForm : AffineForm := (103123164617, 855945643032576)
private def sigmaForm : AffineForm := (1005926311, 8349416423424)
private def fourBForm : AffineForm := (58798181991, 488038239039168)
private def BForm : AffineForm := (14699545498, 122009559759792)
private def upperBForm : AffineForm := (132295909481, 1098086037838128)
private def largeForm : AffineForm := (223249347251, 1853020188851841)
private def smallForm : AffineForm := (2756164781, 22876792454961)

private theorem c_eq (u : Nat) : c u = evalAffine cForm u := by
  simp only [c, j, evalAffine, cForm]
  omega

private theorem upper_c_eq (u : Nat) : 9 * c u - 1 = evalAffine upperCForm u := by
  simp only [c, j, evalAffine, upperCForm]
  omega

private theorem sigma_eq (u : Nat) : sigma u = evalAffine sigmaForm u := by
  change 645031 + 497664 * (2020 + 16777216 * u) = 1005926311 + 8349416423424 * u
  omega

private theorem four_B_eq (u : Nat) : 4 * B u - 1 = evalAffine fourBForm u := by
  simp only [B, a, evalAffine, fourBForm]
  omega

private theorem B_eq (u : Nat) : B u = evalAffine BForm u := by
  simp only [B, a, evalAffine, BForm]
  omega

private theorem upper_B_eq (u : Nat) : 9 * B u - 1 = evalAffine upperBForm u := by
  simp only [B, a, evalAffine, upperBForm]
  omega

private theorem large_eq (u : Nat) : evalAffine largeForm u = 152 + 2187 * a u := by
  simp only [a, evalAffine, largeForm]
  omega

private theorem small_eq (u : Nat) : evalAffine smallForm u = 2 + 27 * a u := by
  simp only [a, evalAffine, smallForm]
  omega

theorem c29 (u : Nat) : shortcutStep^[29] (c u) = 152 + 2187 * a u := by
  rw [c_eq, traceAffine_sound cForm u 29 (by decide +kernel),
    show traceAffine cForm 29 = largeForm from rfl, large_eq]

theorem upper_c29 (u : Nat) : shortcutStep^[29] (9 * c u - 1) = 2 + 27 * a u := by
  rw [upper_c_eq, traceAffine_sound upperCForm u 29 (by decide +kernel),
    show traceAffine upperCForm 29 = smallForm from rfl, small_eq]

theorem B4 (u : Nat) : shortcutStep^[4] (B u) = 2 + 27 * a u := by
  rw [B_eq, traceAffine_sound BForm u 4 (by decide +kernel),
    show traceAffine BForm 4 = smallForm from rfl, small_eq]

theorem upper_B4 (u : Nat) : shortcutStep^[4] (9 * B u - 1) = 152 + 2187 * a u := by
  rw [upper_B_eq, traceAffine_sound upperBForm u 4 (by decide +kernel),
    show traceAffine upperBForm 4 = largeForm from rfl, large_eq]

theorem sigma35 (u : Nat) :
    shortcutStep^[35] (sigma u) = shortcutStep^[6] (4 * B u - 1) := by
  rw [sigma_eq, four_B_eq, traceAffine_sound sigmaForm u 35 (by decide +kernel),
    traceAffine_sound fourBForm u 6 (by decide +kernel)]
  rfl

private theorem sigma_prefix_checks :
    (List.range 36).all (fun i => decide
      (sigmaForm.1 ≤ (traceAffine sigmaForm i).1 ∧
       sigmaForm.2 ≤ (traceAffine sigmaForm i).2)) = true := by
  decide +kernel

theorem sigma_prefix (u i : Nat) (hi : i ≤ 35) : sigma u ≤ shortcutStep^[i] (sigma u) := by
  have parity : evenTrace sigmaForm i = true := by
    have allParity : evenTrace sigmaForm 35 = true := by decide +kernel
    apply List.all_eq_true.mpr
    intro k hk
    have hki := List.mem_range.mp hk
    exact List.all_eq_true.mp allParity k (List.mem_range.mpr (by omega))
  have hcoeff := of_decide_eq_true
    (List.all_eq_true.mp sigma_prefix_checks i (List.mem_range.mpr (by omega)))
  rw [sigma_eq, traceAffine_sound sigmaForm u i parity]
  exact Nat.add_le_add hcoeff.1 (Nat.mul_le_mul_right u hcoeff.2)

theorem sigma_lt (u : Nat) : sigma u < 4 * B u - 1 := by
  simp only [sigma_eq, four_B_eq, evalAffine, sigmaForm, fourBForm]
  omega

end CollatzConjecture.Ray3447


namespace CollatzConjecture.Ray3447
open Function TriplingOneFamilySparseRequests

private theorem drops_false_iff_prefix (n f x : ℕ) :
    drops n f x = false ↔
      ∀ i, i ≤ f → ¬ (0 < shortcutStep^[i] x ∧ shortcutStep^[i] x < n) := by
  induction f generalizing x with
  | zero =>
      simp [drops]
  | succ f ih =>
      rw [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not, ih]
      constructor
      · rintro ⟨head, tail⟩ i hi
        cases i with
        | zero => simpa using head
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact tail i (by omega)
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h 0 (Nat.zero_le _)
        · intro i hi
          simpa only [Function.iterate_succ_apply] using h (i + 1) (by omega)

/-- A smaller source inherits survival when its initial orbit does not descend
and its common suffix starts no earlier than the larger source's. -/
theorem inherit_drops {x y dx dy : ℕ}
    (hle : dy ≤ dx) (hxy : x < y)
    (hprefix : ∀ i, i ≤ dx → x ≤ shortcutStep^[i] x)
    (hjoin : shortcutStep^[dx] x = shortcutStep^[dy] y)
    (hlive : drops y (Nat.size y) y = false) :
    drops x (Nat.size x) x = false := by
  have hs : Nat.size x ≤ Nat.size y :=
    Nat.size_le.mpr (Nat.lt_trans hxy (Nat.size_le.mp (Nat.le_refl (Nat.size y))))
  rw [drops_false_iff_prefix] at hlive ⊢
  intro i hi hit
  by_cases before : i ≤ dx
  · exact (Nat.not_lt_of_ge (hprefix i before)) hit.2
  · have hx : i - dx + dx = i := by omega
    have hy : i - dx + dy ≤ Nat.size y := by omega
    have hsame : shortcutStep^[i] x = shortcutStep^[i - dx + dy] y := by
      calc
        shortcutStep^[i] x = shortcutStep^[i - dx + dx] x := by rw [hx]
        _ = shortcutStep^[i - dx] (shortcutStep^[dx] x) :=
          Function.iterate_add_apply _ _ _ _
        _ = shortcutStep^[i - dx] (shortcutStep^[dy] y) := by rw [hjoin]
        _ = shortcutStep^[i - dx + dy] y :=
          (Function.iterate_add_apply _ _ _ _).symm
    rw [hsame] at hit
    exact hlive _ hy ⟨hit.1, Nat.lt_trans hit.2 hxy⟩

end CollatzConjecture.Ray3447

namespace CollatzConjecture.Ray3447
open TriplingOneFamilySparseRequests

theorem survive_sigma (u : ℕ)
    (live : drops (4*B u-1) (Nat.size (4*B u-1)) (4*B u-1)=false) :
    drops (sigma u) (Nat.size (sigma u)) (sigma u)=false :=
  inherit_drops (dx := 35) (dy := 6) (by decide) (sigma_lt u)
    (sigma_prefix u) (sigma35 u) live

end CollatzConjecture.Ray3447

namespace CollatzConjecture.Ray3447
open Function TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (V label_iterate)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem request_at_3447 : TriplingMersenneSupport.paperRequests[3447]? = some ray := by
  decide +kernel

private def rayZero : RequestRay := ⟨615, 576, 154, 144⟩

private theorem request_at_zero : TriplingMersenneSupport.paperRequests[0]? = some rayZero := rfl

private theorem c_eq_parent (u : ℕ) : c u = parent ray (parameter u) := by
  change 10 + 144 * (79570343 + 660451885056 * u) = 7347322 + 5668704 * (2020 + 16777216 * u)
  omega

private theorem B_eq_parent (u : ℕ) : B u = parent rayZero (a u - 1) := by
  have ha : 1 ≤ a u := by
    change 1 ≤ 102080177 + 847288609443 * u
    omega
  change 10 + 144 * a u = 154 + 144 * (a u - 1)
  omega

private theorem source_at_B (u : ℕ) : source rayZero (a u - 1) = 4 * B u - 1 := by
  have ha : 1 ≤ a u := by
    change 1 ≤ 102080177 + 847288609443 * u
    omega
  change 615 + 576 * (a u - 1) = 4 * (10 + 144 * a u) - 1
  omega

/-- Liveness of request 0 at `B u`, at its original binary-size horizon. -/
def RequestZeroLive (u : ℕ) : Prop :=
  drops (4 * B u - 1) (Nat.size (4 * B u - 1)) (4 * B u - 1) = false

theorem c_lt_B (u : ℕ) : c u < B u := by
  change 10 + 144 * (79570343 + 660451885056 * u) <
    10 + 144 * (102080177 + 847288609443 * u)
  omega

/-- Each of these paid parents lies in the original sparse set. -/
theorem sparse_membership (u : ℕ) (live : RequestZeroLive u) :
    TriplingMersenneSupport.S (c u) ∧ TriplingMersenneSupport.S (B u) ∧ c u < B u := by
  have hc : c u % 144 = 10 := by unfold c; omega
  have hB : B u % 144 = 10 := by unfold B; omega
  refine ⟨?_, ?_, c_lt_B u⟩
  · unfold TriplingMersenneSupport.S
    rw [c_eq_parent u]
    apply sparse_of_request (List.mem_of_getElem? request_at_3447) (by decide)
    · rwa [← c_eq_parent]
    · exact survive_sigma u live
  · unfold TriplingMersenneSupport.S
    rw [B_eq_parent u]
    apply sparse_of_request (List.mem_of_getElem? request_at_zero) (by decide)
    · rwa [← B_eq_parent]
    · unfold RequestZeroLive at live
      simpa only [source_at_B, RequestZeroLive] using live

/-- The crossed endpoint orbits transport the comparison bought at `c u` to `B u`. -/
theorem q_of_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (u : ℕ) (live : RequestZeroLive u) (below : TriplingAgreementBelowWith V P (B u)) :
    Q P (B u) := by
  obtain ⟨hc, hB, hlt⟩ := sparse_membership u live
  have pc : 0 < c u := by unfold c; omega
  have paid : V (c u) < V (B u) := by
    have rc : V (c u) = c u := rank_at_sparse hc
    have rB : V (B u) = B u := rank_at_sparse hB
    simpa only [rc, rB] using hlt
  have gate := below (c u) pc (OneFamilyChainEndToEnd.S_mod_nine hc) paid
  have lo := label_iterate hp 4 (B u)
  have hi := label_iterate hp 4 (9 * B u - 1)
  have gateLo := label_iterate hp 29 (c u)
  have gateHi := label_iterate hp 29 (9 * c u - 1)
  rw [B4] at lo
  rw [upper_B4] at hi
  rw [c29] at gateLo
  rw [upper_c29] at gateHi
  exact lo.trans (gateHi.symm.trans (gate.symm.trans (gateLo.trans hi.symm)))

/-- The CRT progression whose request 0 passes the original liveness test. -/
def Covered (n : ℕ) : Prop := ∃ u, n = B u ∧ RequestZeroLive u

/-- The unhandled part of the original sparse set. `StepOn` intersects this predicate with `S`. -/
def Complement (n : ℕ) : Prop := ¬ Covered n

theorem stepOnCovered : OneFamilyResidual.StepOn Covered := by
  intro P hp n _ _ h below
  obtain ⟨u, rfl, live⟩ := h
  exact q_of_gate hp u live below

/-- At the identical rank, Step on the named complement is equivalent to Collatz. -/
theorem collatz_iff_stepOnComplement :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Complement := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp n pos hS notComplement below
  have h : Covered n := Classical.byContradiction notComplement
  exact stepOnCovered P hp n pos hS h below

#print axioms request_at_3447
#print axioms sparse_membership
#print axioms q_of_gate
#print axioms stepOnCovered
#print axioms collatz_iff_stepOnComplement
end CollatzConjecture.Ray3447

namespace CollatzConjecture.Ray3447

/-- The original Residual4 after discharging the ray-3447 callbacks. -/
def Remaining (n : ℕ) : Prop := TriplingFullHorizonResidual.Residual4 n ∧ Complement n

theorem collatz_iff_remaining :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Remaining := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp n pos sn off below
  by_cases onRay : Covered n
  · exact stepOnCovered P hp n pos sn onRay below
  · apply TriplingFullHorizonResidual.outside_r4_step P hp n pos sn _ below
    exact fun r4 => off ⟨r4, onRay⟩

theorem witness_live : RequestZeroLive 10 := by
  unfold RequestZeroLive
  decide +kernel

theorem removes_sparse_witness : TriplingMersenneSupport.S (B 10) ∧ ¬ Complement (B 10) :=
  ⟨(sparse_membership 10 witness_live).2.1, fun h => h ⟨10,rfl,witness_live⟩⟩

#print axioms collatz_iff_remaining
#print axioms removes_sparse_witness
end CollatzConjecture.Ray3447


namespace CollatzConjecture.Ray3447
open Function TriplingShortAncestorResidual
open private paidNow from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual

/-- Upper bound for a wallet-funded orbit after at most the given number of steps. -/
private def cap (B : ℕ) : ℕ → ℕ
  | 0 => B/196609
  | d+1 => (3 * cap B d + 1)/2

private theorem cap_mono (B d : ℕ) : cap B d ≤ cap B (d+1) := by
  change cap B d ≤ (3 * cap B d + 1)/2
  omega

private theorem orbit_cap {B y : ℕ} (fee : 196609*y ≤ B) :
    ∀ d i, i ≤ d → shortcutStep^[i] y ≤ cap B d := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have : i=0 := by omega
    subst i
    change y ≤ B/196609
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  | succ d ih =>
    intro i hi
    cases i with
    | zero => exact Nat.le_trans (ih 0 (by omega)) (cap_mono _ _)
    | succ i =>
      have h := ih i (by omega)
      rw [iterate_succ_apply']
      have step_bound (z w : ℕ) (le : z ≤ w) :
          shortcutStep z ≤ (3*w+1)/2 := by
        unfold shortcutStep
        split <;> omega
      exact step_bound _ _ h

private theorem reject_above_cap {B d x : ℕ} (above : cap B d < x) :
    search B d x = false := by
  cases h : search B d x with
  | false => rfl
  | true =>
    obtain ⟨y,i,_,fee,clock,e⟩ := (search_iff ..).mp h
    have bound := orbit_cap fee d i clock
    omega

private def clipped (B : ℕ) : ℕ → ℕ → Bool
  | 0, x => paidNow B x
  | d+1, x => if cap B (d+1) < x then false else
    paidNow B x || clipped B d (2*x) ||
      (decide (x%3=2) && clipped B d ((2*x-1)/3))

private theorem clipped_eq (B : ℕ) : ∀ d x, clipped B d x = search B d x := by
  intro d
  induction d with
  | zero => intro x; rfl
  | succ d ih =>
    intro x
    rw [clipped]
    split
    · exact (reject_above_cap ‹_›).symm
    · simp only [ih, search]

set_option maxHeartbeats 0 in
theorem witness_residual4 : TriplingFullHorizonResidual.Residual4 1220110297143418 := by
  let k : ℕ := 8472988174607
  let b := 10+144*k
  have miss : search b 51 (9*b-1) = false := by
    rw [←clipped_eq]
    decide +kernel
  have depth : b.log2+1 = 51 := by decide +kernel
  have clock : TriplingSymmetricResidual.clock b = 51 := by decide +kernel
  have short : shortAncestor b (9*b-1) = false := by
    rw [←reverse_search_eq,depth,miss]
  have high : (ResistantTwoBlockNative.forwardCheck b (9*b-1) ||
      TriplingExactWordDecision.bank b (6*b-1)) = false := by decide +kernel
  change TriplingFullHorizonResidual.test4 k = false
  unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
  change ((((_ && (ResistantTwoBlockNative.forwardCheck b (9*b-1) || TriplingExactWordDecision.bank b (6*b-1))) ||
    (_ && shortAncestor b (9*b-1))) || (_ && search b (TriplingSymmetricResidual.clock b) (9*b-1))) ||
    (_ && search b (b.log2+1) (9*b-1))) = false
  simp [high, short, depth, clock, miss]

#print axioms witness_residual4
end CollatzConjecture.Ray3447

namespace CollatzConjecture.Ray3447

/-- The named residual omits a certified member of the original sparse Residual4. -/
theorem strict_removal :
    TriplingMersenneSupport.S (B 10) ∧ TriplingFullHorizonResidual.Residual4 (B 10) ∧
    ¬ Remaining (B 10) :=
  ⟨removes_sparse_witness.1, witness_residual4, fun h => removes_sparse_witness.2 h.2⟩

#print axioms strict_removal
end CollatzConjecture.Ray3447
