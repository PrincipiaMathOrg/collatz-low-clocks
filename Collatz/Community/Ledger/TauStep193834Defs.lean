import Collatz.Community.Ledger.TauRankReduction
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyTernaryGateReturn

/-! # Step at `Vτ` on `B = 193834 + 995328 t`: definitions and the conditional step

Findings n-9f3df898e8, section 3 (part lean-211833f6048d). The ray separation test `sepOK` over the
18,822 rays of `paperRequests` is checked in the block files `TauStep193834Block0..4` and combined
in `TauStep193834`.

* `meet`: `T^12 (4B - 1) = T^4 (735963 + 3779136 t)`.
* `source_of_parent_of`: from `paperRequests.all sepOK`, every request for a parent
  `193834 + 995328 t` has source `4 B - 1` (only `ray0 = (615, 576, 154, 144)` can hit).
* `tau_eq_of`, `step_193834_of`: the least live source is `4B - 1`, and Step at `Vτ` follows by
  `TauRankReduction.step_tau_meeting`.
-/

namespace CollatzConjecture.TauStep193834Defs

open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
  LeastLiveSourceRank TauRankReduction

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- The single ray that can request a parent `≡ 193834 (mod 995328)`. -/
def ray0 : RequestRay := ⟨615, 576, 154, 144⟩

/-- The per-ray test: `r` is `ray0`, or `parent r u ≡ 193834 (mod 995328)` is impossible. -/
def sepOK (r : RequestRay) : Bool :=
  decide (r = ray0) ||
    decide (r.parentBase % Nat.gcd r.parentStride 995328 ≠ 193834 % Nat.gcd r.parentStride 995328)

theorem chunk_count' : chunks.length = 295 := by decide +kernel

def sepChunk (c : Nat × Nat × String) : Bool := (decodeChunk c).all sepOK

def sepAt (i : Nat) : Bool := sepChunk (chunks[i]!)

theorem sep_of_all (h : ∀ i, i < 295 → sepAt i = true) : paperRequests.all sepOK = true := by
  have hc : chunks.all sepChunk = true := by
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have small : i < 295 := by simpa only [chunk_count'] using hi
    have checked := h i small
    change sepChunk (chunks[i]!) = true at checked
    rw [getElem!_pos chunks i hi, eq] at checked
    exact checked
  change (initialRequests ++ chunks.flatMap decodeChunk).all sepOK = true
  rw [List.all_append, List.all_flatMap]
  change (initialRequests.all sepOK && chunks.all sepChunk) = true
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hc⟩

/-- Every request for a parent `193834 + 995328 t` has source `4 B - 1`, given the ray test. -/
theorem source_of_parent_of (hsep : paperRequests.all sepOK = true) {r : RequestRay}
    (mem : r ∈ paperRequests) {u t : ℕ}
    (h : parent r u = 193834 + 995328 * t) : source r u = 4 * (193834 + 995328 * t) - 1 := by
  have ok := List.all_eq_true.mp hsep r mem
  simp only [sepOK, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with e | ne
  · subst e
    change 154 + 144 * u = 193834 + 995328 * t at h
    change 615 + 576 * u = 4 * (193834 + 995328 * t) - 1
    omega
  · exfalso
    have g1 : Nat.gcd r.parentStride 995328 ∣ r.parentStride := Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd r.parentStride 995328 ∣ 995328 := Nat.gcd_dvd_right _ _
    generalize Nat.gcd r.parentStride 995328 = g at ne g1 g2
    obtain ⟨m, hm⟩ := g1
    obtain ⟨m2, hm2⟩ := g2
    have e1 : parent r u % g = r.parentBase % g := by
      show (r.parentBase + r.parentStride * u) % g = _
      rw [hm, mul_assoc, Nat.add_mul_mod_self_left]
    have e2 : (193834 + 995328 * t) % g = 193834 % g := by
      calc (193834 + 995328 * t) % g = (193834 + g * (m2 * t)) % g := by
            rw [← mul_assoc, ← hm2]
        _ = 193834 % g := Nat.add_mul_mod_self_left _ _ _
    rw [h, e2] at e1
    exact ne e1.symm

theorem tau_eq_of (hsep : paperRequests.all sepOK = true) {fuel : ℕ → ℕ} {t : ℕ}
    (hit : sparse fuel paperRequests (193834 + 995328 * t) = true) :
    tau fuel paperRequests (193834 + 995328 * t) = 4 * (193834 + 995328 * t) - 1 := by
  obtain ⟨r, mem, u, _, eq, _, live⟩ := sparse_iff.mp hit
  obtain ⟨r', mem', u', src, par, _⟩ :=
    tau_spec (fuel := fuel) (rays := paperRequests) (c := 193834 + 995328 * t)
      ⟨_, r, mem, u, rfl, eq, live⟩
  rw [← src]
  exact source_of_parent_of hsep mem' par

/-- The meeting: `T^12 (4B - 1) = T^4 (735963 + 3779136 t)`. -/
theorem meet (t : ℕ) :
    shortcutStep^[12] (4 * (193834 + 995328 * t) - 1) = shortcutStep^[4] (735963 + 3779136 * t) := by
  have w1 : OneFamilyTernaryGateReturn.walk 12 (775335, 3981312) = some (1241939, 6377292) := by
    decide +kernel
  have w2 : OneFamilyTernaryGateReturn.walk 4 (735963, 3779136) = some (1241939, 6377292) := by
    decide +kernel
  have a : shortcutStep^[12] (775335 + 3981312 * t) = 1241939 + 6377292 * t :=
    OneFamilyTernaryGateReturn.walk_sound 12 w1 t
  have b : shortcutStep^[4] (735963 + 3779136 * t) = 1241939 + 6377292 * t :=
    OneFamilyTernaryGateReturn.walk_sound 4 w2 t
  rw [show 4 * (193834 + 995328 * t) - 1 = 775335 + 3981312 * t by omega, a, b]

theorem step_193834_of (hsep : paperRequests.all sepOK = true) {fuel : ℕ → ℕ} {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (hit : sparse fuel paperRequests (193834 + 995328 * t) = true)
    (below : TriplingAgreementBelowWith (Vtau fuel paperRequests) P (193834 + 995328 * t)) :
    Q P (193834 + 995328 * t) :=
  step_tau_meeting OneFamilyPaperSourceRule.sourceRule_paperRequests paper_ray_bounds hp
    (by omega) hit (by omega) (by omega) (tau_eq_of hsep hit).ge below (meet t)

#print axioms step_193834_of

end CollatzConjecture.TauStep193834Defs
