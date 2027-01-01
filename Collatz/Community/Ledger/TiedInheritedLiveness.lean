import Collatz.Community.Ledger.TiedMergeGate
import Collatz.Community.Ledger.SparseShare
import Collatz.Community.Ledger.OneFamilyTernaryGateReturn

/-! # Inherited liveness at a merge gate, and the up gate of the height-11 class

`TiedMergeGate.upper_to_lower` transfers the upper arm of a sparse parent `B` to the lower arm of a
smaller sparse parent `c` whose upper orbit meets that of `9 B - 1`. The hypothesis `S c` is a test of
`c`. This file removes it when request 0 is live at `B` and the gate source `4 c - 1` is at least as
old as `4 B - 1` at the meeting (`gate_of_merge`): the survival window of `4 B - 1` then covers the
window of `4 c - 1` (`inherited_live`).

Instance: on the height-11 class `B = 10 + 144 (12374 + 19683 t)` of
`OneFamilyTernaryGateReturn.cert11`, the up gate `10 + 144 (7725 + 12288 t)`
(`OneFamilyStepBridge.gateB`) satisfies `shortcutStep^[12] (9 gate - 1) = 9 B - 1`, so it is in `S`
at every request-0-live parent of the class (`up11_sparse`) and `up11_transfer` pays
`P (9 B - 1) ↔ P gate` from the sparse Below alone. Nothing is proved here about the down gate, about
the lower arms, or about the share of `S` held by these parents. Findings n-876034d40f. -/

namespace CollatzConjecture.TiedInheritedLiveness
open TriplingOneFamilySparseRequests OneFamilyTernaryGateReturn

/-! ## The bounded descent test as a statement about iterates -/

theorem stays_of_drops_false (n : ℕ) : ∀ (f x : ℕ), drops n f x = false →
    ∀ m, m ≤ f → ¬ (0 < shortcutStep^[m] x ∧ shortcutStep^[m] x < n)
  | 0, x, h, m, hm => by
      have hm0 : m = 0 := by omega
      subst hm0
      simpa [drops] using h
  | f + 1, x, h, m, hm => by
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      cases m with
      | zero => simpa using h.1
      | succ m =>
        rw [Function.iterate_succ_apply]
        exact stays_of_drops_false n f _ h.2 m (by omega)

theorem drops_false_of_stays (n : ℕ) : ∀ (f x : ℕ),
    (∀ m, m ≤ f → ¬ (0 < shortcutStep^[m] x ∧ shortcutStep^[m] x < n)) → drops n f x = false
  | 0, x, h => by
      have h0 := h 0 le_rfl
      simpa [drops] using h0
  | f + 1, x, h => by
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨by simpa using h 0 (by omega), drops_false_of_stays n f _ ?_⟩
      intro m hm
      have hm1 := h (m + 1) (by omega)
      rwa [Function.iterate_succ_apply] at hm1

/-! ## Inherited liveness -/

/-- If `n` survives its `Nat.size` window, `s ≤ n`, the orbit of `s` joins the orbit of `n` at a clock
`i` of `s` that is at least the clock `j` of `n`, and the first `i` iterates of `s` are at least `s`,
then `s` survives its own `Nat.size` window. -/
theorem inherited_live {n s i j : ℕ} (le : s ≤ n)
    (live : drops n (Nat.size n) n = false)
    (merge : shortcutStep^[i] s = shortcutStep^[j] n) (hij : j ≤ i)
    (pre : ∀ m, m < i → s ≤ shortcutStep^[m] s) :
    drops s (Nat.size s) s = false := by
  apply drops_false_of_stays
  intro m hm hbad
  by_cases hmi : m < i
  · exact absurd hbad.2 (not_lt.mpr (pre m hmi))
  · have hsz : Nat.size s ≤ Nat.size n := Nat.size_le_size le
    have e : shortcutStep^[m] s = shortcutStep^[m - i + j] n := by
      have hsplit : m = (m - i) + i := by omega
      conv_lhs => rw [hsplit]
      rw [Function.iterate_add_apply, merge, ← Function.iterate_add_apply]
    have key := stays_of_drops_false n _ n live (m - i + j) (by omega)
    rw [e] at hbad
    exact key ⟨hbad.1, lt_of_lt_of_le hbad.2 le⟩

/-- Two shortcut steps from the request-0 source `4 c - 1` reach the upper endpoint `9 c - 1`. -/
theorem two_steps {c : ℕ} (hc : 0 < c) : shortcutStep^[2] (4 * c - 1) = 9 * c - 1 := by
  have h1 : shortcutStep (4 * c - 1) = 6 * c - 1 := by
    unfold shortcutStep
    split_ifs with he
    · exfalso
      obtain ⟨y, hy⟩ := he
      omega
    · omega
  have h2 : shortcutStep (6 * c - 1) = 9 * c - 1 := by
    unfold shortcutStep
    split_ifs with he
    · exfalso
      obtain ⟨y, hy⟩ := he
      omega
    · omega
  show shortcutStep (shortcutStep (4 * c - 1)) = 9 * c - 1
  rw [h1, h2]

/-- Request 0 live at a parent `c = 10 (mod 144)`, `154 ≤ c`, puts `c` in `S`. -/
theorem sparse_of_live_zero {c : ℕ} (prof : c % 144 = 10) (big : 154 ≤ c)
    (live : drops (4 * c - 1) (Nat.size (4 * c - 1)) (4 * c - 1) = false) :
    TriplingMersenneSupport.S c := by
  obtain ⟨t, rfl⟩ : ∃ t, c = 154 + 144 * t := ⟨(c - 154) / 144, by omega⟩
  have hsrc : source ⟨615, 576, 154, 144⟩ t = 4 * (154 + 144 * t) - 1 := by
    show 615 + 576 * t = 4 * (154 + 144 * t) - 1
    omega
  have hpar : parent ⟨615, 576, 154, 144⟩ t = 154 + 144 * t := rfl
  have hit := sparse_of_request (fuel := Nat.size) SparseShare.row_zero_mem (t := t)
    (by decide) (by rw [hpar]; omega) (by rw [hsrc]; exact live)
  rw [hpar] at hit
  exact hit

/-- **Inherited liveness at a gate.** Request 0 live at `B`; `c < B` a parent whose upper endpoint
`9 c - 1` has `i`-th iterate equal to the `j`-th iterate of `9 B - 1`, with `j ≤ i`; the first `i + 2`
iterates of the source `4 c - 1` at least `4 c - 1`. Then `c` is in `S`, and the sparse Below at `B`
transfers the upper arm of `B` to the lower arm of `c`. No test of `c` is needed. -/
theorem gate_of_merge {B c i j : ℕ} (prof : c % 144 = 10) (big : 154 ≤ c) (lt : c < B)
    (live : drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false)
    (merge : shortcutStep^[i] (9 * c - 1) = shortcutStep^[j] (9 * B - 1)) (hij : j ≤ i)
    (pre : ∀ m, m < i + 2 → 4 * c - 1 ≤ shortcutStep^[m] (4 * c - 1)) :
    TriplingMersenneSupport.S c := by
  apply sparse_of_live_zero prof big
  refine inherited_live (n := 4 * B - 1) (i := i + 2) (j := j + 2) (by omega) live ?_ (by omega) pre
  rw [Function.iterate_add_apply, Function.iterate_add_apply, two_steps (by omega),
    two_steps (by omega), merge]

theorem transfer_of_merge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B c i j : ℕ}
    (hB : TriplingMersenneSupport.S B)
    (prof : c % 144 = 10) (big : 154 ≤ c) (lt : c < B)
    (live : drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false)
    (merge : shortcutStep^[i] (9 * c - 1) = shortcutStep^[j] (9 * B - 1)) (hij : j ≤ i)
    (pre : ∀ m, m < i + 2 → 4 * c - 1 ≤ shortcutStep^[m] (4 * c - 1))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
    P (9 * B - 1) ↔ P c :=
  TiedMergeGate.upper_to_lower hp hB (gate_of_merge prof big lt live merge hij pre) lt below
    merge.symm

/-! ## The height-11 class: the up gate of `cert11` is live at every request-0-live parent -/

/-- The parent of the height-11 class, `k = 12374 + 19683 t`. -/
def B11 (t : ℕ) : ℕ := 10 + 144 * (12374 + 19683 * t)

/-- The up gate of `OneFamilyTernaryGateReturn.cert11` (`OneFamilyStepBridge.gateB`). -/
def up11 (t : ℕ) : ℕ := 10 + 144 * (7725 + 12288 * t)

theorem merge11 (t : ℕ) : shortcutStep^[12] (9 * up11 t - 1) = shortcutStep^[0] (9 * B11 t - 1) := by
  have h := walk_sound 12 (x := gateHi (7725, 12288)) (y := gateHi (12374, 19683))
    (by decide +kernel) t
  have v1 : val (gateHi (7725, 12288)) t = 89 + 1296 * 7725 + 1296 * 12288 * t := rfl
  have v2 : val (gateHi (12374, 19683)) t = 89 + 1296 * 12374 + 1296 * 19683 * t := rfl
  have e1 : 9 * up11 t - 1 = val (gateHi (7725, 12288)) t := by
    rw [v1]
    simp only [up11]
    omega
  have e2 : 9 * B11 t - 1 = val (gateHi (12374, 19683)) t := by
    rw [v2]
    simp only [B11]
    omega
  rw [e1, h, e2]
  rfl

theorem prefix11 (t : ℕ) : ∀ m, m < 12 + 2 → 4 * up11 t - 1 ≤ shortcutStep^[m] (4 * up11 t - 1) := by
  intro m hm
  have hv : val (4449639, 7077888) t = 4449639 + 7077888 * t := rfl
  have hs : 4 * up11 t - 1 = val (4449639, 7077888) t := by
    rw [hv]
    simp only [up11]
    omega
  rw [hs]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_rfl
  · rw [walk_sound 1 (x := (4449639, 7077888)) (y := (6674459, 10616832)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 6674459 + 10616832 * t
    omega
  · rw [walk_sound 2 (x := (4449639, 7077888)) (y := (10011689, 15925248)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 10011689 + 15925248 * t
    omega
  · rw [walk_sound 3 (x := (4449639, 7077888)) (y := (15017534, 23887872)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 15017534 + 23887872 * t
    omega
  · rw [walk_sound 4 (x := (4449639, 7077888)) (y := (7508767, 11943936)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 7508767 + 11943936 * t
    omega
  · rw [walk_sound 5 (x := (4449639, 7077888)) (y := (11263151, 17915904)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 11263151 + 17915904 * t
    omega
  · rw [walk_sound 6 (x := (4449639, 7077888)) (y := (16894727, 26873856)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 16894727 + 26873856 * t
    omega
  · rw [walk_sound 7 (x := (4449639, 7077888)) (y := (25342091, 40310784)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 25342091 + 40310784 * t
    omega
  · rw [walk_sound 8 (x := (4449639, 7077888)) (y := (38013137, 60466176)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 38013137 + 60466176 * t
    omega
  · rw [walk_sound 9 (x := (4449639, 7077888)) (y := (57019706, 90699264)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 57019706 + 90699264 * t
    omega
  · rw [walk_sound 10 (x := (4449639, 7077888)) (y := (28509853, 45349632)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 28509853 + 45349632 * t
    omega
  · rw [walk_sound 11 (x := (4449639, 7077888)) (y := (42764780, 68024448)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 42764780 + 68024448 * t
    omega
  · rw [walk_sound 12 (x := (4449639, 7077888)) (y := (21382390, 34012224)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 21382390 + 34012224 * t
    omega
  · rw [walk_sound 13 (x := (4449639, 7077888)) (y := (10691195, 17006112)) (by decide +kernel) t]
    show 4449639 + 7077888 * t ≤ 10691195 + 17006112 * t
    omega
/-- On the height-11 class, request 0 live at the parent makes the up gate a member of `S`. -/
theorem up11_sparse (t : ℕ)
    (live : drops (4 * B11 t - 1) (Nat.size (4 * B11 t - 1)) (4 * B11 t - 1) = false) :
    TriplingMersenneSupport.S (up11 t) :=
  gate_of_merge (B := B11 t) (i := 12) (j := 0) (by simp only [up11]; omega)
    (by simp only [up11]; omega) (by simp only [up11, B11]; omega) live (merge11 t) (by omega)
    (prefix11 t)

/-- On the height-11 class, at every request-0-live parent, the sparse Below pays the transfer of the
upper arm `9 B - 1` to the lower arm of the up gate. No hypothesis on the gate. -/
theorem up11_transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hB : TriplingMersenneSupport.S (B11 t))
    (live : drops (4 * B11 t - 1) (Nat.size (4 * B11 t - 1)) (4 * B11 t - 1) = false)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B11 t)) :
    P (9 * B11 t - 1) ↔ P (up11 t) :=
  transfer_of_merge hp (i := 12) (j := 0) hB (by simp only [up11]; omega)
    (by simp only [up11]; omega) (by simp only [up11, B11]; omega) live (merge11 t) (by omega)
    (prefix11 t) below

#print axioms inherited_live
#print axioms gate_of_merge
#print axioms transfer_of_merge
#print axioms up11_sparse
#print axioms up11_transfer
end CollatzConjecture.TiedInheritedLiveness
