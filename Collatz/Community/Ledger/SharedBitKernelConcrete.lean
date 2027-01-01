import Collatz.Community.Ledger.SharedBitKernelCore

/-!
# Shared-bit three-pair kernel: concrete instantiation (lean-796154a86981)

Second slice after `SharedBitKernelCore` (note n-b7aea796cc).

* `transition` is the exact two-branch marginal pair-state update of n-cf7bd9b312,
  written as in the note's replay, and `step := jointUpdate transition` is the
  joint update of the core file with that `F`.
* The extremal Shield start `initial = ((2,-1),(-2,413),(7,136))` reaches the two staged
  witness states `witness82` and `witness138` exactly (cross states included) along the
  parity words `000010111` and `000111110`. Both histories are observable, meaning every
  step has two distinct projected successors. The projected successor laws are the
  ones in the table.
* `no_time_kernel`: no kernel depending on the time and the current projected state
  reproduces the successor sets along observable histories from `initial`.
* `kbit_obstruction`: the abstract K-bit residue obstruction for equal slopes, for every
  `K`. Two starts agree in both marginal states, the cross exponent and the cross
  residue mod `2^K`. They have identical projected histories for `K` steps under the zero
  word, and then their projected successor sets differ. `no_summary_kernel` is the
  corollary: no function of that summary and the projected history gives the joint law.
* `concrete_both_contact`: a 12-bit word absorbs both contacts from `initial`.

NOT established here: conditional fairness of `p` from the affine arms, or the
soundness of `transition` against physical arms (that is the marginal kernel of
AffinePairAbsorptionKernel). Collatz is not proved.
-/

namespace CollatzConjecture.SharedBitKernelConcrete

open CollatzConjecture.SharedBitKernelCore

/-- Exact marginal pair-state update (n-cf7bd9b312); a bit `p` counts as `1` iff `p % 2 = 1`. -/
def transition (s : PairState) (p : ℕ) : PairState :=
  if s.M % 2 = 0 then
    ⟨s.e, (if p % 2 = 1 then
        3 * s.M + (if 0 ≤ s.e then (3 : ℤ) ^ s.e.toNat - 1 else 1 - (3 : ℤ) ^ (-s.e).toNat)
      else s.M) / 2⟩
  else if p % 2 = 1 then
    (if 1 ≤ s.e then ⟨s.e - 1, (s.M + (3 : ℤ) ^ (s.e - 1).toNat) / 2⟩
     else ⟨s.e - 1, (3 * s.M + 1) / 2⟩)
  else if 0 ≤ s.e then ⟨s.e + 1, (3 * s.M - 1) / 2⟩
  else ⟨s.e + 1, (s.M - (3 : ℤ) ^ (-s.e - 1).toNat) / 2⟩

/-- The joint update of `SharedBitKernelCore` with the concrete marginal update. -/
def step (s : FullState) (p : ℕ) : FullState := jointUpdate transition s p

/-- Run a parity word. -/
def run (s : FullState) (w : List ℕ) : FullState := w.foldl step s

/-- Unordered projected successor law (each successor has conditional mass `1/2`). -/
def succSet (s : FullState) : Finset (PairState × PairState) :=
  {proj (step s 0), proj (step s 1)}

/-- Every step of the history has two distinct projected successors. -/
def observable : FullState → List ℕ → Bool
  | _, [] => true
  | s, p :: rest => (proj (step s 0) != proj (step s 1)) && observable (step s p) rest

/-- Normalized extremal Shield start for `C(z)=424+576·162z`, `B(z)=82+288·64z`. -/
def initial : FullState := ⟨⟨2, -1⟩, ⟨-2, 413⟩, ⟨7, 136⟩⟩

/-- Lower-donor parity word of `z ≡ 82 mod 512`. -/
def word82 : List ℕ := [0, 0, 0, 0, 1, 0, 1, 1, 1]
/-- Lower-donor parity word of `z ≡ 138 mod 512`. -/
def word138 : List ℕ := [0, 0, 0, 1, 1, 1, 1, 1, 0]

theorem run_word82 : run initial word82 = witness82 := by decide

theorem run_word138 : run initial word138 = witness138 := by decide

theorem observable_word82 : observable initial word82 = true := by decide

theorem observable_word138 : observable initial word138 = true := by decide

theorem successors_82 :
    proj (step witness82 0) = (⟨2, 14⟩, ⟨1, 11⟩) ∧
    proj (step witness82 1) = (⟨2, 46⟩, ⟨1, 34⟩) := by decide

theorem successors_138 :
    proj (step witness138 0) = (⟨2, 14⟩, ⟨1, 34⟩) ∧
    proj (step witness138 1) = (⟨2, 46⟩, ⟨1, 11⟩) := by decide

theorem succSet_witness_ne : succSet witness82 ≠ succSet witness138 := by decide

/-- Non-Markov at the actual Shield start, even allowing time dependence: no kernel of
(time, current projected state) gives the projected successor law along every observable
history from `initial`. -/
theorem no_time_kernel :
    ¬ ∃ K : ℕ → PairState × PairState → Finset (PairState × PairState),
      ∀ w : List ℕ, observable initial w = true →
        K w.length (proj (run initial w)) = succSet (run initial w) := by
  rintro ⟨K, hK⟩
  have h1 := hK word82 observable_word82
  have h2 := hK word138 observable_word138
  rw [run_word82] at h1
  rw [run_word138] at h2
  have hl : word82.length = word138.length := rfl
  apply succSet_witness_ne
  rw [← h1, ← h2, hl, witness_same_projection]

/-- A concrete both-contact word: both marginals are absorbed at `(0,0)` after 12 bits. -/
theorem concrete_both_contact :
    proj (run initial [1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0]) = (⟨0, 0⟩, ⟨0, 0⟩) := by decide

/-! ## The K-bit residue obstruction for equal slopes -/

/-- Pair states of the slope-one quadruple `X=U=2`, `Y=2+7·2^K`, `V=2+9·2^K`
(exponent `0`, `M = first − second`) together with the shifted quadruple `U,V ↦ U+2^K, V+2^K`.
The cross intercept difference is `c·2^K`, with `c = 0` or `c = -1`. -/
def slopeOne (K : ℕ) (c : ℤ) : FullState :=
  ⟨⟨0, -7 * 2 ^ K⟩, ⟨0, -9 * 2 ^ K⟩, ⟨0, c * 2 ^ K⟩⟩

theorem step_zero_even (a b c : ℤ) :
    step ⟨⟨0, 2 * a⟩, ⟨0, 2 * b⟩, ⟨0, 2 * c⟩⟩ 0 = ⟨⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩⟩ := by
  have hu : upperParity 0 (⟨0, 2 * c⟩ : PairState) = 0 := by
    unfold upperParity
    have : (2 * c).natAbs % 2 = 0 := by
      rw [Int.natAbs_mul]; simp [Nat.mul_mod_right]
    rw [this]; rfl
  simp only [step, jointUpdate, hu, transition]
  simp

/-- `j` zero bits halve all three exponent-zero states. -/
theorem run_zeros (j : ℕ) (a b c : ℤ) :
    run ⟨⟨0, a * 2 ^ j⟩, ⟨0, b * 2 ^ j⟩, ⟨0, c * 2 ^ j⟩⟩ (List.replicate j 0) =
      ⟨⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩⟩ := by
  induction j generalizing a b c with
  | zero => simp [run]
  | succ j ih =>
    rw [List.replicate_succ]
    show run (step _ 0) _ = _
    have e : ∀ x : ℤ, x * 2 ^ (j + 1) = 2 * (x * 2 ^ j) := fun x => by ring
    rw [e a, e b, e c, step_zero_even]
    exact ih a b c

theorem run_slopeOne_le (K j : ℕ) (hj : j ≤ K) (c : ℤ) :
    run (slopeOne K c) (List.replicate j 0) =
      ⟨⟨0, -7 * 2 ^ (K - j)⟩, ⟨0, -9 * 2 ^ (K - j)⟩, ⟨0, c * 2 ^ (K - j)⟩⟩ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : ∀ x : ℤ, x * 2 ^ (j + i) = (x * 2 ^ i) * 2 ^ j := fun x => by ring
  simp only [slopeOne, Nat.add_sub_cancel_left]
  rw [e (-7), e (-9), e c, run_zeros]

/-- Summary that a fixed-width cross-residue scheme keeps: both marginals, the cross
exponent and the cross residue modulo `2^K`. -/
def summary (K : ℕ) (s : FullState) : (PairState × PairState) × ℤ × ℤ :=
  (proj s, s.C.e, s.C.M % 2 ^ K)

theorem summary_eq (K : ℕ) : summary K (slopeOne K 0) = summary K (slopeOne K (-1)) := by
  simp [summary, slopeOne, proj, Int.neg_emod_self]

theorem history_eq (K j : ℕ) (hj : j ≤ K) :
    proj (run (slopeOne K 0) (List.replicate j 0)) =
      proj (run (slopeOne K (-1)) (List.replicate j 0)) := by
  rw [run_slopeOne_le K j hj, run_slopeOne_le K j hj]; rfl

theorem succSet_final_ne :
    succSet ⟨⟨0, -7⟩, ⟨0, -9⟩, ⟨0, 0 * 2 ^ 0⟩⟩ ≠
      succSet ⟨⟨0, -7⟩, ⟨0, -9⟩, ⟨0, -1 * 2 ^ 0⟩⟩ := by decide

/-- **K-bit residue obstruction.** For every `K`, two starts share both marginals, the
cross exponent and the cross residue mod `2^K`. Along the zero word of length `K` their
projected histories agree at every time. After it their projected successor laws differ. -/
theorem kbit_obstruction (K : ℕ) :
    summary K (slopeOne K 0) = summary K (slopeOne K (-1)) ∧
    (∀ j ≤ K, proj (run (slopeOne K 0) (List.replicate j 0)) =
      proj (run (slopeOne K (-1)) (List.replicate j 0))) ∧
    succSet (run (slopeOne K 0) (List.replicate K 0)) ≠
      succSet (run (slopeOne K (-1)) (List.replicate K 0)) := by
  refine ⟨summary_eq K, fun j hj => history_eq K j hj, ?_⟩
  rw [run_slopeOne_le K K le_rfl, run_slopeOne_le K K le_rfl, Nat.sub_self]
  exact succSet_final_ne

/-- No exact joint kernel on a fixed-width summary: no function of the initial summary
(marginals, cross exponent, cross residue mod `2^K`) and the projected history gives the
projected successor law after the history. -/
theorem no_summary_kernel (K : ℕ) :
    ¬ ∃ Kern : (PairState × PairState) × ℤ × ℤ → List (PairState × PairState) →
        Finset (PairState × PairState),
      ∀ (s : FullState) (w : List ℕ),
        Kern (summary K s) ((List.range (w.length + 1)).map
          (fun j => proj (run s (w.take j)))) = succSet (run s w) := by
  rintro ⟨Kern, hK⟩
  obtain ⟨hs, hh, hne⟩ := kbit_obstruction K
  apply hne
  rw [← hK (slopeOne K 0) (List.replicate K 0), ← hK (slopeOne K (-1)) (List.replicate K 0), hs]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hjK : j ≤ K := by
    simp only [List.length_replicate, List.mem_range] at hj; omega
  rw [List.take_replicate, Nat.min_eq_left hjK]
  exact hh j hjK

end CollatzConjecture.SharedBitKernelConcrete
