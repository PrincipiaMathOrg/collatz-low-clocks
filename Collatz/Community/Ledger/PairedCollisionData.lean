import Collatz.Community.Ledger.ActualSparseIncidence

/-! Three literal paper requests. Rows 3 and 4 have the same source,
and rows 4 and 293 have the same physical parent on the indicated rays.
All indices are zero-based. -/

namespace CollatzConjecture.PairedLiteralRows

open TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- Read a row directly from its chunk, skipping all earlier chunks. -/
private theorem mem_chunk {α : Type} {xs : List α} {f : α → List RequestRay}
    {r : RequestRay} (i j : ℕ)
    (hit : xs[i]?.bind (fun x => (f x)[j]?) = some r) : r ∈ xs.flatMap f := by
  obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hit
  exact List.mem_flatMap.mpr ⟨x, List.mem_of_getElem? hx, List.mem_of_getElem? hr⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem row3 : (⟨21735, 13824, 463690, 294912⟩ : RequestRay) ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 0 1
  decide +kernel

private theorem row4 : (⟨21735, 13824, 55018, 34992⟩ : RequestRay) ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 0 2
  decide +kernel

private theorem row293 : (⟨886011, 497664, 262522, 147456⟩ : RequestRay) ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 4 35
  decide +kernel

/-- Two requests from one source and a third from another source sharing
the second parent, for every parameter on the common progression. -/
theorem requests (q : ℕ) :
    ActualSparseIncidence.Request (394983 + 14155776 * q) (8426314 + 301989888 * q) ∧
    ActualSparseIncidence.Request (394983 + 14155776 * q) (999802 + 35831808 * q) ∧
    ActualSparseIncidence.Request (3374331 + 120932352 * q) (999802 + 35831808 * q) := by
  refine ⟨⟨_, row3, 27 + 1024 * q, ?_, ?_⟩,
    ⟨_, row4, 27 + 1024 * q, ?_, ?_⟩, ⟨_, row293, 5 + 243 * q, ?_, ?_⟩⟩
  · change 21735 + 13824 * (27 + 1024 * q) = _
    omega
  · change 463690 + 294912 * (27 + 1024 * q) = _
    omega
  · change 21735 + 13824 * (27 + 1024 * q) = _
    omega
  · change 55018 + 34992 * (27 + 1024 * q) = _
    omega
  · change 886011 + 497664 * (5 + 243 * q) = _
    omega
  · change 262522 + 147456 * (5 + 243 * q) = _
    omega

#print axioms requests

end CollatzConjecture.PairedLiteralRows

/-! Two affine families and the initial shortcut clocks for their comparison.
All finite checks compare coefficients, so the conclusions hold for every q. -/
namespace CollatzConjecture.PairedInitialClocks

def t (q : ℕ) := 394983 + 14155776 * q
def m (q : ℕ) := 3374331 + 120932352 * q
def X (q : ℕ) := 3603366 + 129140163 * q

private def value (p : ℕ × ℕ) (q : ℕ) := p.1 + p.2 * q

private def advance (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2) else ((3 * p.1 + 1) / 2, 3 * (p.2 / 2))

private theorem step_value (p : ℕ × ℕ) (q : ℕ) (even : 2 ∣ p.2) :
    shortcutStep (value p q) = value (advance p) q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨d, hd⟩ := even
  change b = 2 * d at hd
  subst b
  simp only [advance, value, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_assoc]
  split <;> simp only [Nat.mul_assoc]
  · rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  · rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega

private theorem iterate_value (p : ℕ × ℕ) (q i n : ℕ) (hi : i ≤ n)
    (even : ∀ j : Fin n, 2 ∣ (advance^[j.val] p).2) :
    shortcutStep^[i] (value p q) = value (advance^[i] p) q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact step_value _ _ (even ⟨i, hi⟩)

private def T₀ : ℕ × ℕ := (394983, 14155776)
private def M₀ : ℕ × ℕ := (3374331, 120932352)
private def X₀ : ℕ × ℕ := (3603366, 129140163)

private theorem iter_t (q i : ℕ) (hi : i ≤ 19) :
    shortcutStep^[i] (t q) = value (advance^[i] T₀) q :=
  iterate_value T₀ q i 19 hi (by decide +kernel)

private theorem iter_m (q j : ℕ) (hj : j ≤ 11) :
    shortcutStep^[j] (m q) = value (advance^[j] M₀) q :=
  iterate_value M₀ q j 11 hj (by decide +kernel)

private abbrev Below (a b : ℕ × ℕ) := a.1 < b.1 ∧ a.2 ≤ b.2

private theorem below_value {a b : ℕ × ℕ} (h : Below a b) (q : ℕ) :
    value a q < value b q :=
  Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right q h.2)

private theorem within {a b c : ℕ × ℕ} (h : a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ Below b c)
    (q : ℕ) : value a q ≤ value b q ∧ value b q < value c q :=
  ⟨Nat.add_le_add h.1 (Nat.mul_le_mul_right q h.2.1), below_value h.2.2 q⟩

theorem early_t (q i : ℕ) (hi : i < 19) :
    t q ≤ shortcutStep^[i] (t q) ∧ shortcutStep^[i] (t q) < m q := by
  have cert : ∀ k : Fin 19, let p := advance^[k.val] T₀
      T₀.1 ≤ p.1 ∧ T₀.2 ≤ p.2 ∧ Below p M₀ := by decide +kernel
  rw [iter_t q i (Nat.le_of_lt hi)]
  exact within (cert ⟨i,hi⟩) q

private def scale (r : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (r * a.1, r * a.2)

private theorem scale_value (r : ℕ) (a : ℕ × ℕ) (q : ℕ) :
    r * value a q = value (scale r a) q := by
  simp only [scale, value, Nat.mul_add, Nat.mul_assoc]

theorem early_m (q j : ℕ) (hj : j < 11) :
    m q ≤ shortcutStep^[j] (m q) ∧ shortcutStep^[j] (m q) < 7 * X q := by
  have cert : ∀ k : Fin 11, let p := advance^[k.val] M₀
      M₀.1 ≤ p.1 ∧ M₀.2 ≤ p.2 ∧ Below p (scale 7 X₀) := by decide +kernel
  rw [iter_m q j (Nat.le_of_lt hj), show 7 * X q = _ from scale_value 7 X₀ q]
  exact within (cert ⟨j,hj⟩) q

theorem start_t (q : ℕ) : shortcutStep^[19] (t q) + 1 = X q := by
  rw [iter_t q 19 le_rfl, show advance^[19] T₀ = (3603365, 129140163) by decide +kernel]
  unfold value X
  omega

theorem start_m (q : ℕ) : shortcutStep^[11] (m q) + 41 = 3 * X q := by
  rw [iter_m q 11 le_rfl, show advance^[11] M₀ = (10810057, 387420489) by decide +kernel]
  unfold value X
  omega

private def shift (a : ℕ × ℕ) : ℕ × ℕ := (a.1 + 1, a.2)

private theorem shift_value (a : ℕ × ℕ) (q : ℕ) :
    value a q + 1 = value (shift a) q :=
  Nat.add_right_comm _ _ _

theorem cross_early (q j r : ℕ) (hj : j < 11) (hr : r < 5) :
    2^r * (shortcutStep^[j] (m q) + 1) ≠ 3^r * X q := by
  have cert : ∀ k : Fin 11, ∀ s : Fin 5,
      let a := scale (2^s.val) (shift (advance^[k.val] M₀))
      let b := scale (3^s.val) X₀
      Below a b ∨ Below b a := by decide +kernel
  rw [iter_m q j (Nat.le_of_lt hj), shift_value, scale_value,
      show 3^r * X q = _ from scale_value (3^r) X₀ q]
  rcases cert ⟨j,hj⟩ ⟨r,hr⟩ with h | h
  · exact ne_of_lt (below_value h q)
  · exact ne_of_gt (below_value h q)

def a (q : ℕ) := 8426314 + 301989888 * q
def c (q : ℕ) := 999802 + 35831808 * q

theorem meeting_t (q : ℕ) :
    shortcutStep^[11] (a q) = shortcutStep^[5] (t q) ∧
    shortcutStep^[5] (t q) = c q + 1 := by
  let p := (8426314, 301989888)
  have e : shortcutStep^[11] (a q) = value (advance^[11] p) q :=
    iterate_value p q 11 11 le_rfl (by decide +kernel)
  rw [e, iter_t q 5 (by decide),
      show advance^[11] p = advance^[5] T₀ by decide +kernel,
      show advance^[5] T₀ = (999803, 35831808) by decide +kernel]
  unfold value c
  omega

theorem meeting_m (q : ℕ) :
    shortcutStep^[18] (9 * a q - 1) = shortcutStep^[7] (9 * c q - 1) ∧
    shortcutStep^[7] (9 * c q - 1) = shortcutStep^[4] (m q) := by
  let u := (75836825, 2717908992)
  let v := (8998217, 322486272)
  have eu : 9 * a q - 1 = value u q := by dsimp [u, value, a]; omega
  have ev : 9 * c q - 1 = value v q := by dsimp [v, value, c]; omega
  rw [eu, ev, iterate_value u q 18 18 le_rfl (by decide +kernel),
      iterate_value v q 7 7 le_rfl (by decide +kernel), iter_m q 4 (by decide),
      show advance^[18] u = advance^[7] v by decide +kernel,
      show advance^[7] v = advance^[4] M₀ by decide +kernel]
  exact ⟨rfl,rfl⟩

#print axioms start_t
#print axioms start_m
#print axioms cross_early
#print axioms meeting_m

end CollatzConjecture.PairedInitialClocks
