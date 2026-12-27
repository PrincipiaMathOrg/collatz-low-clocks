import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find

/-!
# A k-step first-return bound for late visitors

General counting lemma of n-23b83234f1 (@svenullrich), formalized
independently. For any map `f : ℕ → ℕ`, `k > 0` and the window
`X = [0, R)`, the points of `X` reached from `X` after at least `k`
steps number at most `k · |f^k(X)|`.

Proof: for a target `y`, take a witness `(x, n)` with `n` least. With
`z = f^k x`, let `t` be the first time `f^t z` lies in `X`. Then
`y = f^(n-k-t) (f^t z)`, and `n - k - t < k`, otherwise `f^t z` would be a
shorter witness. So `y` lies in a window of length `k` starting at the
first return of some `z ∈ f^k(X)`.
-/

namespace CollatzConjecture.FirstReturnVisitors

open Classical

noncomputable section

variable (f : ℕ → ℕ) (k R : ℕ)

/-- Late visitors: points of `[0,R)` that are `f^n x` for some `x < R`
and `n ≥ k`. -/
def late : Finset ℕ :=
  (Finset.range R).filter (fun y => ∃ x < R, ∃ n, k ≤ n ∧ f^[n] x = y)

/-- The `k`-step image of the window. -/
def image : Finset ℕ := (Finset.range R).image (f^[k])

/-- First return of `z` into `[0,R)` (or `0` if there is none). -/
def ret (z : ℕ) : ℕ :=
  if h : ∃ t, f^[t] z < R then f^[Nat.find h] z else 0

/-- Every late visitor is reached within `k` steps from the first return of
some point of the `k`-step image. -/
theorem window {y : ℕ} (hk : 0 < k) (hy : y ∈ late f k R) :
    ∃ z ∈ image f k R, ∃ s < k, f^[s] (ret f R z) = y := by
  simp only [late, Finset.mem_filter, Finset.mem_range] at hy
  obtain ⟨yR, hex⟩ := hy
  have hex' : ∃ n, k ≤ n ∧ ∃ x < R, f^[n] x = y := by
    obtain ⟨x, xR, n, kn, e⟩ := hex
    exact ⟨n, kn, x, xR, e⟩
  set n := Nat.find hex' with hn
  obtain ⟨kn, x, xR, e⟩ := Nat.find_spec hex'
  set z := f^[k] x with hz
  have zmem : z ∈ image f k R := by
    simp only [image, Finset.mem_image, Finset.mem_range]
    exact ⟨x, xR, rfl⟩
  -- z returns: f^(n-k) z = y < R
  have zy : f^[n-k] z = y := by
    rw [hz, ← Function.iterate_add_apply, Nat.sub_add_cancel kn, e]
  have hr : ∃ t, f^[t] z < R := ⟨n-k, by rw [zy]; exact yR⟩
  set t := Nat.find hr with ht
  have tle : t ≤ n - k := Nat.find_min' hr (by rw [zy]; exact yR)
  have retz : ret f R z = f^[t] z := by
    unfold ret
    rw [dif_pos hr]
  have tR : f^[t] z < R := Nat.find_spec hr
  refine ⟨z, zmem, n - k - t, ?_, ?_⟩
  · by_contra big
    rw [Nat.not_lt] at big
    -- (f^t z, n-k-t) is a shorter eligible witness
    have short : k ≤ n - k - t ∧ ∃ x' < R, f^[n-k-t] x' = y := by
      refine ⟨big, f^[t] z, tR, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel tle, zy]
    have := Nat.find_min hex' (show n - k - t < n by omega)
    exact this short
  · rw [retz, ← Function.iterate_add_apply, Nat.sub_add_cancel tle, zy]

/-- **Visitor bound.** `|late| ≤ k · |f^k([0,R))|`. -/
theorem visitors (hk : 0 < k) :
    (late f k R).card ≤ k * (image f k R).card := by
  have sub : late f k R ⊆
      ((image f k R) ×ˢ (Finset.range k)).image (fun p => f^[p.2] (ret f R p.1)) := by
    intro y hy
    obtain ⟨z, zm, s, sk, e⟩ := window f k R hk hy
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    exact ⟨z, s, ⟨zm, sk⟩, e⟩
  calc (late f k R).card
      ≤ (((image f k R) ×ˢ (Finset.range k)).image
          (fun p => f^[p.2] (ret f R p.1))).card := Finset.card_le_card sub
    _ ≤ ((image f k R) ×ˢ (Finset.range k)).card := Finset.card_image_le
    _ = k * (image f k R).card := by
        rw [Finset.card_product, Finset.card_range, Nat.mul_comm]

#print axioms window
#print axioms visitors

end
end CollatzConjecture.FirstReturnVisitors
