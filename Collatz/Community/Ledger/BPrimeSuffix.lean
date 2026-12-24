import Mathlib

/-!
# All-zero suffix predecessors + Lemma B-prime (abstract core)

Part `lean-280ba41f576b`.  Two abstract pieces of the backward/MITM
formal skeleton toward `dl ≥ 12` / near-minimal swap1 certification,
hence toward `noDivergentOrbit`/`noNontrivialCycle`:

1. All-zero suffix predecessor characterization: with `sw = 0`, the two
   predecessor types `(hh, 2*bb)` and `(hh+1, 2*bb + 3^hh)` are recovered
   from the parity of `b`, and the predecessor map is injective.
   (The counting bijection `2^(s-1)` / binomial distribution is *not*
   proved here; it remains the explicit remaining goal, per the part
   text fallback.  Earlier stage files landed only the counting core
   `card (Fin (s-1) → Bool) = 2^(s-1)` abstractly.)
2. Lemma B-prime: for odd positions `p j` (`j < ob`, `ob ≥ 2`) with
   `e0 + j ≤ p j` and last position `p (ob-1) = L - 1`,
   `C = ∑ j, 3^(ob-1-j) * 2^(p j) ≥ 2^(L-1) + 3 * 2^e0 * (3^(ob-1) - 2^(ob-1))`,
   plus the swap0 corollary given `Cb - Ca = 3^ob - 3^oa`.

`q_last = 2` globally is false and `dl ≥ 12` is unproved; neither is
formalized here.  Collatz is not proved.
-/

namespace BPrimeSuffix

open Finset

/-- The two `sw = 0` predecessor types, indexed by a Bool. -/
def backStep : Bool → ℕ × ℕ → ℕ × ℕ
  | false, (hh, bb) => (hh, 2 * bb)
  | true, (hh, bb) => (hh + 1, 2 * bb + 3 ^ hh)

/-- Parity of `b` recovers the predecessor type. -/
theorem backStep_parity (t : Bool) (hh bb : ℕ) :
    (backStep t (hh, bb)).2 % 2 = if t then 1 else 0 := by
  cases t <;> simp [backStep, Nat.add_mod, Nat.mul_mod]
  · have : (3 ^ hh) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    omega

/-- The predecessor map is injective: type, `hh` and `bb` are all
recovered from the output state. -/
theorem backStep_injective :
    Function.Injective (fun x : Bool × ℕ × ℕ => backStep x.1 (x.2.1, x.2.2)) := by
  rintro ⟨t₁, hh₁, bb₁⟩ ⟨t₂, hh₂, bb₂⟩ h
  have hpar : (if t₁ then 1 else 0) = (if t₂ then 1 else 0) := by
    have h1 := backStep_parity t₁ hh₁ bb₁
    have h2 := backStep_parity t₂ hh₂ bb₂
    have h3 := congrArg (fun x : ℕ × ℕ => x.2 % 2) h
    simp only [] at h3
    omega
  have ht : t₁ = t₂ := by cases t₁ <;> cases t₂ <;> simp_all
  subst ht
  cases t₁ <;> simp only [backStep, Prod.mk.injEq] at h
  · obtain ⟨rfl, h2⟩ := h
    have : bb₁ = bb₂ := by omega
    simp [this]
  · obtain ⟨h1, h2⟩ := h
    have hhh : hh₁ = hh₂ := by omega
    subst hhh
    have : bb₁ = bb₂ := by omega
    simp [this]

/-- Geometric sum identity behind B-prime. -/
theorem geom_sum (m : ℕ) :
    ∑ j ∈ range m, 3 ^ (m - j) * 2 ^ j = 3 * (3 ^ m - 2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hsplit : ∑ j ∈ range m, 3 ^ (m + 1 - j) * 2 ^ j
        = 3 * ∑ j ∈ range m, 3 ^ (m - j) * 2 ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      have : m + 1 - j = (m - j) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hsplit, ih]
    have hle : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
    have hle2 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by norm_num) _
    simp [pow_succ]
    omega

/-- Lemma B-prime, abstract sum form.  `p j` are the odd positions,
`e0` the first odd position offset (`e0 + j ≤ p j`), last position
`p (ob - 1) = L - 1`, `ob ≥ 2`. -/
theorem b_prime {ob L e0 : ℕ} (p : ℕ → ℕ) (hob : 2 ≤ ob)
    (hp : ∀ j < ob, e0 + j ≤ p j) (hlast : p (ob - 1) = L - 1) :
    2 ^ (L - 1) + 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1))
      ≤ ∑ j ∈ range ob, 3 ^ (ob - 1 - j) * 2 ^ (p j) := by
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [sum_range_succ]
  have hlast' : p m = L - 1 := by simpa using hlast
  have hterm : 3 ^ (m + 1 - 1 - m) * 2 ^ (p m) = 2 ^ (L - 1) := by
    simp [hlast']
  rw [hterm]
  have hrest : 3 * 2 ^ e0 * (3 ^ m - 2 ^ m)
      ≤ ∑ j ∈ range m, 3 ^ (m + 1 - 1 - j) * 2 ^ (p j) := by
    have hgeo : ∑ j ∈ range m, 3 ^ (m - j) * 2 ^ (e0 + j)
        = 3 * 2 ^ e0 * (3 ^ m - 2 ^ m) := by
      have : ∑ j ∈ range m, 3 ^ (m - j) * 2 ^ (e0 + j)
          = 2 ^ e0 * ∑ j ∈ range m, 3 ^ (m - j) * 2 ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      rw [this, geom_sum]
      ring
    rw [← hgeo]
    apply Finset.sum_le_sum
    intro j hj
    rw [mem_range] at hj
    have h1 : e0 + j ≤ p j := hp j (by omega)
    have h2 : (2 : ℕ) ^ (e0 + j) ≤ 2 ^ (p j) :=
      Nat.pow_le_pow_right (by norm_num) h1
    have h3 : m + 1 - 1 - j = m - j := by omega
    rw [h3]
    exact Nat.mul_le_mul_left _ h2
  show 2 ^ (L - 1) + 3 * 2 ^ e0 * (3 ^ m - 2 ^ m)
      ≤ (∑ j ∈ range m, 3 ^ (m - j) * 2 ^ (p j)) + 2 ^ (L - 1)
  have hrest' : 3 * 2 ^ e0 * (3 ^ m - 2 ^ m)
      ≤ ∑ j ∈ range m, 3 ^ (m - j) * 2 ^ (p j) := hrest
  omega

/-- Swap0 corollary: from the B-prime bound for `Cb` and
`Cb - Ca = 3^ob - 3^oa` (over ℤ). -/
theorem swap0_corollary {Cb Ca : ℤ} {ob L e0 oa : ℕ}
    (hCb : (2 : ℤ) ^ (L - 1) + 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1)) ≤ Cb)
    (hdiff : Cb - Ca = 3 ^ ob - 3 ^ oa) (hob : 1 ≤ ob) :
    (2 : ℤ) ^ (L - 1) + (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa
      ≤ Ca := by
  have h1 : (3 : ℤ) * 2 ^ e0 * 3 ^ (ob - 1) = 2 ^ e0 * 3 ^ ob := by
    obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
    simp [pow_succ]
    ring
  have h2 : (3 : ℤ) * 2 ^ e0 * 2 ^ (ob - 1) = 3 * 2 ^ (e0 + ob - 1) := by
    have h2a : (3 : ℤ) * 2 ^ e0 * 2 ^ (ob - 1) = 3 * (2 ^ e0 * 2 ^ (ob - 1)) := by ring
    rw [h2a, ← pow_add]
    congr 2
    omega
  have h3 : (3 : ℤ) * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1))
      = 2 ^ e0 * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) := by
    rw [mul_sub, h1, h2]
  linarith [hCb, hdiff, h3]

end BPrimeSuffix
