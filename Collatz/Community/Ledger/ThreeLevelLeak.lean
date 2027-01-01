import Mathlib
import Collatz.Community.Ledger.TwoLevelConvex

/-!
# Three-level cycles: the convexity leak lemma

Setting (Part 33, n-2f84355760 §2; three-level.md §2, corrected list in critic-201).
Heights `h_j ∈ {0,1,2}`, letters `F_j = 2^(2-h_j) ∈ {1,2,4}` in rank order `j < K`, lifts
`Y_j = F_j x_j` with `x_j` odd, the doubled wrap `F (j+K) = 2 F j`, `Y (j+K) = 2 Y j`, and the
cycle in extended rank indexing `Y (j+S) = 3 Y j + F j`. Part 33's normalization `Y_0 = 4m`
gives `F 0 = 4`. We reuse `TwoLevelConvex.D` and `TwoLevelConvex.E`
(`E Y j = Y j - 2 Y (j+1) + Y (j+2)`), and put `C F j = F j - 2 F (j+1) + F (j+2)`,
`T j = (j+S) mod K`, `b j = ⌊(j+S)/K⌋`.

* `rec`: `2^(b j) * E Y (T j) = 3 * E Y j + C F j` for every `j`.
* `nonwrap_local`, `wrap_local`: the finite case analyses (all by `omega`).
* `leak` (main): for `j < K`, `E Y j ≤ 0` and `0 < E Y (T j)` imply either
  `j + 3 ≤ K`, `E Y j = 0`, `(F j, F (j+1), F (j+2)) ∈ {(2,1,4), (4,1,2)}`; or `j + 2 = K` and
  `(F j, F (j+1), E Y j) ∈ {(1,1,-1), (4,1,-2), (2,1,0), (4,2,0)}` (third letter `2 F 0 = 8`).
  Rank `K - 1` never leaks (`no_leak_last`).
* `nonpos_invariant`, `convex_of_no_leak`: with `gcd(S,K) = 1` (T a single `K`-cycle) and
  `Y 0 > 0`, a cycle with no leak rank has strictly convex lifts, `1 ≤ E Y j` for all `j < K`.
  `convex_of_no_pattern` states this with the explicit pattern list.

Hypotheses `K + 2 ≤ S < 2K` and `Nat.Coprime S K` are explicit; the bridge from an actual
shortcut cycle to this data (Part 33) is not formalized here.
-/

namespace CollatzConjecture.ThreeLevelLeak

open Finset CollatzConjecture.TwoLevelConvex

/-- Forcing term `C_j = F_j - 2 F_{j+1} + F_{j+2}`. -/
def C (F : ℕ → ℤ) (j : ℕ) : ℤ := F j - 2 * F (j + 1) + F (j + 2)

/-- The rank travel map `T j = (j + S) mod K`. -/
def T (S K j : ℕ) : ℕ := (j + S) % K

/-- Three-level lift data in rank order (Part 33 §2 normalization). -/
structure Setup (K S : ℕ) (F Y : ℕ → ℤ) : Prop where
  hK : 3 ≤ K
  hS : K + 2 ≤ S
  hS2 : S < 2 * K
  hF : ∀ j < K, F j = 1 ∨ F j = 2 ∨ F j = 4
  hF0 : F 0 = 4
  hFw : ∀ j, F (j + K) = 2 * F j
  hYw : ∀ j, Y (j + K) = 2 * Y j
  hodd : ∀ j < K, ∃ o, Odd o ∧ Y j = F j * o
  hcyc : ∀ j < K, Y (j + S) = 3 * Y j + F j

theorem E_eq (Y : ℕ → ℤ) (j : ℕ) : E Y j = Y j - 2 * Y (j + 1) + Y (j + 2) := by
  simp only [E, D]; ring_nf

variable {K S : ℕ} {F Y : ℕ → ℤ}

theorem cyc_all (h : Setup K S F Y) : ∀ j, Y (j + S) = 3 * Y j + F j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge j K with hj | hj
    · exact h.hcyc j hj
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + K := ⟨j - K, by omega⟩
      have hK := h.hK
      have := ih i (by omega)
      rw [show i + K + S = (i + S) + K by ring, h.hYw, h.hYw, h.hFw, this]; ring

theorem odd_all (h : Setup K S F Y) : ∀ j, ∃ o, Odd o ∧ Y j = F j * o := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge j K with hj | hj
    · exact h.hodd j hj
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + K := ⟨j - K, by omega⟩
      have hK := h.hK
      obtain ⟨o, ho, he⟩ := ih i (by omega)
      exact ⟨o, ho, by rw [h.hYw, h.hFw, he]; ring⟩

theorem Y_shift (h : Setup K S F Y) (i n : ℕ) : Y (i + n * K) = 2 ^ n * Y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + (n + 1) * K = (i + n * K) + K by ring, h.hYw, ih]; ring

theorem E_shift (h : Setup K S F Y) (i n : ℕ) : E Y (i + n * K) = 2 ^ n * E Y i := by
  rw [E_eq, E_eq, show i + n * K + 1 = (i + 1) + n * K by ring,
    show i + n * K + 2 = (i + 2) + n * K by ring, Y_shift h, Y_shift h, Y_shift h]; ring

/-- The second-difference recurrence `2^b E_{Tj} = 3 E_j + C_j`. -/
theorem rec (h : Setup K S F Y) (j : ℕ) :
    2 ^ ((j + S) / K) * E Y (T S K j) = 3 * E Y j + C F j := by
  have hc := cyc_all h
  have h1 : E Y (j + S) = 3 * E Y j + C F j := by
    rw [E_eq, E_eq, C, show j + S + 1 = (j + 1) + S by ring, show j + S + 2 = (j + 2) + S by ring,
      hc, hc, hc]; ring
  rw [← h1, T, ← E_shift h]
  congr 1
  exact (Nat.mod_add_div' (j + S) K)

/-- Non-wrap finite case analysis. `Q = 2^(b-1) E'`. -/
theorem nonwrap_local {F1 F2 F3 o1 o2 o3 Q : ℤ}
    (h1 : F1 = 1 ∨ F1 = 2 ∨ F1 = 4) (h2 : F2 = 1 ∨ F2 = 2 ∨ F2 = 4)
    (h3 : F3 = 1 ∨ F3 = 2 ∨ F3 = 4) (ho1 : Odd o1) (ho2 : Odd o2) (ho3 : Odd o3)
    (hQ : 0 < Q)
    (hrec : 2 * Q = 3 * (F1 * o1 - 2 * (F2 * o2) + F3 * o3) + (F1 - 2 * F2 + F3))
    (hE : F1 * o1 - 2 * (F2 * o2) + F3 * o3 ≤ 0) :
    F1 * o1 - 2 * (F2 * o2) + F3 * o3 = 0 ∧
      ((F1 = 2 ∧ F2 = 1 ∧ F3 = 4) ∨ (F1 = 4 ∧ F2 = 1 ∧ F3 = 2)) := by
  obtain ⟨k1, rfl⟩ := ho1
  obtain ⟨k2, rfl⟩ := ho2
  obtain ⟨k3, rfl⟩ := ho3
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> omega

/-- Wrap rank `K - 2`: third lift `2 Y_0 = 8 o3`, travel exponent `b = 2`. -/
theorem wrap_local {F1 F2 o1 o2 o3 E' : ℤ}
    (h1 : F1 = 1 ∨ F1 = 2 ∨ F1 = 4) (h2 : F2 = 1 ∨ F2 = 2 ∨ F2 = 4)
    (ho1 : Odd o1) (ho2 : Odd o2) (ho3 : Odd o3) (hE' : 0 < E')
    (hrec : 4 * E' = 3 * (F1 * o1 - 2 * (F2 * o2) + 8 * o3) + (F1 - 2 * F2 + 8))
    (hE : F1 * o1 - 2 * (F2 * o2) + 8 * o3 ≤ 0) :
    (F1 = 1 ∧ F2 = 1 ∧ F1 * o1 - 2 * (F2 * o2) + 8 * o3 = -1 ∧ E' = 1) ∨
    (F1 = 4 ∧ F2 = 1 ∧ F1 * o1 - 2 * (F2 * o2) + 8 * o3 = -2 ∧ E' = 1) ∨
    (F1 = 2 ∧ F2 = 1 ∧ F1 * o1 - 2 * (F2 * o2) + 8 * o3 = 0 ∧ E' = 2) ∨
    (F1 = 4 ∧ F2 = 2 ∧ F1 * o1 - 2 * (F2 * o2) + 8 * o3 = 0 ∧ E' = 2) := by
  obtain ⟨k1, rfl⟩ := ho1
  obtain ⟨k2, rfl⟩ := ho2
  obtain ⟨k3, rfl⟩ := ho3
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega

/-- The three-level convexity leak lemma. -/
theorem leak (h : Setup K S F Y) {j : ℕ} (hj : j < K) (hE : E Y j ≤ 0)
    (hE' : 0 < E Y (T S K j)) :
    (j + 3 ≤ K ∧ E Y j = 0 ∧
      ((F j = 2 ∧ F (j + 1) = 1 ∧ F (j + 2) = 4) ∨ (F j = 4 ∧ F (j + 1) = 1 ∧ F (j + 2) = 2))) ∨
    (j + 2 = K ∧
      ((F j = 1 ∧ F (j + 1) = 1 ∧ E Y j = -1 ∧ E Y (T S K j) = 1) ∨
       (F j = 4 ∧ F (j + 1) = 1 ∧ E Y j = -2 ∧ E Y (T S K j) = 1) ∨
       (F j = 2 ∧ F (j + 1) = 1 ∧ E Y j = 0 ∧ E Y (T S K j) = 2) ∨
       (F j = 4 ∧ F (j + 1) = 2 ∧ E Y j = 0 ∧ E Y (T S K j) = 2))) := by
  have hK := h.hK
  have hS := h.hS
  have hS2 := h.hS2
  have hr := rec h j
  have hEe := E_eq Y j
  obtain ⟨o0, ho0, hY0⟩ := odd_all h 0
  rw [h.hF0] at hY0
  rcases (show j + 3 ≤ K ∨ j + 2 = K ∨ j + 1 = K by omega) with hj3 | hj2 | hj1
  · -- non-wrap
    left
    have hb : 1 ≤ (j + S) / K := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    obtain ⟨c, hc⟩ : ∃ c, (j + S) / K = c + 1 := ⟨(j + S) / K - 1, by omega⟩
    rw [hc, pow_succ] at hr
    obtain ⟨o1, ho1, hY1⟩ := odd_all h j
    obtain ⟨o2, ho2, hY2⟩ := odd_all h (j + 1)
    obtain ⟨o3, ho3, hY3⟩ := odd_all h (j + 2)
    have hQ : 0 < 2 ^ c * E Y (T S K j) := mul_pos (by positivity) hE'
    have key := nonwrap_local (h.hF j hj) (h.hF (j + 1) (by omega)) (h.hF (j + 2) (by omega))
      ho1 ho2 ho3 hQ (o1 := o1) (o2 := o2) (o3 := o3)
      (by rw [← hY1, ← hY2, ← hY3, ← hEe]; simp only [C] at hr; linarith)
      (by rw [← hY1, ← hY2, ← hY3, ← hEe]; exact hE)
    rw [← hY1, ← hY2, ← hY3, ← hEe] at key
    exact ⟨hj3, key⟩
  · -- wrap rank K - 2
    right
    refine ⟨hj2, ?_⟩
    have hb : (j + S) / K = 2 := by
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hb] at hr
    obtain ⟨o1, ho1, hY1⟩ := odd_all h j
    obtain ⟨o2, ho2, hY2⟩ := odd_all h (j + 1)
    have hY3 : Y (j + 2) = 8 * o0 := by
      rw [hj2, show K = 0 + K by ring, h.hYw, hY0]; ring
    have hF3 : F (j + 2) = 8 := by
      rw [hj2, show K = 0 + K by ring, h.hFw, h.hF0]; norm_num
    have key := wrap_local (h.hF j hj) (h.hF (j + 1) (by omega)) ho1 ho2 ho0 hE'
      (by rw [← hY1, ← hY2]; rw [← hY3, ← hEe]; simp only [C, hF3] at hr; linarith)
      (by rw [← hY1, ← hY2, ← hY3, ← hEe]; exact hE)
    rw [← hY1, ← hY2, ← hY3, ← hEe] at key
    exact key
  · -- rank K - 1: never a leak
    exfalso
    have hY2 : Y (j + 1) = 8 * o0 := by
      rw [hj1, show K = 0 + K by ring, h.hYw, hY0]; ring
    have hF2 : F (j + 1) = 8 := by
      rw [hj1, show K = 0 + K by ring, h.hFw, h.hF0]; norm_num
    have hF3 : F (j + 2) = 2 * F 1 := by
      rw [show j + 2 = 1 + K by omega, h.hFw]
    have hF1 := h.hF 1 (by omega)
    have hFj := h.hF j hj
    have hpos : 0 < 2 ^ ((j + S) / K) * E Y (T S K j) := mul_pos (by positivity) hE'
    simp only [C, hF2, hF3] at hr
    rcases hF1 with h1 | h1 | h1 <;> rcases hFj with h2 | h2 | h2 <;> rw [h1] at hr <;>
      rw [h2] at hr <;> linarith

/-- Rank `K - 1` is never a leak rank. -/
theorem no_leak_last (h : Setup K S F Y) {j : ℕ} (hj : j + 1 = K) :
    ¬ (E Y j ≤ 0 ∧ 0 < E Y (T S K j)) := by
  rintro ⟨hE, hE'⟩
  rcases leak h (by omega) hE hE' with ⟨h3, -⟩ | ⟨h2, -⟩ <;> omega

/-- `j` is a leak rank: `E_j ≤ 0` but `E_{Tj} > 0`. -/
def IsLeak (S K : ℕ) (Y : ℕ → ℤ) (j : ℕ) : Prop := E Y j ≤ 0 ∧ 0 < E Y (T S K j)

theorem T_iter {S K j : ℕ} (n : ℕ) : T S K ((j + n * S) % K) = (j + (n + 1) * S) % K := by
  simp only [T]; rw [Nat.mod_add_mod]; congr 1; ring

/-- Away from leak ranks, `E ≤ 0` is carried along the travel map. -/
theorem nonpos_invariant (hno : ∀ j < K, ¬ IsLeak S K Y j) (hK : 0 < K) {j : ℕ}
    (hE : E Y (j % K) ≤ 0) : ∀ n, E Y ((j + n * S) % K) ≤ 0 := by
  intro n
  induction n with
  | zero => simpa using hE
  | succ n ih =>
    rw [← T_iter]
    by_contra hc
    exact hno _ (Nat.mod_lt _ hK) ⟨ih, lt_of_not_ge hc⟩

/-- No leak rank (and `gcd(S,K) = 1`, `Y_0 > 0`) ⇒ strictly convex lifts. -/
theorem convex_of_no_leak (h : Setup K S F Y) (hcop : Nat.Coprime S K) (hY : 0 < Y 0)
    (hno : ∀ j < K, ¬ IsLeak S K Y j) : ∀ j < K, 1 ≤ E Y j := by
  have hK : 0 < K := by have := h.hK; omega
  have hK1 : 1 < K := by have := h.hK; omega
  by_contra hc
  push Not at hc
  obtain ⟨j, hj, hEj⟩ := hc
  have hEj' : E Y (j % K) ≤ 0 := by rw [Nat.mod_eq_of_lt hj]; omega
  have hinv := nonpos_invariant hno hK hEj'
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hK1
  have hall : ∀ i < K, E Y i ≤ 0 := by
    intro i hi
    have := hinv (m * (i + K - j))
    have hmod : (j + m * (i + K - j) * S) % K = i := by
      have e1 : j + m * (i + K - j) * S = j + (i + K - j) * (S * m) := by ring
      rw [e1, Nat.add_mod, Nat.mul_mod, hm, mul_one, Nat.mod_mod, ← Nat.add_mod,
        show j + (i + K - j) = i + 1 * K by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hi]
    rwa [hmod] at this
  obtain ⟨hD0, -⟩ := D_bounds hK h.hYw hY (Or.inr hall)
  have : D Y 0 ≤ 0 := by
    rw [← sum_E h.hYw]; exact Finset.sum_nonpos (fun i hi => hall i (mem_range.mp hi))
  omega

/-- Strict convexity from the explicit pattern list: no `E_j = 0` with pattern
`(2,1,4)`/`(4,1,2)` at `j ≤ K-3`, and none of the four wrap entries at `K-2`. -/
theorem convex_of_no_pattern (h : Setup K S F Y) (hcop : Nat.Coprime S K) (hY : 0 < Y 0)
    (hnw : ∀ j, j + 3 ≤ K → E Y j = 0 →
      ¬ ((F j = 2 ∧ F (j + 1) = 1 ∧ F (j + 2) = 4) ∨ (F j = 4 ∧ F (j + 1) = 1 ∧ F (j + 2) = 2)))
    (hw : ¬ ((F (K - 2) = 1 ∧ F (K - 1) = 1 ∧ E Y (K - 2) = -1) ∨
       (F (K - 2) = 4 ∧ F (K - 1) = 1 ∧ E Y (K - 2) = -2) ∨
       (F (K - 2) = 2 ∧ F (K - 1) = 1 ∧ E Y (K - 2) = 0) ∨
       (F (K - 2) = 4 ∧ F (K - 1) = 2 ∧ E Y (K - 2) = 0))) :
    ∀ j < K, 1 ≤ E Y j := by
  refine convex_of_no_leak h hcop hY ?_
  rintro j hj ⟨hE, hE'⟩
  rcases leak h hj hE hE' with ⟨h3, h0, hp⟩ | ⟨h2, hp⟩
  · exact hnw j h3 h0 hp
  · apply hw
    obtain rfl : j = K - 2 := by omega
    rw [show K - 2 + 1 = K - 1 by omega] at hp
    rcases hp with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩
    · exact Or.inl ⟨a, b, c⟩
    · exact Or.inr (Or.inl ⟨a, b, c⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, c⟩))

end CollatzConjecture.ThreeLevelLeak

#print axioms CollatzConjecture.ThreeLevelLeak.leak
#print axioms CollatzConjecture.ThreeLevelLeak.convex_of_no_leak
#print axioms CollatzConjecture.ThreeLevelLeak.convex_of_no_pattern
