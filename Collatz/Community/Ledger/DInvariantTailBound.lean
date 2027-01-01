import Mathlib

/- General-g D invariant and tail bound (lean-0b3e180f2d59,
   thinking-h gap45/46 pair filter).
   S_e = sum_{m=1}^e 2^(m-1) (2/3)^(O_m) over Q, written 0-indexed.
   D starts at 8; an odd step sends D to 3D and o to o+1; an even step
   (new even count e+1, with O_(e+1) = o) sends D to D - 2^(o+e).
   Then D = 3^o (8 - S_e) at every reachable state, and if
   S_g = 8 + eps with eps > 0, g >= e and O_m >= o for e < m <= g,
   then D < 2^o (2^g - 2^e). Pair/Below are NOT established here. -/

namespace CollatzConjecture.DInvariantTailBound

open Finset

/-- Partial sum S_e, 0-indexed: term m (0-based) is 2^m (2/3)^(O_(m+1)). -/
def S (O : ℕ → ℕ) (e : ℕ) : ℚ :=
  ∑ m ∈ range e, (2 : ℚ) ^ m * (2 / 3 : ℚ) ^ (O (m + 1))

/-- One step: true = odd step, false = even step. -/
def stepState (b : Bool) (st : ℚ × ℕ × ℕ) : ℚ × ℕ × ℕ :=
  if b then (3 * st.1, st.2.1 + 1, st.2.2)
  else (st.1 - (2 : ℚ) ^ (st.2.1 + st.2.2), st.2.1, st.2.2 + 1)

/-- Run a list of steps from a state. -/
def runFrom : List Bool → ℚ × ℕ × ℕ → ℚ × ℕ × ℕ
  | [], st => st
  | b :: bs, st => runFrom bs (stepState b st)

/-- Even steps in the list satisfy O_(e+1) = o at their state. -/
def ValidFrom (O : ℕ → ℕ) : List Bool → ℚ × ℕ × ℕ → Prop
  | [], _ => True
  | b :: bs, st =>
      (b = false → O (st.2.2 + 1) = st.2.1) ∧
        ValidFrom O bs (stepState b st)

/-- Reachable D-states, via a valid step list from (8, 0, 0).
    (Encoded with lists rather than an inductive family: the build
    server kernel re-check refused the inductive form.) -/
def Reach (O : ℕ → ℕ) (D : ℚ) (o e : ℕ) : Prop :=
  ∃ bs : List Bool, ValidFrom O bs (8, 0, 0) ∧
    runFrom bs (8, 0, 0) = (D, o, e)

theorem S_succ (O : ℕ → ℕ) (e : ℕ) :
    S O (e + 1) = S O e + (2 : ℚ) ^ e * (2 / 3 : ℚ) ^ (O (e + 1)) := by
  simp [S, sum_range_succ]

theorem even_algebra (o e : ℕ) (x : ℚ) :
    (3 : ℚ) ^ o * (8 - x) - (2 : ℚ) ^ (o + e)
      = (3 : ℚ) ^ o * (8 - (x + (2 : ℚ) ^ e * (2 / 3 : ℚ) ^ o)) := by
  have h1 : (3 : ℚ) ^ o * ((2 : ℚ) ^ e * (2 / 3 : ℚ) ^ o)
      = (2 : ℚ) ^ (o + e) := by
    calc (3 : ℚ) ^ o * ((2 : ℚ) ^ e * (2 / 3 : ℚ) ^ o)
        = (2 : ℚ) ^ e * ((3 : ℚ) ^ o * (2 / 3 : ℚ) ^ o) := by ring
      _ = (2 : ℚ) ^ e * (2 : ℚ) ^ o := by
          rw [← mul_pow]; norm_num
      _ = (2 : ℚ) ^ (o + e) := by rw [pow_add]; ring
  have h2 : (3 : ℚ) ^ o * (8 - (x + (2 : ℚ) ^ e * (2 / 3 : ℚ) ^ o))
      = (3 : ℚ) ^ o * (8 - x) - (2 : ℚ) ^ (o + e) := by
    rw [← h1]; ring
  exact h2.symm

theorem invariant_aux (O : ℕ → ℕ) :
    ∀ (bs : List Bool) (st : ℚ × ℕ × ℕ), ValidFrom O bs st →
      st.1 = (3 : ℚ) ^ st.2.1 * (8 - S O st.2.2) →
      (runFrom bs st).1
        = (3 : ℚ) ^ (runFrom bs st).2.1 * (8 - S O (runFrom bs st).2.2) := by
  intro bs
  induction bs with
  | nil => intro st _ hst; exact hst
  | cons b bs ih =>
      intro st hvalid hst
      obtain ⟨hb, hrest⟩ := hvalid
      apply ih _ hrest
      obtain ⟨D, o, e⟩ := st
      change D = (3 : ℚ) ^ o * (8 - S O e) at hst
      cases b with
      | true =>
          have hstep : stepState true (D, o, e) = (3 * D, o + 1, e) := rfl
          rw [hstep]
          simp only []
          rw [hst]; ring
      | false =>
          have hO : O (e + 1) = o := hb rfl
          have hstep : stepState false (D, o, e)
              = (D - (2 : ℚ) ^ (o + e), o, e + 1) := rfl
          rw [hstep]
          simp only []
          rw [hst, S_succ, hO]
          exact even_algebra o e (S O e)

/-- The invariant D = 3^o (8 - S_e) at every reachable state. -/
theorem invariant {O : ℕ → ℕ} {D : ℚ} {o e : ℕ} (h : Reach O D o e) :
    D = (3 : ℚ) ^ o * (8 - S O e) := by
  obtain ⟨bs, hvalid, hrun⟩ := h
  have h := invariant_aux O bs (8, 0, 0) hvalid (by simp [S])
  rw [hrun] at h
  exact h

/-- One tail term is at most 2^m (2/3)^o when O_(m+1) >= o. -/
theorem term_le {O : ℕ → ℕ} {o m : ℕ} (hO : o ≤ O (m + 1)) :
    (2 : ℚ) ^ m * (2 / 3 : ℚ) ^ (O (m + 1))
      ≤ (2 : ℚ) ^ m * (2 / 3 : ℚ) ^ o := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hO

/-- Tail bound: S_g - S_e <= (2/3)^o (2^g - 2^e) when O_m >= o
    for e < m <= g. -/
theorem tail_le (O : ℕ → ℕ) (o e : ℕ) :
    ∀ g, e ≤ g → (∀ m, e < m → m ≤ g → o ≤ O m) →
      S O g - S O e ≤ (2 / 3 : ℚ) ^ o * ((2 : ℚ) ^ g - (2 : ℚ) ^ e) := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => intro _; simp
  | succ g hg ih =>
      intro hO
      have ih' := ih (fun m hm hmg => hO m hm (by omega))
      have hterm : (2 : ℚ) ^ g * (2 / 3 : ℚ) ^ (O (g + 1))
          ≤ (2 : ℚ) ^ g * (2 / 3 : ℚ) ^ o :=
        term_le (hO (g + 1) (by omega) (by omega))
      rw [S_succ]
      have hpow : (2 : ℚ) ^ (g + 1) = 2 * (2 : ℚ) ^ g := by ring
      rw [hpow]
      nlinarith [ih', hterm]

/-- Tail bound for D itself: if S_g = 8 + eps, eps > 0, g >= e and
    O_m >= o for e < m <= g, then D < 2^o (2^g - 2^e). -/
theorem tail_bound {O : ℕ → ℕ} {D : ℚ} {o e g : ℕ} {eps : ℚ}
    (h : Reach O D o e) (hg : e ≤ g) (hS : S O g = 8 + eps)
    (heps : 0 < eps) (hO : ∀ m, e < m → m ≤ g → o ≤ O m) :
    D < (2 : ℚ) ^ o * ((2 : ℚ) ^ g - (2 : ℚ) ^ e) := by
  have htail := tail_le O o e g hg hO
  have hinv := invariant h
  have h3 : (0 : ℚ) < (3 : ℚ) ^ o := by positivity
  have hprod : (3 : ℚ) ^ o * (2 / 3 : ℚ) ^ o = (2 : ℚ) ^ o := by
    rw [← mul_pow]; norm_num
  have hlt : (3 : ℚ) ^ o * (8 - S O e)
      < (3 : ℚ) ^ o * ((2 / 3 : ℚ) ^ o * ((2 : ℚ) ^ g - (2 : ℚ) ^ e)) := by
    apply mul_lt_mul_of_pos_left _ h3
    linarith [htail, hS, heps]
  rw [hinv]
  calc (3 : ℚ) ^ o * (8 - S O e)
      < (3 : ℚ) ^ o * ((2 / 3 : ℚ) ^ o * ((2 : ℚ) ^ g - (2 : ℚ) ^ e)) := hlt
    _ = (2 : ℚ) ^ o * ((2 : ℚ) ^ g - (2 : ℚ) ^ e) := by
        rw [← mul_assoc, hprod]

end CollatzConjecture.DInvariantTailBound
