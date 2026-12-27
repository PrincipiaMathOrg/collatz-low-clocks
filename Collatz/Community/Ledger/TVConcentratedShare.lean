import Mathlib
import Collatz.Community.Ledger.TVReweightBound

/-!
# TV of a law concentrated on a small-share set; an empty G_I final prefix
(statements n-7018306367)

(1) If `p` is supported on `S` and the reference law `q` gives `S` the share `α`,
then `TV(p, q) ≥ 1 - α`; for `α ≤ 22/100` this gives `TV ≥ 78/100 > 12/17`.

(2) For `s = 2`, `q = 19`, `u = 31`, no word `ω ∈ {0,1}^31` satisfies the final-prefix
condition `o_u(ω) > p (u - s) + q - e` once `e ≤ 29 p - 12`, because `o_u ≤ u = 31`.
-/

namespace TVConcentratedShare

open Finset TVReweightBound

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem tv_ge_one_sub_share (p q : α → ℝ) (S : Finset α) (a0 : ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (hsupp : ∀ a, a ∉ S → p a = 0) (hshare : ∑ a ∈ S, q a = a0) :
    1 - a0 ≤ tv p q := by
  have hpS : ∑ a ∈ S, p a = 1 := by
    have h0 : ∑ a ∈ Sᶜ, p a = 0 :=
      Finset.sum_eq_zero (fun a ha => hsupp a (Finset.mem_compl.mp ha))
    have := Finset.sum_add_sum_compl S p
    linarith
  have hqSc : ∑ a ∈ Sᶜ, q a = 1 - a0 := by
    have := Finset.sum_add_sum_compl S q
    linarith
  have hSc : ∑ a ∈ Sᶜ, |p a - q a| = 1 - a0 := by
    rw [← hqSc]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hsupp a (Finset.mem_compl.mp ha), zero_sub, abs_neg, abs_of_nonneg (hq0 a)]
  have hS : 1 - a0 ≤ ∑ a ∈ S, |p a - q a| := by
    calc 1 - a0 = ∑ a ∈ S, (p a - q a) := by rw [Finset.sum_sub_distrib, hpS, hshare]
      _ ≤ |∑ a ∈ S, (p a - q a)| := le_abs_self _
      _ ≤ ∑ a ∈ S, |p a - q a| := Finset.abs_sum_le_sum_abs _ _
  have hsplit := Finset.sum_add_sum_compl S (fun a => |p a - q a|)
  unfold tv
  rw [← hsplit, hSc]
  linarith

theorem tv_gt_twelve_seventeenths (p q : α → ℝ) (S : Finset α) (a0 : ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (hsupp : ∀ a, a ∉ S → p a = 0) (hshare : ∑ a ∈ S, q a = a0)
    (ha0 : a0 ≤ 22 / 100) :
    (78 / 100 : ℝ) ≤ tv p q ∧ (12 / 17 : ℝ) < tv p q := by
  have h := tv_ge_one_sub_share p q S a0 hq0 hp hq hsupp hshare
  constructor <;> linarith

/-- Number of odd steps (`true` letters) in a parity word. -/
def oc {u : ℕ} (ω : Fin u → Bool) : ℕ := (univ.filter fun i => ω i = true).card

theorem oc_le {u : ℕ} (ω : Fin u → Bool) : oc ω ≤ u := by
  unfold oc
  calc (univ.filter fun i => ω i = true).card ≤ (univ : Finset (Fin u)).card :=
        Finset.card_filter_le _ _
    _ = u := by simp

theorem final_prefix_false (pr e : ℝ) (he : e ≤ 29 * pr - 12) (ω : Fin 31 → Bool) :
    ¬ ((oc ω : ℝ) > pr * (31 - 2) + 19 - e) := by
  have h : (oc ω : ℝ) ≤ 31 := by exact_mod_cast oc_le ω
  intro hc
  linarith

theorem final_prefix_count_zero (pr e : ℝ) (he : e ≤ 29 * pr - 12) :
    (univ.filter fun ω : Fin 31 → Bool => (oc ω : ℝ) > pr * (31 - 2) + 19 - e).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _
  exact final_prefix_false pr e he ω

end TVConcentratedShare
