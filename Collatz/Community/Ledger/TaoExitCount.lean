import Mathlib
import Collatz.Community.Ledger.TaoCountBridge
import Collatz.Community.Ledger.TaoCrossVertical

/-! # Shallow blocks are left quickly (the deterministic step of Tao, (7.68))

Along a walk `t ↦ (x + t, Y t)` whose height rises by at least `2` per step, a stay in a
block of depth `< 2J` (top row minus current row) ends within `J` steps (`stay_exit`). Hence if
every non-good state met at time `T₀ + p` sits in a block of depth `< 2 J(p)`, then along the
renewal times `T(i+1) = T(i) + J(T(i))` each window `[T(i), T(i+1))` contains a step that starts
on a good state or leaves a block (`count_windows`): at least `R` such steps by time `T(R)`.
Such steps are exactly what `Gc` and `Ep` count (`Ep_eq_sum`, `Gc_eq_sum`). -/

namespace CollatzConjecture.TaoWalk
open Real Classical

section
variable {good : ℤ → ℤ → Prop} {B : ℤ → ℤ → ℤ → ℤ → Prop} {L : ℤ → ℤ → ℤ} {X1 : ℤ}

/-- A stay in a block of depth `< 2J` ends within `J` steps. -/
lemma stay_exit (hin : ∀ a c, a ≤ X1 → ¬ good a c → B a c a c)
    (hcons : ∀ a c a' c', a ≤ X1 → ¬ good a c → B a c a' c' →
      ¬ good a' c' ∧ B a' c' = B a c ∧ L a' c' = L a c)
    (htop : ∀ a c a' c', a ≤ X1 → ¬ good a c → B a c a' c' → c' ≤ L a c)
    (x : ℤ) (Y : ℕ → ℤ) (hY : ∀ t, Y t + 2 ≤ Y (t + 1)) (s J : ℕ) (hX : x + (s + J) ≤ X1)
    (hng : ¬ good (x + s) (Y s)) (hd : L (x + s) (Y s) - Y s < 2 * J) :
    ∃ t, s ≤ t ∧ t < s + J ∧ ¬ good (x + t) (Y t) ∧
      ¬ B (x + t) (Y t) (x + (t + 1 : ℕ)) (Y (t + 1)) := by
  by_contra hno
  push_neg at hno
  have key : ∀ j ≤ J, B (x + s) (Y s) (x + (s + j : ℕ)) (Y (s + j)) ∧ Y s + 2 * j ≤ Y (s + j) := by
    intro j
    induction j with
    | zero => intro _; simp only [add_zero]; exact ⟨hin _ _ (by omega) hng, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨hb, hy⟩ := ih (by omega)
      obtain ⟨hng', hB', -⟩ := hcons _ _ _ _ (by omega) hng hb
      have hstay := hno (s + j) (by omega) (by omega) hng'
      rw [hB'] at hstay
      refine ⟨by rw [show s + (j + 1) = s + j + 1 by omega]; exact hstay, ?_⟩
      have := hY (s + j)
      rw [show s + (j + 1) = s + j + 1 by omega]; push_cast; linarith
  obtain ⟨hb, hy⟩ := key J le_rfl
  have := htop _ _ _ _ (by omega) hng hb
  push_cast at hy; omega

/-- Renewal times. -/
def Tn (J : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Tn J i + J (Tn J i)

lemma Tn_mono (J : ℕ → ℕ) {i i' : ℕ} (h : i ≤ i') : Tn J i ≤ Tn J i' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp [Tn])

/-- The deterministic counting step. -/
theorem count_windows (hin : ∀ a c, a ≤ X1 → ¬ good a c → B a c a c)
    (hcons : ∀ a c a' c', a ≤ X1 → ¬ good a c → B a c a' c' →
      ¬ good a' c' ∧ B a' c' = B a c ∧ L a' c' = L a c)
    (htop : ∀ a c a' c', a ≤ X1 → ¬ good a c → B a c a' c' → c' ≤ L a c)
    (x : ℤ) (Y : ℕ → ℤ) (hY : ∀ t, Y t + 2 ≤ Y (t + 1)) (T0 : ℕ) (J : ℕ → ℕ) (hJ : ∀ p, 1 ≤ J p) (R : ℕ)
    (hX : x + (T0 + Tn J R) ≤ X1)
    (hd : ∀ i < R, ¬ good (x + (T0 + Tn J i : ℕ)) (Y (T0 + Tn J i)) →
      L (x + (T0 + Tn J i : ℕ)) (Y (T0 + Tn J i)) - Y (T0 + Tn J i) < 2 * J (Tn J i)) :
    R ≤ ((Finset.range (T0 + Tn J R)).filter (fun t : ℕ => good (x + t) (Y t) ∨
      (¬ good (x + t) (Y t) ∧ ¬ B (x + t) (Y t) (x + (t + 1 : ℕ)) (Y (t + 1))))).card := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hX' : x + (T0 + Tn J R) ≤ X1 := le_trans (by have := Tn_mono J (show R ≤ R + 1 by omega); omega) hX
    have ih := ih hX' (fun i hi => hd i (by omega))
    have hTs : Tn J (R + 1) = Tn J R + J (Tn J R) := rfl
    obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t : ℕ, T0 + Tn J R ≤ t ∧ t < T0 + Tn J (R + 1) ∧
        (good (x + t) (Y t) ∨
          (¬ good (x + t) (Y t) ∧ ¬ B (x + t) (Y t) (x + (t + 1 : ℕ)) (Y (t + 1)))) := by
      by_cases hg : good (x + (T0 + Tn J R : ℕ)) (Y (T0 + Tn J R))
      · refine ⟨T0 + Tn J R, le_rfl, ?_, Or.inl (by exact_mod_cast hg)⟩
        rw [hTs]; have := hJ (Tn J R); omega
      · obtain ⟨t, h1, h2, h3, h4⟩ := stay_exit hin hcons htop x Y hY (T0 + Tn J R) (J (Tn J R))
          (by rw [hTs] at hX; push_cast at hX ⊢; omega) (by exact_mod_cast hg) (by exact_mod_cast hd R (by omega) hg)
        exact ⟨t, h1, by rw [hTs]; omega, Or.inr ⟨h3, h4⟩⟩
    calc R + 1 ≤ ((Finset.range (T0 + Tn J R)).filter (fun t : ℕ => good (x + t) (Y t) ∨
          (¬ good (x + t) (Y t) ∧ ¬ B (x + t) (Y t) (x + (t + 1 : ℕ)) (Y (t + 1))))).card + 1 :=
          Nat.succ_le_succ ih
      _ = (insert t ((Finset.range (T0 + Tn J R)).filter (fun t : ℕ => good (x + t) (Y t) ∨
          (¬ good (x + t) (Y t) ∧ ¬ B (x + t) (Y t) (x + (t + 1 : ℕ)) (Y (t + 1)))))).card := by
          rw [Finset.card_insert_of_notMem (by simp; omega)]
      _ ≤ _ := by
          refine Finset.card_le_card (fun u hu => ?_)
          rw [Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨ht2, ht3⟩
          · simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
            exact ⟨by have := Tn_mono J (show R ≤ R + 1 by omega); omega, hu.2⟩
end

lemma card_filter_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range (n + 1)).filter P).card =
      ((Finset.range n).filter P).card + if P n then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- Positions along a history, as a function of time. -/
lemma pos_drop (x y : ℤ) (h : List ℕ) {t : ℕ} (ht : t ≤ h.length) :
    pos x y (h.drop (h.length - t)) = (x + t, y + pS t h) := by
  simp only [pos, List.length_drop, pS]; congr 1; omega

theorem Ep_eq_sum (good : ℤ → ℤ → Prop) (B : ℤ → ℤ → ℤ → ℤ → Prop) (x y : ℤ) :
    ∀ h : List ℕ, Ep good B x y h = ((Finset.range h.length).filter (fun t : ℕ =>
      ¬ good (x + t) (y + pS t h) ∧
      ¬ B (x + t) (y + pS t h) (x + (t + 1 : ℕ)) (y + pS (t + 1) h))).card := by
  intro h
  induction h with
  | nil => simp [Ep]
  | cons b h ih =>
    rw [Ep, ih, List.length_cons, card_filter_succ]
    have e1 : pS h.length (b :: h) = h.sum := pS_cons b h
    have e2 : pS (h.length + 1) (b :: h) = h.sum + b := by
      rw [show h.length + 1 = (b :: h).length by simp, pS_len]; simp [add_comm]
    have hfil : (Finset.range h.length).filter (fun t : ℕ =>
        ¬ good (x + t) (y + pS t (b :: h)) ∧
        ¬ B (x + t) (y + pS t (b :: h)) (x + (t + 1 : ℕ)) (y + pS (t + 1) (b :: h))) =
        (Finset.range h.length).filter (fun t : ℕ => ¬ good (x + t) (y + pS t h) ∧
        ¬ B (x + t) (y + pS t h) (x + (t + 1 : ℕ)) (y + pS (t + 1) h)) := by
      refine Finset.filter_congr (fun t ht => ?_)
      have ht := Finset.mem_range.mp ht
      rw [pS_cons_le b h (by omega), pS_cons_le b h (by omega)]
    rw [hfil, e1, e2]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [pos, Nat.cast_add, add_assoc, Nat.cast_one]

theorem Gc_eq_sum (W : ℤ → ℤ → Prop) (x y : ℤ) :
    ∀ h : List ℕ, Gc W x y h = ((Finset.range h.length).filter (fun t : ℕ =>
      W (x + t + 1) (y + pS t h + 3))).card := by
  intro h
  induction h with
  | nil => simp [Gc]
  | cons b h ih =>
    rw [Gc, ih, List.length_cons, card_filter_succ]
    have e1 : pS h.length (b :: h) = h.sum := pS_cons b h
    have hfil : (Finset.range h.length).filter (fun t : ℕ => W (x + t + 1) (y + pS t (b :: h) + 3)) =
        (Finset.range h.length).filter (fun t : ℕ => W (x + t + 1) (y + pS t h + 3)) := by
      refine Finset.filter_congr (fun t ht => ?_)
      rw [pS_cons_le b h (by have := Finset.mem_range.mp ht; omega)]
    rw [hfil, e1]
    congr 1

end CollatzConjecture.TaoWalk
