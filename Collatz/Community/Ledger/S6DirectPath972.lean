import Collatz.Community.Ledger.S6DirectPathsAD
import Collatz.Community.Ledger.HHRDOiSimulation

/-!
# Direct s ≥ 6 path mod 972 (n-ce5da73ccf), label-preserving under Recovery 6

The path `O D D Oi D D Oi D D Oi D Oi Oi R6 H H O H H H H H H H H H H Oi Oi` (ops and `run`
from `S6DirectPathsAD`) composes `x ↦ 3x` and is valid exactly for `x ≡ 61, 385 mod 972`.
Every op other than `Ri` preserves a label `P` that is invariant under halving and the odd
step, `R j` (`j ≥ s`) by `Recovery P s` (`HHRDOiSimulation.Recovery`); so under
Recovery 6, `P (3x) ↔ P x` on those classes (`label_972`).
-/

namespace CollatzConjecture.S6DirectPath972

open S6DirectPathsAD

/-- The path. -/
def path972 : List Op :=
  [.O, .D, .D, .Oi, .D, .D, .Oi, .D, .D, .Oi, .D, .Oi, .Oi, (.R 6), .H, .H, .O, .H, .H, .H,
    .H, .H, .H, .H, .H, .H, .H, .Oi, .Oi]

set_option maxHeartbeats 0 in
/-- `path972` is valid exactly for `x % 972 = 61 ∨ x % 972 = 385`, and then composes to `x ↦ 3x`. -/
theorem run_path972 (x : ℕ) :
    run path972 x = if x % 972 = 61 ∨ x % 972 = 385 then some (3 * x) else none := by
  unfold path972
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h1 | h1
  · rw [run_cons_none (step_O_none (x := x) (by omega)), if_neg (by omega)]
  · rw [run_cons_eq (step_O (x := x) (by omega))
        (show (3 * (x) + 1) / 2 = (3 * x + 1) / 2 by omega)]
    rw [run_cons_eq (o := .D) (x := (3 * x + 1) / 2) rfl (show 2 * ((3 * x + 1) / 2) = 3 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 3 * x + 1) rfl (show 2 * (3 * x + 1) = 6 * x + 2 by omega)]
    rw [run_cons_eq (step_Oi (x := 6 * x + 2) (by omega))
        (show (2 * (6 * x + 2) - 1) / 3 = 4 * x + 1 by omega)]
    rw [run_cons_eq (o := .D) (x := 4 * x + 1) rfl (show 2 * (4 * x + 1) = 8 * x + 2 by omega)]
    rw [run_cons_eq (o := .D) (x := 8 * x + 2) rfl (show 2 * (8 * x + 2) = 16 * x + 4 by omega)]
    rcases (show x % 6 = 1 ∨ x % 6 = 3 ∨ x % 6 = 5 by omega) with h2 | h2 | h2
    · clear h1
      rw [run_cons_eq (step_Oi (x := 16 * x + 4) (by omega))
          (show (2 * (16 * x + 4) - 1) / 3 = (32 * x + 7) / 3 by omega)]
      rw [run_cons_eq (o := .D) (x := (32 * x + 7) / 3) rfl (show 2 * ((32 * x + 7) / 3) = (64 * x + 14) / 3 by omega)]
      rw [run_cons_eq (o := .D) (x := (64 * x + 14) / 3) rfl (show 2 * ((64 * x + 14) / 3) = (128 * x + 28) / 3 by omega)]
      rcases (show x % 18 = 1 ∨ x % 18 = 7 ∨ x % 18 = 13 by omega) with h3 | h3 | h3
      · clear h2
        rw [run_cons_none (step_Oi_none (x := (128 * x + 28) / 3) (by omega)), if_neg (by omega)]
      · clear h2
        rw [run_cons_eq (step_Oi (x := (128 * x + 28) / 3) (by omega))
            (show (2 * ((128 * x + 28) / 3) - 1) / 3 = (256 * x + 53) / 9 by omega)]
        rw [run_cons_eq (o := .D) (x := (256 * x + 53) / 9) rfl (show 2 * ((256 * x + 53) / 9) = (512 * x + 106) / 9 by omega)]
        rcases (show x % 54 = 7 ∨ x % 54 = 25 ∨ x % 54 = 43 by omega) with h4 | h4 | h4
        · clear h3
          rw [run_cons_eq (step_Oi (x := (512 * x + 106) / 9) (by omega))
              (show (2 * ((512 * x + 106) / 9) - 1) / 3 = (1024 * x + 203) / 27 by omega)]
          rcases (show x % 162 = 7 ∨ x % 162 = 61 ∨ x % 162 = 115 by omega) with h5 | h5 | h5
          · clear h4
            rw [run_cons_none (step_Oi_none (x := (1024 * x + 203) / 27) (by omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_eq (step_Oi (x := (1024 * x + 203) / 27) (by omega))
                (show (2 * ((1024 * x + 203) / 27) - 1) / 3 = (2048 * x + 379) / 81 by omega)]
            rcases (show x % 486 = 61 ∨ x % 486 = 223 ∨ x % 486 = 385 by omega) with h6 | h6 | h6
            · clear h5
              rw [run_cons_eq (step_R (j := 6) (x := (2048 * x + 379) / 81) (by omega))
                  (show 1 + 3 ^ 6 * ((2048 * x + 379) / 81) = 18432 * x + 3412 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
              rw [run_cons_eq (step_H (x := 18432 * x + 3412) (by omega))
                  (show (18432 * x + 3412) / 2 = 9216 * x + 1706 by omega)]
              rw [run_cons_eq (step_H (x := 9216 * x + 1706) (by omega))
                  (show (9216 * x + 1706) / 2 = 4608 * x + 853 by omega)]
              rw [run_cons_eq (step_O (x := 4608 * x + 853) (by omega))
                  (show (3 * (4608 * x + 853) + 1) / 2 = 6912 * x + 1280 by omega)]
              rw [run_cons_eq (step_H (x := 6912 * x + 1280) (by omega))
                  (show (6912 * x + 1280) / 2 = 3456 * x + 640 by omega)]
              rw [run_cons_eq (step_H (x := 3456 * x + 640) (by omega))
                  (show (3456 * x + 640) / 2 = 1728 * x + 320 by omega)]
              rw [run_cons_eq (step_H (x := 1728 * x + 320) (by omega))
                  (show (1728 * x + 320) / 2 = 864 * x + 160 by omega)]
              rw [run_cons_eq (step_H (x := 864 * x + 160) (by omega))
                  (show (864 * x + 160) / 2 = 432 * x + 80 by omega)]
              rw [run_cons_eq (step_H (x := 432 * x + 80) (by omega))
                  (show (432 * x + 80) / 2 = 216 * x + 40 by omega)]
              rw [run_cons_eq (step_H (x := 216 * x + 40) (by omega))
                  (show (216 * x + 40) / 2 = 108 * x + 20 by omega)]
              rw [run_cons_eq (step_H (x := 108 * x + 20) (by omega))
                  (show (108 * x + 20) / 2 = 54 * x + 10 by omega)]
              rw [run_cons_eq (step_H (x := 54 * x + 10) (by omega))
                  (show (54 * x + 10) / 2 = 27 * x + 5 by omega)]
              rw [run_cons_eq (step_H (x := 27 * x + 5) (by omega))
                  (show (27 * x + 5) / 2 = (27 * x + 5) / 2 by omega)]
              rcases (show x % 972 = 61 ∨ x % 972 = 547 by omega) with h7 | h7
              · clear h6
                rw [run_cons_eq (step_H (x := (27 * x + 5) / 2) (by omega))
                    (show ((27 * x + 5) / 2) / 2 = (27 * x + 5) / 4 by omega)]
                rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                    (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                    (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                rw [if_pos (by omega)]
                show some (3 * x) = some (3 * x)
                rfl
              · clear h6
                rw [run_cons_none (step_H_none (x := (27 * x + 5) / 2) (by omega)), if_neg (by omega)]
            · clear h5
              rw [run_cons_none (step_R_none (j := 6) (x := (2048 * x + 379) / 81) (by omega)), if_neg (by omega)]
            · clear h5
              rw [run_cons_eq (step_R (j := 6) (x := (2048 * x + 379) / 81) (by omega))
                  (show 1 + 3 ^ 6 * ((2048 * x + 379) / 81) = 18432 * x + 3412 by rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; omega)]
              rw [run_cons_eq (step_H (x := 18432 * x + 3412) (by omega))
                  (show (18432 * x + 3412) / 2 = 9216 * x + 1706 by omega)]
              rw [run_cons_eq (step_H (x := 9216 * x + 1706) (by omega))
                  (show (9216 * x + 1706) / 2 = 4608 * x + 853 by omega)]
              rw [run_cons_eq (step_O (x := 4608 * x + 853) (by omega))
                  (show (3 * (4608 * x + 853) + 1) / 2 = 6912 * x + 1280 by omega)]
              rw [run_cons_eq (step_H (x := 6912 * x + 1280) (by omega))
                  (show (6912 * x + 1280) / 2 = 3456 * x + 640 by omega)]
              rw [run_cons_eq (step_H (x := 3456 * x + 640) (by omega))
                  (show (3456 * x + 640) / 2 = 1728 * x + 320 by omega)]
              rw [run_cons_eq (step_H (x := 1728 * x + 320) (by omega))
                  (show (1728 * x + 320) / 2 = 864 * x + 160 by omega)]
              rw [run_cons_eq (step_H (x := 864 * x + 160) (by omega))
                  (show (864 * x + 160) / 2 = 432 * x + 80 by omega)]
              rw [run_cons_eq (step_H (x := 432 * x + 80) (by omega))
                  (show (432 * x + 80) / 2 = 216 * x + 40 by omega)]
              rw [run_cons_eq (step_H (x := 216 * x + 40) (by omega))
                  (show (216 * x + 40) / 2 = 108 * x + 20 by omega)]
              rw [run_cons_eq (step_H (x := 108 * x + 20) (by omega))
                  (show (108 * x + 20) / 2 = 54 * x + 10 by omega)]
              rw [run_cons_eq (step_H (x := 54 * x + 10) (by omega))
                  (show (54 * x + 10) / 2 = 27 * x + 5 by omega)]
              rw [run_cons_eq (step_H (x := 27 * x + 5) (by omega))
                  (show (27 * x + 5) / 2 = (27 * x + 5) / 2 by omega)]
              rcases (show x % 972 = 385 ∨ x % 972 = 871 by omega) with h8 | h8
              · clear h6
                rw [run_cons_eq (step_H (x := (27 * x + 5) / 2) (by omega))
                    (show ((27 * x + 5) / 2) / 2 = (27 * x + 5) / 4 by omega)]
                rw [run_cons_eq (step_Oi (x := (27 * x + 5) / 4) (by omega))
                    (show (2 * ((27 * x + 5) / 4) - 1) / 3 = (9 * x + 1) / 2 by omega)]
                rw [run_cons_eq (step_Oi (x := (9 * x + 1) / 2) (by omega))
                    (show (2 * ((9 * x + 1) / 2) - 1) / 3 = 3 * x by omega)]
                rw [if_pos (by omega)]
                show some (3 * x) = some (3 * x)
                rfl
              · clear h6
                rw [run_cons_none (step_H_none (x := (27 * x + 5) / 2) (by omega)), if_neg (by omega)]
          · clear h4
            rw [run_cons_none (step_Oi_none (x := (1024 * x + 203) / 27) (by omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_none (step_Oi_none (x := (512 * x + 106) / 9) (by omega)), if_neg (by omega)]
        · clear h3
          rw [run_cons_none (step_Oi_none (x := (512 * x + 106) / 9) (by omega)), if_neg (by omega)]
      · clear h2
        rw [run_cons_none (step_Oi_none (x := (128 * x + 28) / 3) (by omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_Oi_none (x := 16 * x + 4) (by omega)), if_neg (by omega)]
    · clear h1
      rw [run_cons_none (step_Oi_none (x := 16 * x + 4) (by omega)), if_neg (by omega)]

/-- One op without `Ri` preserves the label. -/
theorem step_label {P : ℕ → Prop} {s : ℕ} (halves : ∀ n, P (2 * n) ↔ P n)
    (oddStep : ∀ x, x % 2 = 1 → (P x ↔ P (1 + 3 * x)))
    (hR : HHRDOiSimulation.Recovery P s) {o : Op} (hRi : ∀ j, o ≠ .Ri j)
    (hRs : ∀ j, o = .R j → s ≤ j) {x y : ℕ} (h : step o x = some y) : P x ↔ P y := by
  cases o with
  | D =>
    simp only [step, Option.some.injEq] at h
    subst h; exact (halves x).symm
  | H =>
    obtain ⟨hx, rfl⟩ : x % 2 = 0 ∧ x / 2 = y := by
      simp only [step] at h
      split_ifs at h with hx <;> first | exact ⟨hx, Option.some.inj h⟩ | exact absurd h (by simp)
    exact (show P x ↔ P (2 * (x / 2)) by rw [show 2 * (x / 2) = x by omega]).trans (halves _)
  | O =>
    obtain ⟨hx, rfl⟩ : x % 2 = 1 ∧ (3 * x + 1) / 2 = y := by
      simp only [step] at h
      split_ifs at h with hx <;> first | exact ⟨hx, Option.some.inj h⟩ | exact absurd h (by simp)
    rw [oddStep x hx, show 1 + 3 * x = 2 * ((3 * x + 1) / 2) by omega, halves]
  | Oi =>
    obtain ⟨hx, rfl⟩ : x % 3 = 2 ∧ (2 * x - 1) / 3 = y := by
      simp only [step] at h
      split_ifs at h with hx <;> first | exact ⟨hx, Option.some.inj h⟩ | exact absurd h (by simp)
    rw [oddStep ((2 * x - 1) / 3) (by omega),
      show 1 + 3 * ((2 * x - 1) / 3) = 2 * x by omega, halves]
  | R j =>
    obtain ⟨hx, rfl⟩ : x % 3 ≠ 0 ∧ 1 + 3 ^ j * x = y := by
      simp only [step] at h
      split_ifs at h with hx <;> first | exact ⟨hx, Option.some.inj h⟩ | exact absurd h (by simp)
    exact (hR j (hRs j rfl) x hx).symm
  | Ri j => exact absurd rfl (hRi j)

/-- A valid run of an `Ri`-free path with every `R j` at `j ≥ s` preserves the label. -/
theorem run_label {P : ℕ → Prop} {s : ℕ} (halves : ∀ n, P (2 * n) ↔ P n)
    (oddStep : ∀ x, x % 2 = 1 → (P x ↔ P (1 + 3 * x)))
    (hR : HHRDOiSimulation.Recovery P s) :
    ∀ (w : List Op), (∀ j, Op.Ri j ∉ w) → (∀ j, Op.R j ∈ w → s ≤ j) →
      ∀ x y, run w x = some y → (P x ↔ P y)
  | [], _, _, x, y, h => by
    simp only [run, Option.some.injEq] at h; rw [h]
  | o :: w, hRi, hRs, x, y, h => by
    simp only [run] at h
    cases hs : step o x with
    | none => rw [hs] at h; simp at h
    | some z =>
      rw [hs] at h
      exact (step_label halves oddStep hR
        (fun j e => hRi j (by subst e; exact List.mem_cons_self ..))
        (fun j e => hRs j (by subst e; exact List.mem_cons_self ..)) hs).trans
        (run_label halves oddStep hR w (fun j m => hRi j (List.mem_cons_of_mem _ m))
          (fun j m => hRs j (List.mem_cons_of_mem _ m)) z y h)

/-- Under Recovery 6, `P (3x) ↔ P x` for `x ≡ 61, 385 mod 972`. -/
theorem label_972 {P : ℕ → Prop} (halves : ∀ n, P (2 * n) ↔ P n)
    (oddStep : ∀ x, x % 2 = 1 → (P x ↔ P (1 + 3 * x)))
    (hR : HHRDOiSimulation.Recovery P 6) {x : ℕ} (hx : x % 972 = 61 ∨ x % 972 = 385) :
    P (3 * x) ↔ P x := by
  have h := run_path972 x
  rw [if_pos hx] at h
  refine (run_label halves oddStep hR path972 ?_ ?_ x (3 * x) h).symm
  · intro j m; simp [path972] at m
  · intro j m; simp [path972] at m; omega

end CollatzConjecture.S6DirectPath972
