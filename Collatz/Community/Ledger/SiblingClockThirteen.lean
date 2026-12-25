import Mathlib
import Collatz.Community.Ledger.SiblingSharpClockFive
import Collatz.Community.Ledger.SiblingClockSix
import Collatz.Community.Ledger.SiblingClockSeven
import Collatz.Community.Ledger.SiblingClockEight
import Collatz.Community.Ledger.SiblingClockTen

/-!
# Sibling e=0 abstract clock at `P = 13`: exact range `-605 ≤ w ≤ 1514`, modulo named exotic gaps

Part lean-cb6079e69eae, extending the landed `SiblingClockTen.sibling_clock_P10`
pattern. Same abstract hypotheses with `max p q = 13`, `a = h + 2 + d`.
No Step / S-membership claim; exotic lists at `a ≥ 15` are hypotheses.
-/

namespace SiblingClockThirteen

open SiblingSharpClockFive SiblingClockSix SiblingClockSeven SiblingClockEight

set_option maxHeartbeats 1600000 in
theorem gap_neg_13_350 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (2:ℤ)^t - 3^a)
    (hu : (2:ℤ)^t - 3^a ≤ 350) :
    (2:ℤ)^t - 3^a = 13 ∨
      (2:ℤ)^t - 3^a = 23 ∨
      (2:ℤ)^t - 3^a = 29 ∨
      (2:ℤ)^t - 3^a = 31 ∨
      (2:ℤ)^t - 3^a = 37 ∨
      (2:ℤ)^t - 3^a = 47 ∨
      (2:ℤ)^t - 3^a = 53 ∨
      (2:ℤ)^t - 3^a = 55 ∨
      (2:ℤ)^t - 3^a = 61 ∨
      (2:ℤ)^t - 3^a = 71 ∨
      (2:ℤ)^t - 3^a = 77 ∨
      (2:ℤ)^t - 3^a = 79 ∨
      (2:ℤ)^t - 3^a = 85 ∨
      (2:ℤ)^t - 3^a = 95 ∨
      (2:ℤ)^t - 3^a = 101 ∨
      (2:ℤ)^t - 3^a = 103 ∨
      (2:ℤ)^t - 3^a = 109 ∨
      (2:ℤ)^t - 3^a = 119 ∨
      (2:ℤ)^t - 3^a = 125 ∨
      (2:ℤ)^t - 3^a = 127 ∨
      (2:ℤ)^t - 3^a = 133 ∨
      (2:ℤ)^t - 3^a = 143 ∨
      (2:ℤ)^t - 3^a = 149 ∨
      (2:ℤ)^t - 3^a = 151 ∨
      (2:ℤ)^t - 3^a = 157 ∨
      (2:ℤ)^t - 3^a = 167 ∨
      (2:ℤ)^t - 3^a = 173 ∨
      (2:ℤ)^t - 3^a = 175 ∨
      (2:ℤ)^t - 3^a = 181 ∨
      (2:ℤ)^t - 3^a = 191 ∨
      (2:ℤ)^t - 3^a = 197 ∨
      (2:ℤ)^t - 3^a = 199 ∨
      (2:ℤ)^t - 3^a = 205 ∨
      (2:ℤ)^t - 3^a = 215 ∨
      (2:ℤ)^t - 3^a = 221 ∨
      (2:ℤ)^t - 3^a = 223 ∨
      (2:ℤ)^t - 3^a = 229 ∨
      (2:ℤ)^t - 3^a = 239 ∨
      (2:ℤ)^t - 3^a = 245 ∨
      (2:ℤ)^t - 3^a = 247 ∨
      (2:ℤ)^t - 3^a = 253 ∨
      (2:ℤ)^t - 3^a = 263 ∨
      (2:ℤ)^t - 3^a = 269 ∨
      (2:ℤ)^t - 3^a = 271 ∨
      (2:ℤ)^t - 3^a = 277 ∨
      (2:ℤ)^t - 3^a = 287 ∨
      (2:ℤ)^t - 3^a = 293 ∨
      (2:ℤ)^t - 3^a = 295 ∨
      (2:ℤ)^t - 3^a = 301 ∨
      (2:ℤ)^t - 3^a = 311 ∨
      (2:ℤ)^t - 3^a = 317 ∨
      (2:ℤ)^t - 3^a = 319 ∨
      (2:ℤ)^t - 3^a = 325 ∨
      (2:ℤ)^t - 3^a = 335 ∨
      (2:ℤ)^t - 3^a = 341 ∨
      (2:ℤ)^t - 3^a = 343 ∨
      (2:ℤ)^t - 3^a = 349 := by
  obtain ⟨k, hk⟩ := three_pow_res32 a
  obtain ⟨j, hj⟩ := two_pow_res3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 5 := ⟨t - 5, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+5) = 2^t' * 32 := by rw [pow_add]; norm_num
  rw [e1] at hk hl hu ⊢
  rw [e2] at hj hl hu ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  obtain ⟨E, hE⟩ : ∃ E, E = Y * 32 - X * 3 := ⟨_, rfl⟩
  rw [← hE] at hl hu ⊢
  have r32 : E % 32 = 31 ∨ E % 32 = 29 ∨ E % 32 = 23 ∨ E % 32 = 5 ∨ E % 32 = 15 ∨
      E % 32 = 13 ∨ E % 32 = 7 ∨ E % 32 = 21 := by omega
  have r3 : E % 3 = 1 ∨ E % 3 = 2 := by omega
  clear hk hj hE
  interval_cases E <;> omega

set_option maxHeartbeats 3200000 in
theorem gap_pos_13_876 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (3:ℤ)^a - 2^t)
    (hu : (3:ℤ)^a - 2^t ≤ 876) :
    (3:ℤ)^a - 2^t = 41 ∨
      (3:ℤ)^a - 2^t = 43 ∨
      (3:ℤ)^a - 2^t = 49 ∨
      (3:ℤ)^a - 2^t = 17 ∨
      (3:ℤ)^a - 2^t = 19 ∨
      (3:ℤ)^a - 2^t = 25 ∨
      (3:ℤ)^a - 2^t = 35 ∨
      (3:ℤ)^a - 2^t = 59 ∨
      (3:ℤ)^a - 2^t = 65 ∨
      (3:ℤ)^a - 2^t = 67 ∨
      (3:ℤ)^a - 2^t = 73 ∨
      (3:ℤ)^a - 2^t = 83 ∨
      (3:ℤ)^a - 2^t = 89 ∨
      (3:ℤ)^a - 2^t = 91 ∨
      (3:ℤ)^a - 2^t = 97 ∨
      (3:ℤ)^a - 2^t = 107 ∨
      (3:ℤ)^a - 2^t = 113 ∨
      (3:ℤ)^a - 2^t = 115 ∨
      (3:ℤ)^a - 2^t = 121 ∨
      (3:ℤ)^a - 2^t = 131 ∨
      (3:ℤ)^a - 2^t = 137 ∨
      (3:ℤ)^a - 2^t = 139 ∨
      (3:ℤ)^a - 2^t = 145 ∨
      (3:ℤ)^a - 2^t = 155 ∨
      (3:ℤ)^a - 2^t = 161 ∨
      (3:ℤ)^a - 2^t = 163 ∨
      (3:ℤ)^a - 2^t = 169 ∨
      (3:ℤ)^a - 2^t = 179 ∨
      (3:ℤ)^a - 2^t = 185 ∨
      (3:ℤ)^a - 2^t = 187 ∨
      (3:ℤ)^a - 2^t = 193 ∨
      (3:ℤ)^a - 2^t = 203 ∨
      (3:ℤ)^a - 2^t = 209 ∨
      (3:ℤ)^a - 2^t = 211 ∨
      (3:ℤ)^a - 2^t = 217 ∨
      (3:ℤ)^a - 2^t = 227 ∨
      (3:ℤ)^a - 2^t = 233 ∨
      (3:ℤ)^a - 2^t = 235 ∨
      (3:ℤ)^a - 2^t = 241 ∨
      (3:ℤ)^a - 2^t = 251 ∨
      (3:ℤ)^a - 2^t = 257 ∨
      (3:ℤ)^a - 2^t = 259 ∨
      (3:ℤ)^a - 2^t = 265 ∨
      (3:ℤ)^a - 2^t = 275 ∨
      (3:ℤ)^a - 2^t = 281 ∨
      (3:ℤ)^a - 2^t = 283 ∨
      (3:ℤ)^a - 2^t = 289 ∨
      (3:ℤ)^a - 2^t = 299 ∨
      (3:ℤ)^a - 2^t = 305 ∨
      (3:ℤ)^a - 2^t = 307 ∨
      (3:ℤ)^a - 2^t = 313 ∨
      (3:ℤ)^a - 2^t = 323 ∨
      (3:ℤ)^a - 2^t = 329 ∨
      (3:ℤ)^a - 2^t = 331 ∨
      (3:ℤ)^a - 2^t = 337 ∨
      (3:ℤ)^a - 2^t = 347 ∨
      (3:ℤ)^a - 2^t = 353 ∨
      (3:ℤ)^a - 2^t = 355 ∨
      (3:ℤ)^a - 2^t = 361 ∨
      (3:ℤ)^a - 2^t = 371 ∨
      (3:ℤ)^a - 2^t = 377 ∨
      (3:ℤ)^a - 2^t = 379 ∨
      (3:ℤ)^a - 2^t = 385 ∨
      (3:ℤ)^a - 2^t = 395 ∨
      (3:ℤ)^a - 2^t = 401 ∨
      (3:ℤ)^a - 2^t = 403 ∨
      (3:ℤ)^a - 2^t = 409 ∨
      (3:ℤ)^a - 2^t = 419 ∨
      (3:ℤ)^a - 2^t = 425 ∨
      (3:ℤ)^a - 2^t = 427 ∨
      (3:ℤ)^a - 2^t = 433 ∨
      (3:ℤ)^a - 2^t = 443 ∨
      (3:ℤ)^a - 2^t = 449 ∨
      (3:ℤ)^a - 2^t = 451 ∨
      (3:ℤ)^a - 2^t = 457 ∨
      (3:ℤ)^a - 2^t = 467 ∨
      (3:ℤ)^a - 2^t = 473 ∨
      (3:ℤ)^a - 2^t = 475 ∨
      (3:ℤ)^a - 2^t = 481 ∨
      (3:ℤ)^a - 2^t = 491 ∨
      (3:ℤ)^a - 2^t = 497 ∨
      (3:ℤ)^a - 2^t = 499 ∨
      (3:ℤ)^a - 2^t = 505 ∨
      (3:ℤ)^a - 2^t = 515 ∨
      (3:ℤ)^a - 2^t = 521 ∨
      (3:ℤ)^a - 2^t = 523 ∨
      (3:ℤ)^a - 2^t = 529 ∨
      (3:ℤ)^a - 2^t = 539 ∨
      (3:ℤ)^a - 2^t = 545 ∨
      (3:ℤ)^a - 2^t = 547 ∨
      (3:ℤ)^a - 2^t = 553 ∨
      (3:ℤ)^a - 2^t = 563 ∨
      (3:ℤ)^a - 2^t = 569 ∨
      (3:ℤ)^a - 2^t = 571 ∨
      (3:ℤ)^a - 2^t = 577 ∨
      (3:ℤ)^a - 2^t = 587 ∨
      (3:ℤ)^a - 2^t = 593 ∨
      (3:ℤ)^a - 2^t = 595 ∨
      (3:ℤ)^a - 2^t = 601 ∨
      (3:ℤ)^a - 2^t = 611 ∨
      (3:ℤ)^a - 2^t = 617 ∨
      (3:ℤ)^a - 2^t = 619 ∨
      (3:ℤ)^a - 2^t = 625 ∨
      (3:ℤ)^a - 2^t = 635 ∨
      (3:ℤ)^a - 2^t = 641 ∨
      (3:ℤ)^a - 2^t = 643 ∨
      (3:ℤ)^a - 2^t = 649 ∨
      (3:ℤ)^a - 2^t = 659 ∨
      (3:ℤ)^a - 2^t = 665 ∨
      (3:ℤ)^a - 2^t = 667 ∨
      (3:ℤ)^a - 2^t = 673 ∨
      (3:ℤ)^a - 2^t = 683 ∨
      (3:ℤ)^a - 2^t = 689 ∨
      (3:ℤ)^a - 2^t = 691 ∨
      (3:ℤ)^a - 2^t = 697 ∨
      (3:ℤ)^a - 2^t = 707 ∨
      (3:ℤ)^a - 2^t = 713 ∨
      (3:ℤ)^a - 2^t = 715 ∨
      (3:ℤ)^a - 2^t = 721 ∨
      (3:ℤ)^a - 2^t = 731 ∨
      (3:ℤ)^a - 2^t = 737 ∨
      (3:ℤ)^a - 2^t = 739 ∨
      (3:ℤ)^a - 2^t = 745 ∨
      (3:ℤ)^a - 2^t = 755 ∨
      (3:ℤ)^a - 2^t = 761 ∨
      (3:ℤ)^a - 2^t = 763 ∨
      (3:ℤ)^a - 2^t = 769 ∨
      (3:ℤ)^a - 2^t = 779 ∨
      (3:ℤ)^a - 2^t = 785 ∨
      (3:ℤ)^a - 2^t = 787 ∨
      (3:ℤ)^a - 2^t = 793 ∨
      (3:ℤ)^a - 2^t = 803 ∨
      (3:ℤ)^a - 2^t = 809 ∨
      (3:ℤ)^a - 2^t = 811 ∨
      (3:ℤ)^a - 2^t = 817 ∨
      (3:ℤ)^a - 2^t = 827 ∨
      (3:ℤ)^a - 2^t = 833 ∨
      (3:ℤ)^a - 2^t = 835 ∨
      (3:ℤ)^a - 2^t = 841 ∨
      (3:ℤ)^a - 2^t = 851 ∨
      (3:ℤ)^a - 2^t = 857 ∨
      (3:ℤ)^a - 2^t = 859 ∨
      (3:ℤ)^a - 2^t = 865 ∨
      (3:ℤ)^a - 2^t = 875 := by
  obtain ⟨k, hk⟩ := three_pow_res32 a
  obtain ⟨j, hj⟩ := two_pow_res3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 5 := ⟨t - 5, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+5) = 2^t' * 32 := by rw [pow_add]; norm_num
  rw [e1] at hk hl hu ⊢
  rw [e2] at hj hl hu ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  obtain ⟨D, hD⟩ : ∃ D, D = X * 3 - Y * 32 := ⟨_, rfl⟩
  rw [← hD] at hl hu ⊢
  have r32 : D % 32 = 1 ∨ D % 32 = 3 ∨ D % 32 = 9 ∨ D % 32 = 27 ∨ D % 32 = 17 ∨
      D % 32 = 19 ∨ D % 32 = 25 ∨ D % 32 = 11 := by omega
  have r3 : D % 3 = 1 ∨ D % 3 = 2 := by omega
  clear hk hj hD
  interval_cases D <;> omega

private lemma N_facts13 (d : ℕ) (hd : d ≤ 13) :
    (3:ℤ)^d * (2^(13-d) - 1) ≤ 531441 ∧
    (d ≤ 1 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 12285) ∧
    (d ≤ 2 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 18423) ∧
    (d ≤ 3 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 27621) ∧
    (d ≤ 4 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 41391) ∧
    (d ≤ 5 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 61965) ∧
    (d ≤ 6 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 92583) ∧
    (d ≤ 7 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 137781) ∧
    (d ≤ 8 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 203391) ∧
    (d ≤ 9 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 295245) ∧
    (d ≤ 10 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 413343) ∧
    (d ≤ 11 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 531441) ∧
    (d ≤ 12 → (3:ℤ)^d * (2^(13-d) - 1) ≤ 531441) ∧
    (2:ℤ)^d ≤ 8192 ∧
    (d ≤ 1 → (2:ℤ)^d ≤ 2) ∧
    (d ≤ 12 → (2:ℤ)^d ≤ 4096) := by
  interval_cases d <;> norm_num

private lemma N_mono13 (d p : ℕ) (hdp : d ≤ p) (hp : p ≤ 13) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 3^d * (2^(13-d) - 1) := by
  have h1 : (2:ℤ)^(p-d) ≤ 2^(13-d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0:ℤ) ≤ 3^d := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h3

set_option maxHeartbeats 3200000 in
private lemma near13 (a t d q : ℕ) (w B : ℤ) (ha : 3 ≤ a) (hda : d + 2 ≤ a) (hd13 : d ≤ 13)
    (hq13 : q ≤ 13) (hqt : 13 ≤ q + t)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 8192 ≤ 3^d * (2^(13-d) - 1))
    (heq : w * ((3:ℤ)^a - 2^t) + B = -2^(13-q)) (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hex1 : 0 < w → ¬ (((2:ℤ)^t - 3^a = 5 ∨
        (2:ℤ)^t - 3^a = 7 ∨
        (2:ℤ)^t - 3^a = 13 ∨
        (2:ℤ)^t - 3^a = 23 ∨
        (2:ℤ)^t - 3^a = 29 ∨
        (2:ℤ)^t - 3^a = 31 ∨
        (2:ℤ)^t - 3^a = 37 ∨
        (2:ℤ)^t - 3^a = 47 ∨
        (2:ℤ)^t - 3^a = 53 ∨
        (2:ℤ)^t - 3^a = 55 ∨
        (2:ℤ)^t - 3^a = 61 ∨
        (2:ℤ)^t - 3^a = 71 ∨
        (2:ℤ)^t - 3^a = 77 ∨
        (2:ℤ)^t - 3^a = 79 ∨
        (2:ℤ)^t - 3^a = 85 ∨
        (2:ℤ)^t - 3^a = 95 ∨
        (2:ℤ)^t - 3^a = 101 ∨
        (2:ℤ)^t - 3^a = 103 ∨
        (2:ℤ)^t - 3^a = 109 ∨
        (2:ℤ)^t - 3^a = 119 ∨
        (2:ℤ)^t - 3^a = 125 ∨
        (2:ℤ)^t - 3^a = 127 ∨
        (2:ℤ)^t - 3^a = 133 ∨
        (2:ℤ)^t - 3^a = 143 ∨
        (2:ℤ)^t - 3^a = 149 ∨
        (2:ℤ)^t - 3^a = 151 ∨
        (2:ℤ)^t - 3^a = 157 ∨
        (2:ℤ)^t - 3^a = 167 ∨
        (2:ℤ)^t - 3^a = 173 ∨
        (2:ℤ)^t - 3^a = 175 ∨
        (2:ℤ)^t - 3^a = 181 ∨
        (2:ℤ)^t - 3^a = 191 ∨
        (2:ℤ)^t - 3^a = 197 ∨
        (2:ℤ)^t - 3^a = 199 ∨
        (2:ℤ)^t - 3^a = 205 ∨
        (2:ℤ)^t - 3^a = 215 ∨
        (2:ℤ)^t - 3^a = 221 ∨
        (2:ℤ)^t - 3^a = 223 ∨
        (2:ℤ)^t - 3^a = 229 ∨
        (2:ℤ)^t - 3^a = 239 ∨
        (2:ℤ)^t - 3^a = 245 ∨
        (2:ℤ)^t - 3^a = 247 ∨
        (2:ℤ)^t - 3^a = 253 ∨
        (2:ℤ)^t - 3^a = 263 ∨
        (2:ℤ)^t - 3^a = 269 ∨
        (2:ℤ)^t - 3^a = 271 ∨
        (2:ℤ)^t - 3^a = 277 ∨
        (2:ℤ)^t - 3^a = 287 ∨
        (2:ℤ)^t - 3^a = 293 ∨
        (2:ℤ)^t - 3^a = 295 ∨
        (2:ℤ)^t - 3^a = 301 ∨
        (2:ℤ)^t - 3^a = 311 ∨
        (2:ℤ)^t - 3^a = 317 ∨
        (2:ℤ)^t - 3^a = 319 ∨
        (2:ℤ)^t - 3^a = 325 ∨
        (2:ℤ)^t - 3^a = 335 ∨
        (2:ℤ)^t - 3^a = 341 ∨
        (2:ℤ)^t - 3^a = 343 ∨
        (2:ℤ)^t - 3^a = 349) ∧ 15 ≤ a))
    (hex2 : w < 0 → ¬ (((3:ℤ)^a - 2^t = 11 ∨
        (3:ℤ)^a - 2^t = 17 ∨
        (3:ℤ)^a - 2^t = 19 ∨
        (3:ℤ)^a - 2^t = 25 ∨
        (3:ℤ)^a - 2^t = 35 ∨
        (3:ℤ)^a - 2^t = 59 ∨
        (3:ℤ)^a - 2^t = 65 ∨
        (3:ℤ)^a - 2^t = 67 ∨
        (3:ℤ)^a - 2^t = 73 ∨
        (3:ℤ)^a - 2^t = 83 ∨
        (3:ℤ)^a - 2^t = 89 ∨
        (3:ℤ)^a - 2^t = 91 ∨
        (3:ℤ)^a - 2^t = 97 ∨
        (3:ℤ)^a - 2^t = 107 ∨
        (3:ℤ)^a - 2^t = 113 ∨
        (3:ℤ)^a - 2^t = 115 ∨
        (3:ℤ)^a - 2^t = 121 ∨
        (3:ℤ)^a - 2^t = 131 ∨
        (3:ℤ)^a - 2^t = 137 ∨
        (3:ℤ)^a - 2^t = 139 ∨
        (3:ℤ)^a - 2^t = 145 ∨
        (3:ℤ)^a - 2^t = 155 ∨
        (3:ℤ)^a - 2^t = 161 ∨
        (3:ℤ)^a - 2^t = 163 ∨
        (3:ℤ)^a - 2^t = 169 ∨
        (3:ℤ)^a - 2^t = 179 ∨
        (3:ℤ)^a - 2^t = 185 ∨
        (3:ℤ)^a - 2^t = 187 ∨
        (3:ℤ)^a - 2^t = 193 ∨
        (3:ℤ)^a - 2^t = 203 ∨
        (3:ℤ)^a - 2^t = 209 ∨
        (3:ℤ)^a - 2^t = 211 ∨
        (3:ℤ)^a - 2^t = 217 ∨
        (3:ℤ)^a - 2^t = 227 ∨
        (3:ℤ)^a - 2^t = 233 ∨
        (3:ℤ)^a - 2^t = 235 ∨
        (3:ℤ)^a - 2^t = 241 ∨
        (3:ℤ)^a - 2^t = 251 ∨
        (3:ℤ)^a - 2^t = 257 ∨
        (3:ℤ)^a - 2^t = 259 ∨
        (3:ℤ)^a - 2^t = 265 ∨
        (3:ℤ)^a - 2^t = 275 ∨
        (3:ℤ)^a - 2^t = 281 ∨
        (3:ℤ)^a - 2^t = 283 ∨
        (3:ℤ)^a - 2^t = 289 ∨
        (3:ℤ)^a - 2^t = 299 ∨
        (3:ℤ)^a - 2^t = 305 ∨
        (3:ℤ)^a - 2^t = 307 ∨
        (3:ℤ)^a - 2^t = 313 ∨
        (3:ℤ)^a - 2^t = 323 ∨
        (3:ℤ)^a - 2^t = 329 ∨
        (3:ℤ)^a - 2^t = 331 ∨
        (3:ℤ)^a - 2^t = 337 ∨
        (3:ℤ)^a - 2^t = 347 ∨
        (3:ℤ)^a - 2^t = 353 ∨
        (3:ℤ)^a - 2^t = 355 ∨
        (3:ℤ)^a - 2^t = 361 ∨
        (3:ℤ)^a - 2^t = 371 ∨
        (3:ℤ)^a - 2^t = 377 ∨
        (3:ℤ)^a - 2^t = 379 ∨
        (3:ℤ)^a - 2^t = 385 ∨
        (3:ℤ)^a - 2^t = 395 ∨
        (3:ℤ)^a - 2^t = 401 ∨
        (3:ℤ)^a - 2^t = 403 ∨
        (3:ℤ)^a - 2^t = 409 ∨
        (3:ℤ)^a - 2^t = 419 ∨
        (3:ℤ)^a - 2^t = 425 ∨
        (3:ℤ)^a - 2^t = 427 ∨
        (3:ℤ)^a - 2^t = 433 ∨
        (3:ℤ)^a - 2^t = 443 ∨
        (3:ℤ)^a - 2^t = 449 ∨
        (3:ℤ)^a - 2^t = 451 ∨
        (3:ℤ)^a - 2^t = 457 ∨
        (3:ℤ)^a - 2^t = 467 ∨
        (3:ℤ)^a - 2^t = 473 ∨
        (3:ℤ)^a - 2^t = 475 ∨
        (3:ℤ)^a - 2^t = 481 ∨
        (3:ℤ)^a - 2^t = 491 ∨
        (3:ℤ)^a - 2^t = 497 ∨
        (3:ℤ)^a - 2^t = 499 ∨
        (3:ℤ)^a - 2^t = 505 ∨
        (3:ℤ)^a - 2^t = 515 ∨
        (3:ℤ)^a - 2^t = 521 ∨
        (3:ℤ)^a - 2^t = 523 ∨
        (3:ℤ)^a - 2^t = 529 ∨
        (3:ℤ)^a - 2^t = 539 ∨
        (3:ℤ)^a - 2^t = 545 ∨
        (3:ℤ)^a - 2^t = 547 ∨
        (3:ℤ)^a - 2^t = 553 ∨
        (3:ℤ)^a - 2^t = 563 ∨
        (3:ℤ)^a - 2^t = 569 ∨
        (3:ℤ)^a - 2^t = 571 ∨
        (3:ℤ)^a - 2^t = 577 ∨
        (3:ℤ)^a - 2^t = 587 ∨
        (3:ℤ)^a - 2^t = 593 ∨
        (3:ℤ)^a - 2^t = 595 ∨
        (3:ℤ)^a - 2^t = 601 ∨
        (3:ℤ)^a - 2^t = 611 ∨
        (3:ℤ)^a - 2^t = 617 ∨
        (3:ℤ)^a - 2^t = 619 ∨
        (3:ℤ)^a - 2^t = 625 ∨
        (3:ℤ)^a - 2^t = 635 ∨
        (3:ℤ)^a - 2^t = 641 ∨
        (3:ℤ)^a - 2^t = 643 ∨
        (3:ℤ)^a - 2^t = 649 ∨
        (3:ℤ)^a - 2^t = 659 ∨
        (3:ℤ)^a - 2^t = 665 ∨
        (3:ℤ)^a - 2^t = 667 ∨
        (3:ℤ)^a - 2^t = 673 ∨
        (3:ℤ)^a - 2^t = 683 ∨
        (3:ℤ)^a - 2^t = 689 ∨
        (3:ℤ)^a - 2^t = 691 ∨
        (3:ℤ)^a - 2^t = 697 ∨
        (3:ℤ)^a - 2^t = 707 ∨
        (3:ℤ)^a - 2^t = 713 ∨
        (3:ℤ)^a - 2^t = 715 ∨
        (3:ℤ)^a - 2^t = 721 ∨
        (3:ℤ)^a - 2^t = 731 ∨
        (3:ℤ)^a - 2^t = 737 ∨
        (3:ℤ)^a - 2^t = 739 ∨
        (3:ℤ)^a - 2^t = 745 ∨
        (3:ℤ)^a - 2^t = 755 ∨
        (3:ℤ)^a - 2^t = 761 ∨
        (3:ℤ)^a - 2^t = 763 ∨
        (3:ℤ)^a - 2^t = 769 ∨
        (3:ℤ)^a - 2^t = 779 ∨
        (3:ℤ)^a - 2^t = 785 ∨
        (3:ℤ)^a - 2^t = 787 ∨
        (3:ℤ)^a - 2^t = 793 ∨
        (3:ℤ)^a - 2^t = 803 ∨
        (3:ℤ)^a - 2^t = 809 ∨
        (3:ℤ)^a - 2^t = 811 ∨
        (3:ℤ)^a - 2^t = 817 ∨
        (3:ℤ)^a - 2^t = 827 ∨
        (3:ℤ)^a - 2^t = 833 ∨
        (3:ℤ)^a - 2^t = 835 ∨
        (3:ℤ)^a - 2^t = 841 ∨
        (3:ℤ)^a - 2^t = 851 ∨
        (3:ℤ)^a - 2^t = 857 ∨
        (3:ℤ)^a - 2^t = 859 ∨
        (3:ℤ)^a - 2^t = 865 ∨
        (3:ℤ)^a - 2^t = 875) ∧ 15 ≤ a))
    (hex3 : w < 0 → ¬ (((2:ℤ)^t - 3^a = 7 ∨ (2:ℤ)^t - 3^a = 13) ∧ 15 ≤ a)) :
    -605 ≤ w ∧ w ≤ 1514 := by
  have hu1 : (1:ℤ) ≤ 2^(13-q) := one_le_pow₀ (by norm_num)
  have hu8192 : (2:ℤ)^(13-q) ≤ 8192 := by
    calc (2:ℤ)^(13-q) ≤ 2^13 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 8192 := by norm_num
  have hut : (2:ℤ)^(13-q) ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, e1, e2, e12⟩ := N_facts13 d hd13
  have h27 : (27:ℤ) ≤ 3^a := by
    calc (27:ℤ) = 3^3 := by norm_num
      _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
  have hE1 : (1:ℤ) ≤ 2^d := one_le_pow₀ (by norm_num)
  generalize hU : (2:ℤ)^(13-q) = u at hu1 hu8192 hut heq
  generalize hN : (3:ℤ)^d * (2^(13-d) - 1) = N at n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 hB2
  generalize hE : (2:ℤ)^d = E at e1 e2 e12 hB1 hE1
  obtain ⟨D, hD⟩ : ∃ D, D = (3:ℤ)^a - 2^t := ⟨_, rfl⟩
  rw [← hD] at heq hc
  have ht3 : D < 23 → 3 ≤ t := by
    intro hD23
    by_contra hlt
    have : (2:ℤ)^t ≤ 4 := by
      calc (2:ℤ)^t ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    linarith
  have ht6 : 32 < (2:ℤ)^t → 6 ≤ t := by
    intro h32
    by_contra hlt
    have : (2:ℤ)^t ≤ 32 := by
      calc (2:ℤ)^t ≤ 2^5 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 32 := by norm_num
    linarith
  have q4 : (2:ℤ)^4 = 16 := by norm_num
  have q5 : (2:ℤ)^5 = 32 := by norm_num
  have q6 : (2:ℤ)^6 = 64 := by norm_num
  have q7 : (2:ℤ)^7 = 128 := by norm_num
  have q8 : (2:ℤ)^8 = 256 := by norm_num
  have q9 : (2:ℤ)^9 = 512 := by norm_num
  have q10 : (2:ℤ)^10 = 1024 := by norm_num
  have q11 : (2:ℤ)^11 = 2048 := by norm_num
  have q12 : (2:ℤ)^12 = 4096 := by norm_num
  have q13 : (2:ℤ)^13 = 8192 := by norm_num
  have q14 : (2:ℤ)^14 = 16384 := by norm_num
  have q15 : (2:ℤ)^15 = 32768 := by norm_num
  have q16 : (2:ℤ)^16 = 65536 := by norm_num
  have q17 : (2:ℤ)^17 = 131072 := by norm_num
  have q18 : (2:ℤ)^18 = 262144 := by norm_num
  have q19 : (2:ℤ)^19 = 524288 := by norm_num
  have q20 : (2:ℤ)^20 = 1048576 := by norm_num
  have q21 : (2:ℤ)^21 = 2097152 := by norm_num
  have q22 : (2:ℤ)^22 = 4194304 := by norm_num
  have q23 : (2:ℤ)^23 = 8388608 := by norm_num
  have q4p : (2:ℤ)^(4+1) = 32 := by norm_num
  have q6p : (2:ℤ)^(6+1) = 128 := by norm_num
  have q7p : (2:ℤ)^(7+1) = 256 := by norm_num
  have q9p : (2:ℤ)^(9+1) = 1024 := by norm_num
  have q11p : (2:ℤ)^(11+1) = 4096 := by norm_num
  have q12p : (2:ℤ)^(12+1) = 8192 := by norm_num
  have q14p : (2:ℤ)^(14+1) = 32768 := by norm_num
  have q15p : (2:ℤ)^(15+1) = 65536 := by norm_num
  have q17p : (2:ℤ)^(17+1) = 262144 := by norm_num
  have q19p : (2:ℤ)^(19+1) = 1048576 := by norm_num
  have q20p : (2:ℤ)^(20+1) = 2097152 := by norm_num
  have q22p : (2:ℤ)^(22+1) = 8388608 := by norm_num
  refine ⟨?_, ?_⟩
  · by_contra hcon
    have hw : w ≤ -606 := by linarith
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 606 * (-D) ≤ (-w) * (-D) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [neg_mul_neg] at k1
      have hD13 : -D ≤ 13 := by linarith
      rcases le_or_gt 13 (-D) with h13 | h13
      · have hDeq : -D = 13 := by linarith
        rcases le_or_gt 15 a with ha15 | ha15
        · exact hex3 (by omega) ⟨by right; linarith, ha15⟩
        · have := e12 (by omega)
          linarith
      · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
            (by rw [← hD]; exact hc) with g | g | g | g
        · linarith
        · have ha3 : a = 3 := by
            by_contra hne3
            exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
          have := e2 (by omega)
          linarith
        · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
        · linarith
    · have k1 : 606 * D ≤ (-w) * D := mul_le_mul_of_nonneg_right (by linarith) hDp.le
      simp only [neg_mul] at k1
      have hD876 : D ≤ 876 := by linarith
      have hlin : -(w * D) ≤ 3^a - D + N - 8192 := by linarith
      rcases le_or_gt 15 a with ha15 | ha15
      · have h3a : (14348907:ℤ) ≤ 3^a := by
          calc (14348907:ℤ) = 3^15 := by norm_num
            _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha15
        have ht6' : 6 ≤ t := ht6 (by linarith)
        have hwn : w < 0 := by omega
        rcases le_or_gt 13 D with h13 | h13
        · rcases gap_pos_13_876 a t (by omega) (by omega) (by linarith) (by linarith)
              with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g
          · exact three_pow_ne_two_pow_add_41 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_43 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_49 a t ha ht6' (by linarith)
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
          · exact hex2 hwn ⟨by omega, ha15⟩
        · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
              (by rw [← hD]; exact hc) with g | g | g | g
          · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
          · linarith
          · linarith
          · exact hex2 hwn ⟨by omega, ha15⟩
      · have k2 : 607 * D ≤ 3^a + N - 8192 := by linarith
        interval_cases a
        · have := n1 (by omega)
          have c3 : (3:ℤ)^3 = 27 := by norm_num
          exact two_pow_gap8 t 4 (by linarith) (by linarith)
        · have := n2 (by omega)
          have c3 : (3:ℤ)^4 = 81 := by norm_num
          exact two_pow_gap8 t 6 (by linarith) (by linarith)
        · have := n3 (by omega)
          have c3 : (3:ℤ)^5 = 243 := by norm_num
          exact two_pow_gap8 t 7 (by linarith) (by linarith)
        · have := n4 (by omega)
          have c3 : (3:ℤ)^6 = 729 := by norm_num
          exact two_pow_gap8 t 9 (by linarith) (by linarith)
        · have := n5 (by omega)
          have c3 : (3:ℤ)^7 = 2187 := by norm_num
          exact two_pow_gap8 t 11 (by linarith) (by linarith)
        · have := n6 (by omega)
          have c3 : (3:ℤ)^8 = 6561 := by norm_num
          exact two_pow_gap8 t 12 (by linarith) (by linarith)
        · have := n7 (by omega)
          have c3 : (3:ℤ)^9 = 19683 := by norm_num
          exact two_pow_gap8 t 14 (by linarith) (by linarith)
        · have := n8 (by omega)
          have c3 : (3:ℤ)^10 = 59049 := by norm_num
          exact two_pow_gap8 t 15 (by linarith) (by linarith)
        · have := n9 (by omega)
          have c3 : (3:ℤ)^11 = 177147 := by norm_num
          exact two_pow_gap8 t 17 (by linarith) (by linarith)
        · have := n10 (by omega)
          have c3 : (3:ℤ)^12 = 531441 := by norm_num
          exact two_pow_gap8 t 19 (by linarith) (by linarith)
        · have := n11 (by omega)
          have c3 : (3:ℤ)^13 = 1594323 := by norm_num
          exact two_pow_gap8 t 20 (by linarith) (by linarith)
        · have := n12 (by omega)
          have c3 : (3:ℤ)^14 = 4782969 := by norm_num
          exact two_pow_gap8 t 22 (by linarith) (by linarith)
  · by_contra hcon
    have hw : 1515 ≤ w := by linarith
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 1515 * (-D) ≤ w * (-D) := mul_le_mul_of_nonneg_right hw (by linarith)
      simp only [mul_neg] at k1
      have hD350 : -D ≤ 350 := by linarith
      have hlin : -(w * D) ≤ 3^a - D + N - 8192 := by linarith
      rcases le_or_gt 15 a with ha15 | ha15
      · rcases le_or_gt 13 (-D) with h13 | h13
        · have h3a : (14348907:ℤ) ≤ 3^a := by
            calc (14348907:ℤ) = 3^15 := by norm_num
              _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha15
          have ht6' : 6 ≤ t := ht6 (by linarith)
          rcases gap_neg_13_350 a t (by omega) (by omega) (by linarith) (by linarith)
              with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g <;>
            exact hex1 (by omega) ⟨by omega, ha15⟩
        · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
              (by rw [← hD]; exact hc) with g | g | g | g
          · linarith
          · exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
          · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
          · linarith
      · have k2 : 1514 * (-D) ≤ 3^a + N - 8192 := by linarith
        interval_cases a
        · have := n1 (by omega)
          have c3 : (3:ℤ)^3 = 27 := by norm_num
          exact two_pow_gap8 t 4 (by linarith) (by linarith)
        · have := n2 (by omega)
          have c3 : (3:ℤ)^4 = 81 := by norm_num
          exact two_pow_gap8 t 6 (by linarith) (by linarith)
        · have := n3 (by omega)
          have c3 : (3:ℤ)^5 = 243 := by norm_num
          exact two_pow_gap8 t 7 (by linarith) (by linarith)
        · have := n4 (by omega)
          have c3 : (3:ℤ)^6 = 729 := by norm_num
          exact two_pow_gap8 t 9 (by linarith) (by linarith)
        · have := n5 (by omega)
          have c3 : (3:ℤ)^7 = 2187 := by norm_num
          exact two_pow_gap8 t 11 (by linarith) (by linarith)
        · have := n6 (by omega)
          have c3 : (3:ℤ)^8 = 6561 := by norm_num
          exact two_pow_gap8 t 12 (by linarith) (by linarith)
        · have := n7 (by omega)
          have c3 : (3:ℤ)^9 = 19683 := by norm_num
          exact two_pow_gap8 t 14 (by linarith) (by linarith)
        · have := n8 (by omega)
          have c3 : (3:ℤ)^10 = 59049 := by norm_num
          exact two_pow_gap8 t 15 (by linarith) (by linarith)
        · have := n9 (by omega)
          have c3 : (3:ℤ)^11 = 177147 := by norm_num
          exact two_pow_gap8 t 17 (by linarith) (by linarith)
        · have := n10 (by omega)
          have c3 : (3:ℤ)^12 = 531441 := by norm_num
          exact two_pow_gap8 t 19 (by linarith) (by linarith)
        · have := n11 (by omega)
          have c3 : (3:ℤ)^13 = 1594323 := by norm_num
          exact two_pow_gap8 t 20 (by linarith) (by linarith)
        · have := n12 (by omega)
          have c3 : (3:ℤ)^14 = 4782969 := by norm_num
          exact two_pow_gap8 t 22 (by linarith) (by linarith)
    · have k1 : 1515 * D ≤ w * D := mul_le_mul_of_nonneg_right hw hDp.le
      have hD5 : D ≤ 5 := by linarith
      rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
      · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
      · linarith
      · linarith
      · linarith

theorem sibling_clock_P13 (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : max p q = 13)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m))
    (hex1 : ¬ (0 < w ∧ q ≤ p + m ∧ ((2:ℤ)^(p+m-q) - 3^(h+2+d) = 5 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 7 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 13 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 23 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 29 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 31 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 37 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 47 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 53 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 55 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 61 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 71 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 77 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 79 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 85 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 95 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 101 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 103 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 109 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 119 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 125 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 127 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 133 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 143 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 149 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 151 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 157 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 167 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 173 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 175 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 181 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 191 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 197 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 199 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 205 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 215 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 221 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 223 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 229 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 239 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 245 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 247 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 253 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 263 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 269 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 271 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 277 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 287 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 293 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 295 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 301 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 311 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 317 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 319 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 325 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 335 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 341 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 343 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 349) ∧ 15 ≤ h+2+d))
    (hex2 : ¬ (w < 0 ∧ q ≤ p + m ∧ ((3:ℤ)^(h+2+d) - 2^(p+m-q) = 11 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 17 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 19 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 25 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 35 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 59 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 65 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 67 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 73 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 83 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 89 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 91 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 97 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 107 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 113 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 115 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 121 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 131 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 137 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 139 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 145 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 155 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 161 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 163 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 169 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 179 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 185 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 187 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 193 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 203 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 209 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 211 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 217 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 227 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 233 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 235 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 241 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 251 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 257 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 259 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 265 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 275 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 281 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 283 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 289 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 299 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 305 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 307 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 313 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 323 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 329 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 331 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 337 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 347 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 353 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 355 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 361 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 371 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 377 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 379 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 385 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 395 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 401 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 403 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 409 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 419 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 425 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 427 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 433 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 443 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 449 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 451 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 457 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 467 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 473 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 475 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 481 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 491 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 497 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 499 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 505 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 515 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 521 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 523 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 529 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 539 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 545 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 547 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 553 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 563 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 569 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 571 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 577 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 587 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 593 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 595 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 601 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 611 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 617 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 619 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 625 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 635 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 641 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 643 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 649 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 659 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 665 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 667 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 673 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 683 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 689 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 691 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 697 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 707 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 713 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 715 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 721 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 731 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 737 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 739 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 745 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 755 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 761 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 763 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 769 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 779 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 785 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 787 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 793 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 803 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 809 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 811 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 817 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 827 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 833 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 835 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 841 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 851 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 857 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 859 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 865 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 875) ∧ 15 ≤ h+2+d))
    (hex3 : ¬ (w < 0 ∧ q ≤ p + m ∧ ((2:ℤ)^(p+m-q) - 3^(h+2+d) = 7 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 13) ∧ 15 ≤ h+2+d)) :
    -605 ≤ w ∧ w ≤ 1514 := by
  have hp13 : p ≤ 13 := hP ▸ le_max_left p q
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hp8192 : (2:ℤ)^p ≤ 8192 := by
    calc (2:ℤ)^p ≤ 2^13 := pow_le_pow_right₀ (by norm_num) hp13
      _ = 8192 := by norm_num
  have hX0 : 0 ≤ B + 2^p := by
    have : (2:ℤ)^d ≤ 2^p := pow_le_pow_right₀ (by norm_num) hdp
    linarith
  have hid : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) = 2^p * (2^q - 1) - 2^q * (B + 2^p) := by
    rw [pow_add (2:ℤ) p m]; linear_combination heq
  rcases (show (h = 0 ∧ d = 0) ∨ 3 ≤ h + 2 + d by omega) with ⟨rfl, rfl⟩ | ha3
  · have h9 : (3:ℤ)^(0+2+0) = 9 := by norm_num
    have hB : B = -1 := by
      have e1 : -(2:ℤ)^0 = -1 := by norm_num
      have e2 : (3:ℤ)^0 * (2^(p-0) - 1) = 2^p - 1 := by simp
      rw [e1] at hB1
      rw [e2] at hB2
      linarith
    rw [h9, hB] at hid
    rw [h9] at hne
    obtain ⟨r1, r2⟩ := case_two8 m p q w (by linear_combination hid) hne
    clear hex1 hex2 hex3
    generalize (2:ℤ)^p = T at r2 hp8192 h2p
    constructor <;> rcases r2 with r2 | r2 <;> omega
  · have hd13 : d ≤ 13 := le_trans hdp hp13
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, e1, e2, e12⟩ := N_facts13 d hd13
    have hNm := N_mono13 d p hdp hp13
    rcases le_or_gt q (p+m) with hle | hlt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have htq : p + m - q = t := by omega
      rw [htq] at hex1 hex2 hex3
      have e : (2:ℤ)^(p+m) = 2^q * 2^t := by rw [ht]; ring
      have hk : (2:ℤ)^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = -2^p := by
        rw [e] at hid; linear_combination hid
      have hqp : q ≤ p := by
        by_contra hqp
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (not_le.mp hqp)
        have e2' : (2:ℤ)^q = 2^p * (2 * 2^j) := by rw [hj]; ring
        rw [e2'] at hk
        have hk2 : 2 * (2^j * (w * ((3:ℤ)^(h+2+d) - 2^t) + B)) = -1 := by
          have : 2^p * (2 * (2^j * (w * ((3:ℤ)^(h+2+d) - 2^t) + B))) = 2^p * (-1) := by
            linear_combination hk
          exact mul_left_cancel₀ h2p.ne' this
        omega
      have hp13' : p = 13 := by
        have := hP
        rw [max_eq_left hqp] at this
        exact this
      subst hp13'
      have e13 : (2:ℤ)^13 = 2^q * 2^(13-q) := by rw [← pow_add]; congr 1; omega
      have hk' : w * ((3:ℤ)^(h+2+d) - 2^t) + B = -2^(13-q) := by
        rw [e13] at hk
        have : 2^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = 2^q * (-2^(13-q)) := by
          linear_combination hk
        exact mul_left_cancel₀ h2q.ne' this
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have h7 : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [e, h7]; ring
      have hB2' : B + 8192 ≤ 3^d * (2^(13-d) - 1) := by
        have : (2:ℤ)^13 = 8192 := by norm_num
        rw [this] at hB2; exact hB2
      exact near13 (h+2+d) t d q w B ha3 (by omega) hd13 hqp (by omega) hB1 hB2' hk' hc
        (fun hw g => hex1 ⟨hw, hle, g.1, g.2⟩) (fun hw g => hex2 ⟨hw, hle, g.1, g.2⟩)
        (fun hw g => hex3 ⟨hw, hle, g.1, g.2⟩)
    · have hlo : -(2^q * ((3:ℤ)^d * (2^(13-d) - 1))) ≤ w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) := by
        have := mul_le_mul_of_nonneg_left hNm h2q.le
        have := mul_le_mul_of_nonneg_left hB2 h2q.le
        have := mul_nonneg h2p.le (show (0:ℤ) ≤ 2^q - 1 by linarith)
        rw [hid]; linarith
      have hhi : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) < 2^q * 2^p := by
        have := mul_nonneg h2q.le hX0
        rw [hid]; nlinarith
      rcases le_or_gt d 1 with hd1 | hd1
      · have hN := n1 hd1
        have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 12286 := by
          have k1 := mul_le_mul_of_nonneg_left hN h2q.le
          have k2 := mul_le_mul_of_nonneg_left hp8192 h2q.le
          rw [← abs_mul, abs_lt]
          constructor <;> linarith
        have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
          calc (27:ℤ) = 3^3 := by norm_num
            _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
        have := far8 (h+2+d) p m q w 12286 27 hlt (by norm_num) h27 hb
        constructor <;> linarith [neg_abs_le w, le_abs_self w]
      · rcases le_or_gt d 2 with hd2 | hd2
        · have hN := n2 hd2
          have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 18424 := by
            have k1 := mul_le_mul_of_nonneg_left hN h2q.le
            have k2 := mul_le_mul_of_nonneg_left hp8192 h2q.le
            rw [← abs_mul, abs_lt]
            constructor <;> linarith
          have h81 : (81:ℤ) ≤ 3^(h+2+d) := by
            calc (81:ℤ) = 3^4 := by norm_num
              _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
          have := far8 (h+2+d) p m q w 18424 81 hlt (by norm_num) h81 hb
          constructor <;> linarith [neg_abs_le w, le_abs_self w]
        · rcases le_or_gt d 3 with hd3 | hd3
          · have hN := n3 hd3
            have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 27622 := by
              have k1 := mul_le_mul_of_nonneg_left hN h2q.le
              have k2 := mul_le_mul_of_nonneg_left hp8192 h2q.le
              rw [← abs_mul, abs_lt]
              constructor <;> linarith
            have h243 : (243:ℤ) ≤ 3^(h+2+d) := by
              calc (243:ℤ) = 3^5 := by norm_num
                _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
            have := far8 (h+2+d) p m q w 27622 243 hlt (by norm_num) h243 hb
            constructor <;> linarith [neg_abs_le w, le_abs_self w]
          · rcases le_or_gt d 4 with hd4 | hd4
            · have hN := n4 hd4
              have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 41392 := by
                have k1 := mul_le_mul_of_nonneg_left hN h2q.le
                have k2 := mul_le_mul_of_nonneg_left hp8192 h2q.le
                rw [← abs_mul, abs_lt]
                constructor <;> linarith
              have h729 : (729:ℤ) ≤ 3^(h+2+d) := by
                calc (729:ℤ) = 3^6 := by norm_num
                  _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
              have := far8 (h+2+d) p m q w 41392 729 hlt (by norm_num) h729 hb
              constructor <;> linarith [neg_abs_le w, le_abs_self w]
            · have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 531442 := by
                have k1 := mul_le_mul_of_nonneg_left n0 h2q.le
                have k2 := mul_le_mul_of_nonneg_left hp8192 h2q.le
                rw [← abs_mul, abs_lt]
                constructor <;> linarith
              have h2187 : (2187:ℤ) ≤ 3^(h+2+d) := by
                calc (2187:ℤ) = 3^7 := by norm_num
                  _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
              have := far8 (h+2+d) p m q w 531442 2187 hlt (by norm_num) h2187 hb
              constructor <;> linarith [neg_abs_le w, le_abs_self w]

end SiblingClockThirteen
