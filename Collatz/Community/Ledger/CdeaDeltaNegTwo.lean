import Mathlib
import Collatz.Community.Ledger.CdeaFiniteExceptionBox

/-!
# delta = -2 CDEA three-exception classification, c >= 2/3

Formalizes note n-9d1b6604ee exactly.  Order values are those of
`CdeaFiniteExceptionBox` (acde/cdea/deac/eacd in block factors
X = 2^-a', Y = 2^-(t-2), U = (3/2)^d', V = (3/2)^t at partner t).
The landed general finite-exception box (m = 2, A = 9) reduces a
strict CDEA win at every partner t in [2, min (s+a) (s+d)] to
3 <= s <= 10, 1 <= a <= 8, d <= 10 - s: 288 tuples.  Each tuple is
discharged by an exact affine partner gap (282 by one partner on the
whole c-interval, 3 by a two-partner c-split), except the three
exception tuples, whose windows are cut out by their binder partners.
Abstract exact arithmetic only; no census/instantiation claimed.
-/

namespace CdeaDeltaNegTwo

open CdeaFiniteExceptionBox

/-- CDEA strictly exceeds ACDE/DEAC/EACD at every partner t. -/
def Wins (s a d : ℕ) (c : ℝ) : Prop :=
  ∀ t : ℕ, 2 ≤ t → t ≤ min (s + a) (s + d) →
    cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 2)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) c
      > acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 2))
          ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 2)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 2))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 2)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 2))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c

/-- The three exception tuples with their exact open c-windows. -/
def Exception (s a d : ℕ) (c : ℝ) : Prop :=
  (s = 4 ∧ a = 1 ∧ d = 2 ∧ 324 / 503 < c ∧ c < 3026 / 3807)
  ∨ (s = 3 ∧ a = 1 ∧ d = 2 ∧ 108 / 157 < c ∧ c < 152 / 135)
  ∨ (s = 3 ∧ a = 1 ∧ d = 1 ∧ 27 / 19 < c ∧ c < 50 / 27)


set_option maxHeartbeats 1600000 in
private theorem box_s3 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hd : d ≤ 7)
    (hgt : Wins 3 a d c) : Exception 3 a d c := by
  interval_cases a <;> interval_cases d
  · -- (3,1,0) partner EACD(3), gap margin 1
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- exception (3,1,1)
    have h1 := (hgt 3 (by norm_num) (by norm_num)).2.1
    have h2 := (hgt 3 (by norm_num) (by norm_num)).1
    norm_num [cdea, deac] at h1
    norm_num [cdea, acde] at h2
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl, by linarith, by linarith⟩)
  · -- exception (3,1,2)
    have h1 := (hgt 3 (by norm_num) (by norm_num)).2.1
    have h2 := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, deac] at h1
    norm_num [cdea, acde] at h2
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)
  · -- (3,1,3) partner ACDE(4), gap margin 19/32
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,1,4) partner ACDE(4), gap margin 281/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,1,5) partner ACDE(4), gap margin 1291/128
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,1,6) partner ACDE(4), gap margin 4769/256
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,1,7) partner ACDE(4), gap margin 16099/512
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,2,0) partner EACD(3), gap margin 67/48
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,2,1) partner EACD(4), gap margin 13/16
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,2,2) partner EACD(4), gap margin 1/32
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,2,3) split at c = 3 / 4
    exfalso
    by_cases hcle : c ≤ (3 / 4 : ℝ)
    · have h := (hgt 4 (by norm_num) (by norm_num)).2.1
      norm_num [cdea, deac] at h
      linarith
    · push_neg at hcle
      have h := (hgt 4 (by norm_num) (by norm_num)).1
      norm_num [cdea, acde] at h
      linarith
  · -- (3,2,4) partner ACDE(4), gap margin 201/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,2,5) partner ACDE(5), gap margin 2721/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,2,6) partner ACDE(5), gap margin 12003/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,2,7) partner ACDE(5), gap margin 43689/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,3,0) partner EACD(3), gap margin 131/96
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,3,1) partner EACD(4), gap margin 103/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,3,2) partner EACD(4), gap margin 551/384
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,3,3) partner EACD(4), gap margin 901/768
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,3,4) partner ACDE(4), gap margin 161/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,3,5) partner ACDE(5), gap margin 2561/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,3,6) partner ACDE(5), gap margin 11683/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,3,7) partner ACDE(5), gap margin 43049/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,4,0) partner EACD(3), gap margin 259/192
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,4,1) partner EACD(4), gap margin 231/128
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,4,2) partner EACD(4), gap margin 1447/768
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,4,3) partner EACD(4), gap margin 3077/1536
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,4,4) partner ACDE(4), gap margin 141/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,4,5) partner ACDE(5), gap margin 2481/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,4,6) partner ACDE(5), gap margin 11523/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,4,7) partner ACDE(5), gap margin 42729/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,5,0) partner EACD(3), gap margin 515/384
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,5,1) partner EACD(4), gap margin 487/256
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,5,2) partner EACD(4), gap margin 3239/1536
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,5,3) partner EACD(4), gap margin 7429/3072
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,5,4) partner EACD(4), gap margin 17711/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,5,5) partner ACDE(5), gap margin 2441/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,5,6) partner ACDE(5), gap margin 11443/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,5,7) partner ACDE(5), gap margin 42569/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,6,0) partner EACD(3), gap margin 1027/768
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,6,1) partner EACD(4), gap margin 999/512
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,6,2) partner EACD(4), gap margin 6823/3072
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,6,3) partner EACD(4), gap margin 16133/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,6,4) partner EACD(4), gap margin 39727/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,6,5) partner ACDE(5), gap margin 2421/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,6,6) partner ACDE(5), gap margin 11403/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,6,7) partner ACDE(5), gap margin 42489/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,7,0) partner EACD(3), gap margin 2051/1536
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,7,1) partner EACD(4), gap margin 2023/1024
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,7,2) partner EACD(4), gap margin 13991/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,7,3) partner EACD(4), gap margin 33541/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,7,4) partner EACD(4), gap margin 83759/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,7,5) partner ACDE(5), gap margin 2411/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,7,6) partner ACDE(5), gap margin 11383/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,7,7) partner ACDE(5), gap margin 42449/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,8,0) partner EACD(3), gap margin 4099/3072
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,8,1) partner EACD(4), gap margin 4071/2048
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,8,2) partner EACD(4), gap margin 28327/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,8,3) partner EACD(4), gap margin 68357/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,8,4) partner EACD(4), gap margin 171823/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (3,8,5) partner ACDE(5), gap margin 1203/128
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,8,6) partner ACDE(5), gap margin 11373/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (3,8,7) partner ACDE(5), gap margin 42429/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s4 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hd : d ≤ 6)
    (hgt : Wins 4 a d c) : Exception 4 a d c := by
  interval_cases a <;> interval_cases d
  · -- (4,1,0) partner EACD(3), gap margin 7/4
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,1,1) split at c = 5 / 4
    exfalso
    by_cases hcle : c ≤ (5 / 4 : ℝ)
    · have h := (hgt 4 (by norm_num) (by norm_num)).2.2
      norm_num [cdea, eacd] at h
      linarith
    · push_neg at hcle
      have h := (hgt 4 (by norm_num) (by norm_num)).1
      norm_num [cdea, acde] at h
      linarith
  · -- exception (4,1,2)
    have h1 := (hgt 4 (by norm_num) (by norm_num)).2.1
    have h2 := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, deac] at h1
    norm_num [cdea, acde] at h2
    exact Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩
  · -- (4,1,3) partner ACDE(4), gap margin 121/128
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,1,4) partner ACDE(5), gap margin 715/128
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,1,5) partner ACDE(5), gap margin 3617/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,1,6) partner ACDE(5), gap margin 13795/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,2,0) partner EACD(4), gap margin 9/4
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,2,1) partner EACD(4), gap margin 43/32
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,2,2) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 4 (by norm_num) (by norm_num)).2.1
      norm_num [cdea, deac] at h
      linarith
    · push_neg at hcle
      have h := (hgt 4 (by norm_num) (by norm_num)).1
      norm_num [cdea, acde] at h
      linarith
  · -- (4,2,3) partner ACDE(4), gap margin 363/256
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,2,4) partner ACDE(5), gap margin 3831/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,2,5) partner ACDE(5), gap margin 18597/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,2,6) partner ACDE(5), gap margin 69999/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,3,0) partner EACD(4), gap margin 289/128
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,3,1) partner EACD(4), gap margin 1633/768
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,3,2) partner EACD(4), gap margin 2963/1536
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,3,3) partner ACDE(4), gap margin 847/512
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,3,4) partner ACDE(5), gap margin 8633/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,3,5) partner ACDE(5), gap margin 41323/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,3,6) partner ACDE(5), gap margin 154817/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,4,0) partner EACD(4), gap margin 545/256
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,4,1) partner EACD(4), gap margin 3425/1536
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,4,2) partner EACD(4), gap margin 7315/3072
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,4,3) partner EACD(4), gap margin 16025/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,4,4) partner ACDE(5), gap margin 18237/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,4,5) partner ACDE(5), gap margin 86775/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,4,6) partner ACDE(5), gap margin 324453/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,5,0) partner EACD(4), gap margin 1057/512
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,5,1) partner EACD(4), gap margin 7009/3072
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,5,2) partner EACD(4), gap margin 16019/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,5,3) partner EACD(4), gap margin 38041/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,5,4) partner ACDE(5), gap margin 37445/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,5,5) partner ACDE(5), gap margin 177679/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,5,6) partner ACDE(5), gap margin 663725/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,6,0) partner EACD(4), gap margin 2081/1024
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,6,1) partner EACD(4), gap margin 14177/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,6,2) partner EACD(4), gap margin 33427/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,6,3) partner EACD(4), gap margin 82073/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,6,4) partner ACDE(5), gap margin 75861/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,6,5) partner ACDE(5), gap margin 359487/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,6,6) partner ACDE(5), gap margin 1342269/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,7,0) partner EACD(4), gap margin 4129/2048
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,7,1) partner EACD(4), gap margin 28513/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,7,2) partner EACD(4), gap margin 68243/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,7,3) partner EACD(4), gap margin 170137/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,7,4) partner ACDE(5), gap margin 152693/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,7,5) partner ACDE(5), gap margin 723103/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,7,6) partner ACDE(5), gap margin 2699357/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,8,0) partner EACD(4), gap margin 8225/4096
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,8,1) partner EACD(4), gap margin 57185/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,8,2) partner EACD(4), gap margin 137875/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,8,3) partner EACD(4), gap margin 346265/98304
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (4,8,4) partner ACDE(5), gap margin 306357/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,8,5) partner ACDE(5), gap margin 1450335/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (4,8,6) partner ACDE(5), gap margin 5413533/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s5 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hd : d ≤ 5)
    (hgt : Wins 5 a d c) : Exception 5 a d c := by
  interval_cases a <;> interval_cases d
  · -- (5,1,0) partner EACD(3), gap margin 49/16
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,1,1) partner ACDE(4), gap margin 67/128
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,1,2) partner ACDE(4), gap margin 377/256
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,1,3) partner ACDE(5), gap margin 2401/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,1,4) partner ACDE(5), gap margin 11363/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,1,5) partner ACDE(5), gap margin 42409/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,2,0) partner EACD(4), gap margin 59/16
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,2,1) partner EACD(4), gap margin 143/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,2,2) partner ACDE(4), gap margin 861/512
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,2,3) partner ACDE(5), gap margin 7203/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,2,4) partner ACDE(5), gap margin 34089/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,2,5) partner ACDE(5), gap margin 127227/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,3,0) partner EACD(4), gap margin 4661/1536
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,3,1) partner EACD(4), gap margin 8815/3072
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,3,2) partner EACD(4), gap margin 16109/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,3,3) partner ACDE(5), gap margin 16807/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,3,4) partner ACDE(5), gap margin 79541/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,3,5) partner ACDE(5), gap margin 296863/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,4,0) partner EACD(4), gap margin 8245/3072
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,4,1) partner EACD(4), gap margin 17519/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,4,2) partner EACD(4), gap margin 38125/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,4,3) partner ACDE(5), gap margin 36015/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,4,4) partner ACDE(5), gap margin 170445/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,4,5) partner ACDE(5), gap margin 636135/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,5,0) partner EACD(4), gap margin 15413/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,5,1) partner EACD(4), gap margin 34927/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,5,2) partner EACD(4), gap margin 82157/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,5,3) partner ACDE(5), gap margin 74431/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,5,4) partner ACDE(5), gap margin 352253/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,5,5) partner ACDE(5), gap margin 1314679/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,6,0) partner EACD(4), gap margin 29749/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,6,1) partner EACD(4), gap margin 69743/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,6,2) partner EACD(4), gap margin 170221/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,6,3) partner ACDE(5), gap margin 151263/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,6,4) partner ACDE(5), gap margin 715869/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,6,5) partner ACDE(5), gap margin 2671767/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,7,0) partner EACD(4), gap margin 58421/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,7,1) partner EACD(4), gap margin 139375/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,7,2) partner EACD(4), gap margin 346349/98304
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,7,3) partner ACDE(5), gap margin 304927/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,7,4) partner ACDE(5), gap margin 1443101/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,7,5) partner ACDE(5), gap margin 5385943/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,8,0) partner EACD(4), gap margin 115765/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,8,1) partner EACD(4), gap margin 278639/98304
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,8,2) partner EACD(4), gap margin 698605/196608
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (5,8,3) partner ACDE(5), gap margin 612255/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,8,4) partner ACDE(5), gap margin 2897565/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (5,8,5) partner ACDE(5), gap margin 10814295/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s6 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hd : d ≤ 4)
    (hgt : Wins 6 a d c) : Exception 6 a d c := by
  interval_cases a <;> interval_cases d
  · -- (6,1,0) partner EACD(3), gap margin 331/64
    exfalso
    have h := (hgt 3 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,1,1) partner ACDE(4), gap margin 2617/512
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,1,2) partner ACDE(5), gap margin 7799/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,1,3) partner ACDE(5), gap margin 26533/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,1,4) partner ACDE(5), gap margin 85871/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,2,0) partner EACD(4), gap margin 16999/3072
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,2,1) partner EACD(4), gap margin 233/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,2,2) partner ACDE(5), gap margin 17403/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,2,3) partner ACDE(5), gap margin 71985/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,2,4) partner ACDE(5), gap margin 255507/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,3,0) partner EACD(4), gap margin 25703/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,3,1) partner EACD(4), gap margin 48661/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,3,2) partner ACDE(5), gap margin 36611/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,3,3) partner ACDE(5), gap margin 162889/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,3,4) partner ACDE(5), gap margin 594779/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,4,0) partner EACD(4), gap margin 43111/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,4,1) partner EACD(4), gap margin 92693/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,4,2) partner ACDE(5), gap margin 75027/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,4,3) partner ACDE(5), gap margin 344697/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,4,4) partner ACDE(5), gap margin 1273323/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,5,0) partner EACD(4), gap margin 77927/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,5,1) partner EACD(4), gap margin 180757/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,5,2) partner ACDE(5), gap margin 151859/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,5,3) partner ACDE(5), gap margin 708313/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,5,4) partner ACDE(5), gap margin 2630411/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,6,0) partner EACD(4), gap margin 147559/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,6,1) partner EACD(4), gap margin 356885/98304
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,6,2) partner ACDE(5), gap margin 305523/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,6,3) partner ACDE(5), gap margin 1435545/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,6,4) partner ACDE(5), gap margin 5344587/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,7,0) partner EACD(4), gap margin 286823/98304
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,7,1) partner EACD(4), gap margin 709141/196608
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,7,2) partner ACDE(5), gap margin 612851/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,7,3) partner ACDE(5), gap margin 2890009/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,7,4) partner ACDE(5), gap margin 10772939/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,8,0) partner EACD(4), gap margin 565351/196608
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,8,1) partner EACD(4), gap margin 1413653/393216
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (6,8,2) partner ACDE(5), gap margin 1227507/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,8,3) partner ACDE(5), gap margin 5798937/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (6,8,4) partner ACDE(5), gap margin 21629643/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s7 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hd : d ≤ 3)
    (hgt : Wins 7 a d c) : Exception 7 a d c := by
  interval_cases a <;> interval_cases d
  · -- (7,1,0) partner ACDE(4), gap margin 12281/1024
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,1,1) partner ACDE(5), gap margin 28963/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,1,2) partner ACDE(5), gap margin 77609/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,1,3) partner ACDE(5), gap margin 214267/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,2,0) partner EACD(4), gap margin 100837/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (7,2,1) partner ACDE(5), gap margin 48171/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,2,2) partner ACDE(5), gap margin 168513/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,2,3) partner ACDE(5), gap margin 553539/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,3,0) partner EACD(4), gap margin 144869/24576
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (7,3,1) partner ACDE(5), gap margin 86587/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,3,2) partner ACDE(5), gap margin 350321/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,3,3) partner ACDE(5), gap margin 1232083/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,4,0) partner EACD(4), gap margin 232933/49152
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (7,4,1) partner ACDE(5), gap margin 163419/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,4,2) partner ACDE(5), gap margin 713937/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,4,3) partner ACDE(5), gap margin 2589171/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,5,0) partner EACD(4), gap margin 409061/98304
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (7,5,1) partner ACDE(5), gap margin 317083/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,5,2) partner ACDE(5), gap margin 1441169/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,5,3) partner ACDE(5), gap margin 5303347/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,6,0) partner EACD(4), gap margin 761317/196608
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (7,6,1) partner ACDE(5), gap margin 624411/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,6,2) partner ACDE(5), gap margin 2895633/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,6,3) partner ACDE(5), gap margin 10731699/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,7,0) partner EACD(4), gap margin 1465829/393216
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (7,7,1) partner ACDE(5), gap margin 1239067/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,7,2) partner ACDE(5), gap margin 5804561/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,7,3) partner ACDE(5), gap margin 21588403/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,8,0) partner EACD(4), gap margin 2874853/786432
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    norm_num [cdea, eacd] at h
    linarith
  · -- (7,8,1) partner ACDE(5), gap margin 2468379/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,8,2) partner ACDE(5), gap margin 11622417/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (7,8,3) partner ACDE(5), gap margin 43301811/1048576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s8 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hd : d ≤ 2)
    (hgt : Wins 8 a d c) : Exception 8 a d c := by
  interval_cases a <;> interval_cases d
  · -- (8,1,0) partner ACDE(5), gap margin 102395/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,1,1) partner ACDE(5), gap margin 241969/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,1,2) partner ACDE(5), gap margin 595475/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,2,0) partner ACDE(5), gap margin 140811/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,2,1) partner ACDE(5), gap margin 423777/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,2,2) partner ACDE(5), gap margin 1274019/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,3,0) partner ACDE(5), gap margin 217643/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,3,1) partner ACDE(5), gap margin 787393/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,3,2) partner ACDE(5), gap margin 2631107/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,4,0) partner ACDE(5), gap margin 371307/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,4,1) partner ACDE(5), gap margin 1514625/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,4,2) partner ACDE(5), gap margin 5345283/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,5,0) partner ACDE(5), gap margin 678635/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,5,1) partner ACDE(5), gap margin 2969089/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,5,2) partner ACDE(5), gap margin 10773635/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,6,0) partner ACDE(5), gap margin 1293291/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,6,1) partner ACDE(5), gap margin 5878017/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,6,2) partner ACDE(5), gap margin 21630339/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,7,0) partner ACDE(5), gap margin 2522603/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,7,1) partner ACDE(5), gap margin 11695873/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,7,2) partner ACDE(5), gap margin 43343747/1048576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,8,0) partner ACDE(5), gap margin 4981227/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,8,1) partner ACDE(5), gap margin 23331585/1048576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (8,8,2) partner ACDE(5), gap margin 86770563/2097152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s9 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hd : d ≤ 1)
    (hgt : Wins 9 a d c) : Exception 9 a d c := by
  interval_cases a <;> interval_cases d
  · -- (9,1,0) partner ACDE(5), gap margin 757313/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,1,1) partner ACDE(5), gap margin 1731139/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,2,0) partner ACDE(5), gap margin 1120929/32768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,2,1) partner ACDE(5), gap margin 3088227/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,3,0) partner ACDE(5), gap margin 1848161/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,3,1) partner ACDE(5), gap margin 5802403/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,4,0) partner ACDE(5), gap margin 3302625/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,4,1) partner ACDE(5), gap margin 11230755/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,5,0) partner ACDE(5), gap margin 6211553/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,5,1) partner ACDE(5), gap margin 22087459/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,6,0) partner ACDE(5), gap margin 12029409/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,6,1) partner ACDE(5), gap margin 43800867/1048576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,7,0) partner ACDE(5), gap margin 23665121/1048576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,7,1) partner ACDE(5), gap margin 87227683/2097152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,8,0) partner ACDE(5), gap margin 46936545/2097152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (9,8,1) partner ACDE(5), gap margin 174081315/4194304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s10 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hd : d ≤ 0)
    (hgt : Wins 10 a d c) : Exception 10 a d c := by
  interval_cases a <;> interval_cases d
  · -- (10,1,0) partner ACDE(5), gap margin 5122211/65536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (10,2,0) partner ACDE(5), gap margin 7836387/131072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (10,3,0) partner ACDE(5), gap margin 13264739/262144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (10,4,0) partner ACDE(5), gap margin 24121443/524288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (10,5,0) partner ACDE(5), gap margin 45834851/1048576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (10,6,0) partner ACDE(5), gap margin 89261667/2097152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (10,7,0) partner ACDE(5), gap margin 176115299/4194304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith
  · -- (10,8,0) partner ACDE(5), gap margin 349822563/8388608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    norm_num [cdea, acde] at h
    linarith

/-- delta = -2 classification: CDEA strictly wins at every partner
iff (s,a,d,c) is one of the three exceptions/windows. -/
theorem wins_iff_exception {s a d : ℕ} {c : ℝ} (hs : 2 ≤ s)
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) :
    Wins s a d c ↔ Exception s a d c := by
  constructor
  · intro hgt
    have hbox := box_of_cdea_gt (m := 2) (s := s) (a := a) (d := d) (A := 9)
      (c := c) (by norm_num) hs hc1 hc2 (by norm_num) hgt
    obtain ⟨hs3, hs10, ha1, ha9, hd⟩ := hbox
    interval_cases s
    · exact box_s3 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s4 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s5 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s6 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s7 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s8 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s9 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s10 hc1 hc2 ha1 (by omega) (by omega) hgt
  · intro hexc t ht1 ht2
    rcases hexc with ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
      | ⟨rfl, rfl, rfl, hlo, hhi⟩
    · simp at ht2
      interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        norm_num [cdea, acde, deac, eacd] <;> linarith
    · simp at ht2
      interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        norm_num [cdea, acde, deac, eacd] <;> linarith
    · simp at ht2
      interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        norm_num [cdea, acde, deac, eacd] <;> linarith

#print axioms wins_iff_exception

end CdeaDeltaNegTwo
