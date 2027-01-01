import Mathlib
import Collatz.Community.Ledger.CdeaFiniteExceptionBox

/-!
# delta = -3 CDEA eight-exception classification, c >= 2/3

Formalizes note n-38bd5a7e10 exactly.  Order values are those of
`CdeaFiniteExceptionBox` (acde/cdea/deac/eacd in block factors
X = 2^-a', Y = 2^-(t-3), U = (3/2)^d', V = (3/2)^t at partner t).
The landed general finite-exception box (m = 3, A = 10) reduces a
strict CDEA win at every partner t in [3, min (s+a) (s+d)] to
4 <= s <= 11, 1 <= a <= 9, d <= 11 - s: 324 tuples.  Each tuple is
discharged by an exact affine partner gap (one partner on the whole
c-interval, or a two-partner c-split), except the eight exception
tuples, whose windows are cut out by their binder partners (four
listed lower bounds lie below 2/3, where the consumer bound binds).
Abstract exact arithmetic only; no census/instantiation claimed.
-/

namespace CdeaDeltaNegThree

open CdeaFiniteExceptionBox

/-- CDEA strictly exceeds ACDE/DEAC/EACD at every partner t. -/
def Wins (s a d : ℕ) (c : ℝ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → t ≤ min (s + a) (s + d) →
    cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 3)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) c
      > acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 3))
          ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 3)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 3))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 3)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 3))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c

/-- The eight exception tuples with their exact open c-windows. -/
def Exception (s a d : ℕ) (c : ℝ) : Prop :=
  (s = 4 ∧ a = 1 ∧ d = 3 ∧ 648 / 1735 < c ∧ c < 1040 / 1539)
  ∨ (s = 4 ∧ a = 2 ∧ d = 3 ∧ 904 / 1607 < c ∧ c < 4754 / 5859)
  ∨ (s = 5 ∧ a = 1 ∧ d = 2 ∧ 2984 / 4685 < c ∧ c < 10102 / 11421)
  ∨ (s = 4 ∧ a = 1 ∧ d = 2 ∧ 324 / 503 < c ∧ c < 104 / 81)
  ∨ (s = 5 ∧ a = 2 ∧ d = 2 ∧ 1228 / 1445 < c ∧ c < 10102 / 11421)
  ∨ (s = 4 ∧ a = 2 ∧ d = 2 ∧ 452 / 439 < c ∧ c < 2134 / 1593)
  ∨ (s = 5 ∧ a = 1 ∧ d = 1 ∧ 1492 / 1249 < c ∧ c < 4322 / 3159)
  ∨ (s = 4 ∧ a = 1 ∧ d = 1 ∧ 81 / 65 < c ∧ c < 2)


set_option maxHeartbeats 1600000 in
private theorem box_s4 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hd : d ≤ 7)
    (hgt : Wins 4 a d c) : Exception 4 a d c := by
  interval_cases a <;> interval_cases d
  · -- (4,1,0) partner EACD(4), gap margin 1
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- exception (4,1,1)
    have h1 := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ( ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))
  · -- exception (4,1,2)
    have h1 := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))
  · -- exception (4,1,3)
    have h1 := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩
  · -- (4,1,4) partner ACDE(5), gap margin 715/128
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,1,5) partner ACDE(5), gap margin 3617/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,1,6) partner ACDE(5), gap margin 13795/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,1,7) partner ACDE(5), gap margin 47273/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,2,0) partner EACD(4), gap margin 3/2
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,2,1) partner DEAC(4), gap margin 15/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (4,2,2)
    have h1 := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))
  · -- exception (4,2,3)
    have h1 := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)
  · -- (4,2,4) partner ACDE(5), gap margin 411/128
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,2,5) partner ACDE(6), gap margin 7395/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,2,6) partner ACDE(6), gap margin 34473/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,2,7) partner ACDE(6), gap margin 127995/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,3,0) partner EACD(4), gap margin 289/192
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,3,1) partner EACD(5), gap margin 95/64
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,3,2) partner EACD(5), gap margin 805/768
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,3,3) partner EACD(5), gap margin 479/1536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,3,4) partner ACDE(5), gap margin 259/128
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,3,5) partner ACDE(6), gap margin 6787/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,3,6) partner ACDE(6), gap margin 33257/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,3,7) partner ACDE(6), gap margin 125563/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,4,0) partner EACD(4), gap margin 545/384
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,4,1) partner EACD(5), gap margin 453/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,4,2) partner EACD(5), gap margin 2597/1536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,4,3) partner EACD(5), gap margin 4831/3072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,4,4) partner ACDE(5), gap margin 183/128
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,4,5) partner ACDE(6), gap margin 6483/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,4,6) partner ACDE(6), gap margin 32649/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,4,7) partner ACDE(6), gap margin 124347/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,5,0) partner EACD(4), gap margin 1057/768
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,5,1) partner EACD(5), gap margin 965/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,5,2) partner EACD(5), gap margin 6181/3072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,5,3) partner EACD(5), gap margin 13535/6144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,5,4) partner EACD(5), gap margin 30589/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,5,5) partner ACDE(6), gap margin 6331/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,5,6) partner ACDE(6), gap margin 32345/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,5,7) partner ACDE(6), gap margin 123739/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,6,0) partner EACD(4), gap margin 2081/1536
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,6,1) partner EACD(5), gap margin 1989/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,6,2) partner EACD(5), gap margin 13349/6144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,6,3) partner EACD(5), gap margin 30943/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,6,4) partner EACD(5), gap margin 74621/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,6,5) partner ACDE(6), gap margin 6255/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,6,6) partner ACDE(6), gap margin 32193/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,6,7) partner ACDE(6), gap margin 123435/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,7,0) partner EACD(4), gap margin 4129/3072
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,7,1) partner EACD(5), gap margin 4037/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,7,2) partner EACD(5), gap margin 27685/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,7,3) partner EACD(5), gap margin 65759/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,7,4) partner EACD(5), gap margin 162685/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,7,5) partner ACDE(6), gap margin 6217/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,7,6) partner ACDE(6), gap margin 32117/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,7,7) partner ACDE(6), gap margin 123283/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,8,0) partner EACD(4), gap margin 8225/6144
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,8,1) partner EACD(5), gap margin 8133/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,8,2) partner EACD(5), gap margin 56357/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,8,3) partner EACD(5), gap margin 135391/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,8,4) partner EACD(5), gap margin 338813/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,8,5) partner ACDE(6), gap margin 3099/256
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,8,6) partner ACDE(6), gap margin 32079/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,8,7) partner ACDE(6), gap margin 123207/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,9,0) partner EACD(4), gap margin 16417/12288
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,9,1) partner EACD(5), gap margin 16325/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,9,2) partner EACD(5), gap margin 113701/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,9,3) partner EACD(5), gap margin 274655/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,9,4) partner EACD(5), gap margin 691069/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (4,9,5) partner ACDE(6), gap margin 12377/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,9,6) partner ACDE(6), gap margin 8015/256
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (4,9,7) partner ACDE(6), gap margin 123169/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s5 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hd : d ≤ 6)
    (hgt : Wins 5 a d c) : Exception 5 a d c := by
  interval_cases a <;> interval_cases d
  · -- (5,1,0) partner DEAC(4), gap margin 113/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (5,1,1)
    have h1 := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))
  · -- exception (5,1,2)
    have h1 := (hgt 4 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))
  · -- (5,1,3) partner ACDE(5), gap margin 107/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,1,4) partner ACDE(6), gap margin 1889/256
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,1,5) partner ACDE(6), gap margin 10339/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,1,6) partner ACDE(6), gap margin 40361/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,2,0) partner EACD(4), gap margin 19/8
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,2,1) partner EACD(4), gap margin 17/64
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- exception (5,2,2)
    have h1 := (hgt 5 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))
  · -- (5,2,3) partner ACDE(5), gap margin 321/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,2,4) partner ACDE(6), gap margin 9957/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,2,5) partner ACDE(6), gap margin 52719/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,2,6) partner ACDE(6), gap margin 203853/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,3,0) partner EACD(5), gap margin 659/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,3,1) partner EACD(5), gap margin 3347/1536
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,3,2) partner EACD(5), gap margin 4873/3072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,3,3) partner ACDE(5), gap margin 749/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,3,4) partner ACDE(6), gap margin 22315/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,3,5) partner ACDE(6), gap margin 116801/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,3,6) partner ACDE(6), gap margin 450115/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,4,0) partner EACD(5), gap margin 1171/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,4,1) partner EACD(5), gap margin 6931/3072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,4,2) partner EACD(5), gap margin 13577/6144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,4,3) partner EACD(5), gap margin 26299/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,4,4) partner ACDE(6), gap margin 47031/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,4,5) partner ACDE(6), gap margin 244965/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,4,6) partner ACDE(6), gap margin 942639/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,5,0) partner EACD(5), gap margin 2195/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,5,1) partner EACD(5), gap margin 14099/6144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,5,2) partner EACD(5), gap margin 30985/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,5,3) partner EACD(5), gap margin 70331/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,5,4) partner ACDE(6), gap margin 96463/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,5,5) partner ACDE(6), gap margin 501293/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,5,6) partner ACDE(6), gap margin 1927687/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,6,0) partner EACD(5), gap margin 4243/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,6,1) partner EACD(5), gap margin 28435/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,6,2) partner EACD(5), gap margin 65801/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,6,3) partner EACD(5), gap margin 158395/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,6,4) partner ACDE(6), gap margin 195327/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,6,5) partner ACDE(6), gap margin 1013949/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,6,6) partner ACDE(6), gap margin 3897783/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,7,0) partner EACD(5), gap margin 8339/4096
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,7,1) partner EACD(5), gap margin 57107/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,7,2) partner EACD(5), gap margin 135433/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,7,3) partner EACD(5), gap margin 334523/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,7,4) partner ACDE(6), gap margin 393055/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,7,5) partner ACDE(6), gap margin 2039261/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,7,6) partner ACDE(6), gap margin 7837975/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,8,0) partner EACD(5), gap margin 16531/8192
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,8,1) partner EACD(5), gap margin 114451/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,8,2) partner EACD(5), gap margin 274697/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,8,3) partner EACD(5), gap margin 686779/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,8,4) partner ACDE(6), gap margin 788511/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,8,5) partner ACDE(6), gap margin 4089885/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,8,6) partner ACDE(6), gap margin 15718359/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,9,0) partner EACD(5), gap margin 32915/16384
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,9,1) partner EACD(5), gap margin 229139/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,9,2) partner EACD(5), gap margin 553225/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,9,3) partner EACD(5), gap margin 1391291/393216
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (5,9,4) partner ACDE(6), gap margin 1579423/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,9,5) partner ACDE(6), gap margin 8191133/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (5,9,6) partner ACDE(6), gap margin 31479127/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s6 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hd : d ≤ 5)
    (hgt : Wins 6 a d c) : Exception 6 a d c := by
  interval_cases a <;> interval_cases d
  · -- (6,1,0) partner EACD(4), gap margin 49/16
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,1,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 4 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 5 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (6,1,2) partner ACDE(5), gap margin 619/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,1,3) partner ACDE(6), gap margin 6179/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,1,4) partner ACDE(6), gap margin 32041/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,1,5) partner ACDE(6), gap margin 123131/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,2,0) partner EACD(4), gap margin 121/32
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,2,1) partner EACD(4), gap margin 61/128
    exfalso
    have h := (hgt 4 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,2,2) partner ACDE(5), gap margin 1047/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,2,3) partner ACDE(6), gap margin 18537/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,2,4) partner ACDE(6), gap margin 96123/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,2,5) partner ACDE(6), gap margin 369393/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,3,0) partner EACD(5), gap margin 11023/3072
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,3,1) partner EACD(5), gap margin 18845/6144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,3,2) partner EACD(5), gap margin 28087/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,3,3) partner ACDE(6), gap margin 43253/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,3,4) partner ACDE(6), gap margin 224287/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,3,5) partner ACDE(6), gap margin 861917/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,4,0) partner EACD(5), gap margin 18191/6144
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,4,1) partner EACD(5), gap margin 36253/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,4,2) partner EACD(5), gap margin 72119/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,4,3) partner ACDE(6), gap margin 92685/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,4,4) partner ACDE(6), gap margin 480615/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,4,5) partner ACDE(6), gap margin 1846965/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,5,0) partner EACD(5), gap margin 32527/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,5,1) partner EACD(5), gap margin 71069/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,5,2) partner EACD(5), gap margin 160183/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,5,3) partner ACDE(6), gap margin 191549/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,5,4) partner ACDE(6), gap margin 993271/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,5,5) partner ACDE(6), gap margin 3817061/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,6,0) partner EACD(5), gap margin 61199/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,6,1) partner EACD(5), gap margin 140701/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,6,2) partner EACD(5), gap margin 336311/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,6,3) partner ACDE(6), gap margin 389277/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,6,4) partner ACDE(6), gap margin 2018583/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,6,5) partner ACDE(6), gap margin 7757253/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,7,0) partner EACD(5), gap margin 118543/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,7,1) partner EACD(5), gap margin 279965/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,7,2) partner EACD(5), gap margin 688567/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,7,3) partner ACDE(6), gap margin 784733/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,7,4) partner ACDE(6), gap margin 4069207/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,7,5) partner ACDE(6), gap margin 15637637/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,8,0) partner EACD(5), gap margin 233231/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,8,1) partner EACD(5), gap margin 558493/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,8,2) partner EACD(5), gap margin 1393079/393216
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,8,3) partner ACDE(6), gap margin 1575645/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,8,4) partner ACDE(6), gap margin 8170455/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,8,5) partner ACDE(6), gap margin 31398405/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,9,0) partner EACD(5), gap margin 462607/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,9,1) partner EACD(5), gap margin 1115549/393216
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,9,2) partner EACD(5), gap margin 2802103/786432
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,9,3) partner ACDE(6), gap margin 3157469/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,9,4) partner ACDE(6), gap margin 16372951/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,9,5) partner ACDE(6), gap margin 62919941/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s7 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hd : d ≤ 4)
    (hgt : Wins 7 a d c) : Exception 7 a d c := by
  interval_cases a <;> interval_cases d
  · -- (7,1,0) partner ACDE(5), gap margin 3049/512
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,1,1) partner ACDE(5), gap margin 6827/1024
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,1,2) partner ACDE(6), gap margin 21349/2048
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,1,3) partner ACDE(6), gap margin 75503/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,1,4) partner ACDE(6), gap margin 249421/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,0) partner EACD(5), gap margin 377/64
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,2,1) partner ACDE(5), gap margin 7683/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,2) partner ACDE(6), gap margin 46065/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,3) partner ACDE(6), gap margin 203667/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,4) partner ACDE(6), gap margin 741945/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,0) partner EACD(5), gap margin 62341/12288
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,3,1) partner EACD(5), gap margin 106799/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,3,2) partner ACDE(6), gap margin 95497/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,3) partner ACDE(6), gap margin 459995/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,4) partner ACDE(6), gap margin 1726993/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,0) partner EACD(5), gap margin 97157/24576
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,4,1) partner EACD(5), gap margin 194863/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,4,2) partner ACDE(6), gap margin 194361/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,3) partner ACDE(6), gap margin 972651/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,4) partner ACDE(6), gap margin 3697089/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,0) partner EACD(5), gap margin 166789/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,1) partner EACD(5), gap margin 370991/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,2) partner ACDE(6), gap margin 392089/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,3) partner ACDE(6), gap margin 1997963/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,4) partner ACDE(6), gap margin 7637281/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,0) partner EACD(5), gap margin 306053/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,1) partner EACD(5), gap margin 723247/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,2) partner ACDE(6), gap margin 787545/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,3) partner ACDE(6), gap margin 4048587/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,4) partner ACDE(6), gap margin 15517665/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,0) partner EACD(5), gap margin 584581/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,1) partner EACD(5), gap margin 1427759/393216
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,2) partner ACDE(6), gap margin 1578457/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,3) partner ACDE(6), gap margin 8149835/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,4) partner ACDE(6), gap margin 31278433/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,0) partner EACD(5), gap margin 1141637/393216
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,1) partner EACD(5), gap margin 2836783/786432
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,2) partner ACDE(6), gap margin 3160281/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,3) partner ACDE(6), gap margin 16352331/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,4) partner ACDE(6), gap margin 62799969/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,0) partner EACD(5), gap margin 2255749/786432
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,1) partner EACD(5), gap margin 5654831/1572864
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,2) partner ACDE(6), gap margin 6323929/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,3) partner ACDE(6), gap margin 32757323/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,4) partner ACDE(6), gap margin 125843041/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s8 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hd : d ≤ 3)
    (hgt : Wins 8 a d c) : Exception 8 a d c := by
  interval_cases a <;> interval_cases d
  · -- (8,1,0) partner ACDE(5), gap margin 34795/2048
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,1,1) partner ACDE(6), gap margin 82793/4096
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,1,2) partner ACDE(6), gap margin 224635/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,1,3) partner ACDE(6), gap margin 626417/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,0) partner EACD(5), gap margin 2363/256
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,2,1) partner ACDE(6), gap margin 132225/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,2) partner ACDE(6), gap margin 480963/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,3) partner ACDE(6), gap margin 1611465/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,0) partner EACD(5), gap margin 357535/49152
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,3,1) partner ACDE(6), gap margin 231089/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,2) partner ACDE(6), gap margin 993619/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,3) partner ACDE(6), gap margin 3581561/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,0) partner EACD(5), gap margin 533663/98304
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,4,1) partner ACDE(6), gap margin 428817/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,2) partner ACDE(6), gap margin 2018931/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,3) partner ACDE(6), gap margin 7521753/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,0) partner EACD(5), gap margin 885919/196608
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,1) partner ACDE(6), gap margin 824273/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,2) partner ACDE(6), gap margin 4069555/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,3) partner ACDE(6), gap margin 15402137/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,0) partner EACD(5), gap margin 1590431/393216
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,1) partner ACDE(6), gap margin 1615185/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,2) partner ACDE(6), gap margin 8170803/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,3) partner ACDE(6), gap margin 31162905/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,0) partner EACD(5), gap margin 2999455/786432
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,1) partner ACDE(6), gap margin 3197009/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,2) partner ACDE(6), gap margin 16373299/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,3) partner ACDE(6), gap margin 62684441/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,0) partner EACD(5), gap margin 5817503/1572864
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,1) partner ACDE(6), gap margin 6360657/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,2) partner ACDE(6), gap margin 32778291/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,3) partner ACDE(6), gap margin 125727513/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,0) partner EACD(5), gap margin 11453599/3145728
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,1) partner ACDE(6), gap margin 12687953/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,2) partner ACDE(6), gap margin 65588275/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,3) partner ACDE(6), gap margin 251813657/4194304
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s9 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hd : d ≤ 2)
    (hgt : Wins 9 a d c) : Exception 9 a d c := by
  interval_cases a <;> interval_cases d
  · -- (9,1,0) partner ACDE(6), gap margin 298993/8192
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,1) partner ACDE(6), gap margin 709523/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,2) partner ACDE(6), gap margin 1753657/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,0) partner ACDE(6), gap margin 397857/16384
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,1) partner ACDE(6), gap margin 1222179/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,2) partner ACDE(6), gap margin 3723753/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,0) partner ACDE(6), gap margin 595585/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,1) partner ACDE(6), gap margin 2247491/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,2) partner ACDE(6), gap margin 7663945/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,0) partner ACDE(6), gap margin 991041/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,1) partner ACDE(6), gap margin 4298115/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,2) partner ACDE(6), gap margin 15544329/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,0) partner ACDE(6), gap margin 1781953/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,1) partner ACDE(6), gap margin 8399363/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,2) partner ACDE(6), gap margin 31305097/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,0) partner ACDE(6), gap margin 3363777/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,1) partner ACDE(6), gap margin 16601859/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,2) partner ACDE(6), gap margin 62826633/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,0) partner ACDE(6), gap margin 6527425/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,1) partner ACDE(6), gap margin 33006851/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,2) partner ACDE(6), gap margin 125869705/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,0) partner ACDE(6), gap margin 12854721/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,1) partner ACDE(6), gap margin 65816835/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,2) partner ACDE(6), gap margin 251955849/4194304
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,0) partner ACDE(6), gap margin 25509313/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,1) partner ACDE(6), gap margin 131436803/4194304
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,2) partner ACDE(6), gap margin 504128137/8388608
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s10 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hd : d ≤ 1)
    (hgt : Wins 10 a d c) : Exception 10 a d c := by
  interval_cases a <;> interval_cases d
  · -- (10,1,0) partner ACDE(6), gap margin 2239171/32768
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,1) partner ACDE(6), gap margin 5127881/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,0) partner ACDE(6), gap margin 3264483/65536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,1) partner ACDE(6), gap margin 9068073/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,0) partner ACDE(6), gap margin 5315107/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,1) partner ACDE(6), gap margin 16948457/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,0) partner ACDE(6), gap margin 9416355/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,1) partner ACDE(6), gap margin 32709225/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,0) partner ACDE(6), gap margin 17618851/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,1) partner ACDE(6), gap margin 64230761/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,0) partner ACDE(6), gap margin 34023843/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,1) partner ACDE(6), gap margin 127273833/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,0) partner ACDE(6), gap margin 66833827/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,1) partner ACDE(6), gap margin 253359977/4194304
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,0) partner ACDE(6), gap margin 132453795/4194304
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,1) partner ACDE(6), gap margin 505532265/8388608
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,0) partner ACDE(6), gap margin 263693731/8388608
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,1) partner ACDE(6), gap margin 1009876841/16777216
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s11 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hd : d ≤ 0)
    (hgt : Wins 11 a d c) : Exception 11 a d c := by
  interval_cases a <;> interval_cases d
  · -- (11,1,0) partner ACDE(6), gap margin 15235561/131072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,0) partner ACDE(6), gap margin 23115945/262144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,0) partner ACDE(6), gap margin 38876713/524288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,0) partner ACDE(6), gap margin 70398249/1048576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,0) partner ACDE(6), gap margin 133441321/2097152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,0) partner ACDE(6), gap margin 259527465/4194304
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,0) partner ACDE(6), gap margin 511699753/8388608
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,0) partner ACDE(6), gap margin 1016044329/16777216
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,0) partner ACDE(6), gap margin 2024733481/33554432
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
/-- delta = -3 classification: CDEA strictly wins at every partner
iff (s,a,d,c) is one of the eight exceptions/windows. -/
theorem wins_iff_exception {s a d : ℕ} {c : ℝ} (hs : 3 ≤ s)
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) :
    Wins s a d c ↔ Exception s a d c := by
  constructor
  · intro hgt
    have hbox := box_of_cdea_gt (m := 3) (s := s) (a := a) (d := d) (A := 10)
      (c := c) (by norm_num) hs hc1 hc2 (by norm_num) hgt
    obtain ⟨hs4, hs11, ha1, ha10, hd⟩ := hbox
    interval_cases s
    · exact box_s4 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s5 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s6 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s7 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s8 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s9 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s10 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s11 hc1 hc2 ha1 (by omega) (by omega) hgt
  · intro hexc t ht1 ht2
    rcases hexc with ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
      | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
      | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
      | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
    all_goals
      norm_num at ht2
      interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try unfold cdea) <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

#print axioms wins_iff_exception

end CdeaDeltaNegThree
