import Mathlib
import Collatz.Community.Ledger.CdeaFiniteExceptionBox

/-!
# delta = -6 CDEA 25-exception classification, c >= 2/3

Exact affine finite-box classification via the landed general
finite-exception box (m = 6, A = 12): a strict CDEA win at every
partner t in [6, min (s+a) (s+d)] reduces to 7 <= s <= 14,
1 <= a <= 11, d <= 14 - s (396 tuples), each discharged by an
exact affine partner gap (one partner, or a two-partner c-split),
except the 25 exception tuples below, whose exact open
c-windows are cut out by their binder partners.  Abstract exact
arithmetic only; no census/instantiation or threshold elimination
claimed (the union of windows is [2/3, 2) intersected with wins).
-/

namespace CdeaDeltaNegSix

open CdeaFiniteExceptionBox

/-- CDEA strictly exceeds ACDE/DEAC/EACD at every partner t. -/
def Wins (s a d : ℕ) (c : ℝ) : Prop :=
  ∀ t : ℕ, 6 ≤ t → t ≤ min (s + a) (s + d) →
    cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 6)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) c
      > acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 6))
          ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 6)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 6))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 6)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 6))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c

/-- The 25 exception tuples with exact open c-windows. -/
def Exception (s a d : ℕ) (c : ℝ) : Prop :=
  (s = 7 ∧ a = 1 ∧ d = 1 ∧ 1064 / 729 < c ∧ c < 5714 / 2187)
  ∨ (s = 7 ∧ a = 1 ∧ d = 2 ∧ 560 / 729 < c ∧ c < 16472 / 10935)
  ∨ (s = 7 ∧ a = 1 ∧ d = 3 ∧ 4256 / 9477 < c ∧ c < 32944 / 41553)
  ∨ (s = 7 ∧ a = 2 ∧ d = 1 ∧ 1064 / 729 < c ∧ c < 5714 / 2187)
  ∨ (s = 7 ∧ a = 2 ∧ d = 2 ∧ 560 / 729 < c ∧ c < 67346 / 43011)
  ∨ (s = 7 ∧ a = 2 ∧ d = 3 ∧ 4256 / 9477 < c ∧ c < 147814 / 158193)
  ∨ (s = 7 ∧ a = 3 ∧ d = 1 ∧ 591 / 335 < c ∧ c < 5714 / 2187)
  ∨ (s = 7 ∧ a = 3 ∧ d = 2 ∧ 11820 / 13261 < c ∧ c < 474338 / 299619)
  ∨ (s = 7 ∧ a = 3 ∧ d = 3 ∧ 4728 / 9241 < c ∧ c < 1066774 / 1091313)
  ∨ (s = 7 ∧ a = 3 ∧ d = 4 ∧ 47280 / 151459 < c ∧ c < 355406 / 522693)
  ∨ (s = 7 ∧ a = 4 ∧ d = 2 ∧ 15916 / 11213 < c ∧ c < 339646 / 213597)
  ∨ (s = 7 ∧ a = 4 ∧ d = 3 ∧ 31832 / 42109 < c ∧ c < 771146 / 774927)
  ∨ (s = 7 ∧ a = 4 ∧ d = 4 ∧ 2768 / 6229 < c ∧ c < 1817854 / 2593053)
  ∨ (s = 8 ∧ a = 1 ∧ d = 1 ∧ 14528 / 11907 < c ∧ c < 136150 / 85293)
  ∨ (s = 8 ∧ a = 1 ∧ d = 2 ∧ 29056 / 43497 < c ∧ c < 311666 / 308367)
  ∨ (s = 8 ∧ a = 1 ∧ d = 3 ∧ 58112 / 146043 < c ∧ c < 741430 / 1030077)
  ∨ (s = 8 ∧ a = 2 ∧ d = 1 ∧ 2356 / 1849 < c ∧ c < 136150 / 85293)
  ∨ (s = 8 ∧ a = 2 ∧ d = 2 ∧ 89528 / 129311 < c ∧ c < 311666 / 308367)
  ∨ (s = 8 ∧ a = 2 ∧ d = 3 ∧ 179056 / 435769 < c ∧ c < 741430 / 1030077)
  ∨ (s = 8 ∧ a = 3 ∧ d = 1 ∧ 48860 / 33083 < c ∧ c < 136150 / 85293)
  ∨ (s = 8 ∧ a = 3 ∧ d = 2 ∧ 19544 / 25043 < c ∧ c < 311666 / 308367)
  ∨ (s = 8 ∧ a = 3 ∧ d = 3 ∧ 195440 / 427577 < c ∧ c < 741430 / 1030077)
  ∨ (s = 8 ∧ a = 4 ∧ d = 3 ∧ 81160 / 134519 < c ∧ c < 741430 / 1030077)
  ∨ (s = 9 ∧ a = 1 ∧ d = 2 ∧ 582576 / 934405 < c ∧ c < 1417250 / 2092959)
  ∨ (s = 9 ∧ a = 2 ∧ d = 2 ∧ 598960 / 926213 < c ∧ c < 1460990 / 2071089)

set_option maxHeartbeats 1600000 in
private theorem box_s7 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 7)
    (hgt : Wins 7 a d c) : Exception 7 a d c := by
  interval_cases a <;> interval_cases d
  · -- (7,1,0) partner DEAC(6), gap margin 601/128
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (7,1,1)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩
  · -- exception (7,1,2)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)
  · -- exception (7,1,3)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))
  · -- (7,1,4) partner ACDE(8), gap margin 14441/1024
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,1,5) partner ACDE(8), gap margin 87931/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,1,6) partner ACDE(8), gap margin 353009/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,1,7) partner ACDE(8), gap margin 1237459/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,0) partner DEAC(6), gap margin 601/256
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (7,2,1)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))
  · -- exception (7,2,2)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))
  · -- exception (7,2,3)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))
  · -- (7,2,4) partner ACDE(8), gap margin 3801/1024
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,5) partner ACDE(9), gap margin 170481/4096
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,6) partner ACDE(9), gap margin 872403/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,7) partner ACDE(9), gap margin 3339129/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,0) partner EACD(7), gap margin 7/4
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- exception (7,3,1)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))
  · -- exception (7,3,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))
  · -- exception (7,3,3)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))
  · -- exception (7,3,4)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))
  · -- (7,3,5) partner ACDE(9), gap margin 149201/4096
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,6) partner ACDE(9), gap margin 829843/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,7) partner ACDE(9), gap margin 3254009/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,0) partner EACD(7), gap margin 15/8
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,4,1) partner DEAC(7), gap margin 1653/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (7,4,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))
  · -- exception (7,4,3)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))
  · -- exception (7,4,4)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))
  · -- (7,4,5) partner ACDE(9), gap margin 138561/4096
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,6) partner ACDE(9), gap margin 808563/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,7) partner ACDE(9), gap margin 3211449/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,0) partner EACD(7), gap margin 9995/6144
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,1) partner EACD(8), gap margin 7207/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,2) partner EACD(8), gap margin 32519/24576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,3) partner EACD(8), gap margin 32869/49152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,4) split at c = 3 / 4
    exfalso
    by_cases hcle : c ≤ (3 / 4 : ℝ)
    · have h := (hgt 7 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (7,5,5) partner ACDE(9), gap margin 133241/4096
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,6) partner ACDE(9), gap margin 797923/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,7) partner ACDE(9), gap margin 3190169/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,0) partner EACD(7), gap margin 18187/12288
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,1) partner EACD(8), gap margin 15399/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,2) partner EACD(8), gap margin 89863/49152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,3) partner EACD(8), gap margin 172133/98304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,4) partner EACD(8), gap margin 321487/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,5) partner ACDE(9), gap margin 130581/4096
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,6) partner ACDE(9), gap margin 792603/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,7) partner ACDE(9), gap margin 3179529/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,0) partner EACD(7), gap margin 34571/24576
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,1) partner EACD(8), gap margin 31783/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,2) partner EACD(8), gap margin 204551/98304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,3) partner EACD(8), gap margin 450661/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,4) partner EACD(8), gap margin 1025999/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,5) partner ACDE(9), gap margin 129251/4096
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,6) partner ACDE(9), gap margin 789943/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,7) partner ACDE(9), gap margin 3174209/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,0) partner EACD(7), gap margin 67339/49152
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,1) partner EACD(8), gap margin 64551/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,2) partner EACD(8), gap margin 433927/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,3) partner EACD(8), gap margin 1007717/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,4) partner EACD(8), gap margin 2435023/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,5) partner ACDE(9), gap margin 64293/2048
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,6) partner ACDE(9), gap margin 788613/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,7) partner ACDE(9), gap margin 3171549/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,0) partner EACD(7), gap margin 132875/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,1) partner EACD(8), gap margin 130087/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,2) partner EACD(8), gap margin 892679/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,3) partner EACD(8), gap margin 2121829/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,4) partner EACD(8), gap margin 5253071/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,5) partner ACDE(9), gap margin 256507/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,6) partner ACDE(9), gap margin 196987/2048
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,7) partner ACDE(9), gap margin 3170219/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,10,0) partner EACD(7), gap margin 263947/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,1) partner EACD(8), gap margin 261159/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,2) partner EACD(8), gap margin 1810183/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,3) partner EACD(8), gap margin 4350053/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,4) partner EACD(8), gap margin 10889167/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,5) partner ACDE(9), gap margin 512349/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,10,6) partner ACDE(9), gap margin 1575231/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,10,7) partner ACDE(9), gap margin 1584777/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,11,0) partner EACD(7), gap margin 526091/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,11,1) partner EACD(8), gap margin 523303/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,11,2) partner EACD(8), gap margin 3645191/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,11,3) partner EACD(8), gap margin 8806501/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,11,4) partner EACD(8), gap margin 22161359/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,11,5) partner ACDE(9), gap margin 1024033/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,11,6) partner ACDE(9), gap margin 3149797/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,11,7) partner ACDE(9), gap margin 6338443/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s8 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 6)
    (hgt : Wins 8 a d c) : Exception 8 a d c := by
  interval_cases a <;> interval_cases d
  · -- (8,1,0) partner DEAC(6), gap margin 2877/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (8,1,1)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))
  · -- exception (8,1,2)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))
  · -- exception (8,1,3)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))
  · -- (8,1,4) partner ACDE(9), gap margin 41275/2048
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,1,5) partner ACDE(9), gap margin 259697/4096
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,1,6) partner ACDE(9), gap margin 1050835/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,0) partner DEAC(7), gap margin 3467/1024
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (8,2,1)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))
  · -- exception (8,2,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))
  · -- exception (8,2,3)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))
  · -- (8,2,4) partner ACDE(9), gap margin 210471/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,5) partner ACDE(9), gap margin 1306677/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,6) partner ACDE(9), gap margin 5270559/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,0) partner DEAC(7), gap margin 5515/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (8,3,1)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))
  · -- exception (8,3,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))
  · -- exception (8,3,3)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))
  · -- (8,3,4) partner ACDE(9), gap margin 466313/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,5) partner ACDE(9), gap margin 2881243/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,6) partner ACDE(9), gap margin 11608337/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,0) partner EACD(8), gap margin 45/16
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,4,1) partner EACD(7), gap margin 2431/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,4,2) split at c = 6 / 5
    exfalso
    by_cases hcle : c ≤ (6 / 5 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.2
      unfold cdea eacd at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (8,4,3)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))
  · -- (8,4,4) partner ACDE(9), gap margin 977997/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,5) partner ACDE(9), gap margin 6030375/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,6) partner ACDE(9), gap margin 24283893/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,0) partner EACD(8), gap margin 22177/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,1) partner EACD(8), gap margin 117409/49152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,2) partner EACD(8), gap margin 187859/98304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,3) partner EACD(8), gap margin 234841/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,4) partner ACDE(9), gap margin 2001365/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,5) partner ACDE(9), gap margin 12328639/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,6) partner ACDE(9), gap margin 49635005/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,0) partner EACD(8), gap margin 38561/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,1) partner EACD(8), gap margin 232097/98304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,2) partner EACD(8), gap margin 466387/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,3) partner EACD(8), gap margin 939353/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,4) partner ACDE(9), gap margin 4048101/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,5) partner ACDE(9), gap margin 24925167/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,6) partner ACDE(9), gap margin 100337229/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,0) partner EACD(8), gap margin 71329/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,1) partner EACD(8), gap margin 461473/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,2) partner EACD(8), gap margin 1023443/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,3) partner EACD(8), gap margin 2348377/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,4) partner ACDE(9), gap margin 8141573/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,5) partner ACDE(9), gap margin 50118223/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,6) partner ACDE(9), gap margin 201741677/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,0) partner EACD(8), gap margin 136865/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,1) partner EACD(8), gap margin 920225/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,2) partner EACD(8), gap margin 2137555/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,3) partner EACD(8), gap margin 5166425/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,4) partner ACDE(9), gap margin 16328517/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,5) partner ACDE(9), gap margin 100504335/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,6) partner ACDE(9), gap margin 404550573/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,0) partner EACD(8), gap margin 267937/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,1) partner EACD(8), gap margin 1837729/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,2) partner EACD(8), gap margin 4365779/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,3) partner EACD(8), gap margin 10802521/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,4) partner ACDE(9), gap margin 32702405/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,5) partner ACDE(9), gap margin 201276559/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,6) partner ACDE(9), gap margin 810168365/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,0) partner EACD(8), gap margin 530081/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,1) partner EACD(8), gap margin 3672737/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,2) partner EACD(8), gap margin 8822227/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,3) partner EACD(8), gap margin 22074713/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,4) partner ACDE(9), gap margin 65450181/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,5) partner ACDE(9), gap margin 402821007/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,6) partner ACDE(9), gap margin 1621403949/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,11,0) partner EACD(8), gap margin 1054369/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,1) partner EACD(8), gap margin 7342753/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,2) partner EACD(8), gap margin 17735123/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,3) partner EACD(8), gap margin 44619097/12582912
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,4) partner ACDE(9), gap margin 130945733/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,11,5) partner ACDE(9), gap margin 805909903/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,11,6) partner ACDE(9), gap margin 3243875117/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s9 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 5)
    (hgt : Wins 9 a d c) : Exception 9 a d c := by
  interval_cases a <;> interval_cases d
  · -- (9,1,0) partner DEAC(7), gap margin 11447/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (9,1,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 6 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (9,1,2)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))
  · -- (9,1,3) partner ACDE(9), gap margin 127921/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,4) partner ACDE(9), gap margin 787283/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,5) partner ACDE(9), gap margin 3168889/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,0) partner DEAC(7), gap margin 15543/4096
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (9,2,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 6 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (9,2,2)
    have h2 := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ( ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))
  · -- (9,2,3) partner ACDE(9), gap margin 383763/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,4) partner ACDE(9), gap margin 2361849/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,5) partner ACDE(9), gap margin 9506667/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,0) partner EACD(7), gap margin 265/64
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,3,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 6 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (9,3,2) split at c = 5 / 7
    exfalso
    by_cases hcle : c ≤ (5 / 7 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (9,3,3) partner ACDE(9), gap margin 895447/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,4) partner ACDE(9), gap margin 5510981/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,5) partner ACDE(9), gap margin 22182223/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,0) partner EACD(8), gap margin 275/64
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,4,1) partner EACD(7), gap margin 7373/4096
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,4,2) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.2
      unfold cdea eacd at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (9,4,3) partner ACDE(9), gap margin 1918815/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,4) partner ACDE(9), gap margin 11809245/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,5) partner ACDE(9), gap margin 47533335/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,0) partner EACD(8), gap margin 357173/98304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,5,1) partner EACD(8), gap margin 637807/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,5,2) partner EACD(8), gap margin 1045997/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,5,3) partner ACDE(9), gap margin 3965551/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,4) partner ACDE(9), gap margin 24405773/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,5) partner ACDE(9), gap margin 98235559/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,0) partner EACD(8), gap margin 586549/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,1) partner EACD(8), gap margin 1194863/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,2) partner EACD(8), gap margin 2455021/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,3) partner ACDE(9), gap margin 8059023/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,4) partner ACDE(9), gap margin 49598829/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,5) partner ACDE(9), gap margin 199640007/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,0) partner EACD(8), gap margin 1045301/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,1) partner EACD(8), gap margin 2308975/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,2) partner EACD(8), gap margin 5273069/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,3) partner ACDE(9), gap margin 16245967/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,4) partner ACDE(9), gap margin 99984941/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,5) partner ACDE(9), gap margin 402448903/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,0) partner EACD(8), gap margin 1962805/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,1) partner EACD(8), gap margin 4537199/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,2) partner EACD(8), gap margin 10909165/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,3) partner ACDE(9), gap margin 32619855/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,4) partner ACDE(9), gap margin 200757165/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,5) partner ACDE(9), gap margin 808066695/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,0) partner EACD(8), gap margin 3797813/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,1) partner EACD(8), gap margin 8993647/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,2) partner EACD(8), gap margin 22181357/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,3) partner ACDE(9), gap margin 65367631/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,4) partner ACDE(9), gap margin 402301613/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,5) partner ACDE(9), gap margin 1619302279/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,0) partner EACD(8), gap margin 7467829/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,1) partner EACD(8), gap margin 17906543/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,2) partner EACD(8), gap margin 44725741/12582912
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,3) partner ACDE(9), gap margin 130863183/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,4) partner ACDE(9), gap margin 805390509/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,5) partner ACDE(9), gap margin 3241773447/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,0) partner EACD(8), gap margin 14807861/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,1) partner EACD(8), gap margin 35732335/12582912
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,2) partner EACD(8), gap margin 89814509/25165824
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,3) partner ACDE(9), gap margin 261854287/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,4) partner ACDE(9), gap margin 1611568301/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,5) partner ACDE(9), gap margin 6486715783/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s10 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 4)
    (hgt : Wins 10 a d c) : Exception 10 a d c := by
  interval_cases a <;> interval_cases d
  · -- (10,1,0) partner ACDE(8), gap margin 62867/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,1) partner ACDE(8), gap margin 145417/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,2) partner ACDE(9), gap margin 498599/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,3) partner ACDE(9), gap margin 1882933/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,4) partner ACDE(9), gap margin 6423071/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,0) partner EACD(7), gap margin 763/128
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,2,1) partner ACDE(8), gap margin 90705/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,2) partner ACDE(9), gap margin 1010283/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,3) partner ACDE(9), gap margin 5032065/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,4) partner ACDE(9), gap margin 19098627/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,0) partner EACD(7), gap margin 1627/256
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,3,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 6 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (10,3,2) partner ACDE(9), gap margin 2033651/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,3) partner ACDE(9), gap margin 11330329/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,4) partner ACDE(9), gap margin 44449739/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,0) partner EACD(8), gap margin 1673/256
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,4,1) partner EACD(7), gap margin 22495/8192
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,4,2) partner ACDE(9), gap margin 4080387/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,3) partner ACDE(9), gap margin 23926857/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,4) partner ACDE(9), gap margin 95151963/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,0) partner EACD(8), gap margin 1957607/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,5,1) partner EACD(8), gap margin 3508117/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,5,2) partner ACDE(9), gap margin 8173859/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,3) partner ACDE(9), gap margin 49119913/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,4) partner ACDE(9), gap margin 196556411/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,0) partner EACD(8), gap margin 3071719/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,1) partner EACD(8), gap margin 6326165/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,2) partner ACDE(9), gap margin 16360803/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,3) partner ACDE(9), gap margin 99506025/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,4) partner ACDE(9), gap margin 399365307/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,0) partner EACD(8), gap margin 5299943/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,1) partner EACD(8), gap margin 11962261/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,2) partner ACDE(9), gap margin 32734691/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,3) partner ACDE(9), gap margin 200278249/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,4) partner ACDE(9), gap margin 804983099/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,0) partner EACD(8), gap margin 9756391/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,1) partner EACD(8), gap margin 23234453/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,2) partner ACDE(9), gap margin 65482467/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,3) partner ACDE(9), gap margin 401822697/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,4) partner ACDE(9), gap margin 1616218683/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,0) partner EACD(8), gap margin 18669287/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,1) partner EACD(8), gap margin 45778837/12582912
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,2) partner ACDE(9), gap margin 130978019/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,3) partner ACDE(9), gap margin 804911593/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,4) partner ACDE(9), gap margin 3238689851/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,0) partner EACD(8), gap margin 36495079/12582912
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,1) partner EACD(8), gap margin 90867605/25165824
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,2) partner ACDE(9), gap margin 261969123/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,3) partner ACDE(9), gap margin 1611089385/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,4) partner ACDE(9), gap margin 6483632187/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,0) partner EACD(8), gap margin 72146663/25165824
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,1) partner EACD(8), gap margin 181045141/50331648
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,2) partner ACDE(9), gap margin 523951331/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,3) partner ACDE(9), gap margin 3223444969/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,4) partner ACDE(9), gap margin 12973516859/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s11 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 3)
    (hgt : Wins 11 a d c) : Exception 11 a d c := by
  interval_cases a <;> interval_cases d
  · -- (11,1,0) partner ACDE(8), gap margin 861641/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,1) partner ACDE(9), gap margin 2079763/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,2) partner ACDE(9), gap margin 5753849/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,3) partner ACDE(9), gap margin 16290667/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,0) partner ACDE(8), gap margin 752217/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,1) partner ACDE(9), gap margin 3103131/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,2) partner ACDE(9), gap margin 12052113/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,3) partner ACDE(9), gap margin 41641779/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,0) partner EACD(7), gap margin 9937/1024
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,3,1) partner ACDE(9), gap margin 5149867/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,2) partner ACDE(9), gap margin 24648641/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,3) partner ACDE(9), gap margin 92344003/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,0) partner EACD(8), gap margin 10139/1024
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,4,1) partner ACDE(9), gap margin 9243339/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,2) partner ACDE(9), gap margin 49841697/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,3) partner ACDE(9), gap margin 193748451/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,0) partner EACD(8), gap margin 10951781/1572864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,5,1) partner ACDE(9), gap margin 17430283/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,2) partner ACDE(9), gap margin 100227809/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,3) partner ACDE(9), gap margin 396557347/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,0) partner EACD(8), gap margin 16587877/3145728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,6,1) partner ACDE(9), gap margin 33804171/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,2) partner ACDE(9), gap margin 201000033/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,3) partner ACDE(9), gap margin 802175139/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,0) partner EACD(8), gap margin 27860069/6291456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,7,1) partner ACDE(9), gap margin 66551947/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,2) partner ACDE(9), gap margin 402544481/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,3) partner ACDE(9), gap margin 1613410723/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,0) partner EACD(8), gap margin 50404453/12582912
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,8,1) partner ACDE(9), gap margin 132047499/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,2) partner ACDE(9), gap margin 805633377/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,3) partner ACDE(9), gap margin 3235881891/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,0) partner EACD(8), gap margin 95493221/25165824
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,9,1) partner ACDE(9), gap margin 263038603/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,2) partner ACDE(9), gap margin 1611811169/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,3) partner ACDE(9), gap margin 6480824227/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,0) partner EACD(8), gap margin 185670757/50331648
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,10,1) partner ACDE(9), gap margin 525020811/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,2) partner ACDE(9), gap margin 3224166753/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,3) partner ACDE(9), gap margin 12970708899/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,0) partner EACD(8), gap margin 366025829/100663296
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,11,1) partner ACDE(9), gap margin 1048985227/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,2) partner ACDE(9), gap margin 6448877921/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,3) partner ACDE(9), gap margin 25950478243/134217728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s12 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 2)
    (hgt : Wins 12 a d c) : Exception 12 a d c := by
  interval_cases a <;> interval_cases d
  · -- (12,1,0) partner ACDE(9), gap margin 7761515/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,1) partner ACDE(9), gap margin 18534529/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,2) partner ACDE(9), gap margin 46103555/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,0) partner ACDE(9), gap margin 9808251/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,1) partner ACDE(9), gap margin 31131057/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,2) partner ACDE(9), gap margin 96805779/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,0) partner ACDE(9), gap margin 13901723/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,1) partner ACDE(9), gap margin 56324113/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,2) partner ACDE(9), gap margin 198210227/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,0) partner ACDE(9), gap margin 22088667/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,1) partner ACDE(9), gap margin 106710225/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,2) partner ACDE(9), gap margin 401019123/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,0) partner ACDE(9), gap margin 38462555/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,1) partner ACDE(9), gap margin 207482449/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,2) partner ACDE(9), gap margin 806636915/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,0) partner ACDE(9), gap margin 71210331/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,1) partner ACDE(9), gap margin 409026897/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,2) partner ACDE(9), gap margin 1617872499/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,0) partner ACDE(9), gap margin 136705883/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,1) partner ACDE(9), gap margin 812115793/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,2) partner ACDE(9), gap margin 3240343667/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,0) partner ACDE(9), gap margin 267696987/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,1) partner ACDE(9), gap margin 1618293585/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,2) partner ACDE(9), gap margin 6485286003/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,0) partner ACDE(9), gap margin 529679195/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,1) partner ACDE(9), gap margin 3230649169/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,2) partner ACDE(9), gap margin 12975170675/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,0) partner ACDE(9), gap margin 1053643611/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,1) partner ACDE(9), gap margin 6455360337/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,2) partner ACDE(9), gap margin 25954940019/134217728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,0) partner ACDE(9), gap margin 2101572443/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,1) partner ACDE(9), gap margin 12904782673/134217728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,2) partner ACDE(9), gap margin 51914478707/268435456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s13 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 1)
    (hgt : Wins 13 a d c) : Exception 13 a d c := by
  interval_cases a <;> interval_cases d
  · -- (13,1,0) partner ACDE(9), gap margin 59212433/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,1,1) partner ACDE(9), gap margin 135962419/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,0) partner ACDE(9), gap margin 84405489/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,1) partner ACDE(9), gap margin 237366867/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,0) partner ACDE(9), gap margin 134791601/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,1) partner ACDE(9), gap margin 440175763/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,0) partner ACDE(9), gap margin 235563825/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,1) partner ACDE(9), gap margin 845793555/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,0) partner ACDE(9), gap margin 437108273/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,1) partner ACDE(9), gap margin 1657029139/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,0) partner ACDE(9), gap margin 840197169/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,1) partner ACDE(9), gap margin 3279500307/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,0) partner ACDE(9), gap margin 1646374961/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,1) partner ACDE(9), gap margin 6524442643/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,0) partner ACDE(9), gap margin 3258730545/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,1) partner ACDE(9), gap margin 13014327315/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,0) partner ACDE(9), gap margin 6483441713/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,1) partner ACDE(9), gap margin 25994096659/134217728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,0) partner ACDE(9), gap margin 12932864049/134217728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,1) partner ACDE(9), gap margin 51953635347/268435456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,11,0) partner ACDE(9), gap margin 25831708721/268435456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,11,1) partner ACDE(9), gap margin 103872712723/536870912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s14 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 0)
    (hgt : Wins 14 a d c) : Exception 14 a d c := by
  interval_cases a <;> interval_cases d
  · -- (14,1,0) partner ACDE(9), gap margin 406379411/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,2,0) partner ACDE(9), gap margin 609188307/2097152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,3,0) partner ACDE(9), gap margin 1014806099/4194304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,4,0) partner ACDE(9), gap margin 1826041683/8388608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,5,0) partner ACDE(9), gap margin 3448512851/16777216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,6,0) partner ACDE(9), gap margin 6693455187/33554432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,7,0) partner ACDE(9), gap margin 13183339859/67108864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,8,0) partner ACDE(9), gap margin 26163109203/134217728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,9,0) partner ACDE(9), gap margin 52122647891/268435456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,10,0) partner ACDE(9), gap margin 104041725267/536870912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,11,0) partner ACDE(9), gap margin 207879880019/1073741824
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
/-- delta = -6 classification: CDEA strictly wins at every partner
iff (s,a,d,c) is one of the 25 exceptions/windows. -/
theorem wins_iff_exception {s a d : ℕ} {c : ℝ} (hs : 6 ≤ s)
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) :
    Wins s a d c ↔ Exception s a d c := by
  constructor
  · intro hgt
    have hbox := box_of_cdea_gt (m := 6) (s := s) (a := a) (d := d) (A := 12)
      (c := c) (by norm_num) hs hc1 hc2 (by norm_num) hgt
    obtain ⟨hslo, hshi, ha1, haA, hd⟩ := hbox
    interval_cases s
    · exact box_s7 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s8 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s9 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s10 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s11 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s12 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s13 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s14 hc1 hc2 ha1 (by omega) (by omega) hgt
  · intro hexc t ht1 ht2
    rcases hexc with ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
    all_goals
      norm_num at ht2
      interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try unfold cdea) <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

#print axioms wins_iff_exception

end CdeaDeltaNegSix
