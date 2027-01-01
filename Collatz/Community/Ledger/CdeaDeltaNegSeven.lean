import Mathlib
import Collatz.Community.Ledger.CdeaFiniteExceptionBox

/-!
# delta = -7 CDEA 29-exception classification, c >= 2/3

Exact affine finite-box classification via the landed general
finite-exception box (m = 7, A = 12): a strict CDEA win at every
partner t in [7, min (s+a) (s+d)] reduces to 8 <= s <= 15,
1 <= a <= 11, d <= 15 - s (396 tuples), each discharged by an
exact affine partner gap (one partner, or a two-partner c-split),
except the 29 exception tuples below, whose exact open
c-windows are cut out by their binder partners.  Abstract exact
arithmetic only; no census/instantiation or threshold elimination
claimed (the union of windows is [2/3, 2) intersected with wins).
-/

namespace CdeaDeltaNegSeven

open CdeaFiniteExceptionBox

/-- CDEA strictly exceeds ACDE/DEAC/EACD at every partner t. -/
def Wins (s a d : ℕ) (c : ℝ) : Prop :=
  ∀ t : ℕ, 7 ≤ t → t ≤ min (s + a) (s + d) →
    cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 7)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) c
      > acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 7))
          ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 7)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 7))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 7)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 7))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c

/-- The 29 exception tuples with exact open c-windows. -/
def Exception (s a d : ℕ) (c : ℝ) : Prop :=
  (s = 8 ∧ a = 1 ∧ d = 1 ∧ 16472 / 10935 < c ∧ c < 87758 / 32805)
  ∨ (s = 8 ∧ a = 1 ∧ d = 2 ∧ 32944 / 41553 < c ∧ c < 10088 / 6561)
  ∨ (s = 8 ∧ a = 1 ∧ d = 3 ∧ 65888 / 142155 < c ∧ c < 100880 / 124659)
  ∨ (s = 8 ∧ a = 2 ∧ d = 1 ∧ 16472 / 10935 < c ∧ c < 87758 / 32805)
  ∨ (s = 8 ∧ a = 2 ∧ d = 2 ∧ 32944 / 41553 < c ∧ c < 206134 / 129033)
  ∨ (s = 8 ∧ a = 2 ∧ d = 3 ∧ 65888 / 142155 < c ∧ c < 451634 / 474579)
  ∨ (s = 8 ∧ a = 3 ∧ d = 1 ∧ 16472 / 10935 < c ∧ c < 87758 / 32805)
  ∨ (s = 8 ∧ a = 3 ∧ d = 2 ∧ 32944 / 41553 < c ∧ c < 1451686 / 898857)
  ∨ (s = 8 ∧ a = 3 ∧ d = 3 ∧ 65888 / 142155 < c ∧ c < 3257666 / 3273939)
  ∨ (s = 8 ∧ a = 3 ∧ d = 4 ∧ 131776 / 461457 < c ∧ c < 1082602 / 1568079)
  ∨ (s = 8 ∧ a = 4 ∧ d = 2 ∧ 8116 / 7547 < c ∧ c < 1039418 / 640791)
  ∨ (s = 8 ∧ a = 4 ∧ d = 3 ∧ 81160 / 134519 < c ∧ c < 2354398 / 2324781)
  ∨ (s = 8 ∧ a = 4 ∧ d = 4 ∧ 32464 / 89237 < c ∧ c < 5535482 / 7779159)
  ∨ (s = 8 ∧ a = 5 ∧ d = 4 ∧ 240904 / 406893 < c ∧ c < 6932582 / 9611865)
  ∨ (s = 9 ∧ a = 1 ∧ d = 1 ∧ 44608 / 35721 < c ∧ c < 416642 / 255879)
  ∨ (s = 9 ∧ a = 1 ∧ d = 2 ∧ 89216 / 130491 < c ∧ c < 951382 / 925101)
  ∨ (s = 9 ∧ a = 1 ∧ d = 3 ∧ 178432 / 438129 < c ∧ c < 2257058 / 3090231)
  ∨ (s = 9 ∧ a = 2 ∧ d = 1 ∧ 44608 / 35721 < c ∧ c < 416642 / 255879)
  ∨ (s = 9 ∧ a = 2 ∧ d = 2 ∧ 89216 / 130491 < c ∧ c < 951382 / 925101)
  ∨ (s = 9 ∧ a = 2 ∧ d = 3 ∧ 178432 / 438129 < c ∧ c < 2257058 / 3090231)
  ∨ (s = 9 ∧ a = 3 ∧ d = 1 ∧ 2572 / 1879 < c ∧ c < 416642 / 255879)
  ∨ (s = 9 ∧ a = 3 ∧ d = 2 ∧ 282920 / 383837 < c ∧ c < 951382 / 925101)
  ∨ (s = 9 ∧ a = 3 ∧ d = 3 ∧ 113168 / 259823 < c ∧ c < 2257058 / 3090231)
  ∨ (s = 9 ∧ a = 4 ∧ d = 2 ∧ 107404 / 121397 < c ∧ c < 951382 / 925101)
  ∨ (s = 9 ∧ a = 4 ∧ d = 3 ∧ 214808 / 419941 < c ∧ c < 2257058 / 3090231)
  ∨ (s = 9 ∧ a = 5 ∧ d = 3 ∧ 280344 / 387173 < c ∧ c < 2257058 / 3090231)
  ∨ (s = 10 ∧ a = 1 ∧ d = 2 ∧ 352448 / 562059 < c ∧ c < 4317286 / 6278877)
  ∨ (s = 10 ∧ a = 2 ∧ d = 2 ∧ 256112 / 399289 < c ∧ c < 4448506 / 6213267)
  ∨ (s = 10 ∧ a = 3 ∧ d = 2 ∧ 1871368 / 2755731 < c ∧ c < 31401982 / 43361649)

set_option maxHeartbeats 1600000 in
private theorem box_s8 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 7)
    (hgt : Wins 8 a d c) : Exception 8 a d c := by
  interval_cases a <;> interval_cases d
  · -- (8,1,0) partner DEAC(7), gap margin 1931/256
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (8,1,1)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩
  · -- exception (8,1,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)
  · -- exception (8,1,3)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))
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
  · -- (8,1,7) partner ACDE(9), gap margin 3695993/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,0) partner DEAC(7), gap margin 1931/512
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (8,2,1)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))
  · -- exception (8,2,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))
  · -- exception (8,2,3)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))
  · -- (8,2,4) partner ACDE(9), gap margin 8331/2048
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,5) partner ACDE(10), gap margin 499155/8192
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,6) partner ACDE(10), gap margin 2592633/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,7) partner ACDE(10), gap margin 9968235/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,0) partner DEAC(7), gap margin 1931/1024
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (8,3,1)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))
  · -- exception (8,3,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))
  · -- exception (8,3,3)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))
  · -- exception (8,3,4)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))
  · -- (8,3,5) partner ACDE(10), gap margin 433267/8192
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,6) partner ACDE(10), gap margin 2460857/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,7) partner ACDE(10), gap margin 9704683/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,0) partner EACD(8), gap margin 15/8
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,4,1) partner DEAC(8), gap margin 1119/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (8,4,2)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))
  · -- exception (8,4,3)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))
  · -- exception (8,4,4)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))
  · -- (8,4,5) partner ACDE(10), gap margin 400323/8192
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,6) partner ACDE(10), gap margin 2394969/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,7) partner ACDE(10), gap margin 9572907/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,0) partner EACD(8), gap margin 22177/12288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,1) partner EACD(9), gap margin 5471/4096
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,2) partner EACD(9), gap margin 3803/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,3) split at c = 22 / 21
    exfalso
    by_cases hcle : c ≤ (22 / 21 : ℝ)
    · have h := (hgt 9 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (8,5,4)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))
  · -- (8,5,5) partner ACDE(10), gap margin 383851/8192
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,6) partner ACDE(10), gap margin 2362025/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,7) partner ACDE(10), gap margin 9507019/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,0) partner EACD(8), gap margin 38561/24576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,1) partner EACD(9), gap margin 30069/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,2) partner EACD(9), gap margin 155669/98304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,3) partner EACD(9), gap margin 237103/196608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,4) partner EACD(9), gap margin 251501/393216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,5) partner ACDE(10), gap margin 375615/8192
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,6) partner ACDE(10), gap margin 2345553/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,7) partner ACDE(10), gap margin 9474075/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,0) partner EACD(8), gap margin 71329/49152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,1) partner EACD(9), gap margin 62837/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,2) partner EACD(9), gap margin 385045/196608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,3) partner EACD(9), gap margin 794159/393216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,4) partner EACD(9), gap margin 1660525/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,5) partner ACDE(10), gap margin 371497/8192
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,6) partner ACDE(10), gap margin 2337317/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,7) partner ACDE(10), gap margin 9457603/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,0) partner EACD(8), gap margin 136865/98304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,1) partner EACD(9), gap margin 128373/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,2) partner EACD(9), gap margin 843797/393216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,3) partner EACD(9), gap margin 1908271/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,4) partner EACD(9), gap margin 4478573/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,5) partner ACDE(10), gap margin 184719/4096
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,6) partner ACDE(10), gap margin 2333199/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,7) partner ACDE(10), gap margin 9449367/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,0) partner EACD(8), gap margin 267937/196608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,1) partner EACD(9), gap margin 259445/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,2) partner EACD(9), gap margin 1761301/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,3) partner EACD(9), gap margin 4136495/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,4) partner EACD(9), gap margin 10114669/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,5) partner ACDE(10), gap margin 736817/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,6) partner ACDE(10), gap margin 582785/4096
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,7) partner ACDE(10), gap margin 9445249/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,0) partner EACD(8), gap margin 530081/393216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,1) partner EACD(9), gap margin 521589/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,2) partner EACD(9), gap margin 3596309/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,3) partner EACD(9), gap margin 8592943/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,4) partner EACD(9), gap margin 21386861/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,5) partner ACDE(10), gap margin 1471575/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,6) partner ACDE(10), gap margin 4660221/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,7) partner ACDE(10), gap margin 4721595/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,11,0) partner EACD(8), gap margin 1054369/786432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,1) partner EACD(9), gap margin 1045877/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,2) partner EACD(9), gap margin 7266325/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,3) partner EACD(9), gap margin 17505839/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,4) partner EACD(9), gap margin 43931245/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,11,5) partner ACDE(10), gap margin 2941091/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,11,6) partner ACDE(10), gap margin 9318383/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,11,7) partner ACDE(10), gap margin 18884321/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s9 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 6)
    (hgt : Wins 9 a d c) : Exception 9 a d c := by
  interval_cases a <;> interval_cases d
  · -- (9,1,0) partner DEAC(7), gap margin 9399/1024
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (9,1,1)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))
  · -- exception (9,1,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))
  · -- exception (9,1,3)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))
  · -- (9,1,4) partner ACDE(10), gap margin 119729/4096
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,5) partner ACDE(10), gap margin 770899/8192
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,6) partner ACDE(10), gap margin 3136121/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,0) partner DEAC(7), gap margin 9399/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (9,2,1)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))
  · -- exception (9,2,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))
  · -- exception (9,2,3)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))
  · -- (9,2,4) partner ACDE(10), gap margin 606837/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,5) partner ACDE(10), gap margin 3870879/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,6) partner ACDE(10), gap margin 15713373/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,0) partner DEAC(8), gap margin 13217/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (9,3,1)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))
  · -- exception (9,3,2)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))
  · -- exception (9,3,3)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))
  · -- (9,3,4) partner ACDE(10), gap margin 1341595/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,5) partner ACDE(10), gap margin 8529041/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,6) partner ACDE(10), gap margin 34595635/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,0) partner EACD(8), gap margin 91/32
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,4,1) split at c = 5 / 3
    exfalso
    by_cases hcle : c ≤ (5 / 3 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.2
      unfold cdea eacd at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (9,4,2)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))
  · -- exception (9,4,3)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))
  · -- (9,4,4) partner ACDE(10), gap margin 2811111/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,5) partner ACDE(10), gap margin 17845365/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,6) partner ACDE(10), gap margin 72360159/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,0) partner EACD(9), gap margin 93/32
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,5,1) partner EACD(9), gap margin 16541/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,5,2) partner EACD(9), gap margin 11281/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- exception (9,5,3)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))))
  · -- (9,5,4) partner ACDE(10), gap margin 5750143/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,5) partner ACDE(10), gap margin 36478013/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,6) partner ACDE(10), gap margin 147889207/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,0) partner EACD(9), gap margin 83683/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,1) partner EACD(9), gap margin 470755/196608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,2) partner EACD(9), gap margin 847481/393216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,3) partner EACD(9), gap margin 1412875/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,4) partner ACDE(10), gap margin 11628207/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,5) partner ACDE(10), gap margin 73743309/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,6) partner ACDE(10), gap margin 298947303/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,0) partner EACD(9), gap margin 149219/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,1) partner EACD(9), gap margin 929507/393216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,2) partner EACD(9), gap margin 1961593/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,3) partner EACD(9), gap margin 4230923/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,4) partner ACDE(10), gap margin 23384335/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,5) partner ACDE(10), gap margin 148273901/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,6) partner ACDE(10), gap margin 601063495/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,0) partner EACD(9), gap margin 280291/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,1) partner EACD(9), gap margin 1847011/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,2) partner EACD(9), gap margin 4189817/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,3) partner EACD(9), gap margin 9867019/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,4) partner ACDE(10), gap margin 46896591/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,5) partner ACDE(10), gap margin 297335085/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,6) partner ACDE(10), gap margin 1205295879/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,0) partner EACD(9), gap margin 542435/262144
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,1) partner EACD(9), gap margin 3682019/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,2) partner EACD(9), gap margin 8646265/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,3) partner EACD(9), gap margin 21139211/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,4) partner ACDE(10), gap margin 93921103/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,5) partner ACDE(10), gap margin 595457453/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,6) partner ACDE(10), gap margin 2413760647/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,0) partner EACD(9), gap margin 1066723/524288
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,1) partner EACD(9), gap margin 7352035/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,2) partner EACD(9), gap margin 17559161/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,3) partner EACD(9), gap margin 43683595/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,4) partner ACDE(10), gap margin 187970127/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,5) partner ACDE(10), gap margin 1191702189/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,6) partner ACDE(10), gap margin 4830690183/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,0) partner EACD(9), gap margin 2115299/1048576
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,1) partner EACD(9), gap margin 14692067/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,2) partner EACD(9), gap margin 35384953/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,3) partner EACD(9), gap margin 88772363/25165824
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,4) partner ACDE(10), gap margin 376068175/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,5) partner ACDE(10), gap margin 2384191661/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,6) partner ACDE(10), gap margin 9664549255/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s10 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 5)
    (hgt : Wins 10 a d c) : Exception 10 a d c := by
  interval_cases a <;> interval_cases d
  · -- (10,1,0) partner DEAC(7), gap margin 34385/4096
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (10,1,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 7 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (10,1,2)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))))
  · -- (10,1,3) partner ACDE(10), gap margin 367379/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,4) partner ACDE(10), gap margin 2329081/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,5) partner ACDE(10), gap margin 9441131/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,0) partner DEAC(8), gap margin 42021/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (10,2,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 7 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (10,2,2)
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))))))
  · -- (10,2,3) partner ACDE(10), gap margin 1102137/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,4) partner ACDE(10), gap margin 6987243/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,5) partner ACDE(10), gap margin 28323393/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,0) partner EACD(8), gap margin 265/64
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,3,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 7 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (10,3,2)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ( ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))))))
  · -- (10,3,3) partner ACDE(10), gap margin 2571653/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,4) partner ACDE(10), gap margin 16303567/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,5) partner ACDE(10), gap margin 66087917/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,0) partner EACD(8), gap margin 553/128
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,4,1) split at c = 3 / 2
    exfalso
    by_cases hcle : c ≤ (3 / 2 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.2
      unfold cdea eacd at h
      norm_num at h
      linarith
    · have h := (hgt 8 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (10,4,2) split at c = 3 / 4
    exfalso
    by_cases hcle : c ≤ (3 / 4 : ℝ)
    · have h := (hgt 9 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (10,4,3) partner ACDE(10), gap margin 5510685/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,4) partner ACDE(10), gap margin 34936215/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,5) partner ACDE(10), gap margin 141616965/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,0) partner EACD(9), gap margin 852127/196608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,5,1) partner EACD(9), gap margin 50071/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,5,2) partner EACD(9), gap margin 34163/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,5,3) partner ACDE(10), gap margin 11388749/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,4) partner ACDE(10), gap margin 72201511/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,5) partner ACDE(10), gap margin 292675061/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,0) partner EACD(9), gap margin 1310879/393216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,1) partner EACD(9), gap margin 2488141/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,2) partner EACD(9), gap margin 4575431/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,3) partner ACDE(10), gap margin 23144877/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,4) partner ACDE(10), gap margin 146732103/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,5) partner ACDE(10), gap margin 594791253/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,0) partner EACD(9), gap margin 2228383/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,1) partner EACD(9), gap margin 4716365/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,2) partner EACD(9), gap margin 10211527/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,3) partner ACDE(10), gap margin 46657133/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,4) partner ACDE(10), gap margin 295793287/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,5) partner ACDE(10), gap margin 1199023637/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,0) partner EACD(9), gap margin 4063391/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,1) partner EACD(9), gap margin 9172813/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,2) partner EACD(9), gap margin 21483719/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,3) partner ACDE(10), gap margin 93681645/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,4) partner ACDE(10), gap margin 593915655/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,5) partner ACDE(10), gap margin 2407488405/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,0) partner EACD(9), gap margin 7733407/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,1) partner EACD(9), gap margin 18085709/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,2) partner EACD(9), gap margin 44028103/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,3) partner ACDE(10), gap margin 187730669/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,4) partner ACDE(10), gap margin 1190160391/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,5) partner ACDE(10), gap margin 4824417941/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,0) partner EACD(9), gap margin 15073439/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,1) partner EACD(9), gap margin 35911501/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,2) partner EACD(9), gap margin 89116871/25165824
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,3) partner ACDE(10), gap margin 375828717/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,4) partner ACDE(10), gap margin 2382649863/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,5) partner ACDE(10), gap margin 9658277013/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,0) partner EACD(9), gap margin 29753503/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,1) partner EACD(9), gap margin 71563085/25165824
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,2) partner EACD(9), gap margin 179294407/50331648
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,3) partner ACDE(10), gap margin 752024813/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,4) partner ACDE(10), gap margin 4767628807/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,5) partner ACDE(10), gap margin 19325995157/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s11 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 4)
    (hgt : Wins 11 a d c) : Exception 11 a d c := by
  interval_cases a <;> interval_cases d
  · -- (11,1,0) partner ACDE(9), gap margin 180409/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,1) partner ACDE(9), gap margin 419867/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,2) partner ACDE(10), gap margin 1463029/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,3) partner ACDE(10), gap margin 5583263/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,4) partner ACDE(10), gap margin 19138141/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,0) partner EACD(8), gap margin 763/128
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,2,1) partner ACDE(9), gap margin 222963/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,2) partner ACDE(10), gap margin 2932545/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,3) partner ACDE(10), gap margin 14899587/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,4) partner ACDE(10), gap margin 56902665/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,0) partner EACD(8), gap margin 1627/256
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,3,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 7 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (11,3,2) partner ACDE(10), gap margin 5871577/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,3) partner ACDE(10), gap margin 33532235/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,4) partner ACDE(10), gap margin 132431713/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,0) partner EACD(8), gap margin 3355/512
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,4,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 7 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (11,4,2) partner ACDE(10), gap margin 11749641/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,3) partner ACDE(10), gap margin 70797531/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,4) partner ACDE(10), gap margin 283489809/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,0) partner EACD(9), gap margin 4800949/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,5,1) partner EACD(9), gap margin 151397/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,5,2) partner ACDE(10), gap margin 23505769/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,3) partner ACDE(10), gap margin 145328123/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,4) partner ACDE(10), gap margin 585606001/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,0) partner EACD(9), gap margin 7029173/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,6,1) partner EACD(9), gap margin 13419967/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,6,2) partner ACDE(10), gap margin 47018025/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,3) partner ACDE(10), gap margin 294389307/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,4) partner ACDE(10), gap margin 1189838385/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,0) partner EACD(9), gap margin 11485621/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,7,1) partner EACD(9), gap margin 24692159/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,7,2) partner ACDE(10), gap margin 94042537/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,3) partner ACDE(10), gap margin 592511675/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,4) partner ACDE(10), gap margin 2398303153/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,0) partner EACD(9), gap margin 20398517/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,8,1) partner EACD(9), gap margin 47236543/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,8,2) partner ACDE(10), gap margin 188091561/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,3) partner ACDE(10), gap margin 1188756411/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,4) partner ACDE(10), gap margin 4815232689/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,0) partner EACD(9), gap margin 38224309/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,9,1) partner EACD(9), gap margin 92325311/25165824
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,9,2) partner ACDE(10), gap margin 376189609/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,3) partner ACDE(10), gap margin 2381245883/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,4) partner ACDE(10), gap margin 9649091761/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,0) partner EACD(9), gap margin 73875893/25165824
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,10,1) partner EACD(9), gap margin 182502847/50331648
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,10,2) partner ACDE(10), gap margin 752385705/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,3) partner ACDE(10), gap margin 4766224827/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,4) partner ACDE(10), gap margin 19316809905/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,0) partner EACD(9), gap margin 145179061/50331648
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,11,1) partner EACD(9), gap margin 362857919/100663296
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,11,2) partner ACDE(10), gap margin 1504777897/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,3) partner ACDE(10), gap margin 9536182715/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,4) partner ACDE(10), gap margin 38652246193/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s12 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 3)
    (hgt : Wins 12 a d c) : Exception 12 a d c := by
  interval_cases a <;> interval_cases d
  · -- (12,1,0) partner ACDE(9), gap margin 2552155/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,1) partner ACDE(10), gap margin 6173753/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,2) partner ACDE(10), gap margin 17130475/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,3) partner ACDE(10), gap margin 48609857/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,0) partner ACDE(9), gap margin 2158347/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,1) partner ACDE(10), gap margin 9112785/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,2) partner ACDE(10), gap margin 35763123/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,3) partner ACDE(10), gap margin 124138905/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,0) partner ACDE(9), gap margin 1370731/131072
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,1) partner ACDE(10), gap margin 14990849/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,2) partner ACDE(10), gap margin 73028419/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,3) partner ACDE(10), gap margin 275197001/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,0) partner EACD(8), gap margin 20305/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,4,1) partner ACDE(10), gap margin 26746977/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,2) partner ACDE(10), gap margin 147559011/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,3) partner ACDE(10), gap margin 577313193/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,0) partner EACD(9), gap margin 27395119/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,5,1) partner ACDE(10), gap margin 50259233/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,2) partner ACDE(10), gap margin 296620195/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,3) partner ACDE(10), gap margin 1181545577/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,0) partner EACD(9), gap margin 38667311/6291456
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,6,1) partner ACDE(10), gap margin 97283745/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,2) partner ACDE(10), gap margin 594742563/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,3) partner ACDE(10), gap margin 2390010345/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,0) partner EACD(9), gap margin 61211695/12582912
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,7,1) partner ACDE(10), gap margin 191332769/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,2) partner ACDE(10), gap margin 1190987299/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,3) partner ACDE(10), gap margin 4806939881/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,0) partner EACD(9), gap margin 106300463/25165824
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,8,1) partner ACDE(10), gap margin 379430817/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,2) partner ACDE(10), gap margin 2383476771/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,3) partner ACDE(10), gap margin 9640798953/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,0) partner EACD(9), gap margin 196477999/50331648
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,9,1) partner ACDE(10), gap margin 755626913/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,2) partner ACDE(10), gap margin 4768455715/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,3) partner ACDE(10), gap margin 19308517097/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,0) partner EACD(9), gap margin 376833071/100663296
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,10,1) partner ACDE(10), gap margin 1508019105/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,2) partner ACDE(10), gap margin 9538413603/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,3) partner ACDE(10), gap margin 38643953385/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,0) partner EACD(9), gap margin 737543215/201326592
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,11,1) partner ACDE(10), gap margin 3012803489/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,2) partner ACDE(10), gap margin 19078329379/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,3) partner ACDE(10), gap margin 77314825961/268435456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s13 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 2)
    (hgt : Wins 13 a d c) : Exception 13 a d c := by
  interval_cases a <;> interval_cases d
  · -- (13,1,0) partner ACDE(10), gap margin 23153473/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,1,1) partner ACDE(10), gap margin 55341443/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,1,2) partner ACDE(10), gap margin 137786377/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,0) partner ACDE(10), gap margin 29031537/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,1) partner ACDE(10), gap margin 92606739/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,2) partner ACDE(10), gap margin 288844473/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,0) partner ACDE(10), gap margin 40787665/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,1) partner ACDE(10), gap margin 167137331/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,2) partner ACDE(10), gap margin 590960665/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,0) partner ACDE(10), gap margin 64299921/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,1) partner ACDE(10), gap margin 316198515/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,2) partner ACDE(10), gap margin 1195193049/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,0) partner ACDE(10), gap margin 111324433/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,1) partner ACDE(10), gap margin 614320883/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,2) partner ACDE(10), gap margin 2403657817/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,0) partner ACDE(10), gap margin 205373457/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,1) partner ACDE(10), gap margin 1210565619/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,2) partner ACDE(10), gap margin 4820587353/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,0) partner ACDE(10), gap margin 393471505/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,1) partner ACDE(10), gap margin 2403055091/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,2) partner ACDE(10), gap margin 9654446425/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,0) partner ACDE(10), gap margin 769667601/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,1) partner ACDE(10), gap margin 4788034035/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,2) partner ACDE(10), gap margin 19322164569/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,0) partner ACDE(10), gap margin 1522059793/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,1) partner ACDE(10), gap margin 9557991923/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,2) partner ACDE(10), gap margin 38657600857/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,0) partner ACDE(10), gap margin 3026844177/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,1) partner ACDE(10), gap margin 19097907699/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,2) partner ACDE(10), gap margin 77328473433/268435456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,11,0) partner ACDE(10), gap margin 6036412945/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,11,1) partner ACDE(10), gap margin 38177739251/268435456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,11,2) partner ACDE(10), gap margin 154670218585/536870912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s14 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 1)
    (hgt : Wins 14 a d c) : Exception 14 a d c := by
  interval_cases a <;> interval_cases d
  · -- (14,1,0) partner ACDE(10), gap margin 177113011/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,1,1) partner ACDE(10), gap margin 406838681/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,2,0) partner ACDE(10), gap margin 251643603/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,2,1) partner ACDE(10), gap margin 708954873/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,3,0) partner ACDE(10), gap margin 400704787/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,3,1) partner ACDE(10), gap margin 1313187257/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,4,0) partner ACDE(10), gap margin 698827155/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,4,1) partner ACDE(10), gap margin 2521652025/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,5,0) partner ACDE(10), gap margin 1295071891/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,5,1) partner ACDE(10), gap margin 4938581561/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,6,0) partner ACDE(10), gap margin 2487561363/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,6,1) partner ACDE(10), gap margin 9772440633/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,7,0) partner ACDE(10), gap margin 4872540307/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,7,1) partner ACDE(10), gap margin 19440158777/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,8,0) partner ACDE(10), gap margin 9642498195/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,8,1) partner ACDE(10), gap margin 38775595065/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,9,0) partner ACDE(10), gap margin 19182413971/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,9,1) partner ACDE(10), gap margin 77446467641/268435456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,10,0) partner ACDE(10), gap margin 38262245523/268435456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,10,1) partner ACDE(10), gap margin 154788212793/536870912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,11,0) partner ACDE(10), gap margin 76421908627/536870912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,11,1) partner ACDE(10), gap margin 309471703097/1073741824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s15 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 11) (hd : d ≤ 0)
    (hgt : Wins 15 a d c) : Exception 15 a d c := by
  interval_cases a <;> interval_cases d
  · -- (15,1,0) partner ACDE(10), gap margin 1217041081/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,2,0) partner ACDE(10), gap margin 1821273465/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,3,0) partner ACDE(10), gap margin 3029738233/8388608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,4,0) partner ACDE(10), gap margin 5446667769/16777216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,5,0) partner ACDE(10), gap margin 10280526841/33554432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,6,0) partner ACDE(10), gap margin 19948244985/67108864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,7,0) partner ACDE(10), gap margin 39283681273/134217728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,8,0) partner ACDE(10), gap margin 77954553849/268435456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,9,0) partner ACDE(10), gap margin 155296299001/536870912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,10,0) partner ACDE(10), gap margin 309979789305/1073741824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,11,0) partner ACDE(10), gap margin 619346769913/2147483648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 6400000 in
/-- delta = -7 classification: CDEA strictly wins at every partner
iff (s,a,d,c) is one of the 29 exceptions/windows. -/
theorem wins_iff_exception {s a d : ℕ} {c : ℝ} (hs : 7 ≤ s)
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) :
    Wins s a d c ↔ Exception s a d c := by
  constructor
  · intro hgt
    have hbox := box_of_cdea_gt (m := 7) (s := s) (a := a) (d := d) (A := 12)
      (c := c) (by norm_num) hs hc1 hc2 (by norm_num) hgt
    obtain ⟨hslo, hshi, ha1, haA, hd⟩ := hbox
    interval_cases s
    · exact box_s8 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s9 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s10 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s11 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s12 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s13 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s14 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s15 hc1 hc2 ha1 (by omega) (by omega) hgt
  · intro hexc t ht1 ht2
    rcases hexc with ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
    all_goals
      norm_num at ht2
      interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try unfold cdea) <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

#print axioms wins_iff_exception

end CdeaDeltaNegSeven
