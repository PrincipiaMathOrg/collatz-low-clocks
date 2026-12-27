import Mathlib
import Collatz.Community.Ledger.CdeaFiniteExceptionBox

/-!
# delta = -5 CDEA 18-exception classification, c >= 2/3

Exact affine finite-box classification via the landed general
finite-exception box (m = 5, A = 11): a strict CDEA win at every
partner t in [5, min (s+a) (s+d)] reduces to 6 <= s <= 13,
1 <= a <= 10, d <= 13 - s (360 tuples), each discharged by an
exact affine partner gap (one partner, or a two-partner c-split),
except the 18 exception tuples below, whose exact open
c-windows are cut out by their binder partners.  Abstract exact
arithmetic only; no census/instantiation or threshold elimination
claimed (the union of windows is [2/3, 2) intersected with wins).
-/

namespace CdeaDeltaNegFive

open CdeaFiniteExceptionBox

/-- CDEA strictly exceeds ACDE/DEAC/EACD at every partner t. -/
def Wins (s a d : ℕ) (c : ℝ) : Prop :=
  ∀ t : ℕ, 5 ≤ t → t ≤ min (s + a) (s + d) →
    cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 5)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) c
      > acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 5))
          ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 5)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 5))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 5)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 5))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c

/-- The 18 exception tuples with exact open c-windows. -/
def Exception (s a d : ℕ) (c : ℝ) : Prop :=
  (s = 6 ∧ a = 1 ∧ d = 1 ∧ 1688 / 1215 < c ∧ c < 9182 / 3645)
  ∨ (s = 6 ∧ a = 1 ∧ d = 2 ∧ 3376 / 4617 < c ∧ c < 1064 / 729)
  ∨ (s = 6 ∧ a = 1 ∧ d = 3 ∧ 6752 / 15795 < c ∧ c < 560 / 729)
  ∨ (s = 6 ∧ a = 2 ∧ d = 1 ∧ 857 / 601 < c ∧ c < 9182 / 3645)
  ∨ (s = 6 ∧ a = 2 ∧ d = 2 ∧ 3428 / 4591 < c ∧ c < 21766 / 14337)
  ∨ (s = 6 ∧ a = 2 ∧ d = 3 ∧ 6856 / 15743 < c ∧ c < 47906 / 52731)
  ∨ (s = 6 ∧ a = 3 ∧ d = 2 ∧ 4452 / 4079 < c ∧ c < 153334 / 99873)
  ∨ (s = 6 ∧ a = 3 ∧ d = 3 ∧ 8904 / 14719 < c ∧ c < 346034 / 363771)
  ∨ (s = 6 ∧ a = 4 ∧ d = 4 ∧ 5672 / 8769 < c ∧ c < 592298 / 864351)
  ∨ (s = 7 ∧ a = 1 ∧ d = 1 ∧ 14068 / 11881 < c ∧ c < 3386 / 2187)
  ∨ (s = 7 ∧ a = 1 ∧ d = 2 ∧ 28136 / 43445 < c ∧ c < 101158 / 102789)
  ∨ (s = 7 ∧ a = 1 ∧ d = 3 ∧ 56272 / 145939 < c ∧ c < 241682 / 343359)
  ∨ (s = 7 ∧ a = 2 ∧ d = 1 ∧ 15092 / 11369 < c ∧ c < 3386 / 2187)
  ∨ (s = 7 ∧ a = 2 ∧ d = 2 ∧ 30184 / 42421 < c ∧ c < 101158 / 102789)
  ∨ (s = 7 ∧ a = 2 ∧ d = 3 ∧ 5488 / 13081 < c ∧ c < 241682 / 343359)
  ∨ (s = 7 ∧ a = 3 ∧ d = 2 ∧ 11820 / 13261 < c ∧ c < 101158 / 102789)
  ∨ (s = 7 ∧ a = 3 ∧ d = 3 ∧ 4728 / 9241 < c ∧ c < 241682 / 343359)
  ∨ (s = 8 ∧ a = 2 ∧ d = 2 ∧ 202696 / 304827 < c ∧ c < 476074 / 690363)

set_option maxHeartbeats 1600000 in
private theorem box_s6 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 10) (hd : d ≤ 7)
    (hgt : Wins 6 a d c) : Exception 6 a d c := by
  interval_cases a <;> interval_cases d
  · -- (6,1,0) partner DEAC(5), gap margin 179/64
    exfalso
    have h := (hgt 5 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (6,1,1)
    have h1 := (hgt 5 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩
  · -- exception (6,1,2)
    have h1 := (hgt 5 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)
  · -- exception (6,1,3)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))
  · -- (6,1,4) partner ACDE(7), gap margin 5155/512
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,1,5) partner ACDE(7), gap margin 29993/1024
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,1,6) partner ACDE(7), gap margin 119035/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,1,7) partner ACDE(7), gap margin 415217/4096
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,2,0) partner EACD(6), gap margin 3/2
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- exception (6,2,1)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))
  · -- exception (6,2,2)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))
  · -- exception (6,2,3)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))
  · -- (6,2,4) partner ACDE(7), gap margin 1779/512
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,2,5) partner ACDE(8), gap margin 58875/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,2,6) partner ACDE(8), gap margin 294897/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,2,7) partner ACDE(8), gap margin 1121235/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,3,0) partner EACD(6), gap margin 7/4
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,3,1) partner DEAC(6), gap margin 167/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (6,3,2)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))
  · -- exception (6,3,3)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))
  · -- (6,3,4) partner ACDE(7), gap margin 91/512
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,3,5) partner ACDE(8), gap margin 52123/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,3,6) partner ACDE(8), gap margin 281393/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,3,7) partner ACDE(8), gap margin 1094227/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,4,0) partner EACD(6), gap margin 2585/1536
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,4,1) partner EACD(7), gap margin 743/512
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,4,2) partner EACD(7), gap margin 899/1024
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,4,3) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 6 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 7 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (6,4,4)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))
  · -- (6,4,5) partner ACDE(8), gap margin 48747/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,4,6) partner ACDE(8), gap margin 274641/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,4,7) partner ACDE(8), gap margin 1080723/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,5,0) partner EACD(6), gap margin 4633/3072
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,5,1) partner EACD(7), gap margin 3725/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,5,2) partner EACD(7), gap margin 20269/12288
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,5,3) partner EACD(7), gap margin 34295/24576
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,5,4) partner EACD(7), gap margin 49861/49152
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,5,5) partner ACDE(8), gap margin 47059/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,5,6) partner ACDE(8), gap margin 271265/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,5,7) partner ACDE(8), gap margin 1073971/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,6,0) partner EACD(6), gap margin 8729/6144
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,6,1) partner EACD(7), gap margin 7821/4096
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,6,2) partner EACD(7), gap margin 48941/24576
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,6,3) partner EACD(7), gap margin 103927/49152
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,6,4) partner EACD(7), gap margin 225989/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,6,5) partner ACDE(8), gap margin 46215/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,6,6) partner ACDE(8), gap margin 269577/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,6,7) partner ACDE(8), gap margin 1070595/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,7,0) partner EACD(6), gap margin 16921/12288
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,7,1) partner EACD(7), gap margin 16013/8192
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,7,2) partner EACD(7), gap margin 106285/49152
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,7,3) partner EACD(7), gap margin 243191/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,7,4) partner EACD(7), gap margin 578245/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,7,5) partner ACDE(8), gap margin 45793/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,7,6) partner ACDE(8), gap margin 268733/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,7,7) partner ACDE(8), gap margin 1068907/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,8,0) partner EACD(6), gap margin 33305/24576
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,8,1) partner EACD(7), gap margin 32397/16384
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,8,2) partner EACD(7), gap margin 220973/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,8,3) partner EACD(7), gap margin 521719/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,8,4) partner EACD(7), gap margin 1282757/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,8,5) partner ACDE(8), gap margin 22791/1024
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,8,6) partner ACDE(8), gap margin 268311/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,8,7) partner ACDE(8), gap margin 1068063/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,9,0) partner EACD(6), gap margin 66073/49152
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,9,1) partner EACD(7), gap margin 65165/32768
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,9,2) partner EACD(7), gap margin 450349/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,9,3) partner EACD(7), gap margin 1078775/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,9,4) partner EACD(7), gap margin 2691781/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,9,5) partner ACDE(8), gap margin 90953/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,9,6) partner ACDE(8), gap margin 67025/1024
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,9,7) partner ACDE(8), gap margin 1067641/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,10,0) partner EACD(6), gap margin 131609/98304
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,10,1) partner EACD(7), gap margin 130701/65536
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,10,2) partner EACD(7), gap margin 909101/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,10,3) partner EACD(7), gap margin 2192887/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,10,4) partner EACD(7), gap margin 5509829/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (6,10,5) partner ACDE(8), gap margin 181695/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,10,6) partner ACDE(8), gap margin 535989/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (6,10,7) partner ACDE(8), gap margin 533715/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s7 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 10) (hd : d ≤ 6)
    (hgt : Wins 7 a d c) : Exception 7 a d c := by
  interval_cases a <;> interval_cases d
  · -- (7,1,0) partner DEAC(6), gap margin 857/256
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (7,1,1)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))
  · -- exception (7,1,2)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))
  · -- exception (7,1,3)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))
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
  · -- (7,2,0) partner DEAC(6), gap margin 1369/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (7,2,1)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))
  · -- exception (7,2,2)
    have h1 := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))
  · -- exception (7,2,3)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))
  · -- (7,2,4) partner ACDE(8), gap margin 74253/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,5) partner ACDE(8), gap margin 443751/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,2,6) partner ACDE(8), gap margin 1773237/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,0) partner EACD(6), gap margin 43/16
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,3,1) partner EACD(6), gap margin 5/512
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- exception (7,3,2)
    have h1 := (hgt 7 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))
  · -- exception (7,3,3)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))
  · -- (7,3,4) partner ACDE(8), gap margin 164995/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,5) partner ACDE(8), gap margin 979529/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,3,6) partner ACDE(8), gap margin 3907675/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,0) partner EACD(7), gap margin 45/16
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,4,1) partner EACD(7), gap margin 2261/1024
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,4,2) partner EACD(7), gap margin 2665/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,4,3) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 7 (by norm_num) (by norm_num)).2.2
      unfold cdea eacd at h
      norm_num at h
      linarith
    · have h := (hgt 7 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (7,4,4) partner ACDE(8), gap margin 346479/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,5) partner ACDE(8), gap margin 2051085/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,4,6) partner ACDE(8), gap margin 8176551/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,0) partner EACD(7), gap margin 9995/4096
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,1) partner EACD(7), gap margin 57611/24576
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,2) partner EACD(7), gap margin 108145/49152
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,3) partner EACD(7), gap margin 195059/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,5,4) partner ACDE(8), gap margin 709447/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,5) partner ACDE(8), gap margin 4194197/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,5,6) partner ACDE(8), gap margin 16714303/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,0) partner EACD(7), gap margin 18187/8192
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,1) partner EACD(7), gap margin 114955/49152
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,2) partner EACD(7), gap margin 247409/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,3) partner EACD(7), gap margin 547315/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,6,4) partner ACDE(8), gap margin 1435383/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,5) partner ACDE(8), gap margin 8480421/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,6,6) partner ACDE(8), gap margin 33789807/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,0) partner EACD(7), gap margin 34571/16384
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,1) partner EACD(7), gap margin 229643/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,2) partner EACD(7), gap margin 525937/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,3) partner EACD(7), gap margin 1251827/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,7,4) partner ACDE(8), gap margin 2887255/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,5) partner ACDE(8), gap margin 17052869/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,7,6) partner ACDE(8), gap margin 67940815/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,0) partner EACD(7), gap margin 67339/32768
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,1) partner EACD(7), gap margin 459019/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,2) partner EACD(7), gap margin 1082993/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,3) partner EACD(7), gap margin 2660851/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,8,4) partner ACDE(8), gap margin 5790999/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,5) partner ACDE(8), gap margin 34197765/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,8,6) partner ACDE(8), gap margin 136242831/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,0) partner EACD(7), gap margin 132875/65536
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,1) partner EACD(7), gap margin 917771/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,2) partner EACD(7), gap margin 2197105/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,3) partner EACD(7), gap margin 5478899/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,9,4) partner ACDE(8), gap margin 11598487/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,5) partner ACDE(8), gap margin 68487557/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,9,6) partner ACDE(8), gap margin 272846863/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,10,0) partner EACD(7), gap margin 263947/131072
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,1) partner EACD(7), gap margin 1835275/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,2) partner EACD(7), gap margin 4425329/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,3) partner EACD(7), gap margin 11114995/3145728
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (7,10,4) partner ACDE(8), gap margin 23213463/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,10,5) partner ACDE(8), gap margin 137067141/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (7,10,6) partner ACDE(8), gap margin 546054927/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s8 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 10) (hd : d ≤ 5)
    (hgt : Wins 8 a d c) : Exception 8 a d c := by
  interval_cases a <;> interval_cases d
  · -- (8,1,0) partner DEAC(6), gap margin 3901/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (8,1,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 5 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 7 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (8,1,2) partner ACDE(7), gap margin 451/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,1,3) partner ACDE(8), gap margin 45371/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,1,4) partner ACDE(8), gap margin 267889/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,1,5) partner ACDE(8), gap margin 1067219/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,0) partner EACD(6), gap margin 121/32
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,2,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 5 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 7 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (8,2,2)
    have h2 := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ( ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))
  · -- (8,2,3) partner ACDE(8), gap margin 136113/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,4) partner ACDE(8), gap margin 803667/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,2,5) partner ACDE(8), gap margin 3201657/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,0) partner EACD(6), gap margin 265/64
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,3,1) partner EACD(6), gap margin 55/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,3,2) split at c = 3 / 4
    exfalso
    by_cases hcle : c ≤ (3 / 4 : ℝ)
    · have h := (hgt 7 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 7 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (8,3,3) partner ACDE(8), gap margin 317597/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,4) partner ACDE(8), gap margin 1875223/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,3,5) partner ACDE(8), gap margin 7470533/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,0) partner EACD(7), gap margin 98279/24576
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,4,1) partner EACD(7), gap margin 163237/49152
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,4,2) partner EACD(7), gap margin 8075/4096
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,4,3) partner ACDE(8), gap margin 680565/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,4) partner ACDE(8), gap margin 4018335/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,4,5) partner ACDE(8), gap margin 16008285/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,0) partner EACD(7), gap margin 155623/49152
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,1) partner EACD(7), gap margin 302501/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,2) partner EACD(7), gap margin 578767/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,5,3) partner ACDE(8), gap margin 1406501/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,4) partner ACDE(8), gap margin 8304559/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,5,5) partner ACDE(8), gap margin 33083789/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,0) partner EACD(7), gap margin 270311/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,1) partner EACD(7), gap margin 581029/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,2) partner EACD(7), gap margin 1283279/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,6,3) partner ACDE(8), gap margin 2858373/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,4) partner ACDE(8), gap margin 16877007/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,6,5) partner ACDE(8), gap margin 67234797/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,0) partner EACD(7), gap margin 499687/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,1) partner EACD(7), gap margin 1138085/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,2) partner EACD(7), gap margin 2692303/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,7,3) partner ACDE(8), gap margin 5762117/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,4) partner ACDE(8), gap margin 34021903/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,7,5) partner ACDE(8), gap margin 135536813/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,0) partner EACD(7), gap margin 958439/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,1) partner EACD(7), gap margin 2252197/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,2) partner EACD(7), gap margin 5510351/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,8,3) partner ACDE(8), gap margin 11569605/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,4) partner ACDE(8), gap margin 68311695/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,8,5) partner ACDE(8), gap margin 272140845/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,0) partner EACD(7), gap margin 1875943/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,1) partner EACD(7), gap margin 4480421/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,2) partner EACD(7), gap margin 11146447/3145728
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,9,3) partner ACDE(8), gap margin 23184581/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,4) partner ACDE(8), gap margin 136891279/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,9,5) partner ACDE(8), gap margin 545348909/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,0) partner EACD(7), gap margin 3710951/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,1) partner EACD(7), gap margin 8936869/3145728
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,2) partner EACD(7), gap margin 22418639/6291456
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (8,10,3) partner ACDE(8), gap margin 46414533/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,4) partner ACDE(8), gap margin 274050447/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (8,10,5) partner ACDE(8), gap margin 1091765037/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s9 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 10) (hd : d ≤ 4)
    (hgt : Wins 9 a d c) : Exception 9 a d c := by
  interval_cases a <;> interval_cases d
  · -- (9,1,0) partner ACDE(7), gap margin 22321/2048
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,1) partner ACDE(7), gap margin 51203/4096
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,2) partner ACDE(8), gap margin 171661/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,3) partner ACDE(8), gap margin 638567/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,1,4) partner ACDE(8), gap margin 2162869/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,0) partner EACD(6), gap margin 763/128
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,2,1) partner ACDE(7), gap margin 38427/8192
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,2) partner ACDE(8), gap margin 353145/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,3) partner ACDE(8), gap margin 1710123/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,4) partner ACDE(8), gap margin 6431745/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,0) partner EACD(6), gap margin 1627/256
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,3,1) partner ACDE(7), gap margin 12875/16384
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,2) partner ACDE(8), gap margin 716113/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,3) partner ACDE(8), gap margin 3853235/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,4) partner ACDE(8), gap margin 14969497/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,0) partner EACD(7), gap margin 552653/98304
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,4,1) partner EACD(7), gap margin 921607/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,4,2) partner ACDE(8), gap margin 1442049/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,3) partner ACDE(8), gap margin 8139459/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,4) partner ACDE(8), gap margin 32045001/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,0) partner EACD(7), gap margin 831181/196608
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,5,1) partner EACD(7), gap margin 1626119/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,5,2) partner ACDE(8), gap margin 2893921/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,3) partner ACDE(8), gap margin 16711907/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,4) partner ACDE(8), gap margin 66196009/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,0) partner EACD(7), gap margin 1388237/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,1) partner EACD(7), gap margin 3035143/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,2) partner ACDE(8), gap margin 5797665/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,3) partner ACDE(8), gap margin 33856803/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,4) partner ACDE(8), gap margin 134498025/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,0) partner EACD(7), gap margin 2502349/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,1) partner EACD(7), gap margin 5853191/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,2) partner ACDE(8), gap margin 11605153/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,3) partner ACDE(8), gap margin 68146595/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,4) partner ACDE(8), gap margin 271102057/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,0) partner EACD(7), gap margin 4730573/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,1) partner EACD(7), gap margin 11489287/3145728
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,2) partner ACDE(8), gap margin 23220129/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,3) partner ACDE(8), gap margin 136726179/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,4) partner ACDE(8), gap margin 544310121/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,0) partner EACD(7), gap margin 9187021/3145728
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,1) partner EACD(7), gap margin 22761479/6291456
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,2) partner ACDE(8), gap margin 46450081/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,3) partner ACDE(8), gap margin 273885347/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,4) partner ACDE(8), gap margin 1090726249/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,0) partner EACD(7), gap margin 18099917/6291456
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,1) partner EACD(7), gap margin 45305863/12582912
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,2) partner ACDE(8), gap margin 92909985/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,3) partner ACDE(8), gap margin 548203683/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,4) partner ACDE(8), gap margin 2183558505/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s10 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 10) (hd : d ≤ 3)
    (hgt : Wins 10 a d c) : Exception 10 a d c := by
  interval_cases a <;> interval_cases d
  · -- (10,1,0) partner ACDE(7), gap margin 292675/8192
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,1) partner ACDE(8), gap margin 704177/16384
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,2) partner ACDE(8), gap margin 1939795/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,3) partner ACDE(8), gap margin 5473913/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,0) partner ACDE(7), gap margin 267123/16384
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,1) partner ACDE(8), gap margin 1067145/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,2) partner ACDE(8), gap margin 4082907/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,3) partner ACDE(8), gap margin 14011665/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,0) partner EACD(6), gap margin 9937/1024
    exfalso
    have h := (hgt 6 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,3,1) partner ACDE(8), gap margin 1793081/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,2) partner ACDE(8), gap margin 8369131/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,3) partner ACDE(8), gap margin 31087169/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,0) partner EACD(7), gap margin 3151607/393216
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,4,1) partner ACDE(8), gap margin 3244953/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,2) partner ACDE(8), gap margin 16941579/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,3) partner ACDE(8), gap margin 65238177/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,0) partner EACD(7), gap margin 4560631/786432
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,5,1) partner ACDE(8), gap margin 6148697/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,2) partner ACDE(8), gap margin 34086475/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,3) partner ACDE(8), gap margin 133540193/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,0) partner EACD(7), gap margin 7378679/1572864
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,1) partner ACDE(8), gap margin 11956185/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,2) partner ACDE(8), gap margin 68376267/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,3) partner ACDE(8), gap margin 270144225/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,0) partner EACD(7), gap margin 13014775/3145728
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,1) partner ACDE(8), gap margin 23571161/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,2) partner ACDE(8), gap margin 136955851/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,3) partner ACDE(8), gap margin 543352289/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,0) partner EACD(7), gap margin 24286967/6291456
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,1) partner ACDE(8), gap margin 46801113/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,2) partner ACDE(8), gap margin 274115019/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,3) partner ACDE(8), gap margin 1089768417/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,0) partner EACD(7), gap margin 46831351/12582912
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,1) partner ACDE(8), gap margin 93261017/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,2) partner ACDE(8), gap margin 548433355/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,3) partner ACDE(8), gap margin 2182600673/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,0) partner EACD(7), gap margin 91920119/25165824
    exfalso
    have h := (hgt 7 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,1) partner ACDE(8), gap margin 186180825/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,2) partner ACDE(8), gap margin 1097070027/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,3) partner ACDE(8), gap margin 4368265185/33554432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s11 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 10) (hd : d ≤ 2)
    (hgt : Wins 11 a d c) : Exception 11 a d c := by
  interval_cases a <;> interval_cases d
  · -- (11,1,0) partner ACDE(8), gap margin 2609017/32768
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,1) partner ACDE(8), gap margin 6221867/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,2) partner ACDE(8), gap margin 15455233/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,0) partner ACDE(8), gap margin 3334953/65536
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,1) partner ACDE(8), gap margin 10508091/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,2) partner ACDE(8), gap margin 32530737/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,0) partner ACDE(8), gap margin 4786825/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,1) partner ACDE(8), gap margin 19080539/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,2) partner ACDE(8), gap margin 66681745/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,0) partner ACDE(8), gap margin 7690569/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,1) partner ACDE(8), gap margin 36225435/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,2) partner ACDE(8), gap margin 134983761/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,0) partner ACDE(8), gap margin 13498057/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,1) partner ACDE(8), gap margin 70515227/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,2) partner ACDE(8), gap margin 271587793/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,0) partner ACDE(8), gap margin 25113033/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,1) partner ACDE(8), gap margin 139094811/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,2) partner ACDE(8), gap margin 544795857/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,0) partner ACDE(8), gap margin 48342985/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,1) partner ACDE(8), gap margin 276253979/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,2) partner ACDE(8), gap margin 1091211985/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,0) partner ACDE(8), gap margin 94802889/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,1) partner ACDE(8), gap margin 550572315/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,2) partner ACDE(8), gap margin 2184044241/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,0) partner ACDE(8), gap margin 187722697/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,1) partner ACDE(8), gap margin 1099208987/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,2) partner ACDE(8), gap margin 4369708753/33554432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,0) partner ACDE(8), gap margin 373562313/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,1) partner ACDE(8), gap margin 2196482331/33554432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,2) partner ACDE(8), gap margin 8741037777/67108864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s12 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 10) (hd : d ≤ 1)
    (hgt : Wins 12 a d c) : Exception 12 a d c := by
  interval_cases a <;> interval_cases d
  · -- (12,1,0) partner ACDE(8), gap margin 19824859/131072
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,1) partner ACDE(8), gap margin 45495569/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,0) partner ACDE(8), gap margin 28397307/262144
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,1) partner ACDE(8), gap margin 79646577/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,0) partner ACDE(8), gap margin 45542203/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,1) partner ACDE(8), gap margin 147948593/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,0) partner ACDE(8), gap margin 79831995/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,1) partner ACDE(8), gap margin 284552625/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,0) partner ACDE(8), gap margin 148411579/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,1) partner ACDE(8), gap margin 557760689/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,0) partner ACDE(8), gap margin 285570747/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,1) partner ACDE(8), gap margin 1104176817/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,0) partner ACDE(8), gap margin 559889083/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,1) partner ACDE(8), gap margin 2197009073/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,0) partner ACDE(8), gap margin 1108525755/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,1) partner ACDE(8), gap margin 4382673585/33554432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,0) partner ACDE(8), gap margin 2205799099/33554432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,1) partner ACDE(8), gap margin 8754002609/67108864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,0) partner ACDE(8), gap margin 4400345787/67108864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,1) partner ACDE(8), gap margin 17496660657/134217728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s13 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 10) (hd : d ≤ 0)
    (hgt : Wins 13 a d c) : Exception 13 a d c := by
  interval_cases a <;> interval_cases d
  · -- (13,1,0) partner ACDE(8), gap margin 135809329/524288
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,0) partner ACDE(8), gap margin 204111345/1048576
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,0) partner ACDE(8), gap margin 340715377/2097152
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,0) partner ACDE(8), gap margin 613923441/4194304
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,0) partner ACDE(8), gap margin 1160339569/8388608
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,0) partner ACDE(8), gap margin 2253171825/16777216
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,0) partner ACDE(8), gap margin 4438836337/33554432
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,0) partner ACDE(8), gap margin 8810165361/67108864
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,0) partner ACDE(8), gap margin 17552823409/134217728
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,0) partner ACDE(8), gap margin 35038139505/268435456
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
/-- delta = -5 classification: CDEA strictly wins at every partner
iff (s,a,d,c) is one of the 18 exceptions/windows. -/
theorem wins_iff_exception {s a d : ℕ} {c : ℝ} (hs : 5 ≤ s)
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) :
    Wins s a d c ↔ Exception s a d c := by
  constructor
  · intro hgt
    have hbox := box_of_cdea_gt (m := 5) (s := s) (a := a) (d := d) (A := 11)
      (c := c) (by norm_num) hs hc1 hc2 (by norm_num) hgt
    obtain ⟨hslo, hshi, ha1, haA, hd⟩ := hbox
    interval_cases s
    · exact box_s6 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s7 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s8 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s9 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s10 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s11 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s12 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s13 hc1 hc2 ha1 (by omega) (by omega) hgt
  · intro hexc t ht1 ht2
    rcases hexc with ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
    all_goals
      norm_num at ht2
      interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try unfold cdea) <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

#print axioms wins_iff_exception

end CdeaDeltaNegFive
