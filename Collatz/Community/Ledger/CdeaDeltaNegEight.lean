import Mathlib
import Collatz.Community.Ledger.CdeaFiniteExceptionBox

/-!
# delta = -8 CDEA 35-exception classification, c >= 2/3

Exact affine finite-box classification via the landed general
finite-exception box (m = 8, A = 13): a strict CDEA win at every
partner t in [8, min (s+a) (s+d)] reduces to 9 <= s <= 16,
1 <= a <= 12, d <= 16 - s (432 tuples), each discharged by an
exact affine partner gap (one partner, or a two-partner c-split),
except the 35 exception tuples below, whose exact open
c-windows are cut out by their binder partners.  Abstract exact
arithmetic only; no census/instantiation or threshold elimination
claimed (the union of windows is [2/3, 2) intersected with wins).
-/

namespace CdeaDeltaNegEight

open CdeaFiniteExceptionBox

/-- CDEA strictly exceeds ACDE/DEAC/EACD at every partner t. -/
def Wins (s a d : ℕ) (c : ℝ) : Prop :=
  ∀ t : ℕ, 8 ≤ t → t ≤ min (s + a) (s + d) →
    cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 8)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) c
      > acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 8))
          ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 8)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 8))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - 8)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - 8))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c

/-- The 35 exception tuples with exact open c-windows. -/
def Exception (s a d : ℕ) (c : ℝ) : Prop :=
  (s = 9 ∧ a = 1 ∧ d = 1 ∧ 10088 / 6561 < c ∧ c < 53474 / 19683)
  ∨ (s = 9 ∧ a = 1 ∧ d = 2 ∧ 100880 / 124659 < c ∧ c < 153368 / 98415)
  ∨ (s = 9 ∧ a = 1 ∧ d = 3 ∧ 3104 / 6561 < c ∧ c < 16144 / 19683)
  ∨ (s = 9 ∧ a = 2 ∧ d = 1 ∧ 10088 / 6561 < c ∧ c < 53474 / 19683)
  ∨ (s = 9 ∧ a = 2 ∧ d = 2 ∧ 100880 / 124659 < c ∧ c < 626594 / 387099)
  ∨ (s = 9 ∧ a = 2 ∧ d = 3 ∧ 3104 / 6561 < c ∧ c < 195898 / 203391)
  ∨ (s = 9 ∧ a = 3 ∧ d = 1 ∧ 10088 / 6561 < c ∧ c < 53474 / 19683)
  ∨ (s = 9 ∧ a = 3 ∧ d = 2 ∧ 100880 / 124659 < c ∧ c < 4412402 / 2696571)
  ∨ (s = 9 ∧ a = 3 ∧ d = 3 ∧ 3104 / 6561 < c ∧ c < 9887686 / 9821817)
  ∨ (s = 9 ∧ a = 3 ∧ d = 4 ∧ 403520 / 1384371 < c ∧ c < 3280574 / 4704237)
  ∨ (s = 9 ∧ a = 4 ∧ d = 1 ∧ 2441 / 1417 < c ∧ c < 53474 / 19683)
  ∨ (s = 9 ∧ a = 4 ∧ d = 2 ∧ 107404 / 121397 < c ∧ c < 3159214 / 1922373)
  ∨ (s = 9 ∧ a = 4 ∧ d = 3 ∧ 214808 / 419941 < c ∧ c < 7145114 / 6974343)
  ∨ (s = 9 ∧ a = 4 ∧ d = 4 ∧ 429616 / 1371323 < c ∧ c < 16770286 / 23337477)
  ∨ (s = 9 ∧ a = 5 ∧ d = 2 ∧ 140172 / 105013 < c ∧ c < 19608122 / 11908215)
  ∨ (s = 9 ∧ a = 5 ∧ d = 3 ∧ 280344 / 387173 < c ∧ c < 6361522 / 6160779)
  ∨ (s = 9 ∧ a = 5 ∧ d = 4 ∧ 560688 / 1305787 < c ∧ c < 105004538 / 144177975)
  ∨ (s = 10 ∧ a = 1 ∧ d = 1 ∧ 135872 / 107163 < c ∧ c < 1266310 / 767637)
  ∨ (s = 10 ∧ a = 1 ∧ d = 2 ∧ 271744 / 391473 < c ∧ c < 2886914 / 2775303)
  ∨ (s = 10 ∧ a = 1 ∧ d = 3 ∧ 543488 / 1314387 < c ∧ c < 6836710 / 9270693)
  ∨ (s = 10 ∧ a = 2 ∧ d = 1 ∧ 135872 / 107163 < c ∧ c < 1266310 / 767637)
  ∨ (s = 10 ∧ a = 2 ∧ d = 2 ∧ 271744 / 391473 < c ∧ c < 2886914 / 2775303)
  ∨ (s = 10 ∧ a = 2 ∧ d = 3 ∧ 543488 / 1314387 < c ∧ c < 6836710 / 9270693)
  ∨ (s = 10 ∧ a = 3 ∧ d = 1 ∧ 414140 / 318227 < c ∧ c < 1266310 / 767637)
  ∨ (s = 10 ∧ a = 3 ∧ d = 2 ∧ 165656 / 233579 < c ∧ c < 2886914 / 2775303)
  ∨ (s = 10 ∧ a = 3 ∧ d = 3 ∧ 1656560 / 3930113 < c ∧ c < 6836710 / 9270693)
  ∨ (s = 10 ∧ a = 4 ∧ d = 1 ∧ 446908 / 301843 < c ∧ c < 1266310 / 767637)
  ∨ (s = 10 ∧ a = 4 ∧ d = 2 ∧ 127688 / 162161 < c ∧ c < 2886914 / 2775303)
  ∨ (s = 10 ∧ a = 4 ∧ d = 3 ∧ 1787632 / 3864577 < c ∧ c < 6836710 / 9270693)
  ∨ (s = 10 ∧ a = 5 ∧ d = 2 ∧ 359076 / 347807 < c ∧ c < 2886914 / 2775303)
  ∨ (s = 10 ∧ a = 5 ∧ d = 3 ∧ 718152 / 1227055 < c ∧ c < 6836710 / 9270693)
  ∨ (s = 11 ∧ a = 1 ∧ d = 2 ∧ 5344064 / 8430885 < c ∧ c < 13082930 / 18836631)
  ∨ (s = 11 ∧ a = 2 ∧ d = 2 ∧ 5370160 / 8417837 < c ∧ c < 13476590 / 18639801)
  ∨ (s = 11 ∧ a = 3 ∧ d = 2 ∧ 5501232 / 8352301 < c ∧ c < 95123450 / 130084947)
  ∨ (s = 11 ∧ a = 4 ∧ d = 2 ∧ 5868056 / 8168889 < c ∧ c < 13634054 / 18561069)

set_option maxHeartbeats 1600000 in
private theorem box_s9 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 12) (hd : d ≤ 7)
    (hgt : Wins 9 a d c) : Exception 9 a d c := by
  interval_cases a <;> interval_cases d
  · -- (9,1,0) partner DEAC(8), gap margin 6049/512
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (9,1,1)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩
  · -- exception (9,1,2)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)
  · -- exception (9,1,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))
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
  · -- (9,1,7) partner ACDE(10), gap margin 11055211/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,0) partner DEAC(8), gap margin 6049/1024
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (9,2,1)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))
  · -- exception (9,2,2)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))
  · -- exception (9,2,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))
  · -- (9,2,4) partner ACDE(10), gap margin 18849/4096
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,5) partner ACDE(11), gap margin 1472889/16384
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,6) partner ACDE(11), gap margin 7728747/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,2,7) partner ACDE(11), gap margin 29806401/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,0) partner DEAC(8), gap margin 6049/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (9,3,1)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))
  · -- exception (9,3,2)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))
  · -- exception (9,3,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))
  · -- exception (9,3,4)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))
  · -- (9,3,5) partner ACDE(11), gap margin 1271129/16384
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,6) partner ACDE(11), gap margin 7325227/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,3,7) partner ACDE(11), gap margin 28999361/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,0) partner EACD(9), gap margin 15/8
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- exception (9,4,1)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))
  · -- exception (9,4,2)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))
  · -- exception (9,4,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))
  · -- exception (9,4,4)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))
  · -- (9,4,5) partner ACDE(11), gap margin 1170249/16384
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,6) partner ACDE(11), gap margin 7123467/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,4,7) partner ACDE(11), gap margin 28595841/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,0) partner EACD(9), gap margin 31/16
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,5,1) partner DEAC(9), gap margin 12061/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (9,5,2)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))
  · -- exception (9,5,3)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))
  · -- exception (9,5,4)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))
  · -- (9,5,5) partner ACDE(11), gap margin 1119809/16384
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,6) partner ACDE(11), gap margin 7022587/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,5,7) partner ACDE(11), gap margin 28394081/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,0) partner EACD(9), gap margin 83683/49152
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,1) partner EACD(10), gap margin 28957/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,2) partner EACD(10), gap margin 239167/196608
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,3) partner EACD(10), gap margin 152717/393216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,6,4) split at c = 3 / 4
    exfalso
    by_cases hcle : c ≤ (3 / 4 : ℝ)
    · have h := (hgt 10 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 10 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (9,6,5) partner ACDE(11), gap margin 1094589/16384
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,6) partner ACDE(11), gap margin 6972147/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,6,7) partner ACDE(11), gap margin 28293201/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,0) partner EACD(9), gap margin 149219/98304
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,1) partner EACD(10), gap margin 123487/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,2) partner EACD(10), gap margin 697919/393216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,3) partner EACD(10), gap margin 1266829/786432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,4) partner EACD(10), gap margin 2146631/1572864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,7,5) partner ACDE(11), gap margin 1081979/16384
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,6) partner ACDE(11), gap margin 6946927/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,7,7) partner ACDE(11), gap margin 28242761/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,0) partner EACD(9), gap margin 280291/196608
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,1) partner EACD(10), gap margin 254559/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,2) partner EACD(10), gap margin 1615423/786432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,3) partner EACD(10), gap margin 3495053/1572864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,4) partner EACD(10), gap margin 7782727/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,8,5) partner ACDE(11), gap margin 537837/8192
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,6) partner ACDE(11), gap margin 6934317/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,8,7) partner ACDE(11), gap margin 28217541/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,0) partner EACD(9), gap margin 542435/393216
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,1) partner EACD(10), gap margin 516703/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,2) partner EACD(10), gap margin 3450431/1572864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,3) partner EACD(10), gap margin 7951501/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,4) partner EACD(10), gap margin 19054919/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,9,5) partner ACDE(11), gap margin 2145043/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,6) partner ACDE(11), gap margin 1732003/8192
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,9,7) partner ACDE(11), gap margin 28204931/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,0) partner EACD(9), gap margin 1066723/786432
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,1) partner EACD(10), gap margin 1040991/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,2) partner EACD(10), gap margin 7120447/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,3) partner EACD(10), gap margin 16864397/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,4) partner EACD(10), gap margin 41599303/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,10,5) partner ACDE(11), gap margin 4283781/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,6) partner ACDE(11), gap margin 13849719/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,10,7) partner ACDE(11), gap margin 14099313/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,0) partner EACD(9), gap margin 2115299/1572864
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,1) partner EACD(10), gap margin 2089567/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,2) partner EACD(10), gap margin 14460479/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,3) partner EACD(10), gap margin 34690189/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,4) partner EACD(10), gap margin 86688071/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,11,5) partner ACDE(11), gap margin 8561257/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,6) partner ACDE(11), gap margin 27693133/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,11,7) partner ACDE(11), gap margin 56390947/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,12,0) partner EACD(9), gap margin 4212451/3145728
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,12,1) partner EACD(10), gap margin 4186719/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,12,2) partner EACD(10), gap margin 29140543/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,12,3) partner EACD(10), gap margin 70341773/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,12,4) partner EACD(10), gap margin 176865607/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (9,12,5) partner ACDE(11), gap margin 17116209/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,12,6) partner ACDE(11), gap margin 55379961/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (9,12,7) partner ACDE(11), gap margin 112775589/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s10 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 12) (hd : d ≤ 6)
    (hgt : Wins 10 a d c) : Exception 10 a d c := by
  interval_cases a <;> interval_cases d
  · -- (10,1,0) partner DEAC(8), gap margin 29733/2048
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (10,1,1)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))
  · -- exception (10,1,2)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))
  · -- exception (10,1,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))
  · -- (10,1,4) partner ACDE(11), gap margin 350995/8192
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,5) partner ACDE(11), gap margin 2296313/16384
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,1,6) partner ACDE(11), gap margin 9375595/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,0) partner DEAC(8), gap margin 29733/4096
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (10,2,1)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))
  · -- exception (10,2,2)
    have h1 := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))
  · -- exception (10,2,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))
  · -- (10,2,4) partner ACDE(11), gap margin 1771359/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,5) partner ACDE(11), gap margin 11514333/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,2,6) partner ACDE(11), gap margin 46943511/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,0) partner DEAC(9), gap margin 32995/8192
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (10,3,1)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))
  · -- exception (10,3,2)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))
  · -- exception (10,3,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))))
  · -- (10,3,4) partner ACDE(11), gap margin 3910097/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,5) partner ACDE(11), gap margin 25357747/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,3,6) partner ACDE(11), gap margin 103328153/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,0) partner DEAC(9), gap margin 49379/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- exception (10,4,1)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))))
  · -- exception (10,4,2)
    have h1 := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))))))
  · -- exception (10,4,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))))))
  · -- (10,4,4) partner ACDE(11), gap margin 8187573/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,5) partner ACDE(11), gap margin 53044575/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,4,6) partner ACDE(11), gap margin 216097437/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,0) partner EACD(9), gap margin 187/64
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,5,1) partner EACD(9), gap margin 13783/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- exception (10,5,2)
    have h1 := (hgt 10 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))))))))
  · -- exception (10,5,3)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))))))))
  · -- (10,5,4) partner ACDE(11), gap margin 16742525/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,5) partner ACDE(11), gap margin 108418231/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,5,6) partner ACDE(11), gap margin 441636005/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,0) partner EACD(10), gap margin 187049/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,1) partner EACD(10), gap margin 961193/393216
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,2) partner EACD(10), gap margin 1439083/786432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,3) partner EACD(10), gap margin 1428257/1572864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,6,4) partner ACDE(11), gap margin 33852429/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,5) partner ACDE(11), gap margin 219165543/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,6,6) partner ACDE(11), gap margin 892713141/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,0) partner EACD(10), gap margin 318121/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,1) partner EACD(10), gap margin 1878697/786432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,2) partner EACD(10), gap margin 3667307/1572864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,3) partner EACD(10), gap margin 7064353/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,7,4) partner ACDE(11), gap margin 68072237/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,5) partner ACDE(11), gap margin 440660167/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,7,6) partner ACDE(11), gap margin 1794867413/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,0) partner EACD(10), gap margin 580265/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,1) partner EACD(10), gap margin 3713705/1572864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,2) partner EACD(10), gap margin 8123755/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,3) partner EACD(10), gap margin 18336545/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,8,4) partner ACDE(11), gap margin 136511853/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,5) partner ACDE(11), gap margin 883649415/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,8,6) partner ACDE(11), gap margin 3599175957/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,0) partner EACD(10), gap margin 1104553/524288
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,1) partner EACD(10), gap margin 7383721/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,2) partner EACD(10), gap margin 17036651/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,3) partner EACD(10), gap margin 40880929/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,9,4) partner ACDE(11), gap margin 273391085/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,5) partner ACDE(11), gap margin 1769627911/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,9,6) partner ACDE(11), gap margin 7207793045/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,0) partner EACD(10), gap margin 2153129/1048576
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,1) partner EACD(10), gap margin 14723753/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,2) partner EACD(10), gap margin 34862443/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,3) partner EACD(10), gap margin 85969697/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,10,4) partner ACDE(11), gap margin 547149549/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,5) partner ACDE(11), gap margin 3541584903/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,10,6) partner ACDE(11), gap margin 14425027221/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,0) partner EACD(10), gap margin 4250281/2097152
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,1) partner EACD(10), gap margin 29403817/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,2) partner EACD(10), gap margin 70514027/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,3) partner EACD(10), gap margin 176147233/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,11,4) partner ACDE(11), gap margin 1094666477/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,5) partner ACDE(11), gap margin 7085498887/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,11,6) partner ACDE(11), gap margin 28859495573/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,12,0) partner EACD(10), gap margin 8444585/4194304
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,12,1) partner EACD(10), gap margin 58763945/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,12,2) partner EACD(10), gap margin 141817195/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,12,3) partner EACD(10), gap margin 356502305/100663296
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (10,12,4) partner ACDE(11), gap margin 2189700333/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,12,5) partner ACDE(11), gap margin 14173326855/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (10,12,6) partner ACDE(11), gap margin 57728432277/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s11 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 12) (hd : d ≤ 5)
    (hgt : Wins 11 a d c) : Exception 11 a d c := by
  interval_cases a <;> interval_cases d
  · -- (11,1,0) partner DEAC(8), gap margin 110323/8192
    exfalso
    have h := (hgt 8 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (11,1,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 10 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (11,1,2)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))))))))))
  · -- (11,1,3) partner ACDE(11), gap margin 1069369/32768
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,4) partner ACDE(11), gap margin 6921707/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,1,5) partner ACDE(11), gap margin 28192321/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,0) partner DEAC(9), gap margin 116847/16384
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (11,2,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 10 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (11,2,2)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))))))))))
  · -- (11,2,3) partner ACDE(11), gap margin 3208107/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,4) partner ACDE(11), gap margin 20765121/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,2,5) partner ACDE(11), gap margin 84576963/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,0) partner DEAC(9), gap margin 149615/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (11,3,1) split at c = 7 / 6
    exfalso
    by_cases hcle : c ≤ (7 / 6 : ℝ)
    · have h := (hgt 9 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 10 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (11,3,2)
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by linarith, by linarith⟩)))))))))))))))))))))))))))))))))
  · -- (11,3,3) partner ACDE(11), gap margin 7485583/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,4) partner ACDE(11), gap margin 48451949/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,3,5) partner ACDE(11), gap margin 197346247/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,0) partner EACD(9), gap margin 553/128
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,4,1) split at c = 4 / 3
    exfalso
    by_cases hcle : c ≤ (4 / 3 : ℝ)
    · have h := (hgt 10 (by norm_num) (by norm_num)).2.2
      unfold cdea eacd at h
      norm_num at h
      linarith
    · have h := (hgt 9 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- exception (11,4,2)
    have h1 := (hgt 10 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h1
    norm_num at h1
    have h2 := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h2
    norm_num at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ( ⟨rfl, rfl, rfl, by linarith, by linarith⟩))))))))))))))))))))))))))))))))))
  · -- (11,4,3) partner ACDE(11), gap margin 16040535/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,4) partner ACDE(11), gap margin 103825605/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,4,5) partner ACDE(11), gap margin 422884815/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,0) partner EACD(10), gap margin 563/128
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,5,1) partner EACD(9), gap margin 41669/32768
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,5,2) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 10 (by norm_num) (by norm_num)).2.2
      unfold cdea eacd at h
      norm_num at h
      linarith
    · have h := (hgt 10 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (11,5,3) partner ACDE(11), gap margin 33150439/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,4) partner ACDE(11), gap margin 214572917/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,5,5) partner ACDE(11), gap margin 873961951/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,0) partner EACD(10), gap margin 3035101/786432
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,6,1) partner EACD(10), gap margin 5271527/1572864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,6,2) partner EACD(10), gap margin 8147029/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,6,3) partner ACDE(11), gap margin 67370247/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,4) partner ACDE(11), gap margin 436067541/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,6,5) partner ACDE(11), gap margin 1776116223/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,0) partner EACD(10), gap margin 4870109/1572864
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,7,1) partner EACD(10), gap margin 9727975/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,7,2) partner EACD(10), gap margin 19419221/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,7,3) partner ACDE(11), gap margin 135809863/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,4) partner ACDE(11), gap margin 879056789/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,7,5) partner ACDE(11), gap margin 3580424767/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,0) partner EACD(10), gap margin 8540125/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,8,1) partner EACD(10), gap margin 18640871/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,8,2) partner EACD(10), gap margin 41963605/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,8,3) partner ACDE(11), gap margin 272689095/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,4) partner ACDE(11), gap margin 1765035285/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,8,5) partner ACDE(11), gap margin 7189041855/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,0) partner EACD(10), gap margin 15880157/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,9,1) partner EACD(10), gap margin 36466663/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,9,2) partner EACD(10), gap margin 87052373/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,9,3) partner ACDE(11), gap margin 546447559/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,4) partner ACDE(11), gap margin 3536992277/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,9,5) partner ACDE(11), gap margin 14406276031/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,0) partner EACD(10), gap margin 30560221/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,10,1) partner EACD(10), gap margin 72118247/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,10,2) partner EACD(10), gap margin 177229909/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,10,3) partner ACDE(11), gap margin 1093964487/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,4) partner ACDE(11), gap margin 7080906261/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,10,5) partner ACDE(11), gap margin 28840744383/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,0) partner EACD(10), gap margin 59920349/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,11,1) partner EACD(10), gap margin 143421415/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,11,2) partner EACD(10), gap margin 357584981/100663296
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,11,3) partner ACDE(11), gap margin 2188998343/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,4) partner ACDE(11), gap margin 14168734229/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,11,5) partner ACDE(11), gap margin 57709681087/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,12,0) partner EACD(10), gap margin 118640605/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,12,1) partner EACD(10), gap margin 286027751/100663296
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,12,2) partner EACD(10), gap margin 718295125/201326592
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (11,12,3) partner ACDE(11), gap margin 4379066055/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,12,4) partner ACDE(11), gap margin 28344390165/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (11,12,5) partner ACDE(11), gap margin 115447554495/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s12 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 12) (hd : d ≤ 4)
    (hgt : Wins 12 a d c) : Exception 12 a d c := by
  interval_cases a <;> interval_cases d
  · -- (12,1,0) partner ACDE(10), gap margin 524843/16384
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,1) partner ACDE(10), gap margin 1226833/32768
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,2) partner ACDE(11), gap margin 4323551/65536
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,3) partner ACDE(11), gap margin 16618717/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,1,4) partner ACDE(11), gap margin 57152279/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,0) partner DEAC(9), gap margin 443609/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.1
    unfold cdea deac at h
    norm_num at h
    linarith
  · -- (12,2,1) partner ACDE(10), gap margin 570585/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,2) partner ACDE(11), gap margin 8601027/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,3) partner ACDE(11), gap margin 44305545/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,2,4) partner ACDE(11), gap margin 169921563/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,0) partner EACD(9), gap margin 1627/256
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,3,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 10 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (12,3,2) partner ACDE(11), gap margin 17155979/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,3) partner ACDE(11), gap margin 99679201/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,3,4) partner ACDE(11), gap margin 395460131/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,0) partner EACD(9), gap margin 3355/512
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,4,1) split at c = 1
    exfalso
    by_cases hcle : c ≤ (1 : ℝ)
    · have h := (hgt 8 (by norm_num) (by norm_num)).2.1
      unfold cdea deac at h
      norm_num at h
      linarith
    · have h := (hgt 10 (by norm_num) (by norm_num)).1
      unfold cdea acde at h
      norm_num at h
      linarith
  · -- (12,4,2) partner ACDE(11), gap margin 34265883/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,3) partner ACDE(11), gap margin 210426513/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,4,4) partner ACDE(11), gap margin 846537267/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,0) partner EACD(10), gap margin 3401/512
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,5,1) partner EACD(9), gap margin 126511/65536
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,5,2) partner ACDE(11), gap margin 68485691/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,3) partner ACDE(11), gap margin 431921137/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,5,4) partner ACDE(11), gap margin 1748691539/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,0) partner EACD(10), gap margin 16715551/3145728
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,6,1) partner EACD(10), gap margin 29142845/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,6,2) partner ACDE(11), gap margin 136925307/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,3) partner ACDE(11), gap margin 874910385/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,6,4) partner ACDE(11), gap margin 3553000083/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,0) partner EACD(10), gap margin 25628447/6291456
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,7,1) partner EACD(10), gap margin 51687229/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,7,2) partner ACDE(11), gap margin 273804539/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,3) partner ACDE(11), gap margin 1760888881/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,7,4) partner ACDE(11), gap margin 7161617171/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,0) partner EACD(10), gap margin 43454239/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,8,1) partner EACD(10), gap margin 96775997/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,8,2) partner ACDE(11), gap margin 547563003/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,3) partner ACDE(11), gap margin 3532845873/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,8,4) partner ACDE(11), gap margin 14378851347/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,0) partner EACD(10), gap margin 79105823/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,9,1) partner EACD(10), gap margin 186953533/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,9,2) partner ACDE(11), gap margin 1095079931/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,3) partner ACDE(11), gap margin 7076759857/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,9,4) partner ACDE(11), gap margin 28813319699/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,0) partner EACD(10), gap margin 150408991/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,10,1) partner EACD(10), gap margin 367308605/100663296
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,10,2) partner ACDE(11), gap margin 2190113787/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,3) partner ACDE(11), gap margin 14164587825/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,10,4) partner ACDE(11), gap margin 57682256403/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,0) partner EACD(10), gap margin 293015327/100663296
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,11,1) partner EACD(10), gap margin 728018749/201326592
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,11,2) partner ACDE(11), gap margin 4380181499/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,3) partner ACDE(11), gap margin 28340243761/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,11,4) partner ACDE(11), gap margin 115420129811/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,12,0) partner EACD(10), gap margin 578227999/201326592
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,12,1) partner EACD(10), gap margin 1449439037/402653184
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (12,12,2) partner ACDE(11), gap margin 8760316923/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,12,3) partner ACDE(11), gap margin 56691555633/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (12,12,4) partner ACDE(11), gap margin 230895876627/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s13 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 12) (hd : d ≤ 3)
    (hgt : Wins 13 a d c) : Exception 13 a d c := by
  interval_cases a <;> interval_cases d
  · -- (13,1,0) partner ACDE(10), gap margin 7590929/65536
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,1,1) partner ACDE(11), gap margin 18390187/131072
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,1,2) partner ACDE(11), gap margin 51129281/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,1,3) partner ACDE(11), gap margin 145305283/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,0) partner ACDE(10), gap margin 6278433/131072
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,1) partner ACDE(11), gap margin 26945139/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,2) partner ACDE(11), gap margin 106502937/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,2,3) partner ACDE(11), gap margin 370843851/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,0) partner ACDE(10), gap margin 3653441/262144
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,1) partner ACDE(11), gap margin 44055043/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,2) partner ACDE(11), gap margin 217250249/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,3,3) partner ACDE(11), gap margin 821920987/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,0) partner EACD(9), gap margin 20305/2048
    exfalso
    have h := (hgt 9 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,4,1) partner ACDE(11), gap margin 78274851/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,2) partner ACDE(11), gap margin 438744873/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,4,3) partner ACDE(11), gap margin 1724075259/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,0) partner EACD(10), gap margin 20507/2048
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,5,1) partner ACDE(11), gap margin 146714467/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,2) partner ACDE(11), gap margin 881734121/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,5,3) partner ACDE(11), gap margin 3528383803/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,0) partner EACD(10), gap margin 93809293/12582912
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,6,1) partner ACDE(11), gap margin 283593699/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,2) partner ACDE(11), gap margin 1767712617/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,6,3) partner ACDE(11), gap margin 7137000891/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,0) partner EACD(10), gap margin 138898061/25165824
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,7,1) partner ACDE(11), gap margin 557352163/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,2) partner ACDE(11), gap margin 3539669609/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,7,3) partner ACDE(11), gap margin 14354235067/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,0) partner EACD(10), gap margin 229075597/50331648
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,8,1) partner ACDE(11), gap margin 1104869091/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,2) partner ACDE(11), gap margin 7083583593/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,8,3) partner ACDE(11), gap margin 28788703419/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,0) partner EACD(10), gap margin 409430669/100663296
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,9,1) partner ACDE(11), gap margin 2199902947/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,2) partner ACDE(11), gap margin 14171411561/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,9,3) partner ACDE(11), gap margin 57657640123/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,0) partner EACD(10), gap margin 770140813/201326592
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,10,1) partner ACDE(11), gap margin 4389970659/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,2) partner ACDE(11), gap margin 28347067497/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,10,3) partner ACDE(11), gap margin 115395513531/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,11,0) partner EACD(10), gap margin 1491561101/402653184
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,11,1) partner ACDE(11), gap margin 8770106083/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,11,2) partner ACDE(11), gap margin 56698379369/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,11,3) partner ACDE(11), gap margin 230871260347/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,12,0) partner EACD(10), gap margin 2934401677/805306368
    exfalso
    have h := (hgt 10 (by norm_num) (by norm_num)).2.2
    unfold cdea eacd at h
    norm_num at h
    linarith
  · -- (13,12,1) partner ACDE(11), gap margin 17530376931/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,12,2) partner ACDE(11), gap margin 113401003113/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (13,12,3) partner ACDE(11), gap margin 461822753979/1073741824
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s14 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 12) (hd : d ≤ 2)
    (hgt : Wins 14 a d c) : Exception 14 a d c := by
  interval_cases a <;> interval_cases d
  · -- (14,1,0) partner ACDE(11), gap margin 69198275/262144
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,1,1) partner ACDE(11), gap margin 165500041/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,1,2) partner ACDE(11), gap margin 412310555/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,2,0) partner ACDE(11), gap margin 86308179/524288
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,2,1) partner ACDE(11), gap margin 276247353/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,2,2) partner ACDE(11), gap margin 863387691/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,3,0) partner ACDE(11), gap margin 120527987/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,3,1) partner ACDE(11), gap margin 497741977/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,3,2) partner ACDE(11), gap margin 1765541963/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,4,0) partner ACDE(11), gap margin 188967603/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,4,1) partner ACDE(11), gap margin 940731225/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,4,2) partner ACDE(11), gap margin 3569850507/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,5,0) partner ACDE(11), gap margin 325846835/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,5,1) partner ACDE(11), gap margin 1826709721/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,5,2) partner ACDE(11), gap margin 7178467595/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,6,0) partner ACDE(11), gap margin 599605299/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,6,1) partner ACDE(11), gap margin 3598666713/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,6,2) partner ACDE(11), gap margin 14395701771/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,7,0) partner ACDE(11), gap margin 1147122227/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,7,1) partner ACDE(11), gap margin 7142580697/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,7,2) partner ACDE(11), gap margin 28830170123/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,8,0) partner ACDE(11), gap margin 2242156083/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,8,1) partner ACDE(11), gap margin 14230408665/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,8,2) partner ACDE(11), gap margin 57699106827/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,9,0) partner ACDE(11), gap margin 4432223795/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,9,1) partner ACDE(11), gap margin 28406064601/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,9,2) partner ACDE(11), gap margin 115436980235/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,10,0) partner ACDE(11), gap margin 8812359219/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,10,1) partner ACDE(11), gap margin 56757376473/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,10,2) partner ACDE(11), gap margin 230912727051/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,11,0) partner ACDE(11), gap margin 17572630067/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,11,1) partner ACDE(11), gap margin 113460000217/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,11,2) partner ACDE(11), gap margin 461864220683/1073741824
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,12,0) partner ACDE(11), gap margin 35093171763/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,12,1) partner ACDE(11), gap margin 226865247705/1073741824
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (14,12,2) partner ACDE(11), gap margin 923767207947/2147483648
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s15 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 12) (hd : d ≤ 1)
    (hgt : Wins 15 a d c) : Exception 15 a d c := by
  interval_cases a <;> interval_cases d
  · -- (15,1,0) partner ACDE(11), gap margin 530290457/1048576
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,1,1) partner ACDE(11), gap margin 1218418891/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,2,0) partner ACDE(11), gap margin 751785081/2097152
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,2,1) partner ACDE(11), gap margin 2120573163/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,3,0) partner ACDE(11), gap margin 1194774329/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,3,1) partner ACDE(11), gap margin 3924881707/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,4,0) partner ACDE(11), gap margin 2080752825/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,4,1) partner ACDE(11), gap margin 7533498795/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,5,0) partner ACDE(11), gap margin 3852709817/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,5,1) partner ACDE(11), gap margin 14750732971/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,6,0) partner ACDE(11), gap margin 7396623801/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,6,1) partner ACDE(11), gap margin 29185201323/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,7,0) partner ACDE(11), gap margin 14484451769/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,7,1) partner ACDE(11), gap margin 58054138027/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,8,0) partner ACDE(11), gap margin 28660107705/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,8,1) partner ACDE(11), gap margin 115792011435/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,9,0) partner ACDE(11), gap margin 57011419577/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,9,1) partner ACDE(11), gap margin 231267758251/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,10,0) partner ACDE(11), gap margin 113714043321/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,10,1) partner ACDE(11), gap margin 462219251883/1073741824
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,11,0) partner ACDE(11), gap margin 227119290809/1073741824
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,11,1) partner ACDE(11), gap margin 924122239147/2147483648
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,12,0) partner ACDE(11), gap margin 453929785785/2147483648
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (15,12,1) partner ACDE(11), gap margin 1847928213675/4294967296
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 1600000 in
private theorem box_s16 {a d : ℕ} {c : ℝ} (hc1 : 2 / 3 ≤ c) (hc2 : c < 2)
    (ha1 : 1 ≤ a) (haA : a ≤ 12) (hd : d ≤ 0)
    (hgt : Wins 16 a d c) : Exception 16 a d c := by
  interval_cases a <;> interval_cases d
  · -- (16,1,0) partner ACDE(11), gap margin 3646928939/4194304
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,2,0) partner ACDE(11), gap margin 5451237483/8388608
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,3,0) partner ACDE(11), gap margin 9059854571/16777216
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,4,0) partner ACDE(11), gap margin 16277088747/33554432
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,5,0) partner ACDE(11), gap margin 30711557099/67108864
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,6,0) partner ACDE(11), gap margin 59580493803/134217728
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,7,0) partner ACDE(11), gap margin 117318367211/268435456
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,8,0) partner ACDE(11), gap margin 232794114027/536870912
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,9,0) partner ACDE(11), gap margin 463745607659/1073741824
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,10,0) partner ACDE(11), gap margin 925648594923/2147483648
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,11,0) partner ACDE(11), gap margin 1849454569451/4294967296
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith
  · -- (16,12,0) partner ACDE(11), gap margin 3697066518507/8589934592
    exfalso
    have h := (hgt 11 (by norm_num) (by norm_num)).1
    unfold cdea acde at h
    norm_num at h
    linarith

set_option maxHeartbeats 6400000 in
/-- delta = -8 classification: CDEA strictly wins at every partner
iff (s,a,d,c) is one of the 35 exceptions/windows. -/
theorem wins_iff_exception {s a d : ℕ} {c : ℝ} (hs : 8 ≤ s)
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) :
    Wins s a d c ↔ Exception s a d c := by
  constructor
  · intro hgt
    have hbox := box_of_cdea_gt (m := 8) (s := s) (a := a) (d := d) (A := 13)
      (c := c) (by norm_num) hs hc1 hc2 (by norm_num) hgt
    obtain ⟨hslo, hshi, ha1, haA, hd⟩ := hbox
    interval_cases s
    · exact box_s9 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s10 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s11 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s12 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s13 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s14 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s15 hc1 hc2 ha1 (by omega) (by omega) hgt
    · exact box_s16 hc1 hc2 ha1 (by omega) (by omega) hgt
  · intro hexc t ht1 ht2
    rcases hexc with ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
    all_goals
      norm_num at ht2
      interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try unfold cdea) <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

#print axioms wins_iff_exception

end CdeaDeltaNegEight
