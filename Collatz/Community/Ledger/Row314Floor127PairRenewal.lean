import Collatz.Ledger.MixedResiduesMore

/-!
# Renewal merges of the 127-image caller pair

The 127-image callers are `C t = 36658+82944*t` (`Row314Floor127PromotionAudit.caller_chart`).
After 11 shortcut steps the two arms of `C t` are `(y, 9*y-8)` for odd `t` (form 0) and
`(y, 81*y-10)` for even `t` (form 1); form 2 is the label pair `(y, 9*y-1)`.

A transition certificate `(f, r, m, g)` says that on the whole class `y = r + 2^m*q` the pair of
form `f` becomes, after `m` shortcut steps, the pair of form `g` at `T^m y` (an orbit identity).
A merge certificate `(f, r, m)` says that the two arms of form `f` coincide after `m` steps on the
whole class. `Good` is the closure: finitely many transitions in any order, then one merge. Since
transitions can repeat without bound (e.g. the 4-adic strip `(0,1,2,0)` of @kelvinleung's
n-6e62661bd8), `Good` covers infinitely many classes with clocks depending on the input.

`label_odd` / `label_even`: for every shortcut-invariant `P`, `Good` at the 11-step image gives
`P (C t) ↔ P (9*C t-1)` with no price and no rank. The lists are every first-hit word of length
at most 12 of the exact pair automaton between the three forms (257 transitions, 70 merges).
-/

namespace CollatzConjecture.Row314Floor127PairRenewal
open Function

def C (t : ℕ) : ℕ := 36658+82944*t

/-- The three pair forms `(y, K f * y - c f)`. -/
def K (f : ℕ) : ℕ := if f = 1 then 81 else 9
def c (f : ℕ) : ℕ := if f = 0 then 8 else if f = 1 then 10 else 1

theorem c_le_K (f : ℕ) : c f ≤ K f := by
  unfold c K; split_ifs <;> omega

def TransOK (f r m g : ℕ) : Prop :=
  1 ≤ r ∧ 1 ≤ shortcutStep^[m] r ∧
    shortcutStep^[m] (K f*r-c f)=K g*shortcutStep^[m] r-c g ∧
    shortcutSlope m (K f*r-c f)*K f=K g*shortcutSlope m r

def MergeOK (f r m : ℕ) : Prop :=
  1 ≤ r ∧ shortcutStep^[m] r=shortcutStep^[m] (K f*r-c f) ∧
    shortcutSlope m r=K f*shortcutSlope m (K f*r-c f)

instance (f r m g : ℕ) : Decidable (TransOK f r m g) := by unfold TransOK; infer_instance
instance (f r m : ℕ) : Decidable (MergeOK f r m) := by unfold MergeOK; infer_instance

theorem shift {f r q : ℕ} (m : ℕ) (hr : 1 ≤ r) :
    K f*(r+2^m*q)-c f=(K f*r-c f)+2^m*(K f*q) := by
  have h1 : c f ≤ K f*r := (c_le_K f).trans (Nat.le_mul_of_pos_right _ hr)
  rw [Nat.mul_add, Nat.mul_left_comm (K f) (2^m) q]
  exact Nat.sub_add_comm h1

theorem trans_step {f r m g y : ℕ} (ok : TransOK f r m g) (hq : ∃ q, y=r+2^m*q) :
    shortcutStep^[m] (K f*y-c f)=K g*shortcutStep^[m] y-c g := by
  obtain ⟨hr,hA,hb,hs⟩ := ok
  obtain ⟨q,rfl⟩ := hq
  rw [shift m hr, shortcutIterate_add_pow, shortcutIterate_add_pow, hb]
  have e : shortcutSlope m (K f*r-c f)*(K f*q)=K g*(shortcutSlope m r*q) := by
    rw [← Nat.mul_assoc, hs, Nat.mul_assoc]
  rw [e, Nat.mul_add]
  have h1 : c g ≤ K g*shortcutStep^[m] r :=
    (c_le_K g).trans (Nat.le_mul_of_pos_right _ hA)
  exact (Nat.sub_add_comm h1).symm

theorem merge_step {f r m y : ℕ} (ok : MergeOK f r m) (hq : ∃ q, y=r+2^m*q) :
    shortcutStep^[m] y=shortcutStep^[m] (K f*y-c f) := by
  obtain ⟨hr,hb,hs⟩ := ok
  obtain ⟨q,rfl⟩ := hq
  rw [shift m hr, shortcutIterate_add_pow, shortcutIterate_add_pow, hb, hs]
  ring

/-- Transition certificates `(f, r, m, g)`. -/
def transitions : List (ℕ × ℕ × ℕ × ℕ) := [
  (0,1,2,0), (0,8,3,2), (0,10,5,1), (0,26,5,0), (0,46,6,0), (0,6,7,0), (0,70,7,1),
  (0,98,7,2), (0,68,8,0), (0,118,8,0), (0,196,8,1), (0,34,9,2), (0,92,9,2), (0,130,9,2),
  (0,131,9,1), (0,178,9,0), (0,199,9,0), (0,292,9,0), (0,387,9,0), (0,434,9,1), (0,475,9,0),
  (0,60,10,2), (0,195,10,0), (0,204,10,0), (0,315,10,1), (0,391,10,1), (0,402,10,2),
  (0,403,10,2), (0,498,10,0), (0,542,10,2), (0,716,10,1), (0,827,10,0), (0,903,10,0),
  (0,180,11,0), (0,348,11,2), (0,476,11,2), (0,540,11,0), (0,578,11,1), (0,619,11,0),
  (0,723,11,2), (0,802,11,2), (0,819,11,0), (0,844,11,0), (0,882,11,1), (0,1204,11,1),
  (0,1260,11,2), (0,1410,11,2), (0,1470,11,0), (0,1538,11,2), (0,1564,11,1), (0,1602,11,0),
  (0,1659,11,2), (0,1723,11,0), (0,1799,11,0), (0,1842,11,2), (0,1843,11,1), (0,1886,11,2),
  (0,1906,11,0), (0,30,12,2), (0,44,12,1), (0,158,12,0), (0,244,12,2), (0,383,12,0),
  (0,563,12,0), (0,571,12,2), (0,722,12,2), (0,803,12,1), (0,875,12,1), (0,1042,12,2),
  (0,1043,12,1), (0,1596,12,2), (0,1683,12,2), (0,1726,12,0), (0,1751,12,2), (0,1900,12,2),
  (0,1979,12,0), (0,2092,12,0), (0,2204,12,2), (0,2206,12,1), (0,2239,12,0), (0,2332,12,0),
  (0,2846,12,2), (0,2851,12,0), (0,2923,12,0), (0,2962,12,2), (0,2963,12,2), (0,2975,12,0),
  (0,3091,12,0), (0,3266,12,2), (0,3394,12,0), (0,3508,12,0), (0,3571,12,2), (0,3698,12,0),
  (0,3772,12,2), (0,3774,12,1), (0,4027,12,1), (1,95,8,0), (1,15,9,0), (1,106,9,1),
  (1,171,9,0), (1,271,9,1), (1,350,9,0), (1,362,9,0), (1,11,10,1), (1,30,10,0), (1,42,10,0),
  (1,423,10,0), (1,523,10,0), (1,542,10,1), (1,554,10,1), (1,716,10,1), (1,797,10,0),
  (1,943,10,2), (1,975,10,0), (1,79,11,0), (1,477,11,1), (1,551,11,0), (1,746,11,2),
  (1,1103,11,1), (1,1419,11,0), (1,1423,11,2), (1,1501,11,0), (1,1575,11,1), (1,1846,11,0),
  (1,1950,11,0), (1,44,12,1), (1,267,12,2), (1,431,12,2), (1,506,12,0), (1,722,12,2),
  (1,950,12,0), (1,954,12,1), (1,1042,12,2), (1,1079,12,0), (1,1366,12,0), (1,1612,12,1),
  (1,1675,12,0), (1,1902,12,2), (1,2092,12,0), (1,2415,12,2), (1,2907,12,0), (1,2998,12,1),
  (1,3002,12,0), (1,3293,12,0), (1,3359,12,2), (1,3407,12,0), (1,3692,12,0), (1,3723,12,1),
  (1,3879,12,0), (1,3887,12,2), (2,5,3,2), (2,2,4,0), (2,10,4,1), (2,3,5,2), (2,4,5,0),
  (2,17,5,2), (2,20,5,1), (2,6,6,2), (2,23,7,1), (2,51,7,2), (2,65,7,2), (2,75,7,2),
  (2,87,7,0), (2,15,8,2), (2,39,8,0), (2,46,8,1), (2,102,8,2), (2,150,8,2), (2,174,8,0),
  (2,11,9,2), (2,30,9,2), (2,43,9,2), (2,59,9,0), (2,78,9,0), (2,119,9,2), (2,135,9,0),
  (2,257,9,2), (2,315,9,1), (2,371,9,2), (2,391,9,1), (2,22,10,2), (2,86,10,2), (2,118,10,0),
  (2,238,10,2), (2,270,10,0), (2,399,10,2), (2,475,10,2), (2,507,10,0), (2,583,10,0),
  (2,630,10,1), (2,742,10,2), (2,782,10,1), (2,863,10,2), (2,943,10,2), (2,115,11,2),
  (2,267,11,2), (2,367,11,2), (2,635,11,0), (2,798,11,2), (2,875,11,1), (2,950,11,2),
  (2,951,11,1), (2,1014,11,0), (2,1025,11,2), (2,1166,11,0), (2,1195,11,2), (2,1260,11,2),
  (2,1271,11,2), (2,1311,11,2), (2,1659,11,1), (2,1726,11,2), (2,1835,11,2), (2,1855,11,0),
  (2,1886,11,2), (2,1899,11,0), (2,1911,11,2), (2,1975,11,0), (2,1979,11,2), (2,204,12,0),
  (2,230,12,2), (2,347,12,2), (2,431,12,2), (2,534,12,2), (2,575,12,0), (2,734,12,2),
  (2,735,12,1), (2,987,12,2), (2,999,12,2), (2,1131,12,0), (2,1270,12,0), (2,1375,12,2),
  (2,1388,12,0), (2,1750,12,1), (2,1839,12,0), (2,1847,12,2), (2,1902,12,1), (2,2390,12,2),
  (2,2520,12,2), (2,2542,12,2), (2,2622,12,2), (2,2623,12,1), (2,2735,12,2), (2,2783,12,0),
  (2,2959,12,2), (2,2971,12,2), (2,3255,12,0), (2,3318,12,1), (2,3670,12,2), (2,3679,12,2),
  (2,3710,12,0), (2,3798,12,0), (2,3819,12,2), (2,3822,12,2), (2,3887,12,1), (2,3950,12,0),
  (2,3958,12,2), (2,3963,12,0)]

/-- Merge certificates `(f, r, m)`. -/
def merges : List (ℕ × ℕ × ℕ) := [
  (0,930,10), (0,162,11), (0,316,11), (0,1682,11), (0,211,12), (0,1170,12), (0,1374,12),
  (0,2908,12), (0,3195,12), (0,3362,12), (0,3746,12), (0,3900,12), (0,3970,12), (1,687,11),
  (1,1199,12), (2,25,6), (2,73,7), (2,33,8), (2,105,8), (2,147,8), (2,79,9), (2,97,9),
  (2,211,9), (2,294,9), (2,297,9), (2,158,10), (2,385,10), (2,422,10), (2,425,10),
  (2,481,10), (2,499,10), (2,595,10), (2,651,10), (2,975,10), (2,129,11), (2,851,11),
  (2,998,11), (2,1167,11), (2,1190,11), (2,1193,11), (2,1231,11), (2,1243,11), (2,1267,11),
  (2,1302,11), (2,1419,11), (2,1761,11), (2,1950,11), (2,513,12), (2,641,12), (2,719,12),
  (2,879,12), (2,1323,12), (2,1702,12), (2,1705,12), (2,1755,12), (2,1823,12), (2,2334,12),
  (2,2387,12), (2,2462,12), (2,2486,12), (2,2534,12), (2,2838,12), (2,3297,12), (2,3447,12),
  (2,3513,12), (2,3699,12), (2,3727,12), (2,3827,12), (2,3851,12), (2,3979,12)]

theorem transitions_ok : ∀ p ∈ transitions, TransOK p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hall : (transitions.all fun p => decide (TransOK p.1 p.2.1 p.2.2.1 p.2.2.2)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp hall p hp)

theorem merges_ok : ∀ p ∈ merges, MergeOK p.1 p.2.1 p.2.2 := by
  have hall : (merges.all fun p => decide (MergeOK p.1 p.2.1 p.2.2)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp hall p hp)

/-- Finitely many listed transitions in any order (unbounded), then one listed merge. -/
inductive Good : ℕ → ℕ → Prop
  | merge {f y r m : ℕ} : (f,r,m) ∈ merges → (∃ q, y=r+2^m*q) → Good f y
  | trans {f g y r m : ℕ} : (f,r,m,g) ∈ transitions → (∃ q, y=r+2^m*q) →
      Good g (shortcutStep^[m] y) → Good f y

theorem good_meet {f y : ℕ} (h : Good f y) :
    ∃ k, shortcutStep^[k] y=shortcutStep^[k] (K f*y-c f) := by
  induction h with
  | merge mem hq => exact ⟨_, merge_step (merges_ok _ mem) hq⟩
  | @trans f g y r m mem hq _ ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+m, ?_⟩
    rw [iterate_add_apply, iterate_add_apply, trans_step (transitions_ok _ mem) hq]
    exact hk

theorem label {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (a m : ℕ) :
    P a ↔ P (shortcutStep^[m] a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

theorem label_of_meet {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {x y i j : ℕ}
    (e : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
  have hx := label inv x i
  have hy := label inv y j
  rw [e] at hx
  exact hx.trans hy.symm

theorem iter_affine (r s m x : ℕ) (h : 2^m ∣ s) :
    shortcutStep^[m] (r+s*x) = shortcutStep^[m] r + (shortcutSlope m r * (s/2^m)) * x := by
  obtain ⟨d,hd⟩ := h
  rw [hd, mul_assoc, shortcutIterate_add_pow, Nat.mul_div_cancel_left d (by positivity), mul_assoc]

theorem affine_eval (r s m x a b : ℕ) (h : 2^m ∣ s) (ha : shortcutStep^[m] r=a)
    (hb : shortcutSlope m r * (s/2^m)=b) : shortcutStep^[m] (r+s*x)=a+b*x := by
  rw [iter_affine r s m x h, ha, hb]

/-- Odd callers: after 11 steps the arms are `(y, 9*y-8)`. -/
theorem enter_odd (s : ℕ) :
    shortcutStep^[11] (C (1+2*s))=14192+19683*s ∧
      shortcutStep^[11] (9*C (1+2*s)-1)=K 0*(14192+19683*s)-c 0 := by
  have e : shortcutStep^[11] (119602+165888*s)=14192+19683*s :=
    affine_eval 119602 165888 11 s 14192 19683 (by decide) (by decide) (by decide)
  have f : shortcutStep^[11] (1076417+1492992*s)=127720+177147*s :=
    affine_eval 1076417 1492992 11 s 127720 177147 (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [show C (1+2*s)=119602+165888*s by unfold C; ring, e]
  · rw [show 9*C (1+2*s)-1=1076417+1492992*s by unfold C; omega, f]
    show 127720+177147*s = 9*(14192+19683*s)-8; omega

/-- Even callers: after 11 steps the arms are `(y, 81*y-10)`. -/
theorem enter_even (s : ℕ) :
    shortcutStep^[11] (C (2*s))=1450+6561*s ∧
      shortcutStep^[11] (9*C (2*s)-1)=K 1*(1450+6561*s)-c 1 := by
  have e : shortcutStep^[11] (36658+165888*s)=1450+6561*s :=
    affine_eval 36658 165888 11 s 1450 6561 (by decide) (by decide) (by decide)
  have f : shortcutStep^[11] (329921+1492992*s)=117440+531441*s :=
    affine_eval 329921 1492992 11 s 117440 531441 (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [show C (2*s)=36658+165888*s by unfold C; ring, e]
  · rw [show 9*C (2*s)-1=329921+1492992*s by unfold C; omega, f]
    show 117440+531441*s = 81*(1450+6561*s)-10; omega

theorem label_odd {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {s : ℕ}
    (g : Good 0 (14192+19683*s)) : P (C (1+2*s)) ↔ P (9*C (1+2*s)-1) := by
  obtain ⟨e1,e2⟩ := enter_odd s
  obtain ⟨k,hk⟩ := good_meet g
  rw [← e2, ← e1, ← iterate_add_apply, ← iterate_add_apply] at hk
  exact label_of_meet inv hk

theorem label_even {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {s : ℕ}
    (g : Good 1 (1450+6561*s)) : P (C (2*s)) ↔ P (9*C (2*s)-1) := by
  obtain ⟨e1,e2⟩ := enter_even s
  obtain ⟨k,hk⟩ := good_meet g
  rw [← e2, ← e1, ← iterate_add_apply, ← iterate_add_apply] at hk
  exact label_of_meet inv hk

/-- Form 2 is the label pair itself: `Good 2 b` pays `P b ↔ P (9*b-1)` at any `b`. -/
theorem label_q {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {b : ℕ}
    (g : Good 2 b) : P b ↔ P (9*b-1) := by
  obtain ⟨k,hk⟩ := good_meet g
  have e : K 2*b-c 2=9*b-1 := by simp [K, c]
  rw [e] at hk
  exact label_of_meet inv hk

/-- The 4-adic strip of n-6e62661bd8 is the listed transition `(0,1,2,0)`. -/
theorem strip_listed : (0,1,2,0) ∈ transitions := by decide +kernel

#print axioms good_meet
#print axioms label_odd
#print axioms label_even
#print axioms label_q
end CollatzConjecture.Row314Floor127PairRenewal
