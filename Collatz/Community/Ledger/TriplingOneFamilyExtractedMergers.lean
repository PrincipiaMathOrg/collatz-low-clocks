import Collatz.Ledger.BasinDensityBridge

/-!
Exact, unconditional mergers for arithmetic subfamilies of profile (2;1,4).
The map and ReachesOne predicate below are the project's canonical declarations.
The only argument on the generic predicate P is ordinary shortcut invariance.
-/

namespace CollatzConjecture.Q214AffineMergers

open Function

theorem invariant_iterate {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (e n : Nat) :
    P n ↔ P (shortcutStep^[e] n) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simpa only [Function.iterate_succ_apply'] using ih.trans (hP (shortcutStep^[e] n))

theorem invariant_of_sameTimeMerge {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {e n m : Nat}
    (merge : shortcutStep^[e] n = shortcutStep^[e] m) : P n ↔ P m := by
  have hn := invariant_iterate hP e n
  have hm := invariant_iterate hP e m
  rw [merge] at hn
  exact hn.trans hm.symm

/-- Two small closed arithmetic identities extend the merger to a full ray. -/
theorem sameTimeMerge_ray (e b t : Nat) (hb : 0 < b)
    (base : shortcutStep^[e] b = shortcutStep^[e] (9 * b - 1))
    (slope : shortcutSlope e b = 9 * shortcutSlope e (9 * b - 1)) :
    shortcutStep^[e] (b + 2 ^ e * t) =
      shortcutStep^[e] (9 * (b + 2 ^ e * t) - 1) := by
  have hp : 1 ≤ 9 * b := by omega
  have hdistrib : 9 * (b + 2 ^ e * t) = 9 * b + 2 ^ e * (9 * t) := by ring
  have he : 9 * (b + 2 ^ e * t) - 1 =
      (9 * b - 1) + 2 ^ e * (9 * t) := by omega
  rw [he, shortcutIterate_add_pow, shortcutIterate_add_pow, base, slope]
  ring

theorem invariant_ray {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (e b t : Nat) (hb : 0 < b)
    (base : shortcutStep^[e] b = shortcutStep^[e] (9 * b - 1))
    (slope : shortcutSlope e b = 9 * shortcutSlope e (9 * b - 1)) :
    P (b + 2 ^ e * t) ↔ P (9 * (b + 2 ^ e * t) - 1) :=
  invariant_of_sameTimeMerge hP (sameTimeMerge_ray e b t hb base slope)

theorem reachesOne_invariant (n : Nat) :
    ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n, reachesOne_iff_shortcut (shortcutStep n)]
  constructor
  · rintro ⟨k, h⟩
    cases k with
    | zero =>
      have hn : n = 1 := h
      subst n
      exact ⟨1, by norm_num [shortcutStep]⟩
    | succ k =>
      exact ⟨k, by simpa only [Function.iterate_succ_apply] using h⟩
  · rintro ⟨k, h⟩
    exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using h⟩

#print axioms sameTimeMerge_ray
#print axioms invariant_ray
#print axioms reachesOne_invariant


/-- Fixed-time whole-ray identity; original certificate row 9021, gate 73. -/
theorem merge_k2775_mod4096 (t : Nat) :
    shortcutStep^[16] (10 + 144 * (2775 + 4096 * t)) = shortcutStep^[16] (9 * (10 + 144 * (2775 + 4096 * t)) - 1) := by
  have hn : (10 + 144 * (2775 + 4096 * t)) = 6394 + 2 ^ 16 * (6 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 16 6394 (6 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k2775_mod4096 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (2775 + 4096 * t)) ↔ P (9 * (10 + 144 * (2775 + 4096 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k2775_mod4096 t)

theorem q_mod_k2775_mod4096 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 4096 = 2775) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 2775 + 4096 * (k / 4096) := by omega
  simpa only [← hd] using q_k2775_mod4096 hP (k / 4096)

theorem reachesOne_k2775_mod4096 (t : Nat) :
    ReachesOne (10 + 144 * (2775 + 4096 * t)) ↔ ReachesOne (9 * (10 + 144 * (2775 + 4096 * t)) - 1) :=
  q_k2775_mod4096 reachesOne_invariant t

#print axioms merge_k2775_mod4096
#print axioms q_mod_k2775_mod4096
#print axioms reachesOne_k2775_mod4096

/-- Fixed-time whole-ray identity; original certificate row 10014, gate 20. -/
theorem merge_k9016_mod16384 (t : Nat) :
    shortcutStep^[18] (10 + 144 * (9016 + 16384 * t)) = shortcutStep^[18] (9 * (10 + 144 * (9016 + 16384 * t)) - 1) := by
  have hn : (10 + 144 * (9016 + 16384 * t)) = 249738 + 2 ^ 18 * (4 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 18 249738 (4 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k9016_mod16384 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (9016 + 16384 * t)) ↔ P (9 * (10 + 144 * (9016 + 16384 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k9016_mod16384 t)

theorem q_mod_k9016_mod16384 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 16384 = 9016) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 9016 + 16384 * (k / 16384) := by omega
  simpa only [← hd] using q_k9016_mod16384 hP (k / 16384)

theorem reachesOne_k9016_mod16384 (t : Nat) :
    ReachesOne (10 + 144 * (9016 + 16384 * t)) ↔ ReachesOne (9 * (10 + 144 * (9016 + 16384 * t)) - 1) :=
  q_k9016_mod16384 reachesOne_invariant t

#print axioms merge_k9016_mod16384
#print axioms q_mod_k9016_mod16384
#print axioms reachesOne_k9016_mod16384

/-- Fixed-time whole-ray identity; original certificate row 1686, gate 35. -/
theorem merge_k44407_mod65536 (t : Nat) :
    shortcutStep^[20] (10 + 144 * (44407 + 65536 * t)) = shortcutStep^[20] (9 * (10 + 144 * (44407 + 65536 * t)) - 1) := by
  have hn : (10 + 144 * (44407 + 65536 * t)) = 103162 + 2 ^ 20 * (6 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 20 103162 (6 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k44407_mod65536 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (44407 + 65536 * t)) ↔ P (9 * (10 + 144 * (44407 + 65536 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k44407_mod65536 t)

theorem q_mod_k44407_mod65536 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 65536 = 44407) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 44407 + 65536 * (k / 65536) := by omega
  simpa only [← hd] using q_k44407_mod65536 hP (k / 65536)

theorem reachesOne_k44407_mod65536 (t : Nat) :
    ReachesOne (10 + 144 * (44407 + 65536 * t)) ↔ ReachesOne (9 * (10 + 144 * (44407 + 65536 * t)) - 1) :=
  q_k44407_mod65536 reachesOne_invariant t

#print axioms merge_k44407_mod65536
#print axioms q_mod_k44407_mod65536
#print axioms reachesOne_k44407_mod65536

/-- Fixed-time whole-ray identity; original certificate row 4665, gate 29. -/
theorem merge_k16952_mod65536 (t : Nat) :
    shortcutStep^[20] (10 + 144 * (16952 + 65536 * t)) = shortcutStep^[20] (9 * (10 + 144 * (16952 + 65536 * t)) - 1) := by
  have hn : (10 + 144 * (16952 + 65536 * t)) = 343946 + 2 ^ 20 * (2 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 20 343946 (2 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k16952_mod65536 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (16952 + 65536 * t)) ↔ P (9 * (10 + 144 * (16952 + 65536 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k16952_mod65536 t)

theorem q_mod_k16952_mod65536 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 65536 = 16952) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 16952 + 65536 * (k / 65536) := by omega
  simpa only [← hd] using q_k16952_mod65536 hP (k / 65536)

theorem reachesOne_k16952_mod65536 (t : Nat) :
    ReachesOne (10 + 144 * (16952 + 65536 * t)) ↔ ReachesOne (9 * (10 + 144 * (16952 + 65536 * t)) - 1) :=
  q_k16952_mod65536 reachesOne_invariant t

#print axioms merge_k16952_mod65536
#print axioms q_mod_k16952_mod65536
#print axioms reachesOne_k16952_mod65536

/-- Fixed-time whole-ray identity; original certificate row 8168, gate 18. -/
theorem merge_k21304_mod262144 (t : Nat) :
    shortcutStep^[22] (10 + 144 * (21304 + 262144 * t)) = shortcutStep^[22] (9 * (10 + 144 * (21304 + 262144 * t)) - 1) := by
  have hn : (10 + 144 * (21304 + 262144 * t)) = 3067786 + 2 ^ 22 * (0 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 22 3067786 (0 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k21304_mod262144 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (21304 + 262144 * t)) ↔ P (9 * (10 + 144 * (21304 + 262144 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k21304_mod262144 t)

theorem q_mod_k21304_mod262144 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 262144 = 21304) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 21304 + 262144 * (k / 262144) := by omega
  simpa only [← hd] using q_k21304_mod262144 hP (k / 262144)

theorem reachesOne_k21304_mod262144 (t : Nat) :
    ReachesOne (10 + 144 * (21304 + 262144 * t)) ↔ ReachesOne (9 * (10 + 144 * (21304 + 262144 * t)) - 1) :=
  q_k21304_mod262144 reachesOne_invariant t

#print axioms merge_k21304_mod262144
#print axioms q_mod_k21304_mod262144
#print axioms reachesOne_k21304_mod262144

/-- Fixed-time whole-ray identity; original certificate row 3748, gate 35. -/
theorem merge_k169335_mod524288 (t : Nat) :
    shortcutStep^[23] (10 + 144 * (169335 + 524288 * t)) = shortcutStep^[23] (9 * (10 + 144 * (169335 + 524288 * t)) - 1) := by
  have hn : (10 + 144 * (169335 + 524288 * t)) = 7607034 + 2 ^ 23 * (2 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 23 7607034 (2 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k169335_mod524288 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (169335 + 524288 * t)) ↔ P (9 * (10 + 144 * (169335 + 524288 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k169335_mod524288 t)

theorem q_mod_k169335_mod524288 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 524288 = 169335) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 169335 + 524288 * (k / 524288) := by omega
  simpa only [← hd] using q_k169335_mod524288 hP (k / 524288)

theorem reachesOne_k169335_mod524288 (t : Nat) :
    ReachesOne (10 + 144 * (169335 + 524288 * t)) ↔ ReachesOne (9 * (10 + 144 * (169335 + 524288 * t)) - 1) :=
  q_k169335_mod524288 reachesOne_invariant t

#print axioms merge_k169335_mod524288
#print axioms q_mod_k169335_mod524288
#print axioms reachesOne_k169335_mod524288

/-- Fixed-time whole-ray identity; original certificate row 8288, gate 18. -/
theorem merge_k86840_mod524288 (t : Nat) :
    shortcutStep^[23] (10 + 144 * (86840 + 524288 * t)) = shortcutStep^[23] (9 * (10 + 144 * (86840 + 524288 * t)) - 1) := by
  have hn : (10 + 144 * (86840 + 524288 * t)) = 4116362 + 2 ^ 23 * (1 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 23 4116362 (1 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k86840_mod524288 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (86840 + 524288 * t)) ↔ P (9 * (10 + 144 * (86840 + 524288 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k86840_mod524288 t)

theorem q_mod_k86840_mod524288 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 524288 = 86840) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 86840 + 524288 * (k / 524288) := by omega
  simpa only [← hd] using q_k86840_mod524288 hP (k / 524288)

theorem reachesOne_k86840_mod524288 (t : Nat) :
    ReachesOne (10 + 144 * (86840 + 524288 * t)) ↔ ReachesOne (9 * (10 + 144 * (86840 + 524288 * t)) - 1) :=
  q_k86840_mod524288 reachesOne_invariant t

#print axioms merge_k86840_mod524288
#print axioms q_mod_k86840_mod524288
#print axioms reachesOne_k86840_mod524288

/-- Fixed-time whole-ray identity; original certificate row 9741, gate 62. -/
theorem merge_k398068_mod524288 (t : Nat) :
    shortcutStep^[23] (10 + 144 * (398068 + 524288 * t)) = shortcutStep^[23] (9 * (10 + 144 * (398068 + 524288 * t)) - 1) := by
  have hn : (10 + 144 * (398068 + 524288 * t)) = 6990154 + 2 ^ 23 * (6 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 23 6990154 (6 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k398068_mod524288 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (398068 + 524288 * t)) ↔ P (9 * (10 + 144 * (398068 + 524288 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k398068_mod524288 t)

theorem q_mod_k398068_mod524288 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 524288 = 398068) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 398068 + 524288 * (k / 524288) := by omega
  simpa only [← hd] using q_k398068_mod524288 hP (k / 524288)

theorem reachesOne_k398068_mod524288 (t : Nat) :
    ReachesOne (10 + 144 * (398068 + 524288 * t)) ↔ ReachesOne (9 * (10 + 144 * (398068 + 524288 * t)) - 1) :=
  q_k398068_mod524288 reachesOne_invariant t

#print axioms merge_k398068_mod524288
#print axioms q_mod_k398068_mod524288
#print axioms reachesOne_k398068_mod524288

/-- Fixed-time whole-ray identity; original certificate row 3720, gate 35. -/
theorem merge_k562551_mod1048576 (t : Nat) :
    shortcutStep^[24] (10 + 144 * (562551 + 1048576 * t)) = shortcutStep^[24] (9 * (10 + 144 * (562551 + 1048576 * t)) - 1) := by
  have hn : (10 + 144 * (562551 + 1048576 * t)) = 13898490 + 2 ^ 24 * (4 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 24 13898490 (4 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k562551_mod1048576 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (562551 + 1048576 * t)) ↔ P (9 * (10 + 144 * (562551 + 1048576 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k562551_mod1048576 t)

theorem q_mod_k562551_mod1048576 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 1048576 = 562551) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 562551 + 1048576 * (k / 1048576) := by omega
  simpa only [← hd] using q_k562551_mod1048576 hP (k / 1048576)

theorem reachesOne_k562551_mod1048576 (t : Nat) :
    ReachesOne (10 + 144 * (562551 + 1048576 * t)) ↔ ReachesOne (9 * (10 + 144 * (562551 + 1048576 * t)) - 1) :=
  q_k562551_mod1048576 reachesOne_invariant t

#print axioms merge_k562551_mod1048576
#print axioms q_mod_k562551_mod1048576
#print axioms reachesOne_k562551_mod1048576

/-- Fixed-time whole-ray identity; original certificate row 5537, gate 49. -/
theorem merge_k594004_mod1048576 (t : Nat) :
    shortcutStep^[24] (10 + 144 * (594004 + 1048576 * t)) = shortcutStep^[24] (9 * (10 + 144 * (594004 + 1048576 * t)) - 1) := by
  have hn : (10 + 144 * (594004 + 1048576 * t)) = 1650506 + 2 ^ 24 * (5 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 24 1650506 (5 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k594004_mod1048576 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (594004 + 1048576 * t)) ↔ P (9 * (10 + 144 * (594004 + 1048576 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k594004_mod1048576 t)

theorem q_mod_k594004_mod1048576 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 1048576 = 594004) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 594004 + 1048576 * (k / 1048576) := by omega
  simpa only [← hd] using q_k594004_mod1048576 hP (k / 1048576)

theorem reachesOne_k594004_mod1048576 (t : Nat) :
    ReachesOne (10 + 144 * (594004 + 1048576 * t)) ↔ ReachesOne (9 * (10 + 144 * (594004 + 1048576 * t)) - 1) :=
  q_k594004_mod1048576 reachesOne_invariant t

#print axioms merge_k594004_mod1048576
#print axioms q_mod_k594004_mod1048576
#print axioms reachesOne_k594004_mod1048576

/-- Fixed-time whole-ray identity; original certificate row 9750, gate 18. -/
theorem merge_k1004344_mod1048576 (t : Nat) :
    shortcutStep^[24] (10 + 144 * (1004344 + 1048576 * t)) = shortcutStep^[24] (9 * (10 + 144 * (1004344 + 1048576 * t)) - 1) := by
  have hn : (10 + 144 * (1004344 + 1048576 * t)) = 10407818 + 2 ^ 24 * (8 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 24 10407818 (8 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k1004344_mod1048576 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (1004344 + 1048576 * t)) ↔ P (9 * (10 + 144 * (1004344 + 1048576 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k1004344_mod1048576 t)

theorem q_mod_k1004344_mod1048576 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 1048576 = 1004344) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 1004344 + 1048576 * (k / 1048576) := by omega
  simpa only [← hd] using q_k1004344_mod1048576 hP (k / 1048576)

theorem reachesOne_k1004344_mod1048576 (t : Nat) :
    ReachesOne (10 + 144 * (1004344 + 1048576 * t)) ↔ ReachesOne (9 * (10 + 144 * (1004344 + 1048576 * t)) - 1) :=
  q_k1004344_mod1048576 reachesOne_invariant t

#print axioms merge_k1004344_mod1048576
#print axioms q_mod_k1004344_mod1048576
#print axioms reachesOne_k1004344_mod1048576

/-- Fixed-time whole-ray identity; original certificate row 1941, gate 79. -/
theorem merge_k960500_mod2097152 (t : Nat) :
    shortcutStep^[25] (10 + 144 * (960500 + 2097152 * t)) = shortcutStep^[25] (9 * (10 + 144 * (960500 + 2097152 * t)) - 1) := by
  have hn : (10 + 144 * (960500 + 2097152 * t)) = 4094282 + 2 ^ 25 * (4 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 25 4094282 (4 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k960500_mod2097152 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (960500 + 2097152 * t)) ↔ P (9 * (10 + 144 * (960500 + 2097152 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k960500_mod2097152 t)

theorem q_mod_k960500_mod2097152 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 2097152 = 960500) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 960500 + 2097152 * (k / 2097152) := by omega
  simpa only [← hd] using q_k960500_mod2097152 hP (k / 2097152)

theorem reachesOne_k960500_mod2097152 (t : Nat) :
    ReachesOne (10 + 144 * (960500 + 2097152 * t)) ↔ ReachesOne (9 * (10 + 144 * (960500 + 2097152 * t)) - 1) :=
  q_k960500_mod2097152 reachesOne_invariant t

#print axioms merge_k960500_mod2097152
#print axioms q_mod_k960500_mod2097152
#print axioms reachesOne_k960500_mod2097152

/-- Fixed-time whole-ray identity; original certificate row 6544, gate 44. -/
theorem merge_k1612392_mod2097152 (t : Nat) :
    shortcutStep^[25] (10 + 144 * (1612392 + 2097152 * t)) = shortcutStep^[25] (9 * (10 + 144 * (1612392 + 2097152 * t)) - 1) := by
  have hn : (10 + 144 * (1612392 + 2097152 * t)) = 30857866 + 2 ^ 25 * (6 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 25 30857866 (6 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k1612392_mod2097152 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (1612392 + 2097152 * t)) ↔ P (9 * (10 + 144 * (1612392 + 2097152 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k1612392_mod2097152 t)

theorem q_mod_k1612392_mod2097152 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 2097152 = 1612392) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 1612392 + 2097152 * (k / 2097152) := by omega
  simpa only [← hd] using q_k1612392_mod2097152 hP (k / 2097152)

theorem reachesOne_k1612392_mod2097152 (t : Nat) :
    ReachesOne (10 + 144 * (1612392 + 2097152 * t)) ↔ ReachesOne (9 * (10 + 144 * (1612392 + 2097152 * t)) - 1) :=
  q_k1612392_mod2097152 reachesOne_invariant t

#print axioms merge_k1612392_mod2097152
#print axioms q_mod_k1612392_mod2097152
#print axioms reachesOne_k1612392_mod2097152

/-- Fixed-time whole-ray identity; original certificate row 8283, gate 18. -/
theorem merge_k217912_mod2097152 (t : Nat) :
    shortcutStep^[25] (10 + 144 * (217912 + 2097152 * t)) = shortcutStep^[25] (9 * (10 + 144 * (217912 + 2097152 * t)) - 1) := by
  have hn : (10 + 144 * (217912 + 2097152 * t)) = 31379338 + 2 ^ 25 * (0 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 25 31379338 (0 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k217912_mod2097152 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (217912 + 2097152 * t)) ↔ P (9 * (10 + 144 * (217912 + 2097152 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k217912_mod2097152 t)

theorem q_mod_k217912_mod2097152 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 2097152 = 217912) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 217912 + 2097152 * (k / 2097152) := by omega
  simpa only [← hd] using q_k217912_mod2097152 hP (k / 2097152)

theorem reachesOne_k217912_mod2097152 (t : Nat) :
    ReachesOne (10 + 144 * (217912 + 2097152 * t)) ↔ ReachesOne (9 * (10 + 144 * (217912 + 2097152 * t)) - 1) :=
  q_k217912_mod2097152 reachesOne_invariant t

#print axioms merge_k217912_mod2097152
#print axioms q_mod_k217912_mod2097152
#print axioms reachesOne_k217912_mod2097152

/-- Fixed-time whole-ray identity; original certificate row 6533, gate 44. -/
theorem merge_k3185256_mod4194304 (t : Nat) :
    shortcutStep^[26] (10 + 144 * (3185256 + 4194304 * t)) = shortcutStep^[26] (9 * (10 + 144 * (3185256 + 4194304 * t)) - 1) := by
  have hn : (10 + 144 * (3185256 + 4194304 * t)) = 56023690 + 2 ^ 26 * (6 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 26 56023690 (6 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k3185256_mod4194304 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (3185256 + 4194304 * t)) ↔ P (9 * (10 + 144 * (3185256 + 4194304 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k3185256_mod4194304 t)

theorem q_mod_k3185256_mod4194304 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 4194304 = 3185256) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 3185256 + 4194304 * (k / 4194304) := by omega
  simpa only [← hd] using q_k3185256_mod4194304 hP (k / 4194304)

theorem reachesOne_k3185256_mod4194304 (t : Nat) :
    ReachesOne (10 + 144 * (3185256 + 4194304 * t)) ↔ ReachesOne (9 * (10 + 144 * (3185256 + 4194304 * t)) - 1) :=
  q_k3185256_mod4194304 reachesOne_invariant t

#print axioms merge_k3185256_mod4194304
#print axioms q_mod_k3185256_mod4194304
#print axioms reachesOne_k3185256_mod4194304

/-- Fixed-time whole-ray identity; original certificate row 8796, gate 31. -/
theorem merge_k14590520_mod16777216 (t : Nat) :
    shortcutStep^[28] (10 + 144 * (14590520 + 16777216 * t)) = shortcutStep^[28] (9 * (10 + 144 * (14590520 + 16777216 * t)) - 1) := by
  have hn : (10 + 144 * (14590520 + 16777216 * t)) = 221986698 + 2 ^ 28 * (7 + 9 * t) := by norm_num; ring
  rw [hn]
  exact sameTimeMerge_ray 28 221986698 (7 + 9 * t) (by decide) (by decide) (by decide)

theorem q_k14590520_mod16777216 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat) :
    P (10 + 144 * (14590520 + 16777216 * t)) ↔ P (9 * (10 + 144 * (14590520 + 16777216 * t)) - 1) :=
  invariant_of_sameTimeMerge hP (merge_k14590520_mod16777216 t)

theorem q_mod_k14590520_mod16777216 {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : k % 16777216 = 14590520) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hd : k = 14590520 + 16777216 * (k / 16777216) := by omega
  simpa only [← hd] using q_k14590520_mod16777216 hP (k / 16777216)

theorem reachesOne_k14590520_mod16777216 (t : Nat) :
    ReachesOne (10 + 144 * (14590520 + 16777216 * t)) ↔ ReachesOne (9 * (10 + 144 * (14590520 + 16777216 * t)) - 1) :=
  q_k14590520_mod16777216 reachesOne_invariant t

#print axioms merge_k14590520_mod16777216
#print axioms q_mod_k14590520_mod16777216
#print axioms reachesOne_k14590520_mod16777216

/-- Certificate-extracted merger families; novelty against other agents' work is not asserted. -/
def ExtractedCoverage (k : Nat) : Prop :=
  k % 4096 = 2775 ∨
  k % 16384 = 9016 ∨
  k % 65536 = 44407 ∨
  k % 65536 = 16952 ∨
  k % 262144 = 21304 ∨
  k % 524288 = 169335 ∨
  k % 524288 = 86840 ∨
  k % 524288 = 398068 ∨
  k % 1048576 = 562551 ∨
  k % 1048576 = 594004 ∨
  k % 1048576 = 1004344 ∨
  k % 2097152 = 960500 ∨
  k % 2097152 = 1612392 ∨
  k % 2097152 = 217912 ∨
  k % 4194304 = 3185256 ∨
  k % 16777216 = 14590520

theorem q214_of_extracted_coverage {P : Nat → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k : Nat} (hk : ExtractedCoverage k) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  rcases hk with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · exact q_mod_k2775_mod4096 hP h0
  · exact q_mod_k9016_mod16384 hP h1
  · exact q_mod_k44407_mod65536 hP h2
  · exact q_mod_k16952_mod65536 hP h3
  · exact q_mod_k21304_mod262144 hP h4
  · exact q_mod_k169335_mod524288 hP h5
  · exact q_mod_k86840_mod524288 hP h6
  · exact q_mod_k398068_mod524288 hP h7
  · exact q_mod_k562551_mod1048576 hP h8
  · exact q_mod_k594004_mod1048576 hP h9
  · exact q_mod_k1004344_mod1048576 hP h10
  · exact q_mod_k960500_mod2097152 hP h11
  · exact q_mod_k1612392_mod2097152 hP h12
  · exact q_mod_k217912_mod2097152 hP h13
  · exact q_mod_k3185256_mod4194304 hP h14
  · exact q_mod_k14590520_mod16777216 hP h15

theorem reachesOne_of_extracted_coverage {k : Nat} (hk : ExtractedCoverage k) :
    ReachesOne (10 + 144 * k) ↔ ReachesOne (9 * (10 + 144 * k) - 1) :=
  q214_of_extracted_coverage reachesOne_invariant hk

#print axioms q214_of_extracted_coverage
#print axioms reachesOne_of_extracted_coverage

end CollatzConjecture.Q214AffineMergers
