import Collatz.Community.Ledger.AdjacentPairChain

/-!
# The pair walk has no obstruction cylinder

`Rel2 e f b x y` means `3^f y = 3^e x + b`. `Follows w x` says that the first parities of the
shortcut orbit of `x` are the word `w` (entries 0 and 1). One shortcut step on both points sends
the relation `(e, f, b)` to another one that depends only on `(e, f, b)` and the parity of `x`
(`tr_even_even`, `tr_odd_odd`, `tr_even_odd`, `tr_odd_even`). `Merges w e f b`: every pair in the
relation whose `x` follows `w` has merged after `w.length` steps.

* `good_all`: every relation has a merging word;
* `dense`: every word `w0` extends to a merging word, for every relation;
* `adjacent_dense`: for every `w0` there is `w` such that `n` and `n+1` merge whenever `n`
  follows `w0 ++ w`, and then `P (n+1) ↔ P n` for every shortcut-invariant `P`.
-/

namespace CollatzConjecture.AdjacentPairReach
open Function

/-- The relation `(e, f, b)`: `3^f y = 3^e x + b`. -/
def Rel2 (e f : ℕ) (b : ℤ) (x y : ℕ) : Prop := (3:ℤ)^f * (y:ℤ) = 3^e * (x:ℤ) + b

/-- The shortcut orbit of `x` starts with the parities `w`. -/
def Follows : List ℕ → ℕ → Prop
  | [], _ => True
  | p :: w, x => x % 2 = p ∧ Follows w (shortcutStep x)

/-- Every pair in the relation whose `x` follows `w` has merged after `w.length` steps. -/
def Merges (w : List ℕ) (e f : ℕ) (b : ℤ) : Prop :=
  ∀ x y : ℕ, Rel2 e f b x y → Follows w x → shortcutStep^[w.length] y = shortcutStep^[w.length] x

/-- Some word merges the relation. -/
def Good (e f : ℕ) (b : ℤ) : Prop := ∃ w : List ℕ, Merges w e f b

private theorem ev (n : ℕ) : shortcutStep (2*n) = n := by
  have e : Even (2*n) := ⟨n, by ring⟩
  rw [shortcutStep, if_pos e]; omega

private theorem od (n : ℕ) : shortcutStep (2*n+1) = 3*n+2 := by
  have o : ¬Even (2*n+1) := by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
  rw [shortcutStep, if_neg o]; omega

private theorem pow_odd (e : ℕ) : ∃ q : ℤ, (3:ℤ)^e = 2*q+1 := by
  have h : Odd ((3:ℤ)^e) := Odd.pow ⟨1, by norm_num⟩
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq⟩

private theorem par {e f : ℕ} {b : ℤ} {x y : ℕ} (h : Rel2 e f b x y) :
    ∃ z : ℤ, (y:ℤ) = (x:ℤ) + b + 2*z := by
  obtain ⟨p, hp⟩ := pow_odd e
  obtain ⟨q, hq⟩ := pow_odd f
  unfold Rel2 at h
  rw [hp, hq] at h
  exact ⟨p*x - q*y, by linarith⟩

/-! ## The four transitions -/

theorem tr_even_even {e f : ℕ} {b b' : ℤ} {s y : ℕ} (h : Rel2 e f b (2*s) y) (hb : b = 2*b') :
    Rel2 e f b' s (shortcutStep y) := by
  obtain ⟨z, hz⟩ := par h
  obtain ⟨m, rfl⟩ : ∃ m, y = 2*m := ⟨y/2, by omega⟩
  rw [ev]
  unfold Rel2 at h ⊢
  push_cast at h
  linarith

theorem tr_odd_odd {e f : ℕ} {b b' : ℤ} {s y : ℕ} (h : Rel2 e f b (2*s+1) y)
    (hb : 2*b' = 3*b + 3^f - 3^e) : Rel2 e f b' (3*s+2) (shortcutStep y) := by
  obtain ⟨z, hz⟩ := par h
  obtain ⟨p, hp⟩ := pow_odd e
  obtain ⟨q, hq⟩ := pow_odd f
  obtain ⟨m, rfl⟩ : ∃ m, y = 2*m+1 := ⟨y/2, by omega⟩
  rw [od]
  unfold Rel2 at h ⊢
  push_cast at h ⊢
  linarith

theorem tr_even_odd {e f : ℕ} {b b' : ℤ} {s y : ℕ} (h : Rel2 e f b (2*s) y)
    (hb : 2*b' = 3*b + 3^f) : Rel2 (e+1) f b' s (shortcutStep y) := by
  obtain ⟨z, hz⟩ := par h
  obtain ⟨q, hq⟩ := pow_odd f
  obtain ⟨m, rfl⟩ : ∃ m, y = 2*m+1 := ⟨y/2, by omega⟩
  rw [od]
  unfold Rel2 at h ⊢
  rw [pow_succ]
  push_cast at h ⊢
  linarith

theorem tr_odd_even {e f : ℕ} {b b' : ℤ} {s y : ℕ} (h : Rel2 e f b (2*s+1) y)
    (hb : 2*b' = 3*b - 3^e) : Rel2 e (f+1) b' (3*s+2) (shortcutStep y) := by
  obtain ⟨z, hz⟩ := par h
  obtain ⟨p, hp⟩ := pow_odd e
  obtain ⟨m, rfl⟩ : ∃ m, y = 2*m := ⟨y/2, by omega⟩
  rw [ev]
  unfold Rel2 at h ⊢
  rw [pow_succ]
  push_cast at h ⊢
  linarith

/-! ## Words -/

private theorem lift0 {e f e' f' : ℕ} {b b' : ℤ} {w : List ℕ}
    (tr : ∀ s y : ℕ, Rel2 e f b (2*s) y → Rel2 e' f' b' s (shortcutStep y))
    (hw : Merges w e' f' b') : Merges (0 :: w) e f b := by
  intro x y h hf
  have hf2 : x % 2 = 0 ∧ Follows w (shortcutStep x) := hf
  obtain ⟨hx, hf'⟩ := hf2
  obtain ⟨s, rfl⟩ : ∃ s, x = 2*s := ⟨x/2, by omega⟩
  rw [ev] at hf'
  show shortcutStep^[w.length] (shortcutStep y) = shortcutStep^[w.length] (shortcutStep (2*s))
  rw [ev]
  exact hw s (shortcutStep y) (tr s y h) hf'

private theorem lift1 {e f e' f' : ℕ} {b b' : ℤ} {w : List ℕ}
    (tr : ∀ s y : ℕ, Rel2 e f b (2*s+1) y → Rel2 e' f' b' (3*s+2) (shortcutStep y))
    (hw : Merges w e' f' b') : Merges (1 :: w) e f b := by
  intro x y h hf
  have hf2 : x % 2 = 1 ∧ Follows w (shortcutStep x) := hf
  obtain ⟨hx, hf'⟩ := hf2
  obtain ⟨s, rfl⟩ : ∃ s, x = 2*s+1 := ⟨x/2, by omega⟩
  rw [od] at hf'
  show shortcutStep^[w.length] (shortcutStep y) = shortcutStep^[w.length] (shortcutStep (2*s+1))
  rw [od]
  exact hw (3*s+2) (shortcutStep y) (tr s y h) hf'

theorem good_zero : Good 0 0 0 := by
  refine ⟨[], ?_⟩
  intro x y h _
  show y = x
  simpa [Rel2] using h

theorem good_even {e f : ℕ} {b b' : ℤ} (hb : b = 2*b') (g : Good e f b') : Good e f b := by
  obtain ⟨w, hw⟩ := g
  exact ⟨0 :: w, lift0 (fun _ _ h => tr_even_even h hb) hw⟩

theorem good_odd_same {e f : ℕ} {b b' : ℤ} (hb : 2*b' = 3*b + 3^f - 3^e) (g : Good e f b') :
    Good e f b := by
  obtain ⟨w, hw⟩ := g
  exact ⟨1 :: w, lift1 (fun _ _ h => tr_odd_odd h hb) hw⟩

theorem good_xe_yo {e f : ℕ} {b b' : ℤ} (hb : 2*b' = 3*b + 3^f) (g : Good (e+1) f b') :
    Good e f b := by
  obtain ⟨w, hw⟩ := g
  exact ⟨0 :: w, lift0 (fun _ _ h => tr_even_odd h hb) hw⟩

theorem good_xo_ye {e f : ℕ} {b b' : ℤ} (hb : 2*b' = 3*b - 3^e) (g : Good e (f+1) b') :
    Good e f b := by
  obtain ⟨w, hw⟩ := g
  exact ⟨1 :: w, lift1 (fun _ _ h => tr_odd_even h hb) hw⟩

theorem good_cancel {e f : ℕ} {b : ℤ} (g : Good e f b) : Good (e+1) (f+1) (3*b) := by
  obtain ⟨w, hw⟩ := g
  refine ⟨w, ?_⟩
  intro x y h hf
  refine hw x y ?_ hf
  unfold Rel2 at h ⊢
  rw [pow_succ, pow_succ] at h
  linarith

/-- `y = 3^(e+1) x + b`, `b` odd, `x` odd: `e` drops. -/
theorem drop_e {e : ℕ} {b b' : ℤ} (hb : 2*b' = b - 3^e) (g : Good e 0 b') : Good (e+1) 0 b :=
  good_xo_ye (b' := 3*b') (by rw [pow_succ]; linarith) (good_cancel g)

/-- `3^(f+1) y = x + b`, `b` odd, `x` even: `f` drops. -/
theorem drop_f {f : ℕ} {b b' : ℤ} (hb : 2*b' = b + 3^f) (g : Good 0 f b') : Good 0 (f+1) b :=
  good_xe_yo (b' := 3*b') (by rw [pow_succ]; linarith) (good_cancel g)

/-! ## The strategy -/

private theorem halve_right (e : ℕ) : ∀ K : ℕ,
    (∀ b b' : ℤ, -(K:ℤ) ≤ b → b ≤ K → 2*b' = b - 3^e → Good e 0 b') →
    ∀ b : ℤ, b ≠ 0 → -(K:ℤ) ≤ b → b ≤ K → Good (e+1) 0 b := by
  intro K
  induction K with
  | zero => intro _ b hb h1 h2; exact absurd (by omega) hb
  | succ K ih =>
    intro G b hb h1 h2
    obtain ⟨c, hc | hc⟩ : ∃ c, b = 2*c ∨ b = 2*c+1 := ⟨b/2, by omega⟩
    · exact good_even hc (ih (fun b b' k1 k2 k => G b b' (by omega) (by omega) k) c
        (by omega) (by omega) (by omega))
    · obtain ⟨q, hq⟩ := pow_odd e
      exact drop_e (b' := c - q) (by linarith) (G b (c - q) h1 h2 (by linarith))

private theorem halve_left (f : ℕ) : ∀ K : ℕ,
    (∀ b b' : ℤ, -(K:ℤ) ≤ b → b ≤ K → 2*b' = b + 3^f → Good 0 f b') →
    ∀ b : ℤ, b ≠ 0 → -(K:ℤ) ≤ b → b ≤ K → Good 0 (f+1) b := by
  intro K
  induction K with
  | zero => intro _ b hb h1 h2; exact absurd (by omega) hb
  | succ K ih =>
    intro G b hb h1 h2
    obtain ⟨c, hc | hc⟩ : ∃ c, b = 2*c ∨ b = 2*c+1 := ⟨b/2, by omega⟩
    · exact good_even hc (ih (fun b b' k1 k2 k => G b b' (by omega) (by omega) k) c
        (by omega) (by omega) (by omega))
    · obtain ⟨q, hq⟩ := pow_odd f
      exact drop_f (b' := c + q + 1) (by linarith) (G b (c + q + 1) h1 h2 (by linarith))

private theorem base : ∀ N : ℕ, ∀ d : ℤ, -(N:ℤ) ≤ d → d ≤ N → Good 0 0 d := by
  intro N
  induction N with
  | zero =>
    intro d h1 h2
    obtain rfl : d = 0 := by omega
    exact good_zero
  | succ N ih =>
    intro d h1 h2
    have one : Good 0 0 1 :=
      good_xe_yo (b' := 2) (by norm_num)
        (good_even (b' := 1) (by norm_num) (drop_e (b' := 0) (by norm_num) good_zero))
    have mone : Good 0 0 (-1) :=
      good_xo_ye (b' := -2) (by norm_num)
        (good_even (b' := -1) (by norm_num) (drop_f (b' := 0) (by norm_num) good_zero))
    by_cases h0 : d = 0
    · rw [h0]; exact good_zero
    by_cases hp1 : d = 1
    · rw [hp1]; exact one
    by_cases hm1 : d = -1
    · rw [hm1]; exact mone
    obtain ⟨j, hj | hj | hj | hj⟩ : ∃ j, d = 4*j ∨ d = 4*j+1 ∨ d = 4*j+2 ∨ d = 4*j+3 :=
      ⟨d/4, by omega⟩
    · exact good_even (b' := 2*j) (by linarith) (ih _ (by omega) (by omega))
    · refine good_xe_yo (b' := 2*(3*j+1)) (by rw [hj, pow_zero]; ring) ?_
      refine good_even (b' := 3*j+1) rfl ?_
      exact halve_right 0 (2*N-1)
        (fun b b' k1 k2 k => ih b' (by rw [pow_zero] at k; omega) (by rw [pow_zero] at k; omega))
        (3*j+1) (by omega) (by omega) (by omega)
    · exact good_even (b' := 2*j+1) (by linarith) (ih _ (by omega) (by omega))
    · refine good_xo_ye (b' := 2*(3*j+2)) (by rw [hj, pow_zero]; ring) ?_
      refine good_even (b' := 3*j+2) rfl ?_
      exact halve_left 0 (2*N-1)
        (fun b b' k1 k2 k => ih b' (by rw [pow_zero] at k; omega) (by rw [pow_zero] at k; omega))
        (3*j+2) (by omega) (by omega) (by omega)

/-- `y = 3^e x + b` always has a merging word. -/
theorem reach_right : ∀ (e : ℕ) (b : ℤ), Good e 0 b := by
  intro e
  induction e with
  | zero => intro b; exact base b.natAbs b (by omega) (by omega)
  | succ e ih =>
    have nz : ∀ b : ℤ, b ≠ 0 → Good (e+1) 0 b := fun b hb =>
      halve_right e b.natAbs (fun _ b' _ _ _ => ih b') b hb (by omega) (by omega)
    intro b
    by_cases hb : b = 0
    · obtain ⟨q, hq⟩ := pow_odd (e+1)
      rw [hb]
      refine good_odd_same (b' := -q) (by rw [hq, pow_zero]; ring) (nz (-q) ?_)
      intro h
      rw [pow_succ] at hq
      omega
    · exact nz b hb

/-- `3^f y = x + b` always has a merging word. -/
theorem reach_left : ∀ (f : ℕ) (b : ℤ), Good 0 f b := by
  intro f
  induction f with
  | zero => intro b; exact base b.natAbs b (by omega) (by omega)
  | succ f ih =>
    have nz : ∀ b : ℤ, b ≠ 0 → Good 0 (f+1) b := fun b hb =>
      halve_left f b.natAbs (fun _ b' _ _ _ => ih b') b hb (by omega) (by omega)
    intro b
    by_cases hb : b = 0
    · obtain ⟨q, hq⟩ := pow_odd (f+1)
      rw [hb]
      refine good_odd_same (b' := q) (by rw [hq, pow_zero]; ring) (nz q ?_)
      intro h
      rw [pow_succ] at hq
      omega
    · exact nz b hb

/-- Every relation `3^f y = 3^e x + b` has a merging word. -/
theorem good_all : ∀ (e f : ℕ) (b : ℤ), Good e f b := by
  intro e
  induction e with
  | zero => intro f b; exact reach_left f b
  | succ e ih =>
    intro f b
    cases f with
    | zero => exact reach_right (e+1) b
    | succ f =>
      by_cases h3 : ∃ c, b = 3*c
      · obtain ⟨c, rfl⟩ := h3
        exact good_cancel (ih f c)
      · refine ⟨[], ?_⟩
        intro x y h _
        exfalso
        apply h3
        unfold Rel2 at h
        rw [pow_succ, pow_succ] at h
        exact ⟨3^f * (y:ℤ) - 3^e * (x:ℤ), by linarith⟩

/-- No obstruction cylinder: every parity word extends to a merging word, for every relation. -/
theorem dense : ∀ (w0 : List ℕ) (e f : ℕ) (b : ℤ), ∃ w, Merges (w0 ++ w) e f b := by
  intro w0
  induction w0 with
  | nil => intro e f b; exact good_all e f b
  | cons p w0 ih =>
    intro e f b
    obtain ⟨c, hc⟩ : ∃ c, b = 2*c ∨ b = 2*c+1 := ⟨b/2, by omega⟩
    obtain ⟨r, hr⟩ := pow_odd e
    obtain ⟨q, hq⟩ := pow_odd f
    rcases p with _ | _ | p
    · rcases hc with hc | hc
      · obtain ⟨w, hw⟩ := ih e f c
        exact ⟨w, lift0 (fun _ _ h => tr_even_even h hc) hw⟩
      · obtain ⟨w, hw⟩ := ih (e+1) f (3*c+q+2)
        exact ⟨w, lift0 (fun _ _ h => tr_even_odd h (by linarith)) hw⟩
    · rcases hc with hc | hc
      · obtain ⟨w, hw⟩ := ih e f (3*c+q-r)
        exact ⟨w, lift1 (fun _ _ h => tr_odd_odd h (by linarith)) hw⟩
      · obtain ⟨w, hw⟩ := ih e (f+1) (3*c+1-r)
        exact ⟨w, lift1 (fun _ _ h => tr_odd_even h (by linarith)) hw⟩
    · refine ⟨[], ?_⟩
      intro x y _ hf
      have hf2 : x % 2 = p+1+1 ∧ Follows (w0 ++ []) (shortcutStep x) := hf
      omega

/-- Adjacent pairs: every parity word `w0` extends to a word on which `n` and `n+1` merge. -/
theorem adjacent_dense (w0 : List ℕ) :
    ∃ w, ∀ n : ℕ, Follows (w0 ++ w) n →
      shortcutStep^[(w0 ++ w).length] (n+1) = shortcutStep^[(w0 ++ w).length] n := by
  obtain ⟨w, hw⟩ := dense w0 0 0 1
  exact ⟨w, fun n hf => hw n (n+1) (by unfold Rel2; push_cast; ring) hf⟩

/-- A merge settles every comparison of a shortcut-invariant label. -/
theorem cmp_of_merges {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : List ℕ}
    {e f : ℕ} {b : ℤ} (hw : Merges w e f b) {x y : ℕ} (h : Rel2 e f b x y) (hf : Follows w x) :
    P y ↔ P x := by
  have it : ∀ (n z : ℕ), P z ↔ P (shortcutStep^[n] z) := by
    intro n
    induction n with
    | zero => intro z; exact Iff.rfl
    | succ k ih => intro z; exact (inv z).trans (ih (shortcutStep z))
  rw [it w.length y, it w.length x, hw x y h hf]

/-- Adjacent comparisons hold on a dense family of parity words. -/
theorem adjacent_cmp_dense {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (w0 : List ℕ) :
    ∃ w, ∀ n : ℕ, Follows (w0 ++ w) n → (P (n+1) ↔ P n) := by
  obtain ⟨w, hw⟩ := dense w0 0 0 1
  exact ⟨w, fun n hf => cmp_of_merges inv hw (by unfold Rel2; push_cast; ring) hf⟩

end CollatzConjecture.AdjacentPairReach
