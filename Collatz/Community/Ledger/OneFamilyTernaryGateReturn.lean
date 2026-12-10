import Collatz.Community.Ledger.OneFamilyBoundedRank

/-! # Ternary gate returns of (2;1,4) at the one-family rank: one checker, and the families of heights 11 and 12

`B = 10 + 144 k` is the (2;1,4) parent, `Q P c` is `P c ↔ P (9 c - 1)`, and
`OneFamilyBoundedRank.Step P k` is the open induction step of the one-family chain: `Q` at the smaller
family parents and the labels of the `x` with `196609 x ≤ B` give `Q P B`.

**The mechanism as one theorem.** A *certificate* on a progression `k = k₀ + k₁ t` is a list of moves on
affine forms `a + s t`, starting at `B` and ending at `9 B - 1`:

* `fwd n y`, `back n y`: `n` shortcut steps with constant parity word join the current form and `y`;
* `down j`, `up j`: the current form is `9 c - 1` (resp. `c`) for the family parent
  `c = 10 + 144 (j₀ + j₁ t)` with `j₀ < k₀` and `j₁ ≤ k₁`, so `c < B` for every `t`; the move uses `Q P c`;
* `paid y`: the current form and `y` are both at most `B / 196609` for every `t`.

`step_of_cert`: a certificate accepted by the Boolean checker `run` proves `Step P (k₀ + k₁ t)` for every
`t` and every shortcut-invariant `P`. Every return word with helper classes and a budget inequality at
this rank (the 3-adic tails `3^h ∣ 2^a B - ρ` included) is such a list.

**Families.** `tail49_step`, `tail11_step`: two further gate-free label-only tails (`paid` moves).
`height12_step`: the class `k ≡ 19772 (mod 3^10)`. `height11_step`: `Step P k` for every `k ≡ 12374 (mod 3^9)`, that is `3^11 ∣ B - 10396`,
with no 2-adic condition on `k`, no label and no price. With `c₁ = 10 + 144 (10300 + 16384 t)` and
`c₂ = 10 + 144 (7725 + 12288 t)`:
`T^18 (9 c₁ - 1) = T^4 B`, `T^6 c₁ = T^4 c₂`, `T^16 (9 c₂ - 1) = T^4 (9 B - 1)`,
so `Q P c₁` and `Q P c₂` give `Q P B`. The landed label-only tail needs `3^39 ∣ 32 B - 5`. -/

namespace CollatzConjecture.OneFamilyTernaryGateReturn

open CollatzConjecture OneFamilyBoundedRank

private theorem stepN_def (n : ℕ) :
    TriplingProfile214.stepN n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := rfl

/-- The value of the affine form `x = (a, s)` at the cofactor `t`. -/
def val (x : ℕ × ℕ) (t : ℕ) : ℕ := x.1 + x.2 * t

/-- One shortcut step on a form whose parity does not depend on `t`. -/
def stepF (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if x.2 % 2 = 0 then
    (if x.1 % 2 = 0 then some (x.1 / 2, x.2 / 2) else some ((3 * x.1 + 1) / 2, 3 * (x.2 / 2)))
  else none

/-- `n` uniform shortcut steps. -/
def walk : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, x => some x
  | n + 1, x => (stepF x).bind (walk n)

theorem stepF_sound {x y : ℕ × ℕ} (h : stepF x = some y) (t : ℕ) :
    shortcutStep (val x t) = val y t := by
  obtain ⟨a, s⟩ := x
  rw [← TriplingProfile214.stepN_eq, stepN_def]
  unfold stepF at h
  unfold val
  simp only at h ⊢
  by_cases hs : s % 2 = 0
  · obtain ⟨u, rfl⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
    have e : 2 * u * t = 2 * (u * t) := by ring
    have d : 2 * u / 2 = u := by omega
    rw [if_pos hs, d] at h
    by_cases ha : a % 2 = 0
    · rw [if_pos ha] at h
      cases h
      simp only
      rw [e]
      generalize u * t = m
      split_ifs <;> omega
    · rw [if_neg ha] at h
      cases h
      simp only
      rw [e, show 3 * u * t = 3 * (u * t) by ring]
      generalize u * t = m
      split_ifs <;> omega
  · rw [if_neg hs] at h
    cases h

theorem walk_sound : ∀ (n : ℕ) {x y : ℕ × ℕ}, walk n x = some y →
    ∀ t, shortcutStep^[n] (val x t) = val y t := by
  intro n
  induction n with
  | zero =>
    intro x y h t
    have e : x = y := by simpa [walk] using h
    rw [e]; rfl
  | succ n ih =>
    intro x y h t
    have h' : (stepF x).bind (walk n) = some y := h
    cases hz : stepF x with
    | none => rw [hz] at h'; simp at h'
    | some z =>
      rw [hz] at h'
      have hw : walk n z = some y := h'
      rw [Function.iterate_succ_apply, stepF_sound hz t]
      exact ih hw t

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; exact Iff.rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

/-- The family parent `c = 10 + 144 j` and its upper arm `9 c - 1 = 89 + 1296 j` as forms. -/
def gateLo (j : ℕ × ℕ) : ℕ × ℕ := (10 + 144 * j.1, 144 * j.2)
def gateHi (j : ℕ × ℕ) : ℕ × ℕ := (89 + 1296 * j.1, 1296 * j.2)

/-- `x` is at most `B / 196609` on the whole progression. -/
def isPaid (k x : ℕ × ℕ) : Prop :=
  0 < x.1 ∧ 196609 * x.1 ≤ 10 + 144 * k.1 ∧ 196609 * x.2 ≤ 144 * k.2

instance (k x : ℕ × ℕ) : Decidable (isPaid k x) := by unfold isPaid; infer_instance

inductive Move where
  | fwd (n : ℕ) (y : ℕ × ℕ)
  | back (n : ℕ) (y : ℕ × ℕ)
  | down (j : ℕ × ℕ)
  | up (j : ℕ × ℕ)
  | paid (y : ℕ × ℕ)

/-- One move from the current form `x` on the progression `k`. -/
def stepM (k x : ℕ × ℕ) : Move → Option (ℕ × ℕ)
  | .fwd n y => if walk n x = some y then some y else none
  | .back n y => if walk n y = some x then some y else none
  | .down j => if x = gateHi j ∧ j.1 < k.1 ∧ j.2 ≤ k.2 then some (gateLo j) else none
  | .up j => if x = gateLo j ∧ j.1 < k.1 ∧ j.2 ≤ k.2 then some (gateHi j) else none
  | .paid y => if isPaid k x ∧ isPaid k y then some y else none

/-- The checker. -/
def run (k : ℕ × ℕ) : List Move → ℕ × ℕ → Option (ℕ × ℕ)
  | [], x => some x
  | m :: ms, x => (stepM k x m).bind (run k ms)

private theorem val_gateLo (j : ℕ × ℕ) (t : ℕ) : val (gateLo j) t = 10 + 144 * val j t := by
  unfold val gateLo; simp only; ring

private theorem val_gateHi (j : ℕ × ℕ) (t : ℕ) : val (gateHi j) t = 9 * (10 + 144 * val j t) - 1 := by
  unfold val gateHi; simp only
  have e : 1296 * j.2 * t = 1296 * (j.2 * t) := by ring
  rw [e]
  generalize j.2 * t = m
  omega

private theorem gate_lt {j k : ℕ × ℕ} (h1 : j.1 < k.1) (h2 : j.2 ≤ k.2) (t : ℕ) :
    val j t < val k t := by
  unfold val
  have := Nat.mul_le_mul_right t h2
  omega

private theorem paid_label {P : ℕ → Prop} {k x : ℕ × ℕ} (t : ℕ)
    (lab : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * val k t → (P x ↔ P 1))
    (h : isPaid k x) : P (val x t) ↔ P 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  apply lab
  · unfold val; omega
  · unfold val
    have a := Nat.mul_le_mul_right t h2
    have e1 : 196609 * x.2 * t = 196609 * (x.2 * t) := by ring
    have e2 : 144 * k.2 * t = 144 * (k.2 * t) := by ring
    rw [e1, e2] at a
    generalize x.2 * t = m at a ⊢
    generalize k.2 * t = w at a ⊢
    omega

theorem stepM_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ × ℕ) (t : ℕ)
    (hq : ∀ j, j < val k t → TriplingProfile214.Q P (10 + 144 * j))
    (lab : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * val k t → (P x ↔ P 1))
    {x y : ℕ × ℕ} {m : Move} (h : stepM k x m = some y) : P (val x t) ↔ P (val y t) := by
  cases m with
  | fwd n z =>
    have h' : (if walk n x = some z then some z else none) = some y := h
    by_cases hw : walk n x = some z
    · rw [if_pos hw] at h'
      cases h'
      rw [← walk_sound n hw t]
      exact iter_label hp n _
    · rw [if_neg hw] at h'
      cases h'
  | back n z =>
    have h' : (if walk n z = some x then some z else none) = some y := h
    by_cases hw : walk n z = some x
    · rw [if_pos hw] at h'
      cases h'
      rw [← walk_sound n hw t]
      exact (iter_label hp n _).symm
    · rw [if_neg hw] at h'
      cases h'
  | down j =>
    have h' : (if x = gateHi j ∧ j.1 < k.1 ∧ j.2 ≤ k.2 then some (gateLo j) else none) = some y := h
    by_cases hw : x = gateHi j ∧ j.1 < k.1 ∧ j.2 ≤ k.2
    · rw [if_pos hw] at h'
      cases h'
      obtain ⟨hx, h1, h2⟩ := hw
      rw [hx, val_gateHi, val_gateLo]
      exact Iff.symm (hq _ (gate_lt h1 h2 t))
    · rw [if_neg hw] at h'
      cases h'
  | up j =>
    have h' : (if x = gateLo j ∧ j.1 < k.1 ∧ j.2 ≤ k.2 then some (gateHi j) else none) = some y := h
    by_cases hw : x = gateLo j ∧ j.1 < k.1 ∧ j.2 ≤ k.2
    · rw [if_pos hw] at h'
      cases h'
      obtain ⟨hx, h1, h2⟩ := hw
      rw [hx, val_gateHi, val_gateLo]
      exact hq _ (gate_lt h1 h2 t)
    · rw [if_neg hw] at h'
      cases h'
  | paid z =>
    have h' : (if isPaid k x ∧ isPaid k z then some z else none) = some y := h
    by_cases hw : isPaid k x ∧ isPaid k z
    · rw [if_pos hw] at h'
      cases h'
      exact (paid_label t lab hw.1).trans (paid_label t lab hw.2).symm
    · rw [if_neg hw] at h'
      cases h'

theorem run_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ × ℕ) (t : ℕ)
    (hq : ∀ j, j < val k t → TriplingProfile214.Q P (10 + 144 * j))
    (lab : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * val k t → (P x ↔ P 1)) :
    ∀ (ms : List Move) {x y : ℕ × ℕ}, run k ms x = some y → (P (val x t) ↔ P (val y t)) := by
  intro ms
  induction ms with
  | nil =>
    intro x y h
    have e : x = y := by simpa [run] using h
    rw [e]
  | cons m ms ih =>
    intro x y h
    have h' : (stepM k x m).bind (run k ms) = some y := h
    cases hz : stepM k x m with
    | none => rw [hz] at h'; simp at h'
    | some z =>
      rw [hz] at h'
      have hw : run k ms z = some y := h'
      exact (stepM_sound hp k t hq lab hz).trans (ih hw)

/-- **The parametrized theorem.** A checked certificate from `B` to `9 B - 1` on the progression
`k = k₀ + k₁ t` proves the induction step of the one-family chain for every `t`. -/
theorem step_of_cert {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ × ℕ)
    (ms : List Move) (h : run k ms (gateLo k) = some (gateHi k)) (t : ℕ) : Step P (val k t) := by
  intro hq lab
  have e := run_sound hp k t hq lab ms h
  rw [val_gateLo, val_gateHi] at e
  exact e

/-- The height-11 certificate: two gates, no label. -/
def cert11 : List Move :=
  [.fwd 4 (334100, 531441), .back 18 (gateHi (10300, 16384)), .down (10300, 16384),
   .fwd 6 (208577, 331776), .back 4 (gateLo (7725, 12288)), .up (7725, 12288),
   .fwd 16 (27062090, 43046721), .back 4 (gateHi (12374, 19683))]

theorem cert11_ok : run (12374, 19683) cert11 (gateLo (12374, 19683)) = some (gateHi (12374, 19683)) := by
  decide +kernel

/-- **Height 11.** The induction step on the whole ternary class `k ≡ 12374 (mod 3^9)`. -/
theorem height11_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Step P (12374 + 19683 * t) :=
  step_of_cert hp (12374, 19683) cert11 cert11_ok t

/-- The same statement as a ternary tail of the parent: `3^11 ∣ B - 10396`. -/
theorem height11_tail {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (tail : (10 + 144 * k) % 3 ^ 11 = 10396) : Step P k := by
  norm_num at tail
  obtain ⟨t, rfl⟩ : ∃ t, k = 12374 + 19683 * t := ⟨k / 19683, by omega⟩
  exact height11_step hp t

/-- The height-12 certificate (`k ≡ 19772 mod 3^10`), same shape with one more odd step on each arm:
`T^19 (9 c₁ - 1) = T^4 B`, `T^6 c₁ = T^4 c₂`, `T^17 (9 c₂ - 1) = T^4 (9 B - 1)` for
`c₁ = 10 + 144 (10972 + 32768 t)`, `c₂ = 10 + 144 (8229 + 24576 t)`. -/
def cert12 : List Move :=
  [.fwd 4 (533846, 1594323), .back 19 (gateHi (10972, 32768)), .down (10972, 32768),
   .fwd 6 (222185, 663552), .back 4 (gateLo (8229, 24576)), .up (8229, 24576),
   .fwd 17 (43241516, 129140163), .back 4 (gateHi (19772, 59049))]

theorem cert12_ok : run (19772, 59049) cert12 (gateLo (19772, 59049)) = some (gateHi (19772, 59049)) := by
  decide +kernel

/-- **Height 12.** The induction step on the ternary class `k ≡ 19772 (mod 3^10)`. -/
theorem height12_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Step P (19772 + 59049 * t) :=
  step_of_cert hp (19772, 59049) cert12 cert12_ok t

/-- Two gate-free ternary tails found by the exhaustive search, besides the landed `3^39 ∣ 32 B - 5`:
`3^41 ∣ 256 B - 49` and `3^41 ∣ 128 B - 11`. In `k` they are single classes mod `3^39`. Both arms come
down a `-1` tower to labels below `B / 196609` (the `paid` move). -/
def cert49 : List Move :=
  [.fwd 4 (45439868289234014408, 109418989131512359209),
   .back 45 (1183529778020351, 2849934139195392), .paid (935134639423487, 2251799813685248),
   .fwd 51 (3680629331427955167038, 8862938119652501095929),
   .back 4 (gateHi (1682958084786444978, 4052555153018976267))]

theorem cert49_ok : run (1682958084786444978, 4052555153018976267) cert49
    (gateLo (1682958084786444978, 4052555153018976267)) =
    some (gateHi (1682958084786444978, 4052555153018976267)) := by
  decide +kernel

/-- **`3^41 ∣ 256 B - 49`.** Here `256 (10 + 144 k) - 49 = 9 (279 + 4096 k)` and `3^39 = 4052555153018976267`. -/
theorem tail49_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Step P (1682958084786444978 + 4052555153018976267 * t) :=
  step_of_cert hp (1682958084786444978, 4052555153018976267) cert49 cert49_ok t

theorem tail49_class : 3 ^ 39 = 4052555153018976267 ∧
    3 ^ 39 ∣ 279 + 4096 * 1682958084786444978 := by
  constructor
  · norm_num
  · norm_num

def cert11b : List Move :=
  [.fwd 4 (10632020916587382560, 109418989131512359209),
   .back 45 (276922311376895, 2849934139195392), .paid (218802813927423, 2251799813685248),
   .fwd 51 (861193694243577987350, 8862938119652501095929),
   .back 4 (gateHi (393778552466199354, 4052555153018976267))]

theorem cert11b_ok : run (393778552466199354, 4052555153018976267) cert11b
    (gateLo (393778552466199354, 4052555153018976267)) =
    some (gateHi (393778552466199354, 4052555153018976267)) := by
  decide +kernel

/-- **`3^41 ∣ 128 B - 11`.** Here `128 (10 + 144 k) - 11 = 9 (141 + 2048 k)`. -/
theorem tail11_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Step P (393778552466199354 + 4052555153018976267 * t) :=
  step_of_cert hp (393778552466199354, 4052555153018976267) cert11b cert11b_ok t

theorem tail11_class : 3 ^ 39 ∣ 141 + 2048 * 393778552466199354 := by
  norm_num

#print axioms step_of_cert
#print axioms height11_step
#print axioms height11_tail
#print axioms height12_step
#print axioms tail49_step
#print axioms tail11_step
end CollatzConjecture.OneFamilyTernaryGateReturn
