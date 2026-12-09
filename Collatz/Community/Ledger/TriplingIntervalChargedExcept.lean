import Collatz.Ledger.TriplingRevisedRank

/-! # The 38-interval when a list of classes is exempted from clause 3

`initial_interval_except` (in `TriplingIntervalChargedExceptTreeB`): let `W` be compatible except
that clause 3 of `TriplingRaisedWeightCompatible` may fail on the classes `b % m = r` listed in
`charged` (`CompatibleExcept charged W`). Then, under ranked tripling agreement below `B`, every
`n > 0` with `38 n < W B` has the label of `1`.

This is what charge propagation needs from the interval theorem. Every `TriplingRaisedWeightCompatible W`
is `CompatibleExcept` (`compatibleExcept_of_compatible`), and a weight that charges the classes of
`charged` by `2^20` is too. The cover (modules `…WordsA`, `…Words`, `…TreeA`, `…TreeB`) is the
tree of `TriplingInitialInterval38`. Every leaf whose gate helper can meet a charged class is
replaced:
- by a dyadic refinement keeping the original word on the halves whose helper avoids the class;
- by a gate-free descent;
- or by a new word whose gates pass `lightS`.

The route checker and its soundness proofs are those of `TriplingIntervalRoute` (copied, not
imported), with `lightS` in place of `light`. Part think-9d162ddb3649. -/

namespace CollatzConjecture.TriplingIntervalChargedExcept

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-! ## Cover trees (a private copy of the `TriplingDescentWords` API: importing
`TriplingIntervalRoute` clashes in `Collatz.Community` with `TriplingJointClock26Width150`) -/

inductive Tree where
  | leaf (word : List ℕ)
  | two (a b : Tree)
  | three (a b c : Tree)

def accepts (check : ℕ → ℕ → ℕ → List ℕ → Bool) (C : ℕ) :
    Tree → ℕ → ℕ → Bool
  | .leaf w, a, s => check a s C w
  | .two l r, a, s => accepts check C l a (2*s) && accepts check C r (a+s) (2*s)
  | .three l m r, a, s => accepts check C l a (3*s) &&
      accepts check C m (a+s) (3*s) && accepts check C r (a+2*s) (3*s)

theorem covers_tree {check : ℕ → ℕ → ℕ → List ℕ → Bool} {C : ℕ}
    (tree : Tree) (a s k : ℕ) (h : accepts check C tree a s=true) :
    ∃ u v j w, a+s*k=u+v*j ∧ check u v C w=true := by
  induction tree generalizing a s k with
  | leaf w => exact ⟨a,s,k,w,rfl,h⟩
  | two l r hl hr =>
    simp only [accepts,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · rw [e,show a+s*(2*j)=a+(2*s)*j by ring]
      exact hl _ _ _ h.1
    · rw [e,show a+s*(2*j+1)=a+s+(2*s)*j by ring]
      exact hr _ _ _ h.2
  | three l m r hl hm hr =>
    simp only [accepts,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · rw [e,show a+s*(3*j)=a+(3*s)*j by ring]
      exact hl _ _ _ h.1.1
    · rw [e,show a+s*(3*j+1)=a+s+(3*s)*j by ring]
      exact hm _ _ _ h.1.2
    · rw [e,show a+s*(3*j+2)=a+2*s+(3*s)*j by ring]
      exact hr _ _ _ h.2

theorem initial_segment_of_integer_descent {P : ℕ→Prop} {N : ℕ}
    (desc : ∀ n, 2 ≤ n → n ≤ N → ∃ m, 0 < m ∧ m < n ∧ (P n ↔ P m))
    (n : ℕ) (hp : 0 < n) (hn : n ≤ N) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=1
    · rw [h]
    · obtain ⟨m,hm,hmn,labels⟩ := desc n (by omega) hn
      exact labels.trans (ih m hmn hm (by omega))

/-- `TriplingRaisedWeightCompatible` with clause 3 exempting the classes `b % m = r` of `cls`. -/
def CompatibleExcept (cls : List (ℕ × ℕ)) (W : ℕ → ℕ) : Prop :=
  (∀ b, extendedTriplingWeight b ≤ W b) ∧ (∀ b, W b ≤ 1048576 * b) ∧
  (∀ b, extendedTriplingWeight b = b → (b % 4 ≠ 1 ∨ (3 * b + 1) % 512 = 128) →
    b % 262144 ≠ 194543 → (∀ p ∈ cls, b % p.1 ≠ p.2) → W b ≤ b)

theorem compatibleExcept_of_compatible (cls : List (ℕ × ℕ)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) : CompatibleExcept cls W :=
  ⟨hw.1, hw.2.1, fun b h1 h2 h3 _ => hw.2.2 b h1 h2 h3⟩

abbrev Form := ℕ × ℕ

def value (x : Form) (k : ℕ) : ℕ := x.1 + x.2 * k

def avoids (x : Form) (m r : ℕ) : Bool :=
  let g := x.2.gcd m
  decide (x.1 % g ≠ r % g)

theorem test_mod (a s k m r : ℕ) (ha : a % m = r) (hs : s % m = 0) : (a + s * k) % m = r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

theorem avoids_sound {x : Form} {m r : ℕ} (h : avoids x m r = true) (k : ℕ) :
    value x k % m ≠ r := by
  simp only [avoids, decide_eq_true_eq] at h
  intro eqn
  let g := x.2.gcd m
  have hmod := congrArg (fun n => n % g) eqn
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right x.2 m)] at hmod
  have zero : x.2 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x.2 m)
  have same := test_mod x.1 x.2 k g (x.1 % g) rfl zero
  exact h (same.symm.trans hmod)

/-- `TriplingAffineRoute.light` plus avoidance of every class of `cls`. -/
def lightS (cls : List (ℕ × ℕ)) (x : Form) : Bool :=
  avoids x 4 1 && avoids x 8192 2031 && avoids x 262144 194543 &&
  avoids x 4782969 1 && avoids x 4782969 4782952 &&
  avoids x 1099511627776 1099511627759 && avoids x 1099511627776 1099511627768 &&
  avoids x 1099511627776 1099511627775 && avoids x 1099511627776 0 &&
  cls.all (fun p => avoids x p.1 p.2)

theorem lightS_sound {cls : List (ℕ × ℕ)} {W : ℕ → ℕ} (hw : CompatibleExcept cls W)
    {c : Form} (h : lightS cls c = true) (k : ℕ) : W (value c k) ≤ value c k := by
  simp only [lightS, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h4, h8⟩, h262⟩, h31⟩, h317⟩, h217⟩, h28⟩, h21⟩, h20⟩, hS⟩ := h
  have mod4 := avoids_sound h4 k
  have mod16 : value c k % 16 ≠ 1 := by omega
  refine hw.2.2 _ ?_ (Or.inl mod4) (avoids_sound h262 k) ?_
  · simp [extendedTriplingWeight, mod16, avoids_sound h8 k, avoids_sound h31 k,
      avoids_sound h317 k, avoids_sound h217 k, avoids_sound h28 k,
      avoids_sound h21 k, avoids_sound h20 k]
  · intro p hp
    exact avoids_sound (List.all_eq_true.mp hS p hp) k

/-! ## The route checker of `TriplingIntervalRoute`, with an arbitrary affordability test -/

def move (afford : Form → Bool) (x : Form) : ℕ → Option Form
  | 0 => some (2 * x.1, 2 * x.2)
  | 1 => if x.1 % 2 = 0 ∧ x.2 % 2 = 0 then some (x.1 / 2, x.2 / 2) else none
  | 2 => if x.1 % 2 = 1 ∧ x.2 % 2 = 0 then some ((3 * x.1 + 1) / 2, 3 * x.2 / 2) else none
  | 3 => if x.1 % 3 = 2 ∧ x.2 % 3 = 0 then some ((2 * x.1 - 1) / 3, 2 * x.2 / 3) else none
  | 4 => if x.1 % 9 = 1 ∧ x.2 % 9 = 0 ∧ afford x = true then some (9 * x.1 - 1, 9 * x.2) else none
  | 5 => let y : Form := ((x.1 + 1) / 9, x.2 / 9)
         if x.1 % 81 = 8 ∧ x.2 % 81 = 0 ∧ afford y = true then some y else none
  | _ + 6 => none

def walk (afford : Form → Bool) (x : Form) : List ℕ → Option Form
  | [] => some x
  | op :: rest => (move afford x op).bind (fun y => walk afford y rest)

def checked (afford : Form → Bool) (a s : ℕ) (word : List ℕ) : Bool :=
  match walk afford (a, s) word with
  | none => false
  | some y => decide (0 < y.1 ∧ y.1 < a ∧ y.2 ≤ s)

/-- A helper is affordable at leaf `(a, s)` when it passes `lightS` and is at most `C` times the leaf. -/
def affordS (cls : List (ℕ × ℕ)) (a s C : ℕ) (x : Form) : Bool :=
  lightS cls x && decide (x.1 ≤ C * a ∧ x.2 ≤ C * s)

def checkS (cls : List (ℕ × ℕ)) (a s C : ℕ) (word : List ℕ) : Bool :=
  checked (affordS cls a s C) a s word

private theorem linear (k b t a s J L e f : ℕ) (h : J * b + e = L * a + f) (h' : J * t = L * s) :
    J * (b + t * k) + e = L * (a + s * k) + f := by
  nlinarith only [h, congrArg (fun v : ℕ => v * k) h']

private theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2 * n) ↔ P n := by
  have e : Even (2 * n) := by rw [Nat.even_iff]; omega
  simpa [shortcutStep, e] using hp (2 * n)

private theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hm : x % 2 = 1) (eqn : 2 * y = 3 * x + 1) : P x ↔ P y := by
  have odd : ¬Even x := by rw [Nat.even_iff]; omega
  have step : shortcutStep x = y := by rw [shortcutStep, ite_eq_right odd]; omega
  simpa [step] using hp x

private theorem move_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k % 9 = 1 → afford c = true →
      (P (value c k) ↔ P (9 * value c k - 1)))
    (x : Form) (op : ℕ) (y : Form) (hm : move afford x op = some y) :
    P (value x k) ↔ P (value y k) := by
  obtain ⟨a, s⟩ := x
  rcases op with _ | _ | _ | _ | _ | _ | op
  · simp [move] at hm; subst y
    simpa [value, Nat.mul_add, Nat.mul_assoc] using (double_label hp (a + s * k)).symm
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k (a / 2) (s / 2) a s 2 1 0 0 (by omega) (by omega)
      simp only [Nat.add_zero, Nat.one_mul] at eqn
      change P (a + s * k) ↔ P (a / 2 + s / 2 * k)
      nth_rw 1 [← eqn]; exact double_label hp _
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      apply odd_label hp (test_mod _ _ _ 2 1 h.1 h.2)
      exact linear k ((3 * a + 1) / 2) (3 * s / 2) a s 2 3 0 1 (by omega) (by omega)
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k ((2 * a - 1) / 3) (2 * s / 3) a s 3 2 1 0 (by omega) (by omega)
      simp only [Nat.add_zero] at eqn
      exact (odd_label hp (by omega) eqn.symm).symm
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k (9 * a - 1) (9 * s) a s 1 9 1 0 (by omega) (by omega)
      have mod := test_mod _ _ k _ _ h.1 h.2.1
      have pos : 0 < a + s * k := by omega
      have g := gate (a, s) pos mod h.2.2
      dsimp [value] at g ⊢
      apply g.trans; rw [show 9 * (a + s * k) - 1 = (9 * a - 1) + 9 * s * k by omega]
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k ((a + 1) / 9) (s / 9) a s 9 1 0 1 (by omega) (by omega)
      have mod := test_mod ((a + 1) / 9) (s / 9) k 9 1 (by omega) (by omega)
      have pos : 0 < (a + 1) / 9 + s / 9 * k := by omega
      have g := gate ((a + 1) / 9, s / 9) pos mod h.2.2
      dsimp [value] at g ⊢
      apply Iff.trans _ g.symm
      rw [show 9 * ((a + 1) / 9 + s / 9 * k) - 1 = a + s * k by omega]
    · contradiction
  · simp [move] at hm

private theorem walk_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k % 9 = 1 → afford c = true →
      (P (value c k) ↔ P (9 * value c k - 1)))
    (word : List ℕ) (x y : Form) (hw : walk afford x word = some y) :
    P (value x k) ↔ P (value y k) := by
  induction word generalizing x with
  | nil => simpa [walk] using congrArg (fun t => P (value t k)) (Option.some.inj hw) |> Iff.of_eq
  | cons op rest ih =>
    simp only [walk] at hw
    cases e : move afford x op with
    | none => simp [e] at hw
    | some z =>
      rw [e] at hw
      exact (move_label hp gate x op z e).trans (ih z hw)

private theorem checked_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s k : ℕ} {word : List ℕ} {afford : Form → Bool}
    (gate : ∀ c : Form, 0 < value c k → value c k % 9 = 1 → afford c = true →
      (P (value c k) ↔ P (9 * value c k - 1))) (h : checked afford a s word = true) :
    ∃ m, 0 < m ∧ m < a + s * k ∧ (P (a + s * k) ↔ P m) := by
  unfold checked at h
  cases e : walk afford (a, s) word with
  | none => simp [e] at h
  | some y =>
    simp only [e, decide_eq_true_eq] at h
    refine ⟨value y k, ?_, ?_, walk_label hp gate word (a, s) y e⟩
    · dsimp [value]; omega
    · have := Nat.mul_le_mul_right k h.2.2; dsimp [value]; omega

/-- Soundness of one leaf: a passing word gives a strictly smaller label at every member, when
every affordable helper is strictly below the parent weight. -/
theorem checkS_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {cls : List (ℕ × ℕ)} {W : ℕ → ℕ} (hw : CompatibleExcept cls W) {B a s C : ℕ}
    {word : List ℕ} (h : checkS cls a s C word = true) (k : ℕ)
    (below : TriplingAgreementBelowWith W P B) (budget : C * (a + s * k) < W B) :
    ∃ m, 0 < m ∧ m < a + s * k ∧ (P (a + s * k) ↔ P m) := by
  apply checked_sound hp _ h
  intro c hc hm aff
  simp only [affordS, Bool.and_eq_true, decide_eq_true_eq] at aff
  obtain ⟨hl, h1, h2⟩ := aff
  apply below _ hc hm
  have hle : value c k ≤ C * (a + s * k) := by
    dsimp [value]; nlinarith only [h1, Nat.mul_le_mul_right k h2]
  exact lt_of_le_of_lt ((lightS_sound hw hl k).trans hle) budget

end CollatzConjecture.TriplingIntervalChargedExcept

#print axioms CollatzConjecture.TriplingIntervalChargedExcept.checkS_sound
#print axioms CollatzConjecture.TriplingIntervalChargedExcept.lightS_sound
