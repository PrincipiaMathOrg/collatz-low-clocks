import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314NineCallerDescent

private abbrev Line := ℕ × ℕ
private def val (p : Line) (j : ℕ) := p.1 + p.2 * j

private def forward (p : Line) : Line := (shortcutStep p.1, shortcutSlope 1 p.1 * (p.2 / 2))
private def foot (p : Line) : Prop := p.2 = 2 * (p.2 / 2)

private theorem physical (p : Line) (hp : foot p) (j : ℕ) :
    shortcutStep (val p j) = val (forward p) j := by
  change p.2 = 2 * (p.2 / 2) at hp
  have step := shortcutIterate_add_pow 1 p.1 (p.2 / 2 * j)
  simp only [Function.iterate_one, pow_one] at step
  change shortcutStep (p.1+p.2*j) = shortcutStep p.1 + (shortcutSlope 1 p.1*(p.2/2))*j
  rw [Nat.mul_assoc, ← step, ← Nat.mul_assoc, ← hp]

private inductive Move | f | i | d | g deriving DecidableEq
private def dest (o : Move) (p : Line) : Line :=
  match o with
  | .f => forward p
  | .i => ((2*p.1-1)/3,2*p.2/3)
  | .d => (2*p.1,2*p.2)
  | .g => ((p.1-7)/8,p.2/8)

private def valid (o : Move) (p q : Line) : Prop :=
  match o with
  | .f => foot p ∧ forward p = q
  | .i | .d => foot q ∧ forward q = p
  | .g => p = (8*q.1+7,8*q.2) ∧ q.1 % 9 = 0 ∧ q.2 % 9 = 0 ∧ 0 < q.1

private instance footDec (p : Line) : Decidable (foot p) := inferInstanceAs (Decidable (_ = _))
private instance validDec (o : Move) (p q : Line) : Decidable (valid o p q) := by
  cases o <;> unfold valid <;> infer_instance

private abbrev Law (P : ℕ → Prop) := ∀ x, 0 < x → 9 ∣ x → P x → P (8*x+7)
private abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)

private theorem move_ok {P : ℕ → Prop} (inv : Inv P) (law : Law P) (o : Move)
    (p q : Line) (h : valid o p q) (j : ℕ) : P (val q j) → P (val p j) := by
  cases o with
  | f =>
    obtain ⟨hp, rfl⟩ := h
    rw [← physical p hp]; exact (inv _).mpr
  | i | d =>
    obtain ⟨hq, rfl⟩ := h
    rw [← physical q hq]; exact (inv _).mp
  | g =>
    obtain ⟨rfl,ha,hs,hpos⟩ := h
    have da : 9 ∣ q.1 := Nat.dvd_of_mod_eq_zero ha
    have ds : 9 ∣ q.2 := Nat.dvd_of_mod_eq_zero hs
    have good := law (val q j) (by unfold val; omega) (dvd_add da (dvd_mul_of_dvd_left ds j))
    change P (q.1+q.2*j) → P (8*q.1+7+(8*q.2)*j)
    have eq : 8*q.1+7+(8*q.2)*j = 8*val q j+7 := by unfold val; ring
    rw [eq]; exact good

private def route (p : Line) : List Move → Option Line
  | [] => some p
  | o::os => let q := dest o p; if valid o p q then route q os else none

private theorem transport {P : ℕ → Prop} (inv : Inv P) (law : Law P)
    (p q : Line) (os : List Move) (h : route p os = some q) (j : ℕ) :
    P (val q j) → P (val p j) := by
  induction os generalizing p with
  | nil =>
    simp only [route,Option.some.injEq] at h
    subst p; exact id
  | cons o os ih =>
    simp only [route] at h
    split at h
    next ok => exact fun endp => move_ok inv law o _ _ ok j (ih _ h endp)
    next => contradiction

private def drops (p : Line) (os : List Move) : Bool :=
  match route p os with
  | none => false
  | some q => decide (0 < q.1 ∧ q.1 < p.1 ∧ q.2 ≤ p.2)

private abbrev Lower (P : ℕ → Prop) (n : ℕ) := ∃ m, 0 < m ∧ m < n ∧ (P m → P n)

private theorem drops_ok {P : ℕ → Prop} (inv : Inv P) (law : Law P)
    (p : Line) (os : List Move) (h : drops p os = true) (j : ℕ) : Lower P (val p j) := by
  unfold drops at h
  split at h
  next => contradiction
  next q path =>
    simp only [decide_eq_true_eq] at h
    refine ⟨val q j, by unfold val; omega, ?_, transport inv law p q os path j⟩
    exact Nat.add_lt_add_of_lt_of_le h.2.1 (Nat.mul_le_mul_right _ h.2.2)


private inductive Cover
  | leaf (os : List Move)
  | two (first second : Cover)
  | three (first second third : Cover)

private def child (p : Line) (d r : ℕ) : Line := (p.1+p.2*r,p.2*d)

private theorem val_child (p : Line) (d r j : ℕ) :
    val (child p d r) j = val p (r+d*j) := by simp [child,val]; ring

private def covers (p : Line) : Cover → Bool
  | .leaf os => drops p os
  | .two a b => covers (child p 2 0) a && covers (child p 2 1) b
  | .three a b c => covers (child p 3 0) a && covers (child p 3 1) b && covers (child p 3 2) c

private theorem cover_ok {P : ℕ → Prop} (inv : Inv P) (law : Law P)
    (tree : Cover) (p : Line) (ok : covers p tree = true) (j : ℕ) : Lower P (val p j) := by
  induction tree generalizing p j with
  | leaf os => exact drops_ok inv law p os ok j
  | two a b ha hb =>
    simp only [covers,Bool.and_eq_true] at ok
    rcases (show j=0+2*(j/2) ∨ j=1+2*(j/2) by omega) with h | h
    · simpa only [val_child,← h] using ha _ ok.1 (j/2)
    · simpa only [val_child,← h] using hb _ ok.2 (j/2)
  | three a b c ha hb hc =>
    simp only [covers,Bool.and_eq_true] at ok
    rcases (show j=0+3*(j/3) ∨ j=1+3*(j/3) ∨ j=2+3*(j/3) by omega) with h | h | h
    · simpa only [val_child,← h] using ha _ ok.1.1 (j/3)
    · simpa only [val_child,← h] using hb _ ok.1.2 (j/3)
    · simpa only [val_child,← h] using hc _ ok.2 (j/3)


private def w0 : List Move := [.f]
private def w1 : List Move := [.i]
private def w2 : List Move := [.f,.f]
private def w3 : List Move := [.d,.i,.i]
private def w4 : List Move := [.f,.f,.f,.f]
private def w5 : List Move := [.f,.f,.f,.f,.f]
private def w6 : List Move := [.f,.f,.f,.f,.f]
private def w7 : List Move := [.f,.f,.f,.f,.f,.f,.i]
private def w8 : List Move := [.g]
private def w9 : List Move := [.d,.i,.d,.i,.i,.i]
private def w10 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g]
private def w11 : List Move := [.f,.f,.f,.f,.f,.f,.f]
private def w12 : List Move := [.f,.f,.f,.f,.f,.f,.f]
private def w13 : List Move := [.f,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.i]
private def w14 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w15 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.i,.g]
private def w16 : List Move := [.f,.d,.d,.d,.d,.i,.i,.i,.g]
private def w17 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g]
private def w18 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f]
private def w19 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f]
private def w20 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f]
private def w21 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f]
private def w22 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f]
private def w23 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.i,.i]
private def w24 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w25 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f]
private def w26 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.g]
private def w27 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f]
private def w28 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f]
private def w29 : List Move := [.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g]
private def w30 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f]
private def w31 : List Move := [.f,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f]
private def w32 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w33 : List Move := [.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f]
private def w34 : List Move := [.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f]
private def w35 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.g]
private def w36 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w37 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w38 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w39 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w40 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.i,.i,.i]
private def w41 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w42 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f]
private def w43 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.i,.i,.g,.f,.f,.f,.f]
private def w44 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f]
private def w45 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w46 : List Move := [.d,.i,.d,.i,.i,.d,.i,.i,.i]
private def w47 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g]
private def w48 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f]
private def w49 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f]
private def w50 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.i,.g]
private def w51 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.g]
private def w52 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w53 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w54 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w55 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w56 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.i]
private def w57 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.i]
private def w58 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.i,.i,.i,.i]
private def w59 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f]
private def w60 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f]
private def w61 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w62 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w63 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w64 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.i,.i,.i,.i]
private def w65 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.i,.i,.i,.g]
private def w66 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.i]
private def w67 : List Move := [.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w68 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w69 : List Move := [.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w70 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.g]
private def w71 : List Move := [.f,.d,.d,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f]
private def w72 : List Move := [.f,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f]
private def w73 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f]
private def w74 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w75 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f]
private def w76 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w77 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.i,.i]
private def w78 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.g]
private def w79 : List Move := [.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w80 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w81 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.i,.i]
private def w82 : List Move := [.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w83 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w84 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g]
private def w85 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.i,.i,.i,.g]
private def w86 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w87 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w88 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f]
private def w89 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w90 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.i,.i,.i,.i]
private def w91 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.i,.i,.i,.g]
private def w92 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f]
private def w93 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w94 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w95 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.d,.i,.i,.i,.i,.g,.f,.f,.g,.f,.f,.g]
private def w96 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w97 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f]
private def w98 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w99 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.d,.d,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f]
private def w100 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.i,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w101 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.i]
private def w102 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f]
private def w103 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w104 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w105 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w106 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w107 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w108 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.i,.d,.d,.i,.i,.i,.g]
private def w109 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w110 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f]
private def w111 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w112 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w113 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w114 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.g]
private def w115 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w116 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.i,.i,.i,.g]
private def w117 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.i,.i,.i,.i,.g]
private def w118 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w119 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w120 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.d,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f]
private def w121 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w122 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.g]
private def w123 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.g]
private def w124 : List Move := [.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w125 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w126 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w127 : List Move := [.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w128 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.i,.i,.i,.i,.g]
private def w129 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w130 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w131 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.g]
private def w132 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.i,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w133 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w134 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w135 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.i]
private def w136 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w137 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w138 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w139 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w140 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w141 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w142 : List Move := [.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w143 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w144 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w145 : List Move := [.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.g]
private def w146 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.i,.i,.g,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w147 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.i,.d,.d,.i,.i,.i,.g,.f]
private def w148 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.i,.g,.f,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w149 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w150 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.i,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w151 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.i,.i]
private def w152 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w153 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w154 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w155 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.i,.i,.i,.i,.g]
private def w156 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.d,.i,.i,.i,.g]
private def w157 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f]
private def w158 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w159 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w160 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w161 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w162 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w163 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w164 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w165 : List Move := [.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w166 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w167 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w168 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.i,.i]
private def w169 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.i,.d,.i,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w170 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f]
private def w171 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w172 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w173 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w174 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i]
private def w175 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w176 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w177 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.g,.f,.f,.f,.f,.f]
private def w178 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w179 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.i]
private def w180 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w181 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w182 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w183 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w184 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.i,.i,.d,.d,.i,.i,.i,.g]
private def w185 : List Move := [.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.g]
private def w186 : List Move := [.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.i,.g,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.g]
private def w187 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w188 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.g]
private def w189 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w190 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w191 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w192 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.i,.i,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w193 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w194 : List Move := [.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w195 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w196 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w197 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w198 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.g,.f,.f,.f,.f,.f,.f,.f]
private def w199 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w200 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w201 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w202 : List Move := [.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i,.i]
private def w203 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.i,.i,.d,.d,.i,.i,.i,.g]
private def w204 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.d,.d,.d,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w205 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w206 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.i,.d,.d,.d,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w207 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.i,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w208 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w209 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w210 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w211 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.d,.d,.i,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w212 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w213 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.i,.d,.i,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w214 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w215 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w216 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w217 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w218 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f]
private def w219 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f]
private def w220 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w221 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i,.i]
private def w222 : List Move := [.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i,.g,.f,.f,.f]
private def w223 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.d,.i,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w224 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w225 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f]
private def w226 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.d,.d,.i,.i,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f]
private def w227 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.g]
private def w228 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.i,.d,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w229 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.i,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w230 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w231 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w232 : List Move := [.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w233 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w234 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w235 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w236 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w237 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w238 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.i,.i,.i,.d,.d,.i,.i,.i,.g]
private def w239 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.d,.i,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f]
private def w240 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w241 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w242 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w243 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w244 : List Move := [.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w245 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.i,.i,.g,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w246 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w247 : List Move := [.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.i,.g]
private def w248 : List Move := [.f,.d,.d,.d,.d,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i]
private def w249 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.d,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w250 : List Move := [.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w251 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.i,.i,.d,.d,.i,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w252 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w253 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w254 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w255 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.i,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f]
private def w256 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w257 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.d,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w258 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.i,.i]
private def w259 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.i,.i,.i,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w260 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.i,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w261 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.d,.d,.i,.d,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.g,.f,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f]
private def w262 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.i,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w263 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.i,.i,.i,.d,.d,.i,.d,.d,.i,.i,.i,.i,.g,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w264 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.d,.i,.i,.d,.d,.d,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w265 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.i,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f]
private def w266 : List Move := [.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.d,.i,.i,.d,.i,.i,.d,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w267 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.i,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.i]
private def w268 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.i,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w269 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w270 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.i,.d,.d,.d,.i,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f]
private def w271 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.d,.d,.i,.i,.i,.d,.i,.d,.i,.d,.d,.i,.i,.i,.i,.g,.f,.f,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w272 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.i,.d,.d,.i,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.g]
private def w273 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.d,.d,.i,.d,.d,.i,.i,.d,.d,.d,.i,.i,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w274 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.d,.d,.d,.d,.i,.d,.d,.d,.i,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w275 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.i,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g]
private def w276 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.d,.d,.i,.i,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.i,.g]
private def w277 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.d,.d,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.i,.d,.d,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.i]
private def w278 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.d,.d,.d,.d,.i,.d,.d,.d,.d,.d,.i,.i,.d,.d,.i,.d,.i,.d,.i,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
private def w279 : List Move := [.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.d,.d,.i,.i,.i,.i,.d,.d,.d,.d,.d,.d,.i,.i,.i,.i,.d,.d,.i,.d,.d,.d,.i,.i,.i,.g,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]

private theorem two_checked (p : Line) (a b : Cover) (ha : covers (child p 2 0) a = true)
    (hb : covers (child p 2 1) b = true) : covers p (.two a b) = true := by
  simp only [covers,ha,hb,Bool.and_self]
private theorem three_checked (p : Line) (a b c : Cover) (ha : covers (child p 3 0) a = true)
    (hb : covers (child p 3 1) b = true) (hc : covers (child p 3 2) c = true) :
    covers p (.three a b c) = true := by simp only [covers,ha,hb,hc,Bool.and_self]
private def p0 : Cover := .three (.leaf w99) (.leaf w210) (.leaf w181)
private def p1 : Cover := .three (.leaf w151) (.leaf w110) p0
private theorem ck1r0 : covers (763,6912) (.leaf w151) = true := by decide +kernel
private theorem ck1r1 : covers (3067,6912) (.leaf w110) = true := by decide +kernel
private theorem ck1r2 : covers (5371,6912) p0 = true := by decide +kernel
private theorem ck1 : covers (763,2304) p1 = true := three_checked _ _ _ _ ck1r0 ck1r1 ck1r2
private def p2 : Cover := .two p1 (.leaf w19)
private theorem ck2r1 : covers (1915,2304) (.leaf w19) = true := by decide +kernel
private theorem ck2 : covers (763,1152) p2 = true := two_checked _ _ _ ck1 ck2r1
private def p3 : Cover := .two (.leaf w12) p2
private theorem ck3r0 : covers (187,1152) (.leaf w12) = true := by decide +kernel
private theorem ck3 : covers (187,576) p3 = true := two_checked _ _ _ ck3r0 ck2
private def p4 : Cover := .three (.leaf w194) (.leaf w253) (.leaf w252)
private def p5 : Cover := .two (.leaf w53) p4
private def p6 : Cover := .two p5 (.leaf w132)
private theorem ck6r0 : covers (8539,41472) p5 = true := by decide +kernel
private theorem ck6r1 : covers (29275,41472) (.leaf w132) = true := by decide +kernel
private theorem ck6 : covers (8539,20736) p6 = true := two_checked _ _ _ ck6r0 ck6r1
private def p7 : Cover := .three (.leaf w212) p6 (.leaf w205)
private theorem ck7r0 : covers (1627,20736) (.leaf w212) = true := by decide +kernel
private theorem ck7r2 : covers (15451,20736) (.leaf w205) = true := by decide +kernel
private theorem ck7 : covers (1627,6912) p7 = true := three_checked _ _ _ _ ck7r0 ck6 ck7r2
private def p8 : Cover := .three (.leaf w137) (.leaf w99) (.leaf w135)
private def p9 : Cover := .three p7 (.leaf w76) p8
private theorem ck9r1 : covers (3931,6912) (.leaf w76) = true := by decide +kernel
private theorem ck9r2 : covers (6235,6912) p8 = true := by decide +kernel
private theorem ck9 : covers (1627,2304) p9 = true := three_checked _ _ _ _ ck7 ck9r1 ck9r2
private def p10 : Cover := .two (.leaf w21) p9
private theorem ck10r0 : covers (475,2304) (.leaf w21) = true := by decide +kernel
private theorem ck10 : covers (475,1152) p10 = true := two_checked _ _ _ ck10r0 ck9
private def p11 : Cover := .three (.leaf w137) (.leaf w99) (.leaf w135)
private def p12 : Cover := .three (.leaf w137) (.leaf w135) (.leaf w99)
private def p13 : Cover := .two (.leaf w38) p12
private def p14 : Cover := .two p11 p13
private theorem ck14r0 : covers (1051,6912) p11 = true := by decide +kernel
private theorem ck14r1 : covers (4507,6912) p13 = true := by decide +kernel
private theorem ck14 : covers (1051,3456) p14 = true := two_checked _ _ _ ck14r0 ck14r1
private def p15 : Cover := .three (.leaf w185) (.leaf w102) (.leaf w279)
private def p16 : Cover := .two p15 (.leaf w57)
private def p17 : Cover := .two (.leaf w271) p16
private theorem ck17r0 : covers (31003,124416) (.leaf w271) = true := by decide +kernel
private theorem ck17r1 : covers (93211,124416) p16 = true := by decide +kernel
private theorem ck17 : covers (31003,62208) p17 = true := two_checked _ _ _ ck17r0 ck17r1
private def p18 : Cover := .three (.leaf w34) p17 (.leaf w122)
private theorem ck18r0 : covers (10267,62208) (.leaf w34) = true := by decide +kernel
private theorem ck18r2 : covers (51739,62208) (.leaf w122) = true := by decide +kernel
private theorem ck18 : covers (10267,20736) p18 = true := three_checked _ _ _ _ ck18r0 ck17 ck18r2
private def p19 : Cover := .three (.leaf w211) p18 (.leaf w174)
private theorem ck19r0 : covers (3355,20736) (.leaf w211) = true := by decide +kernel
private theorem ck19r2 : covers (17179,20736) (.leaf w174) = true := by decide +kernel
private theorem ck19 : covers (3355,6912) p19 = true := three_checked _ _ _ _ ck19r0 ck18 ck19r2
private def p20 : Cover := .three (.leaf w194) (.leaf w268) (.leaf w267)
private def p21 : Cover := .three (.leaf w174) (.leaf w242) p20
private theorem ck21r0 : covers (6811,41472) (.leaf w174) = true := by decide +kernel
private theorem ck21r1 : covers (20635,41472) (.leaf w242) = true := by decide +kernel
private theorem ck21r2 : covers (34459,41472) p20 = true := by decide +kernel
private theorem ck21 : covers (6811,13824) p21 = true := three_checked _ _ _ _ ck21r0 ck21r1 ck21r2
private def p22 : Cover := .two p21 (.leaf w38)
private theorem ck22r1 : covers (13723,13824) (.leaf w38) = true := by decide +kernel
private theorem ck22 : covers (6811,6912) p22 = true := two_checked _ _ _ ck21 ck22r1
private def p23 : Cover := .two p19 p22
private theorem ck23 : covers (3355,3456) p23 = true := two_checked _ _ _ ck19 ck22
private def p24 : Cover := .three p14 (.leaf w76) p23
private theorem ck24r1 : covers (2203,3456) (.leaf w76) = true := by decide +kernel
private theorem ck24 : covers (1051,1152) p24 = true := three_checked _ _ _ _ ck14 ck24r1 ck23
private def p25 : Cover := .two p10 p24
private theorem ck25 : covers (475,576) p25 = true := two_checked _ _ _ ck10 ck24
private def p26 : Cover := .two p3 p25
private theorem ck26 : covers (187,288) p26 = true := two_checked _ _ _ ck3 ck25
private def p27 : Cover := .two (.leaf w5) p26
private theorem ck27r0 : covers (43,288) (.leaf w5) = true := by decide +kernel
private theorem ck27 : covers (43,144) p27 = true := two_checked _ _ _ ck27r0 ck26
private def p28 : Cover := .two (.leaf w21) (.leaf w86)
private def p29 : Cover := .two (.leaf w86) (.leaf w21)
private def p30 : Cover := .three (.leaf w9) p28 p29
private theorem ck30r0 : covers (91,10368) (.leaf w9) = true := by decide +kernel
private theorem ck30r1 : covers (3547,10368) p28 = true := by decide +kernel
private theorem ck30r2 : covers (7003,10368) p29 = true := by decide +kernel
private theorem ck30 : covers (91,3456) p30 = true := three_checked _ _ _ _ ck30r0 ck30r1 ck30r2
private def p31 : Cover := .two p30 (.leaf w63)
private theorem ck31r1 : covers (1819,3456) (.leaf w63) = true := by decide +kernel
private theorem ck31 : covers (91,1728) p31 = true := two_checked _ _ _ ck30 ck31r1
private def p32 : Cover := .two (.leaf w86) (.leaf w21)
private def p33 : Cover := .two (.leaf w63) p32
private def p34 : Cover := .three p31 p33 (.leaf w29)
private theorem ck34r1 : covers (667,1728) p33 = true := by decide +kernel
private theorem ck34r2 : covers (1243,1728) (.leaf w29) = true := by decide +kernel
private theorem ck34 : covers (91,576) p34 = true := three_checked _ _ _ _ ck31 ck34r1 ck34r2
private def p35 : Cover := .two (.leaf w62) (.leaf w12)
private def p36 : Cover := .two p34 p35
private theorem ck36r1 : covers (379,576) p35 = true := by decide +kernel
private theorem ck36 : covers (91,288) p36 = true := two_checked _ _ _ ck34 ck36r1
private def p37 : Cover := .two p36 (.leaf w5)
private theorem ck37r1 : covers (235,288) (.leaf w5) = true := by decide +kernel
private theorem ck37 : covers (91,144) p37 = true := two_checked _ _ _ ck36 ck37r1
private def p38 : Cover := .three p27 p37 (.leaf w3)
private theorem ck38r2 : covers (139,144) (.leaf w3) = true := by decide +kernel
private theorem ck38 : covers (43,48) p38 = true := three_checked _ _ _ _ ck27 ck37 ck38r2
private def p39 : Cover := .two (.leaf w4) p38
private theorem ck39r0 : covers (19,48) (.leaf w4) = true := by decide +kernel
private theorem ck39 : covers (19,24) p39 = true := two_checked _ _ _ ck39r0 ck38
private def p40 : Cover := .three (.leaf w124) (.leaf w226) (.leaf w118)
private def p41 : Cover := .three (.leaf w118) (.leaf w226) (.leaf w124)
private def p42 : Cover := .two p41 (.leaf w57)
private def p43 : Cover := .two p40 p42
private theorem ck43r0 : covers (6939,41472) p40 = true := by decide +kernel
private theorem ck43r1 : covers (27675,41472) p42 = true := by decide +kernel
private theorem ck43 : covers (6939,20736) p43 = true := two_checked _ _ _ ck43r0 ck43r1
private def p44 : Cover := .three (.leaf w216) p43 (.leaf w27)
private theorem ck44r0 : covers (27,20736) (.leaf w216) = true := by decide +kernel
private theorem ck44r2 : covers (13851,20736) (.leaf w27) = true := by decide +kernel
private theorem ck44 : covers (27,6912) p44 = true := three_checked _ _ _ _ ck44r0 ck43 ck44r2
private def p45 : Cover := .two (.leaf w188) (.leaf w38)
private def p46 : Cover := .two (.leaf w38) (.leaf w188)
private def p47 : Cover := .three (.leaf w27) p45 p46
private theorem ck47r0 : covers (3483,20736) (.leaf w27) = true := by decide +kernel
private theorem ck47r1 : covers (10395,20736) p45 = true := by decide +kernel
private theorem ck47r2 : covers (17307,20736) p46 = true := by decide +kernel
private theorem ck47 : covers (3483,6912) p47 = true := three_checked _ _ _ _ ck47r0 ck47r1 ck47r2
private def p48 : Cover := .two p44 p47
private theorem ck48 : covers (27,3456) p48 = true := two_checked _ _ _ ck44 ck47
private def p49 : Cover := .three (.leaf w175) (.leaf w97) (.leaf w69)
private def p50 : Cover := .two p49 (.leaf w38)
private def p51 : Cover := .three (.leaf w97) (.leaf w175) (.leaf w69)
private def p52 : Cover := .two p50 p51
private theorem ck52r0 : covers (1179,6912) p50 = true := by decide +kernel
private theorem ck52r1 : covers (4635,6912) p51 = true := by decide +kernel
private theorem ck52 : covers (1179,3456) p52 = true := two_checked _ _ _ ck52r0 ck52r1
private def p53 : Cover := .three p48 p52 (.leaf w74)
private theorem ck53r2 : covers (2331,3456) (.leaf w74) = true := by decide +kernel
private theorem ck53 : covers (27,1152) p53 = true := three_checked _ _ _ _ ck48 ck52 ck53r2
private def p54 : Cover := .two (.leaf w21) (.leaf w87)
private def p55 : Cover := .two (.leaf w87) (.leaf w21)
private def p56 : Cover := .three (.leaf w74) p54 p55
private theorem ck56r0 : covers (603,3456) (.leaf w74) = true := by decide +kernel
private theorem ck56r1 : covers (1755,3456) p54 = true := by decide +kernel
private theorem ck56r2 : covers (2907,3456) p55 = true := by decide +kernel
private theorem ck56 : covers (603,1152) p56 = true := three_checked _ _ _ _ ck56r0 ck56r1 ck56r2
private def p57 : Cover := .two p53 p56
private theorem ck57 : covers (27,576) p57 = true := two_checked _ _ _ ck53 ck56
private def p58 : Cover := .three (.leaf w97) (.leaf w170) (.leaf w69)
private def p59 : Cover := .two p58 (.leaf w19)
private def p60 : Cover := .three (.leaf w114) p59 (.leaf w112)
private theorem ck60r0 : covers (891,3456) (.leaf w114) = true := by decide +kernel
private theorem ck60r1 : covers (2043,3456) p59 = true := by decide +kernel
private theorem ck60r2 : covers (3195,3456) (.leaf w112) = true := by decide +kernel
private theorem ck60 : covers (891,1152) p60 = true := three_checked _ _ _ _ ck60r0 ck60r1 ck60r2
private def p61 : Cover := .two (.leaf w12) p60
private theorem ck61r0 : covers (315,1152) (.leaf w12) = true := by decide +kernel
private theorem ck61 : covers (315,576) p61 = true := two_checked _ _ _ ck61r0 ck60
private def p62 : Cover := .two p57 p61
private theorem ck62 : covers (27,288) p62 = true := two_checked _ _ _ ck57 ck61
private def p63 : Cover := .three (.leaf w231) (.leaf w157) (.leaf w236)
private def p64 : Cover := .two p63 (.leaf w55)
private def p65 : Cover := .two p64 (.leaf w130)
private theorem ck65r0 : covers (17403,41472) p64 = true := by decide +kernel
private theorem ck65r1 : covers (38139,41472) (.leaf w130) = true := by decide +kernel
private theorem ck65 : covers (17403,20736) p65 = true := two_checked _ _ _ ck65r0 ck65r1
private def p66 : Cover := .three (.leaf w207) (.leaf w65) p65
private theorem ck66r0 : covers (3579,20736) (.leaf w207) = true := by decide +kernel
private theorem ck66r1 : covers (10491,20736) (.leaf w65) = true := by decide +kernel
private theorem ck66 : covers (3579,6912) p66 = true := three_checked _ _ _ _ ck66r0 ck66r1 ck65
private def p67 : Cover := .three (.leaf w92) (.leaf w171) (.leaf w209)
private def p68 : Cover := .two (.leaf w55) p67
private def p69 : Cover := .two (.leaf w130) p68
private theorem ck69r0 : covers (5883,13824) (.leaf w130) = true := by decide +kernel
private theorem ck69r1 : covers (12795,13824) p68 = true := by decide +kernel
private theorem ck69 : covers (5883,6912) p69 = true := two_checked _ _ _ ck69r0 ck69r1
private def p70 : Cover := .three (.leaf w111) p66 p69
private theorem ck70r0 : covers (1275,6912) (.leaf w111) = true := by decide +kernel
private theorem ck70 : covers (1275,2304) p70 = true := three_checked _ _ _ _ ck70r0 ck66 ck69
private def p71 : Cover := .two (.leaf w19) p70
private theorem ck71r0 : covers (123,2304) (.leaf w19) = true := by decide +kernel
private theorem ck71 : covers (123,1152) p71 = true := two_checked _ _ _ ck71r0 ck70
private def p72 : Cover := .two p71 (.leaf w12)
private theorem ck72r1 : covers (699,1152) (.leaf w12) = true := by decide +kernel
private theorem ck72 : covers (123,576) p72 = true := two_checked _ _ _ ck71 ck72r1
private def p73 : Cover := .two (.leaf w38) (.leaf w187)
private def p74 : Cover := .three (.leaf w166) (.leaf w235) (.leaf w116)
private def p75 : Cover := .three (.leaf w64) (.leaf w139) p74
private theorem ck75r0 : covers (3867,41472) (.leaf w64) = true := by decide +kernel
private theorem ck75r1 : covers (17691,41472) (.leaf w139) = true := by decide +kernel
private theorem ck75r2 : covers (31515,41472) p74 = true := by decide +kernel
private theorem ck75 : covers (3867,13824) p75 = true := three_checked _ _ _ _ ck75r0 ck75r1 ck75r2
private def p76 : Cover := .three (.leaf w116) (.leaf w235) (.leaf w166)
private def p77 : Cover := .three (.leaf w64) p76 (.leaf w139)
private theorem ck77r0 : covers (24603,82944) (.leaf w64) = true := by decide +kernel
private theorem ck77r1 : covers (52251,82944) p76 = true := by decide +kernel
private theorem ck77r2 : covers (79899,82944) (.leaf w139) = true := by decide +kernel
private theorem ck77 : covers (24603,27648) p77 = true := three_checked _ _ _ _ ck77r0 ck77r1 ck77r2
private def p78 : Cover := .two (.leaf w57) p77
private theorem ck78r0 : covers (10779,27648) (.leaf w57) = true := by decide +kernel
private theorem ck78 : covers (10779,13824) p78 = true := two_checked _ _ _ ck78r0 ck77
private def p79 : Cover := .two p75 p78
private theorem ck79 : covers (3867,6912) p79 = true := two_checked _ _ _ ck75 ck78
private def p80 : Cover := .two p73 p79
private theorem ck80r0 : covers (411,6912) p73 = true := by decide +kernel
private theorem ck80 : covers (411,3456) p80 = true := two_checked _ _ _ ck80r0 ck79
private def p81 : Cover := .three (.leaf w208) (.leaf w92) (.leaf w133)
private def p82 : Cover := .two (.leaf w38) (.leaf w190)
private def p83 : Cover := .two p81 p82
private theorem ck83r0 : covers (1563,6912) p81 = true := by decide +kernel
private theorem ck83r1 : covers (5019,6912) p82 = true := by decide +kernel
private theorem ck83 : covers (1563,3456) p83 = true := two_checked _ _ _ ck83r0 ck83r1
private def p84 : Cover := .three p80 p83 (.leaf w113)
private theorem ck84r2 : covers (2715,3456) (.leaf w113) = true := by decide +kernel
private theorem ck84 : covers (411,1152) p84 = true := three_checked _ _ _ _ ck80 ck83 ck84r2
private def p85 : Cover := .two (.leaf w53) (.leaf w109)
private def p86 : Cover := .three (.leaf w201) (.leaf w258) (.leaf w157)
private def p87 : Cover := .two p85 p86
private theorem ck87r0 : covers (4443,41472) p85 = true := by decide +kernel
private theorem ck87r1 : covers (25179,41472) p86 = true := by decide +kernel
private theorem ck87 : covers (4443,20736) p87 = true := two_checked _ _ _ ck87r0 ck87r1
private def p88 : Cover := .two (.leaf w53) (.leaf w109)
private def p89 : Cover := .two (.leaf w241) p88
private def p90 : Cover := .three p87 p89 (.leaf w65)
private theorem ck90r1 : covers (11355,20736) p89 = true := by decide +kernel
private theorem ck90r2 : covers (18267,20736) (.leaf w65) = true := by decide +kernel
private theorem ck90 : covers (4443,6912) p90 = true := three_checked _ _ _ _ ck87 ck90r1 ck90r2
private def p91 : Cover := .three (.leaf w239) (.leaf w133) (.leaf w92)
private def p92 : Cover := .two (.leaf w53) (.leaf w109)
private def p93 : Cover := .two p91 p92
private theorem ck93r0 : covers (6747,13824) p91 = true := by decide +kernel
private theorem ck93r1 : covers (13659,13824) p92 = true := by decide +kernel
private theorem ck93 : covers (6747,6912) p93 = true := two_checked _ _ _ ck93r0 ck93r1
private def p94 : Cover := .three (.leaf w149) p90 p93
private theorem ck94r0 : covers (2139,6912) (.leaf w149) = true := by decide +kernel
private theorem ck94 : covers (2139,2304) p94 = true := three_checked _ _ _ _ ck94r0 ck90 ck93
private def p95 : Cover := .two (.leaf w21) p94
private theorem ck95r0 : covers (987,2304) (.leaf w21) = true := by decide +kernel
private theorem ck95 : covers (987,1152) p95 = true := two_checked _ _ _ ck95r0 ck94
private def p96 : Cover := .two p84 p95
private theorem ck96 : covers (411,576) p96 = true := two_checked _ _ _ ck84 ck95
private def p97 : Cover := .two p72 p96
private theorem ck97 : covers (123,288) p97 = true := two_checked _ _ _ ck72 ck96
private def p98 : Cover := .three p62 p97 (.leaf w15)
private theorem ck98r2 : covers (219,288) (.leaf w15) = true := by decide +kernel
private theorem ck98 : covers (27,96) p98 = true := three_checked _ _ _ _ ck62 ck97 ck98r2
private def p99 : Cover := .two p98 (.leaf w5)
private theorem ck99r1 : covers (75,96) (.leaf w5) = true := by decide +kernel
private theorem ck99 : covers (27,48) p99 = true := two_checked _ _ _ ck98 ck99r1
private def p100 : Cover := .two p99 (.leaf w4)
private theorem ck100r1 : covers (51,48) (.leaf w4) = true := by decide +kernel
private theorem ck100 : covers (27,24) p100 = true := two_checked _ _ _ ck99 ck100r1
private def p101 : Cover := .three (.leaf w1) p39 p100
private theorem ck101r0 : covers (11,24) (.leaf w1) = true := by decide +kernel
private theorem ck101 : covers (11,8) p101 = true := three_checked _ _ _ _ ck101r0 ck39 ck100
private def p102 : Cover := .two (.leaf w22) (.leaf w24)
private def p103 : Cover := .two (.leaf w22) (.leaf w24)
private def p104 : Cover := .three p102 (.leaf w10) p103
private theorem ck104r0 : covers (687,3456) p102 = true := by decide +kernel
private theorem ck104r1 : covers (1839,3456) (.leaf w10) = true := by decide +kernel
private theorem ck104r2 : covers (2991,3456) p103 = true := by decide +kernel
private theorem ck104 : covers (687,1152) p104 = true := three_checked _ _ _ _ ck104r0 ck104r1 ck104r2
private def p105 : Cover := .two (.leaf w14) p104
private theorem ck105r0 : covers (111,1152) (.leaf w14) = true := by decide +kernel
private theorem ck105 : covers (111,576) p105 = true := two_checked _ _ _ ck105r0 ck104
private def p106 : Cover := .two (.leaf w24) (.leaf w22)
private def p107 : Cover := .two p106 (.leaf w14)
private def p108 : Cover := .two (.leaf w24) (.leaf w22)
private def p109 : Cover := .two (.leaf w22) (.leaf w24)
private def p110 : Cover := .two (.leaf w24) (.leaf w22)
private def p111 : Cover := .three p108 p109 p110
private theorem ck111r0 : covers (1071,3456) p108 = true := by decide +kernel
private theorem ck111r1 : covers (2223,3456) p109 = true := by decide +kernel
private theorem ck111r2 : covers (3375,3456) p110 = true := by decide +kernel
private theorem ck111 : covers (1071,1152) p111 = true := three_checked _ _ _ _ ck111r0 ck111r1 ck111r2
private def p112 : Cover := .two (.leaf w14) p111
private theorem ck112r0 : covers (495,1152) (.leaf w14) = true := by decide +kernel
private theorem ck112 : covers (495,576) p112 = true := two_checked _ _ _ ck112r0 ck111
private def p113 : Cover := .three p105 p107 p112
private theorem ck113r1 : covers (303,576) p107 = true := by decide +kernel
private theorem ck113 : covers (111,192) p113 = true := three_checked _ _ _ _ ck105 ck113r1 ck112
private def p114 : Cover := .two (.leaf w7) p113
private theorem ck114r0 : covers (15,192) (.leaf w7) = true := by decide +kernel
private theorem ck114 : covers (15,96) p114 = true := two_checked _ _ _ ck114r0 ck113
private def p115 : Cover := .three (.leaf w164) (.leaf w31) (.leaf w196)
private def p116 : Cover := .two (.leaf w60) p115
private def p117 : Cover := .two (.leaf w42) p116
private theorem ck117r0 : covers (3519,41472) (.leaf w42) = true := by decide +kernel
private theorem ck117r1 : covers (24255,41472) p116 = true := by decide +kernel
private theorem ck117 : covers (3519,20736) p117 = true := two_checked _ _ _ ck117r0 ck117r1
private def p118 : Cover := .three (.leaf w72) (.leaf w145) (.leaf w107)
private def p119 : Cover := .three (.leaf w127) (.leaf w168) (.leaf w202)
private def p120 : Cover := .three p119 (.leaf w248) (.leaf w106)
private theorem ck120r0 : covers (452799,1492992) p119 = true := by decide +kernel
private theorem ck120r1 : covers (950463,1492992) (.leaf w248) = true := by decide +kernel
private theorem ck120r2 : covers (1448127,1492992) (.leaf w106) = true := by decide +kernel
private theorem ck120 : covers (452799,497664) p120 = true := three_checked _ _ _ _ ck120r0 ck120r1 ck120r2
private def p121 : Cover := .two (.leaf w84) p120
private theorem ck121r0 : covers (203967,497664) (.leaf w84) = true := by decide +kernel
private theorem ck121 : covers (203967,248832) p121 = true := two_checked _ _ _ ck121r0 ck120
private def p122 : Cover := .three p118 (.leaf w77) p121
private theorem ck122r0 : covers (38079,248832) p118 = true := by decide +kernel
private theorem ck122r1 : covers (121023,248832) (.leaf w77) = true := by decide +kernel
private theorem ck122 : covers (38079,82944) p122 = true := three_checked _ _ _ _ ck122r0 ck122r1 ck121
private def p123 : Cover := .two p122 (.leaf w60)
private theorem ck123r1 : covers (79551,82944) (.leaf w60) = true := by decide +kernel
private theorem ck123 : covers (38079,41472) p123 = true := two_checked _ _ _ ck122 ck123r1
private def p124 : Cover := .two (.leaf w42) p123
private theorem ck124r0 : covers (17343,41472) (.leaf w42) = true := by decide +kernel
private theorem ck124 : covers (17343,20736) p124 = true := two_checked _ _ _ ck124r0 ck123
private def p125 : Cover := .three p117 (.leaf w68) p124
private theorem ck125r1 : covers (10431,20736) (.leaf w68) = true := by decide +kernel
private theorem ck125 : covers (3519,6912) p125 = true := three_checked _ _ _ _ ck117 ck125r1 ck124
private def p126 : Cover := .two (.leaf w23) p125
private theorem ck126r0 : covers (63,6912) (.leaf w23) = true := by decide +kernel
private theorem ck126 : covers (63,3456) p126 = true := two_checked _ _ _ ck126r0 ck125
private def p127 : Cover := .three (.leaf w275) (.leaf w277) (.leaf w105)
private def p128 : Cover := .three (.leaf w251) (.leaf w262) p127
private theorem ck128r0 : covers (139455,497664) (.leaf w251) = true := by decide +kernel
private theorem ck128r1 : covers (305343,497664) (.leaf w262) = true := by decide +kernel
private theorem ck128r2 : covers (471231,497664) p127 = true := by decide +kernel
private theorem ck128 : covers (139455,165888) p128 = true := three_checked _ _ _ _ ck128r0 ck128r1 ck128r2
private def p129 : Cover := .two (.leaf w84) p128
private theorem ck129r0 : covers (56511,165888) (.leaf w84) = true := by decide +kernel
private theorem ck129 : covers (56511,82944) p129 = true := two_checked _ _ _ ck129r0 ck128
private def p130 : Cover := .two (.leaf w60) p129
private theorem ck130r0 : covers (15039,82944) (.leaf w60) = true := by decide +kernel
private theorem ck130 : covers (15039,41472) p130 = true := two_checked _ _ _ ck130r0 ck129
private def p131 : Cover := .three (.leaf w27) p130 (.leaf w140)
private theorem ck131r0 : covers (1215,41472) (.leaf w27) = true := by decide +kernel
private theorem ck131r2 : covers (28863,41472) (.leaf w140) = true := by decide +kernel
private theorem ck131 : covers (1215,13824) p131 = true := three_checked _ _ _ _ ck131r0 ck130 ck131r2
private def p132 : Cover := .two p131 (.leaf w42)
private theorem ck132r1 : covers (8127,13824) (.leaf w42) = true := by decide +kernel
private theorem ck132 : covers (1215,6912) p132 = true := two_checked _ _ _ ck131 ck132r1
private def p133 : Cover := .two p132 (.leaf w23)
private theorem ck133r1 : covers (4671,6912) (.leaf w23) = true := by decide +kernel
private theorem ck133 : covers (1215,3456) p133 = true := two_checked _ _ _ ck132 ck133r1
private def p134 : Cover := .three (.leaf w48) (.leaf w126) (.leaf w83)
private def p135 : Cover := .two (.leaf w60) p134
private def p136 : Cover := .three (.leaf w215) (.leaf w44) p135
private theorem ck136r0 : covers (5823,41472) (.leaf w215) = true := by decide +kernel
private theorem ck136r1 : covers (19647,41472) (.leaf w44) = true := by decide +kernel
private theorem ck136r2 : covers (33471,41472) p135 = true := by decide +kernel
private theorem ck136 : covers (5823,13824) p136 = true := three_checked _ _ _ _ ck136r0 ck136r1 ck136r2
private def p137 : Cover := .two p136 (.leaf w42)
private theorem ck137r1 : covers (12735,13824) (.leaf w42) = true := by decide +kernel
private theorem ck137 : covers (5823,6912) p137 = true := two_checked _ _ _ ck136 ck137r1
private def p138 : Cover := .two (.leaf w23) p137
private theorem ck138r0 : covers (2367,6912) (.leaf w23) = true := by decide +kernel
private theorem ck138 : covers (2367,3456) p138 = true := two_checked _ _ _ ck138r0 ck137
private def p139 : Cover := .three p126 p133 p138
private theorem ck139 : covers (63,1152) p139 = true := three_checked _ _ _ _ ck126 ck133 ck138
private def p140 : Cover := .three (.leaf w83) (.leaf w48) (.leaf w126)
private def p141 : Cover := .two (.leaf w61) p140
private def p142 : Cover := .three (.leaf w246) (.leaf w44) p141
private theorem ck142r0 : covers (639,41472) (.leaf w246) = true := by decide +kernel
private theorem ck142r1 : covers (14463,41472) (.leaf w44) = true := by decide +kernel
private theorem ck142r2 : covers (28287,41472) p141 = true := by decide +kernel
private theorem ck142 : covers (639,13824) p142 = true := three_checked _ _ _ _ ck142r0 ck142r1 ck142r2
private def p143 : Cover := .two p142 (.leaf w40)
private theorem ck143r1 : covers (7551,13824) (.leaf w40) = true := by decide +kernel
private theorem ck143 : covers (639,6912) p143 = true := two_checked _ _ _ ck142 ck143r1
private def p144 : Cover := .three (.leaf w125) (.leaf w119) (.leaf w264)
private def p145 : Cover := .two p144 (.leaf w58)
private def p146 : Cover := .three (.leaf w119) (.leaf w125) (.leaf w264)
private def p147 : Cover := .two p145 p146
private theorem ck147r0 : covers (11007,41472) p145 = true := by decide +kernel
private theorem ck147r1 : covers (31743,41472) p146 = true := by decide +kernel
private theorem ck147 : covers (11007,20736) p147 = true := two_checked _ _ _ ck147r0 ck147r1
private def p148 : Cover := .three (.leaf w126) (.leaf w48) (.leaf w83)
private def p149 : Cover := .three (.leaf w83) (.leaf w48) (.leaf w126)
private def p150 : Cover := .two p149 (.leaf w58)
private def p151 : Cover := .two p148 p150
private theorem ck151r0 : covers (17919,41472) p148 = true := by decide +kernel
private theorem ck151r1 : covers (38655,41472) p150 = true := by decide +kernel
private theorem ck151 : covers (17919,20736) p151 = true := two_checked _ _ _ ck151r0 ck151r1
private def p152 : Cover := .three (.leaf w44) p147 p151
private theorem ck152r0 : covers (4095,20736) (.leaf w44) = true := by decide +kernel
private theorem ck152 : covers (4095,6912) p152 = true := three_checked _ _ _ _ ck152r0 ck147 ck151
private def p153 : Cover := .two p143 p152
private theorem ck153 : covers (639,3456) p153 = true := two_checked _ _ _ ck143 ck152
private def p154 : Cover := .three (.leaf w31) (.leaf w196) (.leaf w164)
private def p155 : Cover := .three (.leaf w164) (.leaf w196) (.leaf w31)
private def p156 : Cover := .two p155 (.leaf w40)
private def p157 : Cover := .two p154 p156
private theorem ck157r0 : covers (8703,20736) p154 = true := by decide +kernel
private theorem ck157r1 : covers (19071,20736) p156 = true := by decide +kernel
private theorem ck157 : covers (8703,10368) p157 = true := two_checked _ _ _ ck157r0 ck157r1
private def p158 : Cover := .three (.leaf w183) (.leaf w68) p157
private theorem ck158r0 : covers (1791,10368) (.leaf w183) = true := by decide +kernel
private theorem ck158r1 : covers (5247,10368) (.leaf w68) = true := by decide +kernel
private theorem ck158 : covers (1791,3456) p158 = true := three_checked _ _ _ _ ck158r0 ck158r1 ck157
private def p159 : Cover := .three (.leaf w176) (.leaf w140) (.leaf w27)
private def p160 : Cover := .two (.leaf w40) p159
private def p161 : Cover := .three (.leaf w27) (.leaf w140) (.leaf w176)
private def p162 : Cover := .two p160 p161
private theorem ck162r0 : covers (2943,6912) p160 = true := by decide +kernel
private theorem ck162r1 : covers (6399,6912) p161 = true := by decide +kernel
private theorem ck162 : covers (2943,3456) p162 = true := two_checked _ _ _ ck162r0 ck162r1
private def p163 : Cover := .three p153 p158 p162
private theorem ck163 : covers (639,1152) p163 = true := three_checked _ _ _ _ ck153 ck158 ck162
private def p164 : Cover := .two p139 p163
private theorem ck164 : covers (63,576) p164 = true := two_checked _ _ _ ck139 ck163
private def p165 : Cover := .three (.leaf w33) (.leaf w50) (.leaf w80)
private def p166 : Cover := .three (.leaf w179) (.leaf w45) p165
private theorem ck166r0 : covers (255,20736) (.leaf w179) = true := by decide +kernel
private theorem ck166r1 : covers (7167,20736) (.leaf w45) = true := by decide +kernel
private theorem ck166r2 : covers (14079,20736) p165 = true := by decide +kernel
private theorem ck166 : covers (255,6912) p166 = true := three_checked _ _ _ _ ck166r0 ck166r1 ck166r2
private def p167 : Cover := .two (.leaf w128) (.leaf w40)
private def p168 : Cover := .two p166 p167
private theorem ck168r1 : covers (3711,6912) p167 = true := by decide +kernel
private theorem ck168 : covers (255,3456) p168 = true := two_checked _ _ _ ck166 ck168r1
private def p169 : Cover := .three p168 (.leaf w10) (.leaf w115)
private theorem ck169r1 : covers (1407,3456) (.leaf w10) = true := by decide +kernel
private theorem ck169r2 : covers (2559,3456) (.leaf w115) = true := by decide +kernel
private theorem ck169 : covers (255,1152) p169 = true := three_checked _ _ _ _ ck168 ck169r1 ck169r2
private def p170 : Cover := .two (.leaf w23) (.leaf w85)
private def p171 : Cover := .two (.leaf w85) (.leaf w23)
private def p172 : Cover := .three p170 p171 (.leaf w10)
private theorem ck172r0 : covers (831,3456) p170 = true := by decide +kernel
private theorem ck172r1 : covers (1983,3456) p171 = true := by decide +kernel
private theorem ck172r2 : covers (3135,3456) (.leaf w10) = true := by decide +kernel
private theorem ck172 : covers (831,1152) p172 = true := three_checked _ _ _ _ ck172r0 ck172r1 ck172r2
private def p173 : Cover := .two p169 p172
private theorem ck173 : covers (255,576) p173 = true := two_checked _ _ _ ck169 ck172
private def p174 : Cover := .three (.leaf w257) (.leaf w254) (.leaf w261)
private def p175 : Cover := .two (.leaf w84) p174
private def p176 : Cover := .three p175 (.leaf w138) (.leaf w203)
private theorem ck176r0 : covers (7359,82944) p175 = true := by decide +kernel
private theorem ck176r1 : covers (35007,82944) (.leaf w138) = true := by decide +kernel
private theorem ck176r2 : covers (62655,82944) (.leaf w203) = true := by decide +kernel
private theorem ck176 : covers (7359,27648) p176 = true := three_checked _ _ _ _ ck176r0 ck176r1 ck176r2
private def p177 : Cover := .two p176 (.leaf w60)
private theorem ck177r1 : covers (21183,27648) (.leaf w60) = true := by decide +kernel
private theorem ck177 : covers (7359,13824) p177 = true := two_checked _ _ _ ck176 ck177r1
private def p178 : Cover := .two (.leaf w42) p177
private theorem ck178r0 : covers (447,13824) (.leaf w42) = true := by decide +kernel
private theorem ck178 : covers (447,6912) p178 = true := two_checked _ _ _ ck178r0 ck177
private def p179 : Cover := .three (.leaf w278) (.leaf w276) (.leaf w147)
private def p180 : Cover := .two p179 (.leaf w84)
private def p181 : Cover := .three p180 (.leaf w79) (.leaf w260)
private theorem ck181r0 : covers (71871,248832) p180 = true := by decide +kernel
private theorem ck181r1 : covers (154815,248832) (.leaf w79) = true := by decide +kernel
private theorem ck181r2 : covers (237759,248832) (.leaf w260) = true := by decide +kernel
private theorem ck181 : covers (71871,82944) p181 = true := three_checked _ _ _ _ ck181r0 ck181r1 ck181r2
private def p182 : Cover := .three (.leaf w136) (.leaf w247) p181
private theorem ck182r0 : covers (16575,82944) (.leaf w136) = true := by decide +kernel
private theorem ck182r1 : covers (44223,82944) (.leaf w247) = true := by decide +kernel
private theorem ck182 : covers (16575,27648) p182 = true := three_checked _ _ _ _ ck182r0 ck182r1 ck181
private def p183 : Cover := .two (.leaf w60) p182
private theorem ck183r0 : covers (2751,27648) (.leaf w60) = true := by decide +kernel
private theorem ck183 : covers (2751,13824) p183 = true := two_checked _ _ _ ck183r0 ck182
private def p184 : Cover := .two p183 (.leaf w42)
private theorem ck184r1 : covers (9663,13824) (.leaf w42) = true := by decide +kernel
private theorem ck184 : covers (2751,6912) p184 = true := two_checked _ _ _ ck183 ck184r1
private def p185 : Cover := .three p178 p184 (.leaf w30)
private theorem ck185r2 : covers (5055,6912) (.leaf w30) = true := by decide +kernel
private theorem ck185 : covers (447,2304) p185 = true := three_checked _ _ _ _ ck178 ck184 ck185r2
private def p186 : Cover := .two p185 (.leaf w23)
private theorem ck186r1 : covers (1599,2304) (.leaf w23) = true := by decide +kernel
private theorem ck186 : covers (447,1152) p186 = true := two_checked _ _ _ ck185 ck186r1
private def p187 : Cover := .three (.leaf w108) (.leaf w250) (.leaf w148)
private def p188 : Cover := .three (.leaf w265) (.leaf w230) p187
private theorem ck188r0 : covers (7935,248832) (.leaf w265) = true := by decide +kernel
private theorem ck188r1 : covers (90879,248832) (.leaf w230) = true := by decide +kernel
private theorem ck188r2 : covers (173823,248832) p187 = true := by decide +kernel
private theorem ck188 : covers (7935,82944) p188 = true := three_checked _ _ _ _ ck188r0 ck188r1 ck188r2
private def p189 : Cover := .two p188 (.leaf w58)
private theorem ck189r1 : covers (49407,82944) (.leaf w58) = true := by decide +kernel
private theorem ck189 : covers (7935,41472) p189 = true := two_checked _ _ _ ck188 ck189r1
private def p190 : Cover := .three (.leaf w148) (.leaf w250) (.leaf w108)
private def p191 : Cover := .three (.leaf w230) (.leaf w265) p190
private theorem ck191r0 : covers (28671,124416) (.leaf w230) = true := by decide +kernel
private theorem ck191r1 : covers (70143,124416) (.leaf w265) = true := by decide +kernel
private theorem ck191r2 : covers (111615,124416) p190 = true := by decide +kernel
private theorem ck191 : covers (28671,41472) p191 = true := three_checked _ _ _ _ ck191r0 ck191r1 ck191r2
private def p192 : Cover := .two p189 p191
private theorem ck192 : covers (7935,20736) p192 = true := two_checked _ _ _ ck189 ck191
private def p193 : Cover := .three (.leaf w136) p192 (.leaf w180)
private theorem ck193r0 : covers (1023,20736) (.leaf w136) = true := by decide +kernel
private theorem ck193r2 : covers (14847,20736) (.leaf w180) = true := by decide +kernel
private theorem ck193 : covers (1023,6912) p193 = true := three_checked _ _ _ _ ck193r0 ck192 ck193r2
private def p194 : Cover := .three (.leaf w256) (.leaf w228) (.leaf w35)
private def p195 : Cover := .three p194 (.leaf w217) (.leaf w138)
private theorem ck195r0 : covers (5631,20736) p194 = true := by decide +kernel
private theorem ck195r1 : covers (12543,20736) (.leaf w217) = true := by decide +kernel
private theorem ck195r2 : covers (19455,20736) (.leaf w138) = true := by decide +kernel
private theorem ck195 : covers (5631,6912) p195 = true := three_checked _ _ _ _ ck195r0 ck195r1 ck195r2
private def p196 : Cover := .three p193 (.leaf w30) p195
private theorem ck196r1 : covers (3327,6912) (.leaf w30) = true := by decide +kernel
private theorem ck196 : covers (1023,2304) p196 = true := three_checked _ _ _ _ ck193 ck196r1 ck195
private def p197 : Cover := .three (.leaf w233) (.leaf w269) (.leaf w229)
private def p198 : Cover := .two p197 (.leaf w61)
private def p199 : Cover := .three p198 (.leaf w238) (.leaf w138)
private theorem ck199r0 : covers (2175,41472) p198 = true := by decide +kernel
private theorem ck199r1 : covers (15999,41472) (.leaf w238) = true := by decide +kernel
private theorem ck199r2 : covers (29823,41472) (.leaf w138) = true := by decide +kernel
private theorem ck199 : covers (2175,13824) p199 = true := three_checked _ _ _ _ ck199r0 ck199r1 ck199r2
private def p200 : Cover := .two p199 (.leaf w40)
private theorem ck200r1 : covers (9087,13824) (.leaf w40) = true := by decide +kernel
private theorem ck200 : covers (2175,6912) p200 = true := two_checked _ _ _ ck199 ck200r1
private def p201 : Cover := .three (.leaf w148) (.leaf w108) (.leaf w250)
private def p202 : Cover := .three (.leaf w274) (.leaf w230) p201
private theorem ck202r0 : covers (39039,248832) (.leaf w274) = true := by decide +kernel
private theorem ck202r1 : covers (121983,248832) (.leaf w230) = true := by decide +kernel
private theorem ck202r2 : covers (204927,248832) p201 = true := by decide +kernel
private theorem ck202 : covers (39039,82944) p202 = true := three_checked _ _ _ _ ck202r0 ck202r1 ck202r2
private def p203 : Cover := .two p202 (.leaf w61)
private theorem ck203r1 : covers (80511,82944) (.leaf w61) = true := by decide +kernel
private theorem ck203 : covers (39039,41472) p203 = true := two_checked _ _ _ ck202 ck203r1
private def p204 : Cover := .three (.leaf w136) (.leaf w180) p203
private theorem ck204r0 : covers (11391,41472) (.leaf w136) = true := by decide +kernel
private theorem ck204r1 : covers (25215,41472) (.leaf w180) = true := by decide +kernel
private theorem ck204 : covers (11391,13824) p204 = true := three_checked _ _ _ _ ck204r0 ck204r1 ck203
private def p205 : Cover := .two (.leaf w40) p204
private theorem ck205r0 : covers (4479,13824) (.leaf w40) = true := by decide +kernel
private theorem ck205 : covers (4479,6912) p205 = true := two_checked _ _ _ ck205r0 ck204
private def p206 : Cover := .three p200 p205 (.leaf w30)
private theorem ck206r2 : covers (6783,6912) (.leaf w30) = true := by decide +kernel
private theorem ck206 : covers (2175,2304) p206 = true := three_checked _ _ _ _ ck200 ck205 ck206r2
private def p207 : Cover := .two p196 p206
private theorem ck207 : covers (1023,1152) p207 = true := two_checked _ _ _ ck196 ck206
private def p208 : Cover := .two p186 p207
private theorem ck208 : covers (447,576) p208 = true := two_checked _ _ _ ck186 ck207
private def p209 : Cover := .three p164 p173 p208
private theorem ck209 : covers (63,192) p209 = true := three_checked _ _ _ _ ck164 ck173 ck208
private def p210 : Cover := .two (.leaf w39) (.leaf w41)
private def p211 : Cover := .two (.leaf w25) p210
private def p212 : Cover := .two p211 (.leaf w13)
private def p213 : Cover := .two (.leaf w39) (.leaf w41)
private def p214 : Cover := .two (.leaf w41) (.leaf w39)
private def p215 : Cover := .three p213 p214 (.leaf w68)
private theorem ck215r0 : covers (4383,20736) p213 = true := by decide +kernel
private theorem ck215r1 : covers (11295,20736) p214 = true := by decide +kernel
private theorem ck215r2 : covers (18207,20736) (.leaf w68) = true := by decide +kernel
private theorem ck215 : covers (4383,6912) p215 = true := three_checked _ _ _ _ ck215r0 ck215r1 ck215r2
private def p216 : Cover := .two (.leaf w25) p215
private theorem ck216r0 : covers (927,6912) (.leaf w25) = true := by decide +kernel
private theorem ck216 : covers (927,3456) p216 = true := two_checked _ _ _ ck216r0 ck215
private def p217 : Cover := .two (.leaf w41) (.leaf w39)
private def p218 : Cover := .two p217 (.leaf w25)
private def p219 : Cover := .two (.leaf w41) (.leaf w39)
private def p220 : Cover := .two (.leaf w25) p219
private def p221 : Cover := .three p216 p218 p220
private theorem ck221r1 : covers (2079,3456) p218 = true := by decide +kernel
private theorem ck221r2 : covers (3231,3456) p220 = true := by decide +kernel
private theorem ck221 : covers (927,1152) p221 = true := three_checked _ _ _ _ ck216 ck221r1 ck221r2
private def p222 : Cover := .two (.leaf w13) p221
private theorem ck222r0 : covers (351,1152) (.leaf w13) = true := by decide +kernel
private theorem ck222 : covers (351,576) p222 = true := two_checked _ _ _ ck222r0 ck221
private def p223 : Cover := .two (.leaf w41) (.leaf w39)
private def p224 : Cover := .two (.leaf w25) p223
private def p225 : Cover := .two (.leaf w39) (.leaf w41)
private def p226 : Cover := .two p225 (.leaf w25)
private def p227 : Cover := .three (.leaf w10) p224 p226
private theorem ck227r0 : covers (543,3456) (.leaf w10) = true := by decide +kernel
private theorem ck227r1 : covers (1695,3456) p224 = true := by decide +kernel
private theorem ck227r2 : covers (2847,3456) p226 = true := by decide +kernel
private theorem ck227 : covers (543,1152) p227 = true := three_checked _ _ _ _ ck227r0 ck227r1 ck227r2
private def p228 : Cover := .two p227 (.leaf w13)
private theorem ck228r1 : covers (1119,1152) (.leaf w13) = true := by decide +kernel
private theorem ck228 : covers (543,576) p228 = true := two_checked _ _ _ ck227 ck228r1
private def p229 : Cover := .three p212 p222 p228
private theorem ck229r0 : covers (159,576) p212 = true := by decide +kernel
private theorem ck229 : covers (159,192) p229 = true := three_checked _ _ _ _ ck229r0 ck222 ck228
private def p230 : Cover := .two p209 p229
private theorem ck230 : covers (63,96) p230 = true := two_checked _ _ _ ck209 ck229
private def p231 : Cover := .two p114 p230
private theorem ck231 : covers (15,48) p231 = true := two_checked _ _ _ ck114 ck230
private def p232 : Cover := .three (.leaf w237) (.leaf w193) (.leaf w162)
private def p233 : Cover := .three (.leaf w198) (.leaf w160) (.leaf w273)
private def p234 : Cover := .three p232 (.leaf w91) p233
private theorem ck234r0 : covers (231,41472) p232 = true := by decide +kernel
private theorem ck234r1 : covers (14055,41472) (.leaf w91) = true := by decide +kernel
private theorem ck234r2 : covers (27879,41472) p233 = true := by decide +kernel
private theorem ck234 : covers (231,13824) p234 = true := three_checked _ _ _ _ ck234r0 ck234r1 ck234r2
private def p235 : Cover := .two p234 (.leaf w37)
private theorem ck235r1 : covers (7143,13824) (.leaf w37) = true := by decide +kernel
private theorem ck235 : covers (231,6912) p235 = true := two_checked _ _ _ ck234 ck235r1
private def p236 : Cover := .two (.leaf w37) (.leaf w189)
private def p237 : Cover := .three (.leaf w90) (.leaf w240) (.leaf w134)
private def p238 : Cover := .two p237 (.leaf w37)
private def p239 : Cover := .three p235 p236 p238
private theorem ck239r1 : covers (2535,6912) p236 = true := by decide +kernel
private theorem ck239r2 : covers (4839,6912) p238 = true := by decide +kernel
private theorem ck239 : covers (231,2304) p239 = true := three_checked _ _ _ _ ck235 ck239r1 ck239r2
private def p240 : Cover := .three (.leaf w193) (.leaf w237) (.leaf w162)
private def p241 : Cover := .two (.leaf w56) p240
private def p242 : Cover := .three (.leaf w91) (.leaf w206) p241
private theorem ck242r0 : covers (3687,41472) (.leaf w91) = true := by decide +kernel
private theorem ck242r1 : covers (17511,41472) (.leaf w206) = true := by decide +kernel
private theorem ck242r2 : covers (31335,41472) p241 = true := by decide +kernel
private theorem ck242 : covers (3687,13824) p242 = true := three_checked _ _ _ _ ck242r0 ck242r1 ck242r2
private def p243 : Cover := .two p242 (.leaf w43)
private theorem ck243r1 : covers (10599,13824) (.leaf w43) = true := by decide +kernel
private theorem ck243 : covers (3687,6912) p243 = true := two_checked _ _ _ ck242 ck243r1
private def p244 : Cover := .two (.leaf w223) (.leaf w56)
private def p245 : Cover := .three (.leaf w182) p244 (.leaf w96)
private def p246 : Cover := .two (.leaf w43) p245
private theorem ck246r0 : covers (5991,13824) (.leaf w43) = true := by decide +kernel
private theorem ck246r1 : covers (12903,13824) p245 = true := by decide +kernel
private theorem ck246 : covers (5991,6912) p246 = true := two_checked _ _ _ ck246r0 ck246r1
private def p247 : Cover := .three (.leaf w152) p243 p246
private theorem ck247r0 : covers (1383,6912) (.leaf w152) = true := by decide +kernel
private theorem ck247 : covers (1383,2304) p247 = true := three_checked _ _ _ _ ck247r0 ck243 ck246
private def p248 : Cover := .two p239 p247
private theorem ck248 : covers (231,1152) p248 = true := two_checked _ _ _ ck239 ck247
private def p249 : Cover := .two (.leaf w169) (.leaf w52)
private def p250 : Cover := .three (.leaf w160) (.leaf w232) (.leaf w198)
private def p251 : Cover := .two p249 p250
private theorem ck251r0 : covers (1959,41472) p249 = true := by decide +kernel
private theorem ck251r1 : covers (22695,41472) p250 = true := by decide +kernel
private theorem ck251 : covers (1959,20736) p251 = true := two_checked _ _ _ ck251r0 ck251r1
private def p252 : Cover := .two (.leaf w52) (.leaf w169)
private def p253 : Cover := .two p252 (.leaf w243)
private def p254 : Cover := .three p251 (.leaf w91) p253
private theorem ck254r1 : covers (8871,20736) (.leaf w91) = true := by decide +kernel
private theorem ck254r2 : covers (15783,20736) p253 = true := by decide +kernel
private theorem ck254 : covers (1959,6912) p254 = true := three_checked _ _ _ _ ck251 ck254r1 ck254r2
private def p255 : Cover := .two (.leaf w52) (.leaf w169)
private def p256 : Cover := .three (.leaf w213) (.leaf w134) (.leaf w90)
private def p257 : Cover := .two p255 p256
private theorem ck257r0 : covers (6567,13824) p255 = true := by decide +kernel
private theorem ck257r1 : covers (13479,13824) p256 = true := by decide +kernel
private theorem ck257 : covers (6567,6912) p257 = true := two_checked _ _ _ ck257r0 ck257r1
private def p258 : Cover := .three p254 (.leaf w153) p257
private theorem ck258r1 : covers (4263,6912) (.leaf w153) = true := by decide +kernel
private theorem ck258 : covers (1959,2304) p258 = true := three_checked _ _ _ _ ck254 ck258r1 ck257
private def p259 : Cover := .two (.leaf w18) p258
private theorem ck259r0 : covers (807,2304) (.leaf w18) = true := by decide +kernel
private theorem ck259 : covers (807,1152) p259 = true := two_checked _ _ _ ck259r0 ck258
private def p260 : Cover := .two p248 p259
private theorem ck260 : covers (231,576) p260 = true := two_checked _ _ _ ck248 ck259
private def p261 : Cover := .two (.leaf w18) (.leaf w89)
private def p262 : Cover := .two (.leaf w89) (.leaf w18)
private def p263 : Cover := .three (.leaf w75) p261 p262
private theorem ck263r0 : covers (423,3456) (.leaf w75) = true := by decide +kernel
private theorem ck263r1 : covers (1575,3456) p261 = true := by decide +kernel
private theorem ck263r2 : covers (2727,3456) p262 = true := by decide +kernel
private theorem ck263 : covers (423,1152) p263 = true := three_checked _ _ _ _ ck263r0 ck263r1 ck263r2
private def p264 : Cover := .three (.leaf w272) (.leaf w195) (.leaf w163)
private def p265 : Cover := .two (.leaf w37) p264
private def p266 : Cover := .three (.leaf w167) (.leaf w270) (.leaf w158)
private def p267 : Cover := .two p266 (.leaf w37)
private def p268 : Cover := .three p265 p267 (.leaf w27)
private theorem ck268r0 : covers (999,20736) p265 = true := by decide +kernel
private theorem ck268r1 : covers (7911,20736) p267 = true := by decide +kernel
private theorem ck268r2 : covers (14823,20736) (.leaf w27) = true := by decide +kernel
private theorem ck268 : covers (999,6912) p268 = true := three_checked _ _ _ _ ck268r0 ck268r1 ck268r2
private def p269 : Cover := .three (.leaf w163) (.leaf w195) (.leaf w263)
private def p270 : Cover := .two p269 (.leaf w56)
private def p271 : Cover := .three (.leaf w167) (.leaf w158) (.leaf w259)
private def p272 : Cover := .two p271 (.leaf w56)
private def p273 : Cover := .three p270 (.leaf w27) p272
private theorem ck273r0 : covers (11367,41472) p270 = true := by decide +kernel
private theorem ck273r1 : covers (25191,41472) (.leaf w27) = true := by decide +kernel
private theorem ck273r2 : covers (39015,41472) p272 = true := by decide +kernel
private theorem ck273 : covers (11367,13824) p273 = true := three_checked _ _ _ _ ck273r0 ck273r1 ck273r2
private def p274 : Cover := .two (.leaf w43) p273
private theorem ck274r0 : covers (4455,13824) (.leaf w43) = true := by decide +kernel
private theorem ck274 : covers (4455,6912) p274 = true := two_checked _ _ _ ck274r0 ck273
private def p275 : Cover := .two p268 p274
private theorem ck275 : covers (999,3456) p275 = true := two_checked _ _ _ ck268 ck274
private def p276 : Cover := .two (.leaf w192) (.leaf w37)
private def p277 : Cover := .two (.leaf w37) (.leaf w192)
private def p278 : Cover := .three p276 p277 (.leaf w93)
private theorem ck278r0 : covers (3303,20736) p276 = true := by decide +kernel
private theorem ck278r1 : covers (10215,20736) p277 = true := by decide +kernel
private theorem ck278r2 : covers (17127,20736) (.leaf w93) = true := by decide +kernel
private theorem ck278 : covers (3303,6912) p278 = true := three_checked _ _ _ _ ck278r0 ck278r1 ck278r2
private def p279 : Cover := .three (.leaf w72) (.leaf w145) (.leaf w107)
private def p280 : Cover := .two p279 (.leaf w56)
private def p281 : Cover := .three p280 (.leaf w255) (.leaf w77)
private theorem ck281r0 : covers (20583,124416) p280 = true := by decide +kernel
private theorem ck281r1 : covers (62055,124416) (.leaf w255) = true := by decide +kernel
private theorem ck281r2 : covers (103527,124416) (.leaf w77) = true := by decide +kernel
private theorem ck281 : covers (20583,41472) p281 = true := three_checked _ _ _ _ ck281r0 ck281r1 ck281r2
private def p282 : Cover := .two p281 (.leaf w43)
private theorem ck282r1 : covers (41319,41472) (.leaf w43) = true := by decide +kernel
private theorem ck282 : covers (20583,20736) p282 = true := two_checked _ _ _ ck281 ck282r1
private def p283 : Cover := .three (.leaf w93) (.leaf w214) p282
private theorem ck283r0 : covers (6759,20736) (.leaf w93) = true := by decide +kernel
private theorem ck283r1 : covers (13671,20736) (.leaf w214) = true := by decide +kernel
private theorem ck283 : covers (6759,6912) p283 = true := three_checked _ _ _ _ ck283r0 ck283r1 ck282
private def p284 : Cover := .two p278 p283
private theorem ck284 : covers (3303,3456) p284 = true := two_checked _ _ _ ck278 ck283
private def p285 : Cover := .three p275 (.leaf w75) p284
private theorem ck285r1 : covers (2151,3456) (.leaf w75) = true := by decide +kernel
private theorem ck285 : covers (999,1152) p285 = true := three_checked _ _ _ _ ck275 ck285r1 ck284
private def p286 : Cover := .two p263 p285
private theorem ck286 : covers (423,576) p286 = true := two_checked _ _ _ ck263 ck285
private def p287 : Cover := .three (.leaf w26) p260 p286
private theorem ck287r0 : covers (39,576) (.leaf w26) = true := by decide +kernel
private theorem ck287 : covers (39,192) p287 = true := three_checked _ _ _ _ ck287r0 ck260 ck286
private def p288 : Cover := .two (.leaf w20) (.leaf w150)
private def p289 : Cover := .three (.leaf w27) (.leaf w204) (.leaf w177)
private def p290 : Cover := .two p289 (.leaf w20)
private def p291 : Cover := .three (.leaf w244) (.leaf w44) (.leaf w173)
private def p292 : Cover := .two (.leaf w59) (.leaf w54)
private def p293 : Cover := .two p291 p292
private theorem ck293r0 : covers (6471,13824) p291 = true := by decide +kernel
private theorem ck293r1 : covers (13383,13824) p292 = true := by decide +kernel
private theorem ck293 : covers (6471,6912) p293 = true := two_checked _ _ _ ck293r0 ck293r1
private def p294 : Cover := .two (.leaf w20) p293
private theorem ck294r0 : covers (3015,6912) (.leaf w20) = true := by decide +kernel
private theorem ck294 : covers (3015,3456) p294 = true := two_checked _ _ _ ck294r0 ck293
private def p295 : Cover := .three p288 p290 p294
private theorem ck295r0 : covers (711,3456) p288 = true := by decide +kernel
private theorem ck295r1 : covers (1863,3456) p290 = true := by decide +kernel
private theorem ck295 : covers (711,1152) p295 = true := three_checked _ _ _ _ ck295r0 ck295r1 ck294
private def p296 : Cover := .two (.leaf w11) p295
private theorem ck296r0 : covers (135,1152) (.leaf w11) = true := by decide +kernel
private theorem ck296 : covers (135,576) p296 = true := two_checked _ _ _ ck296r0 ck295
private def p297 : Cover := .two (.leaf w59) (.leaf w54)
private def p298 : Cover := .two p297 (.leaf w131)
private def p299 : Cover := .two (.leaf w59) (.leaf w54)
private def p300 : Cover := .two (.leaf w131) p299
private def p301 : Cover := .two (.leaf w54) (.leaf w59)
private def p302 : Cover := .two p301 (.leaf w131)
private def p303 : Cover := .three p298 p300 p302
private theorem ck303r0 : covers (1095,6912) p298 = true := by decide +kernel
private theorem ck303r1 : covers (3399,6912) p300 = true := by decide +kernel
private theorem ck303r2 : covers (5703,6912) p302 = true := by decide +kernel
private theorem ck303 : covers (1095,2304) p303 = true := three_checked _ _ _ _ ck303r0 ck303r1 ck303r2
private def p304 : Cover := .two p303 (.leaf w20)
private theorem ck304r1 : covers (2247,2304) (.leaf w20) = true := by decide +kernel
private theorem ck304 : covers (1095,1152) p304 = true := two_checked _ _ _ ck303 ck304r1
private def p305 : Cover := .two (.leaf w11) p304
private theorem ck305r0 : covers (519,1152) (.leaf w11) = true := by decide +kernel
private theorem ck305 : covers (519,576) p305 = true := two_checked _ _ _ ck305r0 ck304
private def p306 : Cover := .three p296 (.leaf w26) p305
private theorem ck306r1 : covers (327,576) (.leaf w26) = true := by decide +kernel
private theorem ck306 : covers (135,192) p306 = true := three_checked _ _ _ _ ck296 ck306r1 ck305
private def p307 : Cover := .two p287 p306
private theorem ck307 : covers (39,96) p307 = true := two_checked _ _ _ ck287 ck306
private def p308 : Cover := .two p307 (.leaf w6)
private theorem ck308r1 : covers (87,96) (.leaf w6) = true := by decide +kernel
private theorem ck308 : covers (39,48) p308 = true := two_checked _ _ _ ck307 ck308r1
private def p309 : Cover := .two p231 p308
private theorem ck309 : covers (15,24) p309 = true := two_checked _ _ _ ck231 ck308
private def p310 : Cover := .three (.leaf w141) (.leaf w186) (.leaf w221)
private def p311 : Cover := .three (.leaf w82) (.leaf w81) p310
private theorem ck311r0 : covers (55423,248832) (.leaf w82) = true := by decide +kernel
private theorem ck311r1 : covers (138367,248832) (.leaf w81) = true := by decide +kernel
private theorem ck311r2 : covers (221311,248832) p310 = true := by decide +kernel
private theorem ck311 : covers (55423,82944) p311 = true := three_checked _ _ _ _ ck311r0 ck311r1 ck311r2
private def p312 : Cover := .two (.leaf w61) p311
private theorem ck312r0 : covers (13951,82944) (.leaf w61) = true := by decide +kernel
private theorem ck312 : covers (13951,41472) p312 = true := two_checked _ _ _ ck312r0 ck311
private def p313 : Cover := .three (.leaf w94) p312 (.leaf w28)
private theorem ck313r0 : covers (127,41472) (.leaf w94) = true := by decide +kernel
private theorem ck313r2 : covers (27775,41472) (.leaf w28) = true := by decide +kernel
private theorem ck313 : covers (127,13824) p313 = true := three_checked _ _ _ _ ck313r0 ck312 ck313r2
private def p314 : Cover := .two p313 (.leaf w40)
private theorem ck314r1 : covers (7039,13824) (.leaf w40) = true := by decide +kernel
private theorem ck314 : covers (127,6912) p314 = true := two_checked _ _ _ ck313 ck314r1
private def p315 : Cover := .three (.leaf w186) (.leaf w141) (.leaf w221)
private def p316 : Cover := .three p315 (.leaf w81) (.leaf w82)
private theorem ck316r0 : covers (3583,124416) p315 = true := by decide +kernel
private theorem ck316r1 : covers (45055,124416) (.leaf w81) = true := by decide +kernel
private theorem ck316r2 : covers (86527,124416) (.leaf w82) = true := by decide +kernel
private theorem ck316 : covers (3583,41472) p316 = true := three_checked _ _ _ _ ck316r0 ck316r1 ck316r2
private def p317 : Cover := .three (.leaf w186) (.leaf w221) (.leaf w141)
private def p318 : Cover := .three (.leaf w82) (.leaf w81) p317
private theorem ck318r0 : covers (24319,248832) (.leaf w82) = true := by decide +kernel
private theorem ck318r1 : covers (107263,248832) (.leaf w81) = true := by decide +kernel
private theorem ck318r2 : covers (190207,248832) p317 = true := by decide +kernel
private theorem ck318 : covers (24319,82944) p318 = true := three_checked _ _ _ _ ck318r0 ck318r1 ck318r2
private def p319 : Cover := .two p318 (.leaf w58)
private theorem ck319r1 : covers (65791,82944) (.leaf w58) = true := by decide +kernel
private theorem ck319 : covers (24319,41472) p319 = true := two_checked _ _ _ ck318 ck319r1
private def p320 : Cover := .two p316 p319
private theorem ck320 : covers (3583,20736) p320 = true := two_checked _ _ _ ck316 ck319
private def p321 : Cover := .three p320 (.leaf w94) (.leaf w28)
private theorem ck321r1 : covers (10495,20736) (.leaf w94) = true := by decide +kernel
private theorem ck321r2 : covers (17407,20736) (.leaf w28) = true := by decide +kernel
private theorem ck321 : covers (3583,6912) p321 = true := three_checked _ _ _ _ ck320 ck321r1 ck321r2
private def p322 : Cover := .two p314 p321
private theorem ck322 : covers (127,3456) p322 = true := two_checked _ _ _ ck314 ck321
private def p323 : Cover := .three (.leaf w186) (.leaf w141) (.leaf w221)
private def p324 : Cover := .two p323 (.leaf w84)
private def p325 : Cover := .three (.leaf w81) p324 (.leaf w82)
private theorem ck325r0 : covers (60607,248832) (.leaf w81) = true := by decide +kernel
private theorem ck325r1 : covers (143551,248832) p324 = true := by decide +kernel
private theorem ck325r2 : covers (226495,248832) (.leaf w82) = true := by decide +kernel
private theorem ck325 : covers (60607,82944) p325 = true := three_checked _ _ _ _ ck325r0 ck325r1 ck325r2
private def p326 : Cover := .two (.leaf w60) p325
private theorem ck326r0 : covers (19135,82944) (.leaf w60) = true := by decide +kernel
private theorem ck326 : covers (19135,41472) p326 = true := two_checked _ _ _ ck326r0 ck325
private def p327 : Cover := .three (.leaf w94) p326 (.leaf w28)
private theorem ck327r0 : covers (5311,41472) (.leaf w94) = true := by decide +kernel
private theorem ck327r2 : covers (32959,41472) (.leaf w28) = true := by decide +kernel
private theorem ck327 : covers (5311,13824) p327 = true := three_checked _ _ _ _ ck327r0 ck326 ck327r2
private def p328 : Cover := .two p327 (.leaf w42)
private theorem ck328r1 : covers (12223,13824) (.leaf w42) = true := by decide +kernel
private theorem ck328 : covers (5311,6912) p328 = true := two_checked _ _ _ ck327 ck328r1
private def p329 : Cover := .two (.leaf w23) p328
private theorem ck329r0 : covers (1855,6912) (.leaf w23) = true := by decide +kernel
private theorem ck329 : covers (1855,3456) p329 = true := two_checked _ _ _ ck329r0 ck328
private def p330 : Cover := .two p322 p329
private theorem ck330 : covers (127,1728) p330 = true := two_checked _ _ _ ck322 ck329
private def p331 : Cover := .three (.leaf w95) (.leaf w17) (.leaf w70)
private def p332 : Cover := .two p331 (.leaf w23)
private def p333 : Cover := .three (.leaf w17) (.leaf w70) (.leaf w95)
private def p334 : Cover := .three (.leaf w95) (.leaf w17) (.leaf w70)
private def p335 : Cover := .two p333 p334
private theorem ck335r0 : covers (2431,6912) p333 = true := by decide +kernel
private theorem ck335r1 : covers (5887,6912) p334 = true := by decide +kernel
private theorem ck335 : covers (2431,3456) p335 = true := two_checked _ _ _ ck335r0 ck335r1
private def p336 : Cover := .two p332 p335
private theorem ck336r0 : covers (703,3456) p332 = true := by decide +kernel
private theorem ck336 : covers (703,1728) p336 = true := two_checked _ _ _ ck336r0 ck335
private def p337 : Cover := .two (.leaf w191) (.leaf w40)
private def p338 : Cover := .two (.leaf w224) (.leaf w58)
private def p339 : Cover := .two (.leaf w245) p338
private def p340 : Cover := .three (.leaf w123) p339 (.leaf w49)
private theorem ck340r0 : covers (15103,62208) (.leaf w123) = true := by decide +kernel
private theorem ck340r1 : covers (35839,62208) p339 = true := by decide +kernel
private theorem ck340r2 : covers (56575,62208) (.leaf w49) = true := by decide +kernel
private theorem ck340 : covers (15103,20736) p340 = true := three_checked _ _ _ _ ck340r0 ck340r1 ck340r2
private def p341 : Cover := .two p337 p340
private theorem ck341r0 : covers (4735,20736) p337 = true := by decide +kernel
private theorem ck341 : covers (4735,10368) p341 = true := two_checked _ _ _ ck341r0 ck340
private def p342 : Cover := .three (.leaf w98) p341 (.leaf w9)
private theorem ck342r0 : covers (1279,10368) (.leaf w98) = true := by decide +kernel
private theorem ck342r2 : covers (8191,10368) (.leaf w9) = true := by decide +kernel
private theorem ck342 : covers (1279,3456) p342 = true := three_checked _ _ _ _ ck342r0 ck341 ck342r2
private def p343 : Cover := .two (.leaf w154) (.leaf w23)
private def p344 : Cover := .three (.leaf w9) (.leaf w98) p343
private def p345 : Cover := .two p342 p344
private theorem ck345r1 : covers (3007,3456) p344 = true := by decide +kernel
private theorem ck345 : covers (1279,1728) p345 = true := two_checked _ _ _ ck342 ck345r1
private def p346 : Cover := .three p330 p336 p345
private theorem ck346 : covers (127,576) p346 = true := three_checked _ _ _ _ ck330 ck336 ck345
private def p347 : Cover := .two (.leaf w39) (.leaf w41)
private def p348 : Cover := .three (.leaf w98) (.leaf w9) p347
private def p349 : Cover := .two (.leaf w25) p348
private theorem ck349r0 : covers (415,6912) (.leaf w25) = true := by decide +kernel
private theorem ck349r1 : covers (3871,6912) p348 = true := by decide +kernel
private theorem ck349 : covers (415,3456) p349 = true := two_checked _ _ _ ck349r0 ck349r1
private def p350 : Cover := .two (.leaf w41) (.leaf w39)
private def p351 : Cover := .two p350 (.leaf w25)
private def p352 : Cover := .two (.leaf w41) (.leaf w39)
private def p353 : Cover := .two (.leaf w25) p352
private def p354 : Cover := .three p349 p351 p353
private theorem ck354r1 : covers (1567,3456) p351 = true := by decide +kernel
private theorem ck354r2 : covers (2719,3456) p353 = true := by decide +kernel
private theorem ck354 : covers (415,1152) p354 = true := three_checked _ _ _ _ ck349 ck354r1 ck354r2
private def p355 : Cover := .two p354 (.leaf w13)
private theorem ck355r1 : covers (991,1152) (.leaf w13) = true := by decide +kernel
private theorem ck355 : covers (415,576) p355 = true := two_checked _ _ _ ck354 ck355r1
private def p356 : Cover := .two p346 p355
private theorem ck356 : covers (127,288) p356 = true := two_checked _ _ _ ck346 ck355
private def p357 : Cover := .two (.leaf w24) (.leaf w22)
private def p358 : Cover := .two (.leaf w22) (.leaf w24)
private def p359 : Cover := .two (.leaf w24) (.leaf w22)
private def p360 : Cover := .three p357 p358 p359
private theorem ck360r0 : covers (559,3456) p357 = true := by decide +kernel
private theorem ck360r1 : covers (1711,3456) p358 = true := by decide +kernel
private theorem ck360r2 : covers (2863,3456) p359 = true := by decide +kernel
private theorem ck360 : covers (559,1152) p360 = true := three_checked _ _ _ _ ck360r0 ck360r1 ck360r2
private def p361 : Cover := .two p360 (.leaf w14)
private theorem ck361r1 : covers (1135,1152) (.leaf w14) = true := by decide +kernel
private theorem ck361 : covers (559,576) p361 = true := two_checked _ _ _ ck360 ck361r1
private def p362 : Cover := .two (.leaf w7) p361
private theorem ck362r0 : covers (271,576) (.leaf w7) = true := by decide +kernel
private theorem ck362 : covers (271,288) p362 = true := two_checked _ _ _ ck362r0 ck361
private def p363 : Cover := .two p356 p362
private theorem ck363 : covers (127,144) p363 = true := two_checked _ _ _ ck356 ck362
private def p364 : Cover := .three (.leaf w3) (.leaf w8) p363
private theorem ck364r0 : covers (31,144) (.leaf w3) = true := by decide +kernel
private theorem ck364r1 : covers (79,144) (.leaf w8) = true := by decide +kernel
private theorem ck364 : covers (31,48) p364 = true := three_checked _ _ _ _ ck364r0 ck364r1 ck363
private def p365 : Cover := .two (.leaf w20) (.leaf w88)
private def p366 : Cover := .two (.leaf w20) (.leaf w88)
private def p367 : Cover := .three p365 (.leaf w9) p366
private theorem ck367r0 : covers (199,10368) p365 = true := by decide +kernel
private theorem ck367r1 : covers (3655,10368) (.leaf w9) = true := by decide +kernel
private theorem ck367r2 : covers (7111,10368) p366 = true := by decide +kernel
private theorem ck367 : covers (199,3456) p367 = true := three_checked _ _ _ _ ck367r0 ck367r1 ck367r2
private def p368 : Cover := .two (.leaf w20) (.leaf w88)
private def p369 : Cover := .three p367 (.leaf w47) p368
private theorem ck369r1 : covers (1351,3456) (.leaf w47) = true := by decide +kernel
private theorem ck369r2 : covers (2503,3456) p368 = true := by decide +kernel
private theorem ck369 : covers (199,1152) p369 = true := three_checked _ _ _ _ ck367 ck369r1 ck369r2
private def p370 : Cover := .two p369 (.leaf w11)
private theorem ck370r1 : covers (775,1152) (.leaf w11) = true := by decide +kernel
private theorem ck370 : covers (199,576) p370 = true := two_checked _ _ _ ck369 ck370r1
private def p371 : Cover := .three (.leaf w227) (.leaf w78) (.leaf w200)
private def p372 : Cover := .two (.leaf w56) p371
private def p373 : Cover := .three (.leaf w178) (.leaf w28) p372
private theorem ck373r0 : covers (1639,41472) (.leaf w178) = true := by decide +kernel
private theorem ck373r1 : covers (15463,41472) (.leaf w28) = true := by decide +kernel
private theorem ck373r2 : covers (29287,41472) p372 = true := by decide +kernel
private theorem ck373 : covers (1639,13824) p373 = true := three_checked _ _ _ _ ck373r0 ck373r1 ck373r2
private def p374 : Cover := .two p373 (.leaf w43)
private theorem ck374r1 : covers (8551,13824) (.leaf w43) = true := by decide +kernel
private theorem ck374 : covers (1639,6912) p374 = true := two_checked _ _ _ ck373 ck374r1
private def p375 : Cover := .three (.leaf w227) (.leaf w200) (.leaf w78)
private def p376 : Cover := .two (.leaf w37) p375
private def p377 : Cover := .three (.leaf w28) (.leaf w178) p376
private theorem ck377r0 : covers (5095,20736) (.leaf w28) = true := by decide +kernel
private theorem ck377r1 : covers (12007,20736) (.leaf w178) = true := by decide +kernel
private theorem ck377r2 : covers (18919,20736) p376 = true := by decide +kernel
private theorem ck377 : covers (5095,6912) p377 = true := three_checked _ _ _ _ ck377r0 ck377r1 ck377r2
private def p378 : Cover := .two p374 p377
private theorem ck378 : covers (1639,3456) p378 = true := two_checked _ _ _ ck374 ck377
private def p379 : Cover := .three (.leaf w81) (.leaf w234) (.leaf w82)
private def p380 : Cover := .two p379 (.leaf w52)
private def p381 : Cover := .two (.leaf w129) p380
private theorem ck381r0 : covers (6823,41472) (.leaf w129) = true := by decide +kernel
private theorem ck381r1 : covers (27559,41472) p380 = true := by decide +kernel
private theorem ck381 : covers (6823,20736) p381 = true := two_checked _ _ _ ck381r0 ck381r1
private def p382 : Cover := .three p381 (.leaf w172) (.leaf w28)
private theorem ck382r1 : covers (13735,20736) (.leaf w172) = true := by decide +kernel
private theorem ck382r2 : covers (20647,20736) (.leaf w28) = true := by decide +kernel
private theorem ck382 : covers (6823,6912) p382 = true := three_checked _ _ _ _ ck381 ck382r1 ck382r2
private def p383 : Cover := .two (.leaf w18) p382
private theorem ck383r0 : covers (3367,6912) (.leaf w18) = true := by decide +kernel
private theorem ck383 : covers (3367,3456) p383 = true := two_checked _ _ _ ck383r0 ck382
private def p384 : Cover := .two p378 p383
private theorem ck384 : covers (1639,1728) p384 = true := two_checked _ _ _ ck378 ck383
private def p385 : Cover := .three (.leaf w47) (.leaf w73) p384
private theorem ck385r0 : covers (487,1728) (.leaf w47) = true := by decide +kernel
private theorem ck385r1 : covers (1063,1728) (.leaf w73) = true := by decide +kernel
private theorem ck385 : covers (487,576) p385 = true := three_checked _ _ _ _ ck385r0 ck385r1 ck384
private def p386 : Cover := .two p370 p385
private theorem ck386 : covers (199,288) p386 = true := two_checked _ _ _ ck370 ck385
private def p387 : Cover := .two (.leaf w6) p386
private theorem ck387r0 : covers (55,288) (.leaf w6) = true := by decide +kernel
private theorem ck387 : covers (55,144) p387 = true := two_checked _ _ _ ck387r0 ck386
private def p388 : Cover := .three p387 (.leaf w3) (.leaf w8)
private theorem ck388r1 : covers (103,144) (.leaf w3) = true := by decide +kernel
private theorem ck388r2 : covers (151,144) (.leaf w8) = true := by decide +kernel
private theorem ck388 : covers (55,48) p388 = true := three_checked _ _ _ _ ck387 ck388r1 ck388r2
private def p389 : Cover := .two p364 p388
private theorem ck389 : covers (31,24) p389 = true := two_checked _ _ _ ck364 ck388
private def p390 : Cover := .three p309 (.leaf w1) p389
private theorem ck390r1 : covers (23,24) (.leaf w1) = true := by decide +kernel
private theorem ck390 : covers (15,8) p390 = true := three_checked _ _ _ _ ck309 ck390r1 ck389
private def p391 : Cover := .two p101 p390
private theorem ck391 : covers (11,4) p391 = true := two_checked _ _ _ ck101 ck390
private def p392 : Cover := .two (.leaf w2) p391
private theorem ck392r0 : covers (9,4) (.leaf w2) = true := by decide +kernel
private theorem ck392 : covers (9,2) p392 = true := two_checked _ _ _ ck392r0 ck391
private def p393 : Cover := .two (.leaf w0) p392
private theorem ck393r0 : covers (8,2) (.leaf w0) = true := by decide +kernel
private theorem ck393 : covers (8,1) p393 = true := two_checked _ _ _ ck393r0 ck392
private def charts : Cover := p393
private theorem checked : covers (8,1) charts = true := ck393
/-- Every positive point is forced by the forward comparisons with nine-divisible input. -/
theorem all_of_multiples {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (one : P 1)
    (law : ∀ x, 0 < x → 9 ∣ x → P x → P (8*x+7)) : ∀ n, 0 < n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos
    by_cases small : n < 8
    · have little : ∀ i : Fin 7, shortcutStep^[16] (i.val+1)=1 ∨ shortcutStep^[16] (i.val+1)=2 := by decide +kernel
      let i : Fin 7 := ⟨n-1,by omega⟩
      have eq : i.val+1=n := by dsimp [i]; omega
      have hit := little i
      rw [eq] at hit
      apply (OneFamilyChainEndToEnd.label_iterate inv 16 n).mpr
      rcases hit with h | h
      · rwa [h]
      · rw [h]
        have k : shortcutStep 1=2 := by decide +kernel
        exact k ▸ (inv 1).mp one
    · have index : val (8,1) (n-8)=n := by simp [val]; omega
      have h := cover_ok inv law charts (8,1) checked (n-8)
      rw [index] at h
      obtain ⟨m,hm,lt,step⟩ := h
      exact step (ih m lt hm)

/-- This unguarded implication on one residue family is equivalent to both original goals. -/
theorem goals_iff : Row314RayFirstFailureCriteria.Goals ↔
    ∀ x, 0 < x → 9 ∣ x → ReachesOne x → ReachesOne (8*x+7) := by
  rw [Row314RayFirstFailureCriteria.goals_iff]
  exact ⟨fun all x hx _ _ => all _ (by omega),
    fun law => all_of_multiples OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩) law⟩

#print axioms all_of_multiples
#print axioms goals_iff
end CollatzConjecture.Row314NineCallerDescent
