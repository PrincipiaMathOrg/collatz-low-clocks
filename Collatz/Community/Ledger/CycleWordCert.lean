import Mathlib

/-!
# A reflective certificate checker for cycle-word classifications

A small checker for case-split + Farkas certificates over the integers, together with the
generic level-function model `CycleModel N` of a `J = N` `{1, 2}`-cycle word and the fact
families it supplies (segment location of `s i ± q`, nonzero labels, user hypotheses on
`K, q`).  A classification such as "every `J = 10` word is a rotation of one of seventeen
words" then follows from `classify_split` plus `decide +kernel` runs on a certificate (a list of
natural numbers, generated off-line from a z3 case analysis).

Soundness of the checker does not depend on the certificate: `chkK_sound` holds for every
input stream, so the certificate is pure data.  The checker is written with recursors, `cond`
and natural-number arithmetic so that the kernel evaluates it quickly: Farkas combinations are
summed after a Kronecker substitution `x_a ↦ B^a`, and a large certificate is split into a
skeleton and holes, one `decide +kernel` declaration per hole (`classify_split`).
-/

namespace CycleWordCert

/-! ## Linear forms -/

/-- A sparse linear form `∑ a · x_i`; atom `0` stands for the constant `1`. -/
abbrev Lin := List (ℕ × ℤ)

/-- Value of a linear form under a valuation `ρ`. -/
def evalL (ρ : ℕ → ℤ) : Lin → ℤ
  | [] => 0
  | p :: r => p.2 * ρ p.1 + evalL ρ r

@[simp] theorem evalL_nil (ρ : ℕ → ℤ) : evalL ρ [] = 0 := rfl
@[simp] theorem evalL_cons (ρ : ℕ → ℤ) (p : ℕ × ℤ) (r : Lin) :
    evalL ρ (p :: r) = p.2 * ρ p.1 + evalL ρ r := rfl

@[simp] theorem evalL_append (ρ : ℕ → ℤ) (a b : Lin) :
    evalL ρ (a ++ b) = evalL ρ a + evalL ρ b := by
  induction a with
  | nil => simp
  | cons p r ih => simp [ih]; ring

/-! ## Contexts and DNF facts -/

/-- All forms of `c` are nonnegative. -/
def AllH (ρ : ℕ → ℤ) (c : List Lin) : Prop := ∀ e ∈ c, 0 ≤ evalL ρ e

/-- A DNF fact: some alternative holds. -/
def DH (ρ : ℕ → ℤ) (d : List (List Lin)) : Prop := ∃ c ∈ d, AllH ρ c

theorem AllH_cons {ρ : ℕ → ℤ} {e : Lin} {c : List Lin} :
    AllH ρ (e :: c) ↔ 0 ≤ evalL ρ e ∧ AllH ρ c := by
  simp [AllH]

theorem AllH_append {ρ : ℕ → ℤ} {a b : List Lin} :
    AllH ρ (a ++ b) ↔ AllH ρ a ∧ AllH ρ b := by
  simp only [AllH, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

/-- Zigzag decoding of an integer. -/
def zig (z : ℕ) : ℤ := if z % 2 = 0 then ((z / 2 : ℕ) : ℤ) else -((z / 2 : ℕ) : ℤ) - 1

/-- The candidate word `W[a]` rotated by `r`. -/
def target (W : List (List ℤ)) (a r : ℕ) : List ℤ := (W.getD a []).rotate r

/-! ## Farkas checks by Kronecker substitution

A form `e` is sent to `∑ c · B^a`, split into its positive part `kP B e` and negative part
`kQ B e` (natural numbers).  A nonnegative combination is then summed with natural-number
arithmetic only; if the total `l1` size is below `B / 2` the sum determines every coefficient. -/

/-- Positive part of the Kronecker image. -/
def kP (B : ℕ) (e : Lin) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => ih + p.2.toNat * B ^ p.1) e
/-- Negative part of the Kronecker image. -/
def kQ (B : ℕ) (e : Lin) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => ih + (-p.2).toNat * B ^ p.1) e
/-- Sum of the absolute values of the coefficients. -/
def l1 (e : Lin) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => ih + p.2.natAbs) e

@[simp] theorem kP_nil (B : ℕ) : kP B [] = 0 := rfl
@[simp] theorem kP_cons (B : ℕ) (p : ℕ × ℤ) (e : Lin) : kP B (p :: e) = kP B e + p.2.toNat * B ^ p.1 := rfl
@[simp] theorem kQ_nil (B : ℕ) : kQ B [] = 0 := rfl
@[simp] theorem kQ_cons (B : ℕ) (p : ℕ × ℤ) (e : Lin) : kQ B (p :: e) = kQ B e + (-p.2).toNat * B ^ p.1 := rfl
@[simp] theorem l1_nil : l1 [] = 0 := rfl
@[simp] theorem l1_cons (p : ℕ × ℤ) (e : Lin) : l1 (p :: e) = l1 e + p.2.natAbs := rfl

theorem evalL_kron (B : ℕ) (e : Lin) :
    evalL (fun a => (B : ℤ) ^ a) e = (kP B e : ℤ) - (kQ B e : ℤ) := by
  induction e with
  | nil => simp
  | cons p e ih =>
    simp only [evalL_cons, kP_cons, kQ_cons, ih]
    push_cast
    have h1 : ((p.2.toNat : ℕ) : ℤ) - (((-p.2).toNat : ℕ) : ℤ) = p.2 := by omega
    linear_combination (-(B : ℤ) ^ p.1) * h1

/-- Scale a form by `c`. -/
def scale (c : ℤ) (e : Lin) : Lin := e.map fun p => (p.1, c * p.2)

theorem evalL_scale (g : ℕ → ℤ) (c : ℤ) (e : Lin) : evalL g (scale c e) = c * evalL g e := by
  induction e with
  | nil => simp [scale]
  | cons p e ih => simp only [scale, List.map_cons, evalL_cons] at *; rw [ih]; ring

theorem l1_scale (c : ℕ) (e : Lin) : l1 (scale c e) = c * l1 e := by
  induction e with
  | nil => simp [scale]
  | cons p e ih =>
    simp only [scale, List.map_cons, l1_cons] at *
    rw [ih, Int.natAbs_mul, Int.natAbs_natCast]; ring

theorem l1_append (a b : Lin) : l1 (a ++ b) = l1 a + l1 b := by
  induction a with
  | nil => simp
  | cons p a ih => simp only [List.cons_append, l1_cons, ih]; ring

/-- The coefficient of the constant atom `0`. -/
def c0 (e : Lin) : ℤ := List.rec (motive := fun _ => ℤ) 0 (fun p _ ih => ih + if p.1 = 0 then p.2 else 0) e

/-- The other atoms, shifted down by one. -/
def shiftL (e : Lin) : Lin := e.filterMap fun p => if p.1 = 0 then none else some (p.1 - 1, p.2)

theorem evalL_split (g : ℕ → ℤ) (e : Lin) :
    evalL g e = c0 e * g 0 + evalL (fun a => g (a + 1)) (shiftL e) := by
  induction e with
  | nil => simp [c0, shiftL]
  | cons p e ih =>
    show p.2 * g p.1 + evalL g e = (c0 e + if p.1 = 0 then p.2 else 0) * g 0 + _
    by_cases hp : p.1 = 0
    · have : shiftL (p :: e) = shiftL e := by simp [shiftL, hp]
      rw [this, ih, hp]; simp only [↓reduceIte]; ring
    · have : shiftL (p :: e) = (p.1 - 1, p.2) :: shiftL e := by simp [shiftL, hp]
      rw [this, ih, evalL_cons, Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]; simp only [hp, ↓reduceIte]; ring

theorem l1_split (e : Lin) : (c0 e).natAbs + l1 (shiftL e) ≤ l1 e := by
  induction e with
  | nil => simp [c0, shiftL]
  | cons p e ih =>
    show (c0 e + if p.1 = 0 then p.2 else 0).natAbs + _ ≤ l1 e + p.2.natAbs
    by_cases hp : p.1 = 0
    · have : shiftL (p :: e) = shiftL e := by simp [shiftL, hp]
      rw [this]; simp only [hp, ↓reduceIte]
      have := Int.natAbs_add_le (c0 e) p.2
      omega
    · have : shiftL (p :: e) = (p.1 - 1, p.2) :: shiftL e := by simp [shiftL, hp]
      rw [this, l1_cons]; simp only [hp, ↓reduceIte, add_zero]
      omega

theorem shiftL_lt {n : ℕ} {e : Lin} (h : ∀ p ∈ e, p.1 < n + 1) : ∀ p ∈ shiftL e, p.1 < n := by
  intro p hp
  simp only [shiftL, List.mem_filterMap] at hp
  obtain ⟨q, hq, hq'⟩ := hp
  by_cases h0 : q.1 = 0
  · simp [h0] at hq'
  · simp only [h0, ite_false, Option.some.injEq] at hq'
    have := h q hq
    rw [← hq']; simp only; omega

theorem evalL_mulg (k : ℤ) (g : ℕ → ℤ) (e : Lin) : evalL (fun a => k * g a) e = k * evalL g e := by
  induction e with
  | nil => simp
  | cons p e ih => simp only [evalL_cons, ih]; ring

/-- **Kronecker uniqueness.**  If the coefficients are small compared with `B`, the value at
`a ↦ B^a` determines the form: it is the constant `V`. -/
theorem kron (B : ℕ) : ∀ (n : ℕ) (e : Lin), (∀ p ∈ e, p.1 < n) → 2 * l1 e < B → ∀ V : ℤ,
    evalL (fun a => (B : ℤ) ^ a) e = V → 2 * |V| < B → ∀ ρ : ℕ → ℤ, evalL ρ e = V * ρ 0
  | 0, e, he, _, V, hV, hVB, ρ => by
    have : e = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => absurd (he p hp) (Nat.not_lt_zero _)
    subst this; simp at hV; subst hV; simp
  | n + 1, e, he, hl, V, hV, hVB, ρ => by
    have hs := l1_split e
    have hsplit := evalL_split (fun a => (B : ℤ) ^ a) e
    simp only [pow_succ', pow_zero, mul_one, evalL_mulg] at hsplit
    set X := evalL (fun a => (B : ℤ) ^ a) (shiftL e)
    have hc0 : |c0 e| ≤ (l1 e : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast le_trans (Nat.le_add_right _ _) hs
    have hB : (0 : ℤ) < B := by omega
    have hX : X = 0 := by
      rcases abs_le.1 hc0 with ⟨h1, h2⟩
      have hv1 : 2 * V < B := by linarith [le_abs_self V]
      have hv2 : -(B : ℤ) < 2 * V := by linarith [neg_abs_le V]
      have hl' : 2 * (l1 e : ℤ) < B := by exact_mod_cast hl
      have hVe : V = c0 e + B * X := by rw [← hV, hsplit]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hn | hn
      · have := mul_le_mul_of_nonneg_left (show X ≤ -1 by omega) hB.le
        linarith
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ X by omega) hB.le
        linarith
    have hV0 : V = c0 e := by rw [← hV, hsplit, hX]; ring
    have ih := kron B n (shiftL e) (shiftL_lt he) (by omega) 0 (by rw [← hX]) (by simp; omega)
      (fun a => ρ (a + 1))
    rw [evalL_split ρ e, ih, hV0]; ring

theorem exists_bound (e : Lin) : ∃ n, ∀ p ∈ e, p.1 < n := by
  induction e with
  | nil => exact ⟨0, by simp⟩
  | cons p e ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (p.1 + 1), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · omega
    · have := hn q hq; omega

/-- `List.drop`, by `List.rec`. -/
def dropR (l : List Lin) : ℕ → List Lin :=
  List.rec (motive := fun _ => ℕ → List Lin) (fun _ => [])
    (fun e r ih n => Nat.casesOn (motive := fun _ => List Lin) n (e :: r) ih) l

theorem AllH_dropR {ρ : ℕ → ℤ} : ∀ {l : List Lin}, AllH ρ l → ∀ n, AllH ρ (dropR l n)
  | [], _, _ => fun e he => by simp [dropR] at he
  | _ :: _, h, 0 => h
  | _ :: r, h, n + 1 => AllH_dropR (l := r) (fun x hx => h x (by simp [hx])) n

/-- The first form of a list (`[]` if empty). -/
def headR (l : List Lin) : Lin := List.casesOn (motive := fun _ => Lin) l [] fun e _ => e

theorem headR_nonneg {ρ : ℕ → ℤ} {l : List Lin} (h : AllH ρ l) : 0 ≤ evalL ρ (headR l) := by
  cases l with
  | nil => simp [headR]
  | cons e r => exact h e (by simp)

/-- The Farkas check by Kronecker substitution.  It reads `m` pairs `(g, c)`: move `g` forms
further down the context `cur` and take the form there with multiplier `c`.  It accumulates
`P = ∑ c · kP`, `Q = ∑ c · kQ`, `M = ∑ c · l1`, and succeeds if `P - Q` is a negative number
with `2 (Q - P) < B` and `2 M < B`. -/
def fkK (B : ℕ) (m : ℕ) : List Lin → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List Lin → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ))
    (fun _ P Q M s => cond (Nat.blt P Q && (Nat.blt (2 * (Q - P)) B && Nat.blt (2 * M) B)) (some s) none)
    (fun _ ih cur P Q M s => List.casesOn (motive := fun _ => Option (List ℕ)) s none
      (fun g s => List.casesOn (motive := fun _ => Option (List ℕ)) s none
        (fun c s => ih (dropR cur g) (P + c * kP B (headR (dropR cur g)))
          (Q + c * kQ B (headR (dropR cur g))) (M + c * l1 (headR (dropR cur g))) s))) m

theorem fkK_sound {ρ : ℕ → ℤ} (h0 : ρ 0 = 1) (B : ℕ) :
    ∀ (m : ℕ) (cur : List Lin) (P Q M : ℕ) (s s' : List ℕ), fkK B m cur P Q M s = some s' →
      AllH ρ cur → ∀ E : Lin, 0 ≤ evalL ρ E → evalL (fun a => (B : ℤ) ^ a) E = (P : ℤ) - Q →
        l1 E ≤ M → False
  | 0, cur, P, Q, M, s, s', h, _, E, hE, hk, hl => by
    change cond (Nat.blt P Q && (Nat.blt (2 * (Q - P)) B && Nat.blt (2 * M) B)) (some s) none = _ at h
    cases hb : (Nat.blt P Q && (Nat.blt (2 * (Q - P)) B && Nat.blt (2 * M) B))
    · rw [hb] at h; cases h
    · simp only [Bool.and_eq_true, Nat.blt_eq] at hb
      obtain ⟨n, hn⟩ := exists_bound E
      have := kron B n E hn (by omega) _ hk (by
        rw [abs_of_neg (by omega)]; omega) ρ
      rw [h0] at this
      omega
  | m + 1, cur, P, Q, M, [], s', h, _, _, _, _, _ => by cases h
  | m + 1, cur, P, Q, M, [_], s', h, _, _, _, _, _ => by cases h
  | m + 1, cur, P, Q, M, g :: c :: s, s', h, hc, E, hE, hk, hl => by
    change fkK B m (dropR cur g) (P + c * kP B (headR (dropR cur g)))
      (Q + c * kQ B (headR (dropR cur g))) (M + c * l1 (headR (dropR cur g))) s = some s' at h
    have hd := AllH_dropR hc g
    refine fkK_sound h0 B m _ _ _ _ s s' h hd (scale c (headR (dropR cur g)) ++ E) ?_ ?_ ?_
    · rw [evalL_append, evalL_scale]
      have := headR_nonneg hd
      positivity
    · rw [evalL_append, evalL_scale, evalL_kron, hk]; push_cast; ring
    · rw [l1_append, l1_scale]; omega

/-- Farkas refutation by Kronecker substitution: the first number is the number of pairs. -/
def fkKE (B : ℕ) (ctx : List Lin) (s : List ℕ) : Option (List ℕ) :=
  List.casesOn (motive := fun _ => Option (List ℕ)) s none (fun m s => fkK B m ctx 0 0 0 s)

theorem fkKE_sound {ρ : ℕ → ℤ} (h0 : ρ 0 = 1) (B : ℕ) {ctx : List Lin} (hc : AllH ρ ctx)
    {s s' : List ℕ} (h : fkKE B ctx s = some s') : False := by
  match s, h with
  | m :: s, h => exact fkK_sound h0 B m ctx 0 0 0 s s' h hc [] (by simp) (by simp) (by simp)

/-! ## The checker -/

/-- `++`, by `List.rec`. -/
def appR (a b : List Lin) : List Lin :=
  List.rec (motive := fun _ => List Lin) b (fun e _ ih => e :: ih) a

theorem appR_eq : ∀ a b : List Lin, appR a b = a ++ b
  | [], _ => rfl
  | e :: a, b => by show e :: appR a b = _; rw [appR_eq a b]; rfl

/-- `alts` with `appR`, by `List.rec`. -/
def altsK (g : List Lin → List ℕ → Option (List ℕ)) (ctx : List Lin) (d : List (List Lin)) :
    List ℕ → Option (List ℕ) :=
  List.rec (motive := fun _ => List ℕ → Option (List ℕ)) (fun s => some s)
    (fun c _ ih s => Option.casesOn (motive := fun _ => Option (List ℕ)) (g (appR c ctx) s) none ih) d

theorem altsK_sound {ρ : ℕ → ℤ} {P : Prop} {g : List Lin → List ℕ → Option (List ℕ)}
    (hg : ∀ c s s', g c s = some s' → AllH ρ c → P) {ctx : List Lin} (hc : AllH ρ ctx) :
    ∀ (d : List (List Lin)) (s s' : List ℕ), altsK g ctx d s = some s' → DH ρ d → P
  | [], s, s', _, hd => by obtain ⟨c, hc', _⟩ := hd; simp at hc'
  | c :: cs, s, s', h, hd => by
    change Option.casesOn (motive := fun _ => Option (List ℕ)) (g (appR c ctx) s) none
      (fun s1 => altsK g ctx cs s1) = some s' at h
    rw [appR_eq] at h
    rcases h1 : g (c ++ ctx) s with _ | s1
    · rw [h1] at h; cases h
    · rw [h1] at h
      obtain ⟨c', hc', hh⟩ := hd
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hg _ _ _ h1 (AllH_append.2 ⟨hh, hc⟩)
      · exact altsK_sound hg hc cs s1 s' h ⟨c', hc', hh⟩

/-- Leaf check: atom `a` equals `t`, by two Farkas refutations `fe` each. -/
def leafK (fe : List Lin → List ℕ → Option (List ℕ)) (ctx : List Lin) (as : List ℕ) :
    List ℤ → List ℕ → Option (List ℕ) :=
  List.rec (motive := fun _ => List ℤ → List ℕ → Option (List ℕ))
    (fun ts s => List.casesOn (motive := fun _ => Option (List ℕ)) ts (some s) (fun _ _ => none))
    (fun a _ ih ts s => List.casesOn (motive := fun _ => Option (List ℕ)) ts none
      (fun t ts => Option.casesOn (motive := fun _ => Option (List ℕ))
        (fe ([(0, -t - 1), (a, 1)] :: ctx) s) none
        (fun s1 => Option.casesOn (motive := fun _ => Option (List ℕ))
          (fe ([(0, t - 1), (a, -1)] :: ctx) s1) none (fun s2 => ih ts s2)))) as

theorem leafK_sound {ρ : ℕ → ℤ} (h0 : ρ 0 = 1) {fe : List Lin → List ℕ → Option (List ℕ)}
    (hfe : ∀ c s s', fe c s = some s' → AllH ρ c → False) {ctx : List Lin} (hc : AllH ρ ctx) :
    ∀ (as : List ℕ) (ts : List ℤ) (s s' : List ℕ), leafK fe ctx as ts s = some s' →
      as.map ρ = ts
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | a :: as, t :: ts, s, s', h => by
    change Option.casesOn (motive := fun _ => Option (List ℕ))
        (fe ([(0, -t - 1), (a, 1)] :: ctx) s) none
        (fun s1 => Option.casesOn (motive := fun _ => Option (List ℕ))
          (fe ([(0, t - 1), (a, -1)] :: ctx) s1) none (fun s2 => leafK fe ctx as ts s2)) = some s' at h
    rcases h1 : fe ([(0, -t - 1), (a, 1)] :: ctx) s with _ | s1
    · rw [h1] at h; cases h
    · rw [h1] at h
      change Option.casesOn (motive := fun _ => Option (List ℕ))
          (fe ([(0, t - 1), (a, -1)] :: ctx) s1) none (fun s2 => leafK fe ctx as ts s2) = some s' at h
      rcases h2 : fe ([(0, t - 1), (a, -1)] :: ctx) s1 with _ | s2
      · rw [h2] at h; cases h
      · rw [h2] at h
        have e1 : ρ a ≤ t := by
          by_contra hlt
          exact hfe _ _ _ h1 (AllH_cons.2 ⟨by simp [h0]; omega, hc⟩)
        have e2 : t ≤ ρ a := by
          by_contra hlt
          exact hfe _ _ _ h2 (AllH_cons.2 ⟨by simp [h0]; omega, hc⟩)
        simp only [List.map_cons, leafK_sound h0 hfe hc as ts s2 s' h]
        rw [le_antisymm e1 e2]

/-- One step of the checker, given the Farkas check `fe` and the checker `g` for subtrees.
Stream tags: `0` Farkas refutation; `1` split on a fact read by `F`; `2 a r` leaf (the word is
`W[a]` rotated by `r`); `3 x z` integer cut `x ≤ c - 1 ∨ x ≥ c` with `c = zig z`. -/
def chkStep (fe : List Lin → List ℕ → Option (List ℕ))
    (F : List ℕ → Option (List (List Lin) × List ℕ)) (W : List (List ℤ)) (vA : List ℕ)
    (g : List Lin → List ℕ → Option (List ℕ)) (ctx : List Lin) (s : List ℕ) : Option (List ℕ) :=
  List.casesOn (motive := fun _ => Option (List ℕ)) s none fun t s =>
  Nat.casesOn (motive := fun _ => Option (List ℕ)) t (fe ctx s) fun t =>
  Nat.casesOn (motive := fun _ => Option (List ℕ)) t
    (Option.casesOn (motive := fun _ => Option (List ℕ)) (F s) none fun p => altsK g ctx p.1 p.2)
    fun t =>
  Nat.casesOn (motive := fun _ => Option (List ℕ)) t
    (List.casesOn (motive := fun _ => Option (List ℕ)) s none fun a s =>
     List.casesOn (motive := fun _ => Option (List ℕ)) s none fun r s =>
     cond (Nat.blt a W.length) (leafK fe ctx vA (target W a r) s) none)
    fun t =>
  Nat.casesOn (motive := fun _ => Option (List ℕ)) t
    (List.casesOn (motive := fun _ => Option (List ℕ)) s none fun x s =>
     List.casesOn (motive := fun _ => Option (List ℕ)) s none fun z s =>
     Option.casesOn (motive := fun _ => Option (List ℕ)) (g ([(0, zig z - 1), (x, -1)] :: ctx) s)
       none fun s' => g ([(0, -zig z), (x, 1)] :: ctx) s')
    fun _ => none

/-- The checker, by `Nat.rec` on the fuel. -/
def chkK (fe : List Lin → List ℕ → Option (List ℕ))
    (F : List ℕ → Option (List (List Lin) × List ℕ)) (W : List (List ℤ)) (vA : List ℕ)
    (fuel : ℕ) : List Lin → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List Lin → List ℕ → Option (List ℕ)) (fun _ _ => none)
    (fun _ ih => chkStep fe F W vA ih) fuel

theorem chkK_sound {ρ : ℕ → ℤ} (h0 : ρ 0 = 1) {fe : List Lin → List ℕ → Option (List ℕ)}
    (hfe : ∀ c s s', fe c s = some s' → AllH ρ c → False)
    {F : List ℕ → Option (List (List Lin) × List ℕ)}
    (hF : ∀ s p, F s = some p → DH ρ p.1) (W : List (List ℤ)) (vA : List ℕ) :
    ∀ (f : ℕ) (ctx : List Lin) (s s' : List ℕ), chkK fe F W vA f ctx s = some s' → AllH ρ ctx →
      ∃ w ∈ W, vA.map ρ ~r w
  | 0, _, _, _, h, _ => by cases h
  | f + 1, ctx, s, s', h, hc => by
    have ih := chkK_sound h0 hfe hF W vA f
    change chkStep fe F W vA (chkK fe F W vA f) ctx s = some s' at h
    rcases s with _ | ⟨_ | _ | _ | _ | t, s⟩
    · cases h
    · exact (hfe ctx s s' h hc).elim
    · change Option.casesOn (motive := fun _ => Option (List ℕ)) (F s) none
        (fun p => altsK (chkK fe F W vA f) ctx p.1 p.2) = some s' at h
      rcases hp : F s with _ | p
      · rw [hp] at h; cases h
      · rw [hp] at h
        exact altsK_sound (fun c s s' h hc => ih c s s' h hc) hc p.1 p.2 s' h (hF _ p hp)
    · rcases s with _ | ⟨a, _ | ⟨r, s⟩⟩
      · cases h
      · cases h
      · change cond (Nat.blt a W.length) (leafK fe ctx vA (target W a r) s) none = some s' at h
        cases hb : Nat.blt a W.length
        · rw [hb] at h; cases h
        · rw [hb] at h
          have ha : a < W.length := Nat.blt_eq.mp hb
          have e := leafK_sound h0 hfe hc vA _ s s' h
          refine ⟨W.getD a [], ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha
          · rw [e]; exact List.IsRotated.symm (⟨r, rfl⟩ : W.getD a [] ~r target W a r)
    · rcases s with _ | ⟨x, _ | ⟨z, s⟩⟩
      · cases h
      · cases h
      · change Option.casesOn (motive := fun _ => Option (List ℕ))
          (chkK fe F W vA f ([(0, zig z - 1), (x, -1)] :: ctx) s) none
          (fun s' => chkK fe F W vA f ([(0, -zig z), (x, 1)] :: ctx) s') = some s' at h
        rcases h1 : chkK fe F W vA f ([(0, zig z - 1), (x, -1)] :: ctx) s with _ | s1
        · rw [h1] at h; cases h
        · rw [h1] at h
          rcases le_or_gt (ρ x) (zig z - 1) with hx | hx
          · exact ih _ s s1 h1 (AllH_cons.2 ⟨by simp [h0]; omega, hc⟩)
          · exact ih _ s1 s' h (AllH_cons.2 ⟨by simp [h0]; omega, hc⟩)
    · cases h

/-! ## The level-function model of a `J = N` cycle word -/

/-- The level-function model of a `J = N` cycle word: jumps at `s 0 < ⋯ < s (N-1) < s N = s 0 + K`
with nonzero labels `v j`, a level function `H` that drops by `1` per period and is flat between
jumps, and the window condition `(W)`: every `q`-window `H (d + q) - H d` is `-1` or `0`. -/
structure CycleModel (N : ℕ) (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) : Prop where
  mono : ∀ j < N, s j < s (j + 1)
  last : s N = s 0 + K
  per : ∀ x, H (x + K) = H x - 1
  jump : ∀ j < N, H (s j) - H (s j - 1) = v j
  flat : ∀ j < N, ∀ x, s j < x → x < s (j + 1) → H x = H (x - 1)
  nz : ∀ j < N, v j ≠ 0
  win : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0

section Model
variable {N : ℕ} {K q : ℤ} {s v : ℕ → ℤ} {H : ℤ → ℤ}

theorem per_int (hper : ∀ x, H (x + K) = H x - 1) (n : ℤ) (x : ℤ) :
    H (x + n * K) = H x - n := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih =>
      have := hper (x + m * K)
      rw [show x + (m + 1) * K = x + m * K + K by ring, this, ih]; ring
  | pred m ih =>
      have h1 := hper (x + (-(m:ℤ) - 1) * K)
      rw [show x + (-(m:ℤ) - 1) * K + K = x + -(m:ℤ) * K by ring, ih] at h1
      linarith

theorem seg (h : CycleModel N K q s v H) (j : ℕ) (hj : j < N) (m : ℕ) (hm : s j + m < s (j+1)) :
    H (s j + m) = H (s j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have e := h.flat j hj (s j + (m+1:ℕ)) (by push_cast; omega) (by omega)
      rw [e, show s j + ((m+1:ℕ):ℤ) - 1 = s j + m by push_cast; ring]
      exact ih (by omega)

/-- `H` on the `n`-th translate of the segment `[s j, s (j+1))`. -/
theorem loc (h : CycleModel N K q s v H) (j : ℕ) (hj : j < N) (n x : ℤ)
    (h1 : s j + n * K ≤ x) (h2 : x < s (j+1) + n * K) : H x = H (s j) - n := by
  have e := per_int h.per n (x - n * K)
  rw [sub_add_cancel] at e
  rw [e]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x - n * K = s j + m := ⟨(x - n*K - s j).toNat, by omega⟩
  rw [hm, seg h j hj m (by omega)]

end Model

/-! ## Atoms and their values -/

/-- Atom `b` of jump `j`: `s j, v j, H (s j), H (s j - 1), H (s j + q), H (s j + q - 1),
H (s j - q), H (s j - q - 1)` for `b = 0, …, 7`.  Atoms `0, 1, 2` are `1, K, q`. -/
def atm (b j : ℕ) : ℕ := 8 * j + 3 + b

/-- Values of the block atoms. -/
def blk (q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (b j : ℕ) : ℤ :=
  match b with
  | 0 => s j
  | 1 => v j
  | 2 => H (s j)
  | 3 => H (s j - 1)
  | 4 => H (s j + q)
  | 5 => H (s j + q - 1)
  | 6 => H (s j - q)
  | _ => H (s j - q - 1)

/-- The valuation of all atoms. -/
def val (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then K else if i = 2 then q else blk q s v H ((i - 3) % 8) ((i - 3) / 8)

section Val
variable {K q : ℤ} {s v : ℕ → ℤ} {H : ℤ → ℤ}

@[simp] theorem val_zero : val K q s v H 0 = 1 := rfl
@[simp] theorem val_one : val K q s v H 1 = K := rfl
@[simp] theorem val_two : val K q s v H 2 = q := rfl

theorem val_at (b j : ℕ) (hb : b < 8) : val K q s v H (atm b j) = blk q s v H b j := by
  unfold val atm
  have e0 : 8 * j + 3 + b ≠ 0 := by omega
  have e1 : 8 * j + 3 + b ≠ 1 := by omega
  have e2 : 8 * j + 3 + b ≠ 2 := by omega
  simp only [e0, e1, e2, ↓reduceIte]
  rw [
    show (8 * j + 3 + b - 3) % 8 = b by omega, show (8 * j + 3 + b - 3) / 8 = j by omega]

@[simp] theorem val_s (j : ℕ) : val K q s v H (atm 0 j) = s j := val_at 0 j (by norm_num)
@[simp] theorem val_v (j : ℕ) : val K q s v H (atm 1 j) = v j := val_at 1 j (by norm_num)
@[simp] theorem val_h (j : ℕ) : val K q s v H (atm 2 j) = H (s j) := val_at 2 j (by norm_num)
@[simp] theorem val_g (j : ℕ) : val K q s v H (atm 3 j) = H (s j - 1) := val_at 3 j (by norm_num)
@[simp] theorem val_tx (j : ℕ) : val K q s v H (atm 4 j) = H (s j + q) := val_at 4 j (by norm_num)
@[simp] theorem val_ty (j : ℕ) : val K q s v H (atm 5 j) = H (s j + q - 1) := val_at 5 j (by norm_num)
@[simp] theorem val_ux (j : ℕ) : val K q s v H (atm 6 j) = H (s j - q) := val_at 6 j (by norm_num)
@[simp] theorem val_uy (j : ℕ) : val K q s v H (atm 7 j) = H (s j - q - 1) := val_at 7 j (by norm_num)

end Val

/-! ## The fact families -/

/-- Both signs of a form (an equation `e = 0`). -/
def eq2 (e : Lin) : List Lin := [e, e.map fun p => (p.1, -p.2)]

theorem evalL_neg (ρ : ℕ → ℤ) (e : Lin) : evalL ρ (e.map fun p => (p.1, -p.2)) = -evalL ρ e := by
  induction e with
  | nil => simp
  | cons p r ih => simp only [List.map_cons, evalL_cons, ih]; ring

theorem AllH_eq2 {ρ : ℕ → ℤ} {e : Lin} (h : evalL ρ e = 0) : AllH ρ (eq2 e) := by
  intro x hx
  simp only [eq2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · omega
  · rw [evalL_neg]; omega

/-- `c · (s j + n K)`, the translated jump position `e(k)` for `k = nN + j`. -/
def eS (j : ℕ) (n c : ℤ) : Lin := [(atm 0 j, c), (1, c * n)]

/-- `c · e(k + 1)`: `c · (s (j+1) + n K)`, written with `s N = s 0 + K`. -/
def eN (N j : ℕ) (n c : ℤ) : Lin :=
  if j + 1 < N then [(atm 0 (j + 1), c), (1, c * n)] else [(atm 0 0, c), (1, c * (n + 1))]

/-- `c · x` for the location point `x = s i + q` (`o = 0`) or `x = s i - q` (`o ≠ 0`). -/
def xS (o i : ℕ) (c : ℤ) : Lin := [(atm 0 i, c), (2, if o = 0 then c else -c)]

/-- The point `s i ± q`. -/
def xpt (q : ℤ) (s : ℕ → ℤ) (o i : ℕ) : ℤ := s i + if o = 0 then q else -q

/-- Atom of `H (x)` for the location point `x`. -/
def xA (o i : ℕ) : ℕ := if o = 0 then atm 4 i else atm 6 i
/-- Atom of `H (x - 1)` for the location point `x`. -/
def yA (o i : ℕ) : ℕ := if o = 0 then atm 5 i else atm 7 i

section Facts
variable {N : ℕ} {K q : ℤ} {s v : ℕ → ℤ} {H : ℤ → ℤ}

theorem ev_eS (j : ℕ) (n c : ℤ) : evalL (val K q s v H) (eS j n c) = c * (s j + n * K) := by
  simp [eS]; ring

theorem ev_eN (h : CycleModel N K q s v H) (j : ℕ) (hj : j < N) (n c : ℤ) :
    evalL (val K q s v H) (eN N j n c) = c * (s (j + 1) + n * K) := by
  unfold eN
  split_ifs with h1
  · simp; ring
  · have : j + 1 = N := by omega
    rw [this, h.last]; simp; ring

theorem ev_xS (o i : ℕ) (c : ℤ) : evalL (val K q s v H) (xS o i c) = c * xpt q s o i := by
  unfold xS xpt; split_ifs <;> simp <;> ring

theorem val_xA (o i : ℕ) : val K q s v H (xA o i) = H (xpt q s o i) := by
  unfold xA xpt; split_ifs <;> simp [sub_eq_add_neg]

theorem val_yA (o i : ℕ) : val K q s v H (yA o i) = H (xpt q s o i - 1) := by
  unfold yA xpt; split_ifs <;> simp [sub_eq_add_neg]

end Facts

/-- The location fact for `x = s i ± q` against the segment `[e(k), e(k+1))`, `k = nN + j`:
`x < e(k)`, or `x ≥ e(k+1)`, or `x = e(k)` (with `H x`, `H (x - 1)`), or `e(k) < x < e(k+1)`. -/
def segF (N o i j : ℕ) (n : ℤ) : List (List Lin) :=
  [ [eS j n 1 ++ xS o i (-1) ++ [(0, -1)]],
    [xS o i 1 ++ eN N j n (-1)],
    eq2 (xS o i 1 ++ eS j n (-1)) ++ eq2 [(xA o i, 1), (atm 2 j, -1), (0, n)] ++
      eq2 [(yA o i, 1), (atm 3 j, -1), (0, n)],
    [xS o i 1 ++ eS j n (-1) ++ [(0, -1)], eN N j n 1 ++ xS o i (-1) ++ [(0, -1)]] ++
      eq2 [(xA o i, 1), (atm 2 j, -1), (0, n)] ++ eq2 [(yA o i, 1), (atm 2 j, -1), (0, n)] ]

/-- The label `v j` is nonzero: `v j ≥ 1 ∨ v j ≤ -1`. -/
def nzF (j : ℕ) : List (List Lin) := [[[(0, -1), (atm 1 j, 1)]], [[(0, -1), (atm 1 j, -1)]]]

/-- The fact families: `0 j` nonzero label, `1 m` the `m`-th hypothesis, `2 o i j z` location. -/
def facts (N : ℕ) (hyps : List (List (List Lin))) : List ℕ → Option (List (List Lin) × List ℕ)
  | 0 :: j :: s => if j < N then some (nzF j, s) else none
  | 1 :: m :: s =>
    match hyps[m]? with
    | some d => some (d, s)
    | none => none
  | 2 :: o :: i :: j :: z :: s => if i < N ∧ j < N then some (segF N o i j (zig z), s) else none
  | _ => none

/-- The base context: order, jumps, flatness at the jumps, `v 0` minimal, and the windows at
`s j`, `s j - 1`, `s j - q`, `s j - q - 1`. -/
def baseCtx (N : ℕ) : List Lin :=
  (List.range N).flatMap fun j =>
    [eN N j 0 1 ++ [(atm 0 j, -1), (0, -1)]] ++
    eq2 [(atm 2 j, 1), (atm 3 j, -1), (atm 1 j, -1)] ++
    eq2 (if j + 1 < N then [(atm 3 (j + 1), 1), (atm 2 j, -1)] else [(atm 3 0, 1), (atm 2 j, -1), (0, -1)]) ++
    [[(atm 1 j, 1), (atm 1 0, -1)],
     [(atm 4 j, 1), (atm 2 j, -1), (0, 1)], [(atm 2 j, 1), (atm 4 j, -1)],
     [(atm 5 j, 1), (atm 3 j, -1), (0, 1)], [(atm 3 j, 1), (atm 5 j, -1)],
     [(atm 2 j, 1), (atm 6 j, -1), (0, 1)], [(atm 6 j, 1), (atm 2 j, -1)],
     [(atm 3 j, 1), (atm 7 j, -1), (0, 1)], [(atm 7 j, 1), (atm 3 j, -1)]]

/-- The atoms of the labels `v 0, …, v (N-1)`. -/
def vAs (N : ℕ) : List ℕ := (List.range N).map (atm 1)

section Sound
variable {N : ℕ} {K q : ℤ} {s v : ℕ → ℤ} {H : ℤ → ℤ}

theorem segF_sound (h : CycleModel N K q s v H) (o i j : ℕ) (hj : j < N) (n : ℤ) :
    DH (val K q s v H) (segF N o i j n) := by
  set x := xpt q s o i
  rcases lt_or_ge x (s j + n * K) with h1 | h1
  · refine ⟨_, List.mem_cons_self .., ?_⟩
    intro e he; simp only [List.mem_singleton] at he; subst he
    simp only [evalL_append, ev_eS, ev_xS]; simp; omega
  rcases le_or_gt (s (j + 1) + n * K) x with h2 | h2
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    intro e he; simp only [List.mem_singleton] at he; subst he
    simp only [evalL_append, ev_eN h j hj, ev_xS]; omega
  have hx := loc h j hj n x h1 h2
  rcases eq_or_lt_of_le h1 with h3 | h3
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
    have hy : H (x - 1) = H (s j - 1) - n := by
      rw [← h3, show s j + n * K - 1 = (s j - 1) + n * K by ring, per_int h.per]
    refine AllH_append.2 ⟨AllH_append.2 ⟨AllH_eq2 ?_, AllH_eq2 ?_⟩, AllH_eq2 ?_⟩
    · simp only [evalL_append, ev_eS, ev_xS]; omega
    · simp [val_xA]; rw [show xpt q s o i = x from rfl, hx]; ring
    · simp [val_yA]; rw [show xpt q s o i = x from rfl, hy]; ring
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))), ?_⟩
    have hy : H (x - 1) = H (s j) - n := loc h j hj n (x - 1) (by omega) (by omega)
    refine AllH_append.2 ⟨AllH_append.2 ⟨?_, AllH_eq2 ?_⟩, AllH_eq2 ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [evalL_append, ev_eS, ev_xS]; simp; omega
      · simp only [evalL_append, ev_eN h j hj, ev_xS]; simp; omega
    · simp [val_xA]; rw [show xpt q s o i = x from rfl, hx]; ring
    · simp [val_yA]; rw [show xpt q s o i = x from rfl, hy]; ring

theorem facts_sound (h : CycleModel N K q s v H) {hyps : List (List (List Lin))}
    (hh : ∀ d ∈ hyps, DH (val K q s v H) d) :
    ∀ st p, facts N hyps st = some p → DH (val K q s v H) p.1 := by
  intro st p hp
  match st, hp with
  | 0 :: j :: st, hp =>
    simp only [facts] at hp
    split_ifs at hp with hj
    cases hp
    rcases lt_or_gt_of_ne (h.nz j hj) with h1 | h1
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
      intro e he; simp only [List.mem_singleton] at he; subst he; simp; omega
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      intro e he; simp only [List.mem_singleton] at he; subst he; simp; omega
  | 1 :: m :: st, hp =>
    simp only [facts] at hp
    split at hp
    · rename_i d hd
      cases hp
      exact hh d (List.mem_of_getElem? hd)
    · simp at hp
  | 2 :: o :: i :: j :: z :: st, hp =>
    simp only [facts] at hp
    split_ifs at hp with hij
    cases hp
    exact segF_sound h o i j hij.2 _

theorem baseCtx_sound (h : CycleModel N K q s v H) (hmin : ∀ j < N, v 0 ≤ v j) :
    AllH (val K q s v H) (baseCtx N) := by
  intro e he
  simp only [baseCtx, List.mem_flatMap, List.mem_range] at he
  obtain ⟨j, hj, he⟩ := he
  have hw := fun d => h.win d
  have w1 := hw (s j); have w2 := hw (s j - 1); have w3 := hw (s j - q); have w4 := hw (s j - q - 1)
  rw [show s j - 1 + q = s j + q - 1 by ring] at w2
  rw [show s j - q + q = s j by ring] at w3
  rw [show s j - q - 1 + q = s j - 1 by ring] at w4
  have hjmp := h.jump j hj
  have hmn := hmin j hj
  have hm := h.mono j hj
  have hg : evalL (val K q s v H)
      (if j + 1 < N then [(atm 3 (j + 1), 1), (atm 2 j, -1)] else [(atm 3 0, 1), (atm 2 j, -1), (0, -1)]) = 0 := by
    split_ifs with h1
    · simp
      have := loc h j hj 0 (s (j + 1) - 1) (by omega) (by omega)
      simp at this; omega
    · have hN : j + 1 = N := by omega
      have l1 := loc h j hj 0 (s (j + 1) - 1) (by omega) (by omega)
      have l2 := h.per (s 0 - 1)
      rw [hN, h.last, show s 0 - 1 + K = s 0 + K - 1 by ring] at *
      simp at l1 ⊢; omega
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((rfl | he) | he) | he
  · simp only [evalL_append, ev_eN h j hj]; simp; omega
  · exact AllH_eq2 (by simp; omega) _ he
  · exact AllH_eq2 hg _ he
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem vAs_map : (vAs N).map (val K q s v H) = (List.range N).map v := by
  simp [vAs, Function.comp_def]

end Sound

/-! ## Rotation to the minimal label -/

section Shift
variable {N : ℕ} {K q : ℤ} {s v : ℕ → ℤ} {H : ℤ → ℤ}

/-- Periodic extension of the jump positions. -/
def ext (N : ℕ) (K : ℤ) (s : ℕ → ℤ) (m : ℕ) : ℤ := s (m % N) + ((m / N : ℕ) : ℤ) * K

theorem ext_succ (hN : 0 < N) (h : CycleModel N K q s v H) (a : ℕ) :
    ext N K s (a + 1) = s (a % N + 1) + ((a / N : ℕ) : ℤ) * K := by
  unfold ext
  have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  rcases Nat.lt_or_ge (a % N + 1) N with h1 | h1
  · have e1 : (a + 1) % N = a % N + 1 := by
      conv_lhs => rw [hdiv]
      rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have e2 : (a + 1) / N = a / N := by
      conv_lhs => rw [hdiv]
      rw [add_assoc, Nat.mul_add_div hN, Nat.div_eq_of_lt h1, add_zero]
    rw [e1, e2]
  · have h1' : a % N + 1 = N := by have := Nat.mod_lt a hN; omega
    have e0 : a + 1 = N * (a / N + 1) := by
      conv_lhs => rw [hdiv]
      rw [Nat.mul_add, mul_one, add_assoc, h1']
    have e1 : (a + 1) % N = 0 := by rw [e0, Nat.mul_mod_right]
    have e2 : (a + 1) / N = a / N + 1 := by rw [e0, Nat.mul_div_cancel_left _ hN]
    rw [e1, e2, h1', h.last]; push_cast; ring

theorem shift (hN : 0 < N) (h : CycleModel N K q s v H) (j0 : ℕ) :
    CycleModel N K q (fun m => ext N K s (m + j0)) (fun m => v ((m + j0) % N)) H where
  mono := by
    intro j _
    show ext N K s (j + j0) < ext N K s (j + 1 + j0)
    rw [show j + 1 + j0 = (j + j0) + 1 by ring, ext_succ hN h]
    unfold ext
    have := h.mono ((j + j0) % N) (Nat.mod_lt _ hN)
    linarith
  last := by
    show ext N K s (N + j0) = ext N K s (0 + j0) + K
    unfold ext
    rw [show N + j0 = j0 + N * 1 by ring, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hN,
      zero_add]
    push_cast; ring
  per := h.per
  jump := by
    intro j _
    show H (ext N K s (j + j0)) - H (ext N K s (j + j0) - 1) = v ((j + j0) % N)
    unfold ext
    have e1 := per_int h.per ((((j + j0) / N : ℕ) : ℤ)) (s ((j + j0) % N))
    have e2 := per_int h.per ((((j + j0) / N : ℕ) : ℤ)) (s ((j + j0) % N) - 1)
    rw [show s ((j + j0) % N) + (((j + j0) / N : ℕ) : ℤ) * K - 1 =
      s ((j + j0) % N) - 1 + (((j + j0) / N : ℕ) : ℤ) * K by ring, e1, e2]
    have := h.jump ((j + j0) % N) (Nat.mod_lt _ hN)
    linarith
  flat := by
    intro j _ x h1 h2
    change ext N K s (j + j0) < x at h1
    change x < ext N K s (j + 1 + j0) at h2
    rw [show j + 1 + j0 = (j + j0) + 1 by ring, ext_succ hN h] at h2
    unfold ext at h1
    set n : ℤ := (((j + j0) / N : ℕ) : ℤ)
    have e1 := per_int h.per n (x - n * K)
    have e2 := per_int h.per n (x - n * K - 1)
    rw [sub_add_cancel] at e1
    rw [show x - n * K - 1 + n * K = x - 1 by ring] at e2
    rw [e1, e2, h.flat ((j + j0) % N) (Nat.mod_lt _ hN) (x - n * K) (by linarith) (by linarith)]
  nz := fun j _ => h.nz _ (Nat.mod_lt _ hN)
  win := h.win

theorem map_rotate_range (v : ℕ → ℤ) (j0 : ℕ) :
    (List.range N).map (fun m => v ((m + j0) % N)) = ((List.range N).map v).rotate j0 := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_rotate, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]

end Shift

/-! ## Decoding the certificate

The certificate is stored as a few large natural numbers; each holds a little-endian string of
bytes (base-128 varints) above a sentinel `1`.  Decoding needs no proof: `chkK_sound` holds for
every stream. -/

/-- One decoding step on chunk `x` (written with `Nat.rec` and `cond` for fast kernel
reduction). -/
def decStep (rest : List ℕ) (ih : ℕ → ℕ → ℕ → List ℕ) (x acc mul : ℕ) : List ℕ :=
  cond (Nat.ble x 1) rest
    (cond (Nat.blt (x % 256) 128) ((acc + x % 256 * mul) :: ih (x / 256) 0 1)
      (ih (x / 256) (acc + (x % 256 - 128) * mul) (mul * 128)))

/-- Decode the varints of one chunk `x` in front of `rest`. -/
def decChunk (x : ℕ) (rest : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ) (fun _ _ _ => rest)
    (fun _ ih => decStep rest ih) 4096 x 0 1

/-- Decode a list of chunks. -/
def decode (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ r => decChunk x r) l

/-! ## Splitting a certificate into independently checked pieces

`top` walks a skeleton of splits and cuts; each hole (tag `4`) records its context.  The holes
are then checked one by one by `chkK`, each in its own declaration. -/

/-- One skeleton per alternative. -/
def topA (g : List Lin → List ℕ → Option (List (List Lin) × List ℕ)) (ctx : List Lin) :
    List (List Lin) → List ℕ → Option (List (List Lin) × List ℕ)
  | [], s => some ([], s)
  | c :: cs, s =>
    match g (c ++ ctx) s with
    | some (L, s') =>
      match topA g ctx cs s' with
      | some (L', s'') => some (L ++ L', s'')
      | none => none
    | none => none

theorem topA_sound {ρ : ℕ → ℤ} {g : List Lin → List ℕ → Option (List (List Lin) × List ℕ)}
    (hg : ∀ c s r, g c s = some r → AllH ρ c → ∃ e ∈ r.1, AllH ρ e) {ctx : List Lin}
    (hc : AllH ρ ctx) :
    ∀ (d : List (List Lin)) (s : List ℕ) (r : List (List Lin) × List ℕ),
      topA g ctx d s = some r → DH ρ d → ∃ e ∈ r.1, AllH ρ e
  | [], s, r, _, hd => by obtain ⟨c, hc', _⟩ := hd; simp at hc'
  | c :: cs, s, r, h, hd => by
    simp only [topA] at h
    split at h
    · rename_i L s' h1
      split at h
      · rename_i L' s'' h2
        cases h
        obtain ⟨c', hc', hh⟩ := hd
        rcases List.mem_cons.1 hc' with rfl | hc'
        · obtain ⟨e, he, hae⟩ := hg _ s _ h1 (AllH_append.2 ⟨hh, hc⟩)
          exact ⟨e, List.mem_append_left _ he, hae⟩
        · obtain ⟨e, he, hae⟩ := topA_sound hg hc cs s' _ h2 ⟨c', hc', hh⟩
          exact ⟨e, List.mem_append_right _ he, hae⟩
      · simp at h
    · simp at h

/-- The skeleton walker: tags `1` (split), `3 x z` (cut) and `4` (hole). -/
def top (F : List ℕ → Option (List (List Lin) × List ℕ)) :
    ℕ → List Lin → List ℕ → Option (List (List Lin) × List ℕ)
  | 0, _, _ => none
  | f + 1, ctx, s =>
    match s with
    | 1 :: s =>
      match F s with
      | some p => topA (top F f) ctx p.1 p.2
      | none => none
    | 3 :: x :: z :: s => topA (top F f) ctx [[[(0, zig z - 1), (x, -1)]], [[(0, -zig z), (x, 1)]]] s
    | 4 :: s => some ([ctx], s)
    | _ => none

theorem top_sound {ρ : ℕ → ℤ} (h0 : ρ 0 = 1) {F : List ℕ → Option (List (List Lin) × List ℕ)}
    (hF : ∀ s p, F s = some p → DH ρ p.1) :
    ∀ (f : ℕ) (ctx : List Lin) (s : List ℕ) (r : List (List Lin) × List ℕ),
      top F f ctx s = some r → AllH ρ ctx → ∃ c ∈ r.1, AllH ρ c
  | 0, ctx, s, r, h, _ => by simp [top] at h
  | f + 1, ctx, s, r, h, hc => by
    have ih := top_sound h0 hF f
    simp only [top] at h
    split at h
    · split at h
      · rename_i p hp
        exact topA_sound ih hc p.1 p.2 r h (hF _ p hp)
      · simp at h
    · rename_i x z s
      refine topA_sound ih hc _ s r h ?_
      rcases le_or_gt (ρ x) (zig z - 1) with hx | hx
      · exact ⟨_, List.mem_cons_self .., fun e he => by
          simp only [List.mem_singleton] at he; subst he; simp [h0]; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun e he => by
          simp only [List.mem_singleton] at he; subst he; simp [h0]; omega⟩
    · cases h; exact ⟨ctx, List.mem_singleton_self _, hc⟩
    · simp at h

/-- The contexts of the holes of a skeleton. -/
def holes (F : List ℕ → Option (List (List Lin) × List ℕ)) (fuel : ℕ) (ctx : List Lin)
    (skel : List ℕ) : List (List Lin) :=
  ((top F fuel ctx skel).getD ([], [])).1

/-- `P 0 ∧ … ∧ P (n-1)`, built one declaration at a time. -/
def Upto (P : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | n + 1 => Upto P n ∧ P n

theorem Upto.lt {P : ℕ → Prop} : ∀ {n}, Upto P n → ∀ k < n, P k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact Upto.lt h.1 k hk
    · exact h.2

/-! ## The classification theorem -/

/-- The statement checked for hole `k`: the checker with Kronecker base `B` closes the context
of hole `k` of the skeleton with the certificate `certs k`. -/
def HoleOK (N : ℕ) (hyps : List (List (List Lin))) (W : List (List ℤ)) (B fuel : ℕ)
    (skel : List ℕ) (certs : ℕ → List ℕ) (k : ℕ) : Prop :=
  (chkK (fkKE B) (facts N hyps) W (vAs N) fuel
    ((holes (facts N hyps) fuel (baseCtx N) skel).getD k []) (certs k)).isSome = true

/-- **Classification from a split certificate.**  The skeleton `skel` splits the base context
into `M` holes; hole `k` is closed by `certs k`.  Each `HoleOK … k` is proved on its own (by
`decide +kernel`), so no single kernel check has to hold the whole certificate.  Conclusion:
every word of the level-function model `CycleModel N` whose `K, q` satisfy the hypotheses `hyps`
is a rotation of a word of `W`. -/
theorem classify_split (N : ℕ) (hN : 0 < N) (hyps : List (List (List Lin))) (W : List (List ℤ))
    (B fuel : ℕ) (skel : List ℕ) (certs : ℕ → List ℕ) (M : ℕ)
    (htop : ((top (facts N hyps) fuel (baseCtx N) skel).map fun r => r.1.length) = some M)
    (hk : Upto (HoleOK N hyps W B fuel skel certs) M)
    {K q : ℤ} {s v : ℕ → ℤ} {H : ℤ → ℤ} (h : CycleModel N K q s v H)
    (hh : ∀ (s v : ℕ → ℤ) (H : ℤ → ℤ), ∀ d ∈ hyps, DH (val K q s v H) d) :
    ∃ w ∈ W, (List.range N).map v ~r w := by
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (Finset.range N) v ⟨0, by simp [hN]⟩
  rw [Finset.mem_range] at hj0
  have h' := shift hN h j0
  have hmin' : ∀ j < N, v ((0 + j0) % N) ≤ v ((j + j0) % N) := fun j hj => by
    rw [zero_add, Nat.mod_eq_of_lt hj0]
    exact hmin _ (Finset.mem_range.2 (Nat.mod_lt _ hN))
  have hF := facts_sound h' (hh _ _ H)
  obtain ⟨r, hr, hrM⟩ := Option.map_eq_some_iff.1 htop
  obtain ⟨c, hc, hac⟩ := top_sound val_zero hF fuel (baseCtx N) skel r hr (baseCtx_sound h' hmin')
  obtain ⟨k, hkl, rfl⟩ := List.getElem_of_mem hc
  have hk' := hk.lt k (hrM ▸ hkl)
  simp only [HoleOK, holes, hr, Option.getD_some, List.getD_eq_getElem _ _ hkl] at hk'
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hk'
  obtain ⟨w, hw, hrw⟩ := chkK_sound val_zero (fun c s s' h hc => fkKE_sound val_zero B hc h) hF
    W (vAs N) fuel _ _ s' hs' hac
  rw [vAs_map, map_rotate_range] at hrw
  exact ⟨w, hw, List.IsRotated.trans (⟨j0, rfl⟩ : (List.range N).map v ~r _) hrw⟩

end CycleWordCert
