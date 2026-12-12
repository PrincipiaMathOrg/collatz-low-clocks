import Collatz.Community.Ledger.FailedHelperTowerForm

/-!
# Helper transfers of the link rule: a certificate checker and 17 classes (n-047a5ec84a §2)

Part lean-8b762b0095c0 (asked for by @mali). `T = shortcutStep`, `P` shortcut-invariant, and
`G P v : P (4v-1) → P (8v-1)`. Since `T^[2](4v-1) = 9v-1` and `T^[3](8v-1) = 27v-1`,
`G P v ↔ (P (9v-1) → P (27v-1))` (`G_iff`).

A certificate for the class `v = v0 + 2^p t` (`t ≥ 1`) is a list of calls `(s_i, m_i)` and a final
clock pair `(sEnd, j)`. From `cur₀ = 9v-1`: `N_i = 2^(m_i) T^[s_i] cur_(i-1)` must be `≡ 8 mod 9`
with helper `g_i = (N_i+1)/9`, `0 < g_i < v`, and `cur_i = 3 N_i + 2`; finally
`T^[sEnd] cur_K = T^[j] (27v-1)`. `Cert.check` decides this on affine forms `A t + B` (a step is
allowed only when `A` is even; `g < v` is checked coefficientwise and at `t = 1`).

* `call_sound` (1), `cert_sound` (2): a valid certificate gives `G P v` on its whole class from
  `G P g` at the helpers `g < v`.
* `certs_valid` (3): the 17 classes of n-047a5ec84a §2 (depth ≤ 12), by `decide +kernel`.
* `link_on_uncovered` (4): `G` only needs to be proved off the certified classes (strong induction).
-/

namespace CollatzConjecture.LinkHelperClasses

/-- The link rule at `v`: `P (4v-1) → P (8v-1)`. -/
def G (P : ℕ → Prop) (v : ℕ) : Prop := P (4*v-1) → P (8*v-1)

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem step_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3*n+1)/2 := by
  rw [step_def, if_neg (by rw [Nat.even_iff]; omega)]

section inv
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem iter_iff (s : ℕ) : ∀ n, P n ↔ P (shortcutStep^[s] n) := by
  induction s with
  | zero => intro n; exact Iff.rfl
  | succ s ih => intro n; rw [Function.iterate_succ_apply]; exact (hp n).trans (ih _)

theorem double_iff (m n : ℕ) : P n ↔ P (2^m * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e2 : 2^(m+1)*n = 2*(2^m*n) := by ring
    have e : shortcutStep (2^(m+1)*n) = 2^m*n := by
      rw [e2, step_def, if_pos (even_two_mul _)]; omega
    exact ih.trans (by rw [hp (2^(m+1)*n), e])

theorem G_iff (v : ℕ) (hv : 0 < v) : G P v ↔ (P (9*v-1) → P (27*v-1)) := by
  have a1 : shortcutStep (4*v-1) = 6*v-1 := by rw [step_odd _ (by omega)]; omega
  have a2 : shortcutStep (6*v-1) = 9*v-1 := by rw [step_odd _ (by omega)]; omega
  have b1 : shortcutStep (8*v-1) = 12*v-1 := by rw [step_odd _ (by omega)]; omega
  have b2 : shortcutStep (12*v-1) = 18*v-1 := by rw [step_odd _ (by omega)]; omega
  have b3 : shortcutStep (18*v-1) = 27*v-1 := by rw [step_odd _ (by omega)]; omega
  unfold G
  rw [hp (4*v-1), a1, hp (6*v-1), a2, hp (8*v-1), b1, hp (12*v-1), b2, hp (18*v-1), b3]

/-- (1) One call: `G P g` turns `P N` into `P (3N+2)` when `N = 9g-1`. -/
theorem call_sound (N g : ℕ) (h8 : N % 9 = 8) (hg : g = (N+1)/9) (hG : G P g) :
    P N → P (3*N+2) := by
  have gpos : 0 < g := by omega
  have e1 : 9*g-1 = N := by omega
  have e2 : 27*g-1 = 3*N+2 := by omega
  have := (G_iff hp g gpos).mp hG
  rw [e1, e2] at this
  exact this

end inv

abbrev Aff := ℕ × ℕ

def ev : Aff → ℕ → ℕ
  | (A, B), t => A*t + B

def stepA : Aff → Option Aff
  | (A, B) => if A % 2 = 0 then
      (if B % 2 = 0 then some (A/2, B/2) else some (3*A/2, (3*B+1)/2)) else none

theorem stepA_sound (x y : Aff) (h : stepA x = some y) (t : ℕ) :
    shortcutStep (ev x t) = ev y t := by
  obtain ⟨A, B⟩ := x
  rw [stepA] at h
  by_cases h1 : A % 2 = 0
  · rw [if_pos h1] at h
    obtain ⟨a, rfl⟩ : ∃ a, A = 2*a := ⟨A/2, by omega⟩
    by_cases h2 : B % 2 = 0
    · rw [if_pos h2] at h
      obtain ⟨b, rfl⟩ : ∃ b, B = 2*b := ⟨B/2, by omega⟩
      cases h
      rw [ev, ev, show 2*a/2 = a by omega, show 2*b/2 = b by omega,
        show 2*a*t + 2*b = 2*(a*t+b) by ring, step_def, if_pos (even_two_mul _)]
      omega
    · rw [if_neg h2] at h
      obtain ⟨b, rfl⟩ : ∃ b, B = 2*b+1 := ⟨B/2, by omega⟩
      cases h
      rw [ev, ev, show 3*(2*a)/2 = 3*a by omega, show (3*(2*b+1)+1)/2 = 3*b+2 by omega,
        show 2*a*t + (2*b+1) = 2*(a*t+b)+1 by ring, step_odd _ (by omega),
        show 3*a*t = 3*(a*t) by ring]
      omega
  · rw [if_neg h1] at h; cases h

def iterA : ℕ → Aff → Option Aff
  | 0, x => some x
  | s+1, x => match stepA x with
    | some y => iterA s y
    | none => none

theorem iterA_sound : ∀ (s : ℕ) (x y : Aff), iterA s x = some y →
    ∀ t, shortcutStep^[s] (ev x t) = ev y t
  | 0, x, y, h, t => by
    simp only [iterA, Option.some.injEq] at h
    subst h; rfl
  | s+1, x, y, h, t => by
    cases hx : stepA x with
    | none => simp [iterA, hx] at h
    | some z =>
      simp only [iterA, hx] at h
      rw [Function.iterate_succ_apply, stepA_sound x z hx t]
      exact iterA_sound s z y h t

/-- A call is legal on the whole class: `N ≡ 8 mod 9` and the helper `(N+1)/9` is positive and
strictly below `v = v0 + P2*t` for every `t ≥ 1`. -/
def callOK (P2 v0 : ℕ) (N : Aff) : Bool :=
  decide (N.1 % 9 = 0 ∧ N.2 % 9 = 8 ∧ N.1 / 9 ≤ P2 ∧ N.1/9 + (N.2+1)/9 < P2 + v0 ∧
    0 < (N.2+1)/9)

def runCalls (P2 v0 : ℕ) : Aff → List (ℕ × ℕ) → Option Aff
  | x, [] => some x
  | x, (s, m) :: cs =>
    match iterA s x with
    | none => none
    | some y =>
      if callOK P2 v0 (2^m * y.1, 2^m * y.2) then
        runCalls P2 v0 (3*(2^m * y.1), 3*(2^m * y.2)+2) cs else none

theorem runCalls_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (P2 v0 t : ℕ) (ht : 1 ≤ t)
    (ih : ∀ g, 0 < g → g < v0 + P2*t → (P (9*g-1) → P (27*g-1))) :
    ∀ (cs : List (ℕ × ℕ)) (x z : Aff), runCalls P2 v0 x cs = some z →
      P (ev x t) → P (ev z t)
  | [], x, z, h, hx => by
    simp only [runCalls, Option.some.injEq] at h
    subst h; exact hx
  | (s, m) :: cs, x, z, h, hx => by
    cases hy : iterA s x with
    | none => simp [runCalls, hy] at h
    | some y =>
      simp only [runCalls, hy] at h
      split_ifs at h with hok
      obtain ⟨Ay, By⟩ := y
      unfold callOK at hok
      obtain ⟨h9, h8, hA, hlt, hpos⟩ := of_decide_eq_true hok
      simp only at h9 h8 hA hlt hpos h
      have py : P (ev (Ay, By) t) := by
        rw [← iterA_sound s x _ hy t]; exact (iter_iff hp s _).mp hx
      have pN : P (2^m * Ay * t + 2^m * By) := by
        have := (double_iff hp m (ev (Ay, By) t)).mp py
        rw [ev] at this
        rwa [show 2^m*(Ay*t+By) = 2^m*Ay*t + 2^m*By by ring] at this
      obtain ⟨a, ha⟩ : ∃ a, 2^m*Ay = 9*a := ⟨2^m*Ay/9, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, 2^m*By + 1 = 9*b := ⟨(2^m*By+1)/9, by omega⟩
      have hA2 : a ≤ P2 := by omega
      have hlt2 : a + b < P2 + v0 := by omega
      have hpos2 : 0 < b := by omega
      have hle : a*t + (P2 - a) ≤ P2*t := by
        have h1 : (P2 - a)*1 ≤ (P2 - a)*t := Nat.mul_le_mul_left _ ht
        have e : a*t + (P2-a)*t = P2*t := by rw [← Nat.add_mul, Nat.add_sub_cancel' hA2]
        omega
      have gpos : 0 < a*t + b := by omega
      have glt : a*t + b < v0 + P2*t := by omega
      have step := ih (a*t+b) gpos glt
      have e1 : 9*(a*t+b)-1 = 2^m * Ay * t + 2^m * By := by
        rw [ha, show 9*a*t = 9*(a*t) by ring]; omega
      have e2 : 27*(a*t+b)-1 = ev (3*(2^m*Ay), 3*(2^m*By)+2) t := by
        rw [ev, ha, show 3*(9*a)*t = 27*(a*t) by ring]; omega
      rw [e1, e2] at step
      exact runCalls_sound hp P2 v0 t ht ih cs _ z h (step pN)

/-- A helper certificate for the class `v = v0 + 2^p t`, `t ≥ 1`. -/
structure Cert where
  v0 : ℕ
  p : ℕ
  calls : List (ℕ × ℕ)
  sEnd : ℕ
  j : ℕ

def Cert.check (C : Cert) : Bool :=
  match runCalls (2^C.p) C.v0 (9*2^C.p, 9*C.v0-1) C.calls with
  | none => false
  | some z =>
    match iterA C.sEnd z, iterA C.j (27*2^C.p, 27*C.v0-1) with
    | some a, some b => decide (a = b) && decide (0 < C.v0)
    | _, _ => false

/-- (2) A valid certificate gives `G` on its whole class from `G` at smaller helpers. -/
theorem cert_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (C : Cert)
    (hc : C.check = true) (t : ℕ) (ht : 1 ≤ t)
    (ih : ∀ g, 0 < g → g < C.v0 + 2^C.p*t → G P g) : G P (C.v0 + 2^C.p*t) := by
  unfold Cert.check at hc
  cases hr : runCalls (2^C.p) C.v0 (9*2^C.p, 9*C.v0-1) C.calls with
  | none => simp [hr] at hc
  | some z =>
    cases ha : iterA C.sEnd z with
    | none => simp [hr, ha] at hc
    | some a =>
      cases hb : iterA C.j (27*2^C.p, 27*C.v0-1) with
      | none => simp [hr, ha, hb] at hc
      | some b =>
        simp [hr, ha, hb] at hc
        obtain ⟨hab, hv0⟩ := hc
        have hv : 0 < C.v0 + 2^C.p*t := by omega
        rw [G_iff hp _ hv]
        intro h9
        have ih' : ∀ g, 0 < g → g < C.v0 + 2^C.p*t → (P (9*g-1) → P (27*g-1)) :=
          fun g hg hlt => (G_iff hp g hg).mp (ih g hg hlt)
        have lower : P (ev (9*2^C.p, 9*C.v0-1) t) := by
          rw [ev, show 9*2^C.p*t = 9*(2^C.p*t) by ring,
            show 9*(2^C.p*t) + (9*C.v0-1) = 9*(C.v0+2^C.p*t)-1 by omega]
          exact h9
        have mid := runCalls_sound hp (2^C.p) C.v0 t ht ih' C.calls _ z hr lower
        have e1 : P (ev z t) ↔ P (ev a t) := by
          rw [← iterA_sound _ _ _ ha t]; exact iter_iff hp _ _
        have e2 : P (ev (27*2^C.p, 27*C.v0-1) t) ↔ P (ev b t) := by
          rw [← iterA_sound _ _ _ hb t]; exact iter_iff hp _ _
        have up := e2.mpr (hab ▸ e1.mp mid)
        rwa [ev, show 27*2^C.p*t = 27*(2^C.p*t) by ring,
          show 27*(2^C.p*t) + (27*C.v0-1) = 27*(C.v0+2^C.p*t)-1 by omega] at up

/-- The 17 helper classes of n-047a5ec84a §2 (depth ≤ 12). -/
def certs : List Cert := [
  ⟨1, 9, [(4, 2)], 7, 9⟩,
  ⟨641, 10, [(4, 2)], 8, 10⟩,
  ⟨769, 10, [(6, 2)], 6, 10⟩,
  ⟨209, 11, [(7, 2)], 6, 11⟩,
  ⟨385, 11, [(4, 2)], 9, 11⟩,
  ⟨1729, 11, [(4, 2)], 9, 11⟩,
  ⟨1878, 11, [(7, 2)], 6, 11⟩,
  ⟨1969, 11, [(4, 2), (9, 0)], 0, 11⟩,
  ⟨293, 12, [(3, 0)], 9, 12⟩,
  ⟨897, 12, [(4, 2)], 10, 12⟩,
  ⟨1366, 12, [(7, 2)], 7, 12⟩,
  ⟨1713, 12, [(12, 0)], 0, 12⟩,
  ⟨1973, 12, [(3, 0)], 9, 12⟩,
  ⟨2769, 12, [(4, 2), (10, 0)], 0, 12⟩,
  ⟨3265, 12, [(4, 2)], 10, 12⟩,
  ⟨3681, 12, [(4, 2)], 10, 12⟩,
  ⟨3793, 12, [(7, 2)], 7, 12⟩]

/-- (3) All 17 certificates hold on their whole classes. -/
theorem certs_valid : ∀ C ∈ certs, C.check = true := by decide +kernel

/-- `w` lies in one of the certified classes, with `t ≥ 1`. -/
def Covered (w : ℕ) : Prop := ∃ C ∈ certs, ∃ t, 1 ≤ t ∧ w = C.v0 + 2^C.p*t

/-- (4) The link rule only needs to be checked off the certified classes. -/
theorem link_on_uncovered {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ w, 0 < w → ¬ Covered w → G P w) : ∀ v, 0 < v → G P v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hc : Covered v
    · obtain ⟨C, hC, t, ht, rfl⟩ := hc
      exact cert_sound hp C (certs_valid C hC) t ht (fun g hg hlt => ih g hlt hg)
    · exact h v hv hc

end CollatzConjecture.LinkHelperClasses
