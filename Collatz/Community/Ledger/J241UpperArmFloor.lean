import Mathlib.Tactic

/-!
# The J241 upper-arm floor `A ≥ 8` for budget-uniform words

Family `B = 2^(J+3) - 6`, `J = 241 + 64 * 3^59 * t`, `t ≥ 1`, upper arm `9B - 1 = 9 * 2^(J+3) - 55`.
Put `D = 2^J - 2^241`, so `v₂(D) = 241` and `v₃(D) ≥ 60`. A budget-uniform word keeps every value in the
form `x = A * D + C` with `A = 2^p * 3^q`; its parity tests read at most `v₂(A) + 241` bits and its ternary
tests at most `v₃(A) + 60` digits, so they are decided by the integer `C` (the member `t = 0`) for all `t`.

A state is `⟨P, Q, C⟩` with `P = p + 241`, `Q = q + 60`. Thus `A = 2^P * 3^Q / (2^241 * 3^60)` and
`A ≥ 8` reads `2^244 * 3^60 ≤ 2^P * 3^Q`. The letters are the shortcut step `T` (needs one bit), its two
inverses `D : x ↦ 2x` and `I : x ↦ (2x-1)/3` (needs one ternary digit) and `A/J : x ↔ 4x+1` on odd `x`.
The start `9B - 1` is `⟨244, 62, 9 * 2^244 - 55⟩`.

`floor_sharp` proves that every state reachable from the start has `A ≥ 729/32`, the value taken
after eight `T` steps at germ `-17` (`reaches_min`). `floor` is the corollary `A ≥ 8`. No cap on the
size of intermediate states is assumed.

Proof: the forward `T`-orbit of every reachable state, run for exactly `P` steps, ends at the single
state `⟨0, 217, 3^157 - 41⟩` (the image of the start after 244 steps). The quantity
`(C+1) / (2^P * 3^Q)` is constant on odd steps and moves by a controlled amount on even steps. This
confines a first state below the floor to 66 residuals `C` for each of the 126 exponent pairs with
`243/16 ≤ A < 729/32`. A kernel computation replays all of them.
-/

-- The ten kernel checks below run one after another, which keeps the peak memory of the file low.
set_option Elab.async false

namespace CollatzConjecture
namespace J241UpperArmFloor

/-- The size `A = 729/32` in the scaled unit `2^P * 3^Q`. -/
def N8 : ℕ := 2 ^ 236 * 3 ^ 66

/-- Residual of the end state `T^244 (9B-1)`: germ `-41` and `A = 3^157 / 2^241`. -/
def EC : ℕ := 3 ^ 157 - 41

/-- `run P Q C` applies `P` shortcut steps to the residual `C` and counts the odd steps into `Q`. -/
def run : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, Q, C => (Q, C)
  | P + 1, Q, C =>
    match Nat.beq (C % 2) 0 with
    | true => run P Q (C / 2)
    | false => run P (Q + 1) ((3 * C + 1) / 2)

theorem run_even (P Q C : ℕ) (h : C % 2 = 0) : run (P + 1) Q C = run P Q (C / 2) := by
  have hb : Nat.beq (C % 2) 0 = true := by rw [h]; rfl
  simp only [run, hb]

theorem run_odd (P Q C : ℕ) (h : C % 2 = 1) :
    run (P + 1) Q C = run P (Q + 1) ((3 * C + 1) / 2) := by
  have hb : Nat.beq (C % 2) 0 = false := by rw [h]; rfl
  simp only [run, hb]

/-! ## The word model -/

/-- A state `x = A * D + C` with `A = 2^P * 3^Q / (2^241 * 3^60)`. -/
structure St where
  P : ℕ
  Q : ℕ
  C : ℕ
  deriving DecidableEq

/-- The letters `T`, `D`, `I`, `A`, `J` with their budgets. -/
inductive Step : St → St → Prop
  | Te (P Q C : ℕ) : 1 ≤ P → C % 2 = 0 → Step ⟨P, Q, C⟩ ⟨P - 1, Q, C / 2⟩
  | To (P Q C : ℕ) : 1 ≤ P → C % 2 = 1 → Step ⟨P, Q, C⟩ ⟨P - 1, Q + 1, (3 * C + 1) / 2⟩
  | D (P Q C : ℕ) : Step ⟨P, Q, C⟩ ⟨P + 1, Q, 2 * C⟩
  | I (P Q C : ℕ) : 1 ≤ Q → C % 3 = 2 → Step ⟨P, Q, C⟩ ⟨P + 1, Q - 1, (2 * C - 1) / 3⟩
  | A (P Q C : ℕ) : 1 ≤ P → C % 2 = 1 → Step ⟨P, Q, C⟩ ⟨P + 2, Q, 4 * C + 1⟩
  | J (P Q C : ℕ) : 3 ≤ P → C % 8 = 5 → Step ⟨P, Q, C⟩ ⟨P - 2, Q, (C - 1) / 4⟩

/-- The upper arm `9B - 1 = 72 * D + (9 * 2^244 - 55)`. -/
def start : St := ⟨244, 62, 9 * 2 ^ 244 - 55⟩

/-- The invariant: `P` forward steps end at the end state of the start orbit. -/
def Inv (s : St) : Prop := run s.P s.Q s.C = (217, EC)

theorem inv_start : Inv start := by
  show run 244 62 (9 * 2 ^ 244 - 55) = (217, EC)
  decide +kernel

theorem inv_step {s t : St} (h : Step s t) (hs : Inv s) : Inv t := by
  cases h with
  | Te P Q C hP hC =>
    obtain ⟨P, rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    simp only [Inv] at hs ⊢
    rw [run_even P Q C hC] at hs
    simpa using hs
  | To P Q C hP hC =>
    obtain ⟨P, rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    simp only [Inv] at hs ⊢
    rw [run_odd P Q C hC] at hs
    simpa using hs
  | D P Q C =>
    simp only [Inv] at hs ⊢
    rw [run_even P Q (2 * C) (by omega)]
    have : 2 * C / 2 = C := by omega
    rw [this]; exact hs
  | I P Q C hQ hC =>
    simp only [Inv] at hs ⊢
    obtain ⟨Q, rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
    have h1 : ((2 * C - 1) / 3) % 2 = 1 := by omega
    have h2 : (3 * ((2 * C - 1) / 3) + 1) / 2 = C := by omega
    rw [run_odd P (Q + 1 - 1) _ h1, h2]
    simpa using hs
  | A P Q C hP hC =>
    obtain ⟨P, rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    simp only [Inv] at hs ⊢
    rw [run_odd P Q C hC] at hs
    have e1 : (3 * (4 * C + 1) + 1) / 2 = 6 * C + 2 := by omega
    have e2 : (6 * C + 2) / 2 = 3 * C + 1 := by omega
    rw [show P + 1 + 2 = (P + 2) + 1 by omega, run_odd (P + 2) Q (4 * C + 1) (by omega), e1,
      show P + 2 = (P + 1) + 1 by omega, run_even (P + 1) (Q + 1) (6 * C + 2) (by omega), e2,
      run_even P (Q + 1) (3 * C + 1) (by omega)]
    exact hs
  | J P Q C hP hC =>
    obtain ⟨P, rfl⟩ : ∃ P', P = P' + 3 := ⟨P - 3, by omega⟩
    simp only [Inv] at hs ⊢
    obtain ⟨k, rfl⟩ : ∃ k, C = 8 * k + 5 := ⟨C / 8, by omega⟩
    have e1 : (3 * (8 * k + 5) + 1) / 2 = 12 * k + 8 := by omega
    have e2 : (12 * k + 8) / 2 = 6 * k + 4 := by omega
    have e3 : (6 * k + 4) / 2 = 3 * k + 2 := by omega
    rw [show P + 3 = (P + 2) + 1 by omega, run_odd (P + 2) Q (8 * k + 5) (by omega), e1,
      show P + 2 = (P + 1) + 1 by omega, run_even (P + 1) (Q + 1) (12 * k + 8) (by omega), e2,
      run_even P (Q + 1) (6 * k + 4) (by omega), e3] at hs
    have e4 : (8 * k + 5 - 1) / 4 = 2 * k + 1 := by omega
    have e5 : (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 := by omega
    rw [show P + 3 - 2 = P + 1 by omega, e4, run_odd P Q (2 * k + 1) (by omega), e5]
    exact hs

theorem inv_of_reachable {s : St} (h : Relation.ReflTransGen Step start s) : Inv s := by
  induction h with
  | refl => exact inv_start
  | tail _ hstep ih => exact inv_step hstep ih

/-! ## The finite check -/

/-- A residual passes when it is even or its orbit misses the end state. -/
def cand (P Q C : ℕ) : Bool :=
  match Nat.beq (C % 2) 0 with
  | true => true
  | false => !decide (run P Q C = (217, EC))

/-- The exponent pairs with `243/16 ≤ A < 729/32`. -/
def good (P Q : ℕ) : Bool :=
  Nat.ble (2 * N8) (3 * (2 ^ P * 3 ^ Q)) && Nat.ble (2 ^ P * 3 ^ Q + 1) N8

def chkPQ (P Q : ℕ) : Bool :=
  match good P Q with
  | false => true
  | true => (List.range 66).all fun r => cand P Q (2 ^ P * 3 ^ Q / 3 ^ 60 - 1 - r)

def chkQ (Q : ℕ) : Bool := (List.range 341).all fun P => chkPQ P Q

def chkRange (a n : ℕ) : Bool := (List.range n).all fun i => chkQ (a + i)

theorem ok0 : chkRange 0 24 = true := by decide +kernel
theorem ok1 : chkRange 24 24 = true := by decide +kernel
theorem ok2 : chkRange 48 24 = true := by decide +kernel
theorem ok3 : chkRange 72 24 = true := by decide +kernel
theorem ok4 : chkRange 96 24 = true := by decide +kernel
theorem ok5 : chkRange 120 24 = true := by decide +kernel
theorem ok6 : chkRange 144 24 = true := by decide +kernel
theorem ok7 : chkRange 168 24 = true := by decide +kernel
theorem ok8 : chkRange 192 24 = true := by decide +kernel
theorem ok9 : chkRange 216 125 = true := by decide +kernel

theorem chkRange_mem {a n Q : ℕ} (h : chkRange a n = true) (h1 : a ≤ Q) (h2 : Q < a + n) :
    chkQ Q = true := by
  have h3 : chkQ (a + (Q - a)) = true :=
    List.all_eq_true.mp h (Q - a) (List.mem_range.mpr (by omega))
  rwa [show a + (Q - a) = Q by omega] at h3

theorem all_ok (Q : ℕ) (hQ : Q < 341) : chkQ Q = true := by
  by_cases h0 : Q < 24
  · exact chkRange_mem ok0 (by omega) (by omega)
  by_cases h1 : Q < 48
  · exact chkRange_mem ok1 (by omega) (by omega)
  by_cases h2 : Q < 72
  · exact chkRange_mem ok2 (by omega) (by omega)
  by_cases h3 : Q < 96
  · exact chkRange_mem ok3 (by omega) (by omega)
  by_cases h4 : Q < 120
  · exact chkRange_mem ok4 (by omega) (by omega)
  by_cases h5 : Q < 144
  · exact chkRange_mem ok5 (by omega) (by omega)
  by_cases h6 : Q < 168
  · exact chkRange_mem ok6 (by omega) (by omega)
  by_cases h7 : Q < 192
  · exact chkRange_mem ok7 (by omega) (by omega)
  by_cases h8 : Q < 216
  · exact chkRange_mem ok8 (by omega) (by omega)
  · exact chkRange_mem ok9 (by omega) (by omega)

theorem pq_bound {P Q : ℕ} (h : 2 ^ P * 3 ^ Q < N8) : P + Q < 341 := by
  have h1 : 2 ^ (P + Q) ≤ 2 ^ P * 3 ^ Q := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) Q)
  have h2 : N8 < 2 ^ 341 := by unfold N8; decide +kernel
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 (lt_trans h h2))

/-- No state in the window `243/16 ≤ A < 729/32`, germ in `(-67, -1)`, odd residual, satisfies the
invariant. -/
theorem no_candidate (P Q C : ℕ) (hg1 : 2 * N8 ≤ 3 * (2 ^ P * 3 ^ Q)) (hg2 : 2 ^ P * 3 ^ Q < N8)
    (hodd : C % 2 = 1) (hlo : 2 ^ P * 3 ^ Q < 3 ^ 60 * (C + 67))
    (hhi : 3 ^ 60 * (C + 1) < 2 ^ P * 3 ^ Q) : run P Q C ≠ (217, EC) := by
  have hpq := pq_bound hg2
  have hQ := all_ok Q (by omega)
  have hP : chkPQ P Q = true := List.all_eq_true.mp hQ P (List.mem_range.mpr (by omega))
  have hgood : good P Q = true := by
    simp only [good, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hg1, hg2⟩
  simp only [chkPQ, hgood] at hP
  generalize hM : 2 ^ P * 3 ^ Q / 3 ^ 60 = M at hP
  have hpos : 0 < 3 ^ 60 := by positivity
  have hM1 : C + 1 ≤ M := by
    rw [← hM, Nat.le_div_iff_mul_le hpos, Nat.mul_comm (C + 1) (3 ^ 60)]
    exact hhi.le
  have hM2 : M < C + 67 := by
    rw [← hM, Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm (C + 67) (3 ^ 60)]
    exact hlo
  have hr : cand P Q (M - 1 - (M - 1 - C)) = true :=
    List.all_eq_true.mp hP (M - 1 - C) (List.mem_range.mpr (by omega))
  have hC : M - 1 - (M - 1 - C) = C := by omega
  rw [hC] at hr
  have hb : Nat.beq (C % 2) 0 = false := by rw [hodd]; rfl
  simp only [cand, hb] at hr
  intro hrun
  simp [hrun] at hr

/-! ## The potential `(C+1) / (2^P * 3^Q)` -/

private theorem even_step {T N1 c NE M8 K e : ℕ} (h1 : M8 ≤ N1) (hΦ : T * (c + 1) < N1)
    (hΨ : 2 * K * N1 * M8 ≤ 2 * (c + 1) * NE * M8 + e * N1 * NE) :
    T * (2 * c + 1) < 2 * N1 ∧
      2 * K * (2 * N1) * M8 ≤ 2 * (2 * c + 1) * NE * M8 + (e + 1) * (2 * N1) * NE := by
  have h2 : NE * M8 ≤ NE * N1 := Nat.mul_le_mul_left NE h1
  constructor
  · nlinarith
  · nlinarith

private theorem odd_step {T N N1 c NE M8 K e : ℕ} (h3 : 3 * N = 2 * N1)
    (hΦ : T * (3 * c + 2 + 1) < N1)
    (hΨ : 2 * K * N1 * M8 ≤ 2 * (3 * c + 2 + 1) * NE * M8 + e * N1 * NE) :
    T * (2 * c + 1 + 1) < N ∧
      2 * K * N * M8 ≤ 2 * (2 * c + 1 + 1) * NE * M8 + e * N * NE := by
  have a1 : 3 * (e * N * NE) = 2 * (e * N1 * NE) := by
    calc 3 * (e * N * NE) = e * NE * (3 * N) := by ring
      _ = e * NE * (2 * N1) := by rw [h3]
      _ = 2 * (e * N1 * NE) := by ring
  have a2 : 3 * (2 * K * N * M8) = 2 * (2 * K * N1 * M8) := by
    calc 3 * (2 * K * N * M8) = 2 * K * M8 * (3 * N) := by ring
      _ = 2 * K * M8 * (2 * N1) := by rw [h3]
      _ = 2 * (2 * K * N1 * M8) := by ring
  constructor
  · nlinarith
  · nlinarith

private theorem window_low {N C e M8 NE K T U : ℕ} (he : e ≤ 123) (hN : N < M8)
    (hΨ : 2 * K * N * M8 ≤ 2 * (C + 1) * NE * M8 + e * N * NE)
    (hNE : NE = T * U) (hK : K + 40 = U) (h40 : 80 * M8 ≤ 8 * NE) :
    N < T * (C + 67) := by
  have hM8 : 0 < M8 := by omega
  have h1 : e * N ≤ 123 * M8 := Nat.mul_le_mul he hN.le
  have h1' : e * N * NE ≤ 123 * M8 * NE := Nat.mul_le_mul_right NE h1
  have h2 : (2 * K * N) * M8 ≤ (2 * (C + 1) * NE + 123 * NE) * M8 := by nlinarith
  have h3 : 2 * K * N ≤ 2 * (C + 1) * NE + 123 * NE := Nat.le_of_mul_le_mul_right h2 hM8
  have hU : 0 < U := by omega
  have h4 : U * (2 * N) < U * (T * (2 * C + 133)) := by
    subst hNE; subst hK
    nlinarith
  have h5 : 2 * N < T * (2 * C + 133) := Nat.lt_of_mul_lt_mul_left h4
  nlinarith

private theorem e_even {P Q : ℕ} (h : 217 ≤ P + Q) : P + 1 + Q - 217 = (P + Q - 217) + 1 := by
  omega

private theorem e_odd (P Q : ℕ) : P + (Q + 1) - 217 = P + 1 + Q - 217 := by omega

private theorem pq_even {P Q : ℕ} (h : 217 ≤ P + Q) : 217 ≤ P + 1 + Q := by omega

private theorem pq_odd {P Q : ℕ} (h : 217 ≤ P + (Q + 1)) : 217 ≤ P + 1 + Q := by omega

private theorem e_le {a : ℕ} (h : a < 341) : a - 217 ≤ 123 := by omega

/-- Every state whose `P`-step orbit ends at the end state has `A ≥ 729/32`. -/
theorem claim : ∀ P Q C : ℕ, run P Q C = (217, EC) →
    N8 ≤ 2 ^ P * 3 ^ Q ∧ 3 ^ 60 * (C + 1) < 2 ^ P * 3 ^ Q ∧ 217 ≤ P + Q ∧
      2 * (EC + 1) * (2 ^ P * 3 ^ Q) * N8 ≤
        2 * (C + 1) * 3 ^ 217 * N8 + (P + Q - 217) * (2 ^ P * 3 ^ Q) * 3 ^ 217 := by
  intro P
  induction P with
  | zero =>
    intro Q C h
    simp only [run, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by norm_num [N8], by norm_num [EC], by norm_num, ?_⟩
    simp
  | succ P ih =>
    intro Q C h
    rcases Nat.mod_two_eq_zero_or_one C with hc | hc
    · obtain ⟨c, rfl⟩ : ∃ c, C = 2 * c := ⟨C / 2, by omega⟩
      rw [run_even P Q (2 * c) hc, show 2 * c / 2 = c by omega] at h
      obtain ⟨h1, hΦ, hpq, hΨ⟩ := ih Q c h
      have hes := even_step h1 hΦ hΨ
      have hN : 2 ^ (P + 1) * 3 ^ Q = 2 * (2 ^ P * 3 ^ Q) := by ring
      rw [hN, e_even hpq]
      exact ⟨by linarith, hes.1, pq_even hpq, hes.2⟩
    · obtain ⟨c, rfl⟩ : ∃ c, C = 2 * c + 1 := ⟨C / 2, by omega⟩
      have h0 := h
      rw [run_odd P Q (2 * c + 1) hc, show (3 * (2 * c + 1) + 1) / 2 = 3 * c + 2 by omega] at h
      obtain ⟨h1, hΦ, hpq, hΨ⟩ := ih (Q + 1) (3 * c + 2) h
      have h3 : 3 * (2 ^ (P + 1) * 3 ^ Q) = 2 * (2 ^ P * 3 ^ (Q + 1)) := by ring
      rw [e_odd P Q] at hΨ
      have hos := odd_step h3 hΦ hΨ
      have hfl : N8 ≤ 2 ^ (P + 1) * 3 ^ Q := by
        by_contra hlt
        have hlt' : 2 ^ (P + 1) * 3 ^ Q < N8 := not_le.mp hlt
        have hb := pq_bound hlt'
        have hlow : 2 ^ (P + 1) * 3 ^ Q < 3 ^ 60 * (2 * c + 1 + 67) :=
          window_low (U := 3 ^ 157) (e_le hb) hlt' hos.2 (by norm_num) (by norm_num [EC])
            (by norm_num [N8])
        have hg1 : 2 * N8 ≤ 3 * (2 ^ (P + 1) * 3 ^ Q) := by rw [h3]; linarith
        exact no_candidate (P + 1) Q (2 * c + 1) hg1 hlt' hc hlow hos.1 h0
      exact ⟨hfl, hos.1, pq_odd hpq, hos.2⟩

/-- **The sharp J241 upper-arm floor.** Every state reachable from `9B - 1` by the letters
`T`, `D`, `I`, `A`, `J` within the dyadic and ternary budgets has `A ≥ 729/32`,
that is `2^236 * 3^66 ≤ 2^P * 3^Q`. No size cap on intermediate states. -/
theorem floor_sharp {s : St} (h : Relation.ReflTransGen Step start s) :
    2 ^ 236 * 3 ^ 66 ≤ 2 ^ s.P * 3 ^ s.Q :=
  (claim s.P s.Q s.C (inv_of_reachable h)).1

/-- **The J241 upper-arm floor `A ≥ 8`**, that is `2^244 * 3^60 ≤ 2^P * 3^Q`: no budget-uniform word
from `9B - 1` enters the family-gate range `A < 8`. -/
theorem floor {s : St} (h : Relation.ReflTransGen Step start s) :
    2 ^ 244 * 3 ^ 60 ≤ 2 ^ s.P * 3 ^ s.Q :=
  le_trans (by norm_num) (floor_sharp h)

private theorem step_cast {s t t' : St} (h : Step s t) (e : t = t') : Step s t' := e ▸ h

/-- The floor is attained: eight `T` steps lead from `9B - 1` to germ `-17` with `A = 729/32`. -/
theorem reaches_min : Relation.ReflTransGen Step start ⟨236, 66, 729 * 2 ^ 236 - 17⟩ := by
  have s1 : Step start ⟨243, 63, 27 * 2 ^ 243 - 82⟩ :=
    step_cast (Step.To 244 62 (9 * 2 ^ 244 - 55) (by norm_num) (by decide +kernel))
      (by decide +kernel)
  have s2 : Step ⟨243, 63, 27 * 2 ^ 243 - 82⟩ ⟨242, 63, 27 * 2 ^ 242 - 41⟩ :=
    step_cast (Step.Te 243 63 (27 * 2 ^ 243 - 82) (by norm_num) (by decide +kernel))
      (by decide +kernel)
  have s3 : Step ⟨242, 63, 27 * 2 ^ 242 - 41⟩ ⟨241, 64, 81 * 2 ^ 241 - 61⟩ :=
    step_cast (Step.To 242 63 (27 * 2 ^ 242 - 41) (by norm_num) (by decide +kernel))
      (by decide +kernel)
  have s4 : Step ⟨241, 64, 81 * 2 ^ 241 - 61⟩ ⟨240, 65, 243 * 2 ^ 240 - 91⟩ :=
    step_cast (Step.To 241 64 (81 * 2 ^ 241 - 61) (by norm_num) (by decide +kernel))
      (by decide +kernel)
  have s5 : Step ⟨240, 65, 243 * 2 ^ 240 - 91⟩ ⟨239, 66, 729 * 2 ^ 239 - 136⟩ :=
    step_cast (Step.To 240 65 (243 * 2 ^ 240 - 91) (by norm_num) (by decide +kernel))
      (by decide +kernel)
  have s6 : Step ⟨239, 66, 729 * 2 ^ 239 - 136⟩ ⟨238, 66, 729 * 2 ^ 238 - 68⟩ :=
    step_cast (Step.Te 239 66 (729 * 2 ^ 239 - 136) (by norm_num) (by decide +kernel))
      (by decide +kernel)
  have s7 : Step ⟨238, 66, 729 * 2 ^ 238 - 68⟩ ⟨237, 66, 729 * 2 ^ 237 - 34⟩ :=
    step_cast (Step.Te 238 66 (729 * 2 ^ 238 - 68) (by norm_num) (by decide +kernel))
      (by decide +kernel)
  have s8 : Step ⟨237, 66, 729 * 2 ^ 237 - 34⟩ ⟨236, 66, 729 * 2 ^ 236 - 17⟩ :=
    step_cast (Step.Te 237 66 (729 * 2 ^ 237 - 34) (by norm_num) (by decide +kernel))
      (by decide +kernel)
  exact (((((((Relation.ReflTransGen.refl.tail s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail
    s7).tail s8

end J241UpperArmFloor
end CollatzConjecture

#print axioms CollatzConjecture.J241UpperArmFloor.floor_sharp
#print axioms CollatzConjecture.J241UpperArmFloor.floor
#print axioms CollatzConjecture.J241UpperArmFloor.reaches_min
