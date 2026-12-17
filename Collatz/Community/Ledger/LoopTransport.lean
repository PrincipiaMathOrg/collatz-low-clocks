import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CollatzConjecture.LoopTransport

/-- Staged formalization for part `lean-6a9027b17da6`: the Loop transport
cylinder of `n-640c3b40e5`.

The shortcut step is `T (2m) = m` and `T (2m + 1) = 3m + 2` (equivalently
`(3x + 1) / 2` for odd `x`). `oddc n x` counts the odd values among the
first `n` iterates `T^[0] x, …, T^[n-1] x`. A loop `Loop j k o b` means the
orbit of `b` returns after the segment from step `j` to step `j + k`
(`T^[j+k] b = T^[j] b`) with exactly `o` odd steps in that segment
(`oddc (j+k) b = oddc j b + o`).

Proved here: the affine cylinder lemma — adding a multiple of `2^n` does
not change the first `n` parities of the orbit, and
`T^[n] (x + 2^n * t) = T^[n] x + 3^(oddc n x) * t` — and the transport
conclusion: for every shortcut-invariant `P` (that is, `P x ↔ P (T x)` for
all `x`) and every `t`,
`P (b + 2^(j+k) * t) ↔ P (b + 2^j * 3^o * t)`.
The proof applies `T^[j+k]` to the left point and `T^[j]` to the right
point; both give `T^[j] b + 3^(oddc (j+k) b) * t` by the cylinder lemma and
the loop equations.

Not proved here: that any particular `b` (for example a row-314 residual
buyer) carries a loop with useful parameters, any density statement for
transported cylinders, and any use inside `open_steps_iff`. Both row-314
callbacks and ChartAsk remain open; Collatz is not proved or close. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even (m : ℕ) : T (2 * m) = m := by
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  unfold T
  rw [if_pos h1, h2]

theorem T_odd (m : ℕ) : T (2 * m + 1) = 3 * m + 2 := by
  have h1 : ¬ ((2 * m + 1) % 2 = 0) := by omega
  unfold T
  rw [if_neg h1]
  omega

theorem T_add_even (u s : ℕ) :
    T (u + 2 * s) = T u + 3 ^ (if u % 2 = 1 then 1 else 0) * s := by
  by_cases hu : u % 2 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m + 1 := ⟨u / 2, by omega⟩
    rw [if_pos (by omega : (2 * m + 1) % 2 = 1)]
    have e1 : 2 * m + 1 + 2 * s = 2 * (m + s) + 1 := by ring
    rw [e1, T_odd, T_odd]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m := ⟨u / 2, by omega⟩
    rw [if_neg (by omega : ¬ ((2 * m) % 2 = 1))]
    have e1 : 2 * m + 2 * s = 2 * (m + s) := by ring
    rw [e1, T_even, T_even]
    ring

/-- The number of odd values among `T^[0] x, …, T^[n-1] x`. -/
def oddc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => oddc n x + (if T^[n] x % 2 = 1 then 1 else 0)

theorem oddc_zero (x : ℕ) : oddc 0 x = 0 := rfl

theorem oddc_succ (n x : ℕ) :
    oddc (n + 1) x = oddc n x + (if T^[n] x % 2 = 1 then 1 else 0) := rfl

/-- The affine cylinder lemma: adding `2^n * t` preserves the first `n`
parities of the orbit and shifts the endpoint by `3^(oddc n x) * t`. -/
theorem cylinder (n : ℕ) (x t : ℕ) :
    T^[n] (x + 2 ^ n * t) = T^[n] x + 3 ^ (oddc n x) * t ∧
      oddc n (x + 2 ^ n * t) = oddc n x := by
  induction n generalizing x t with
  | zero =>
    simp [oddc_zero]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih x (2 * t)
    have e2n : (2 : ℕ) ^ (n + 1) * t = 2 ^ n * (2 * t) := by ring
    have e3 : 3 ^ (oddc n x) * (2 * t) = 2 * (3 ^ (oddc n x) * t) := by ring
    have hpar : (T^[n] (x + 2 ^ n * (2 * t))) % 2 = (T^[n] x) % 2 := by
      rw [h1, e3]
      omega
    constructor
    · simp only [Function.iterate_succ_apply']
      rw [e2n, h1, e3, T_add_even, oddc_succ, pow_add]
      ring
    · rw [oddc_succ, oddc_succ, e2n, h2, hpar]

/-- A loop at `b`: the orbit returns at step `j + k` to its step-`j` value,
with exactly `o` odd steps in between (`n-640c3b40e5`). -/
def Loop (j k o b : ℕ) : Prop :=
  T^[j + k] b = T^[j] b ∧ oddc (j + k) b = oddc j b + o

/-- Loop transport: along a loop, `P` at `b + 2^(j+k) * t` agrees with `P`
at `b + 2^j * 3^o * t`, for every shortcut-invariant `P`. -/
theorem loop_transport {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (T x))
    {j k o b : ℕ} (hloop : Loop j k o b) (t : ℕ) :
    P (b + 2 ^ (j + k) * t) ↔ P (b + 2 ^ j * 3 ^ o * t) := by
  have hinv : ∀ n x, P x ↔ P (T^[n] x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply]
      exact (hP x).trans (ih (T x))
  have h1 : T^[j + k] (b + 2 ^ (j + k) * t) = T^[j] b + 3 ^ (oddc (j + k) b) * t := by
    rw [(cylinder (j + k) b t).1, hloop.1]
  have e : b + 2 ^ j * 3 ^ o * t = b + 2 ^ j * (3 ^ o * t) := by ring
  have h2 : T^[j] (b + 2 ^ j * 3 ^ o * t) = T^[j] b + 3 ^ (oddc j b) * (3 ^ o * t) := by
    rw [e]
    exact (cylinder j b (3 ^ o * t)).1
  have h3 : T^[j] b + 3 ^ (oddc (j + k) b) * t =
      T^[j] b + 3 ^ (oddc j b) * (3 ^ o * t) := by
    rw [hloop.2, pow_add]
    ring
  calc P (b + 2 ^ (j + k) * t)
      ↔ P (T^[j + k] (b + 2 ^ (j + k) * t)) := hinv (j + k) _
    _ ↔ P (T^[j] b + 3 ^ (oddc (j + k) b) * t) := by rw [h1]
    _ ↔ P (T^[j] b + 3 ^ (oddc j b) * (3 ^ o * t)) := by rw [h3]
    _ ↔ P (T^[j] (b + 2 ^ j * 3 ^ o * t)) := by rw [h2]
    _ ↔ P (b + 2 ^ j * 3 ^ o * t) := (hinv j _).symm

/-- The trivial loop at `b = 1`: `T^[2] 1 = 1` with one odd step (`1` is
odd, `2` is even) in the segment. -/
theorem loop_one : Loop 0 2 1 1 := ⟨by decide, by decide⟩

end CollatzConjecture.LoopTransport
