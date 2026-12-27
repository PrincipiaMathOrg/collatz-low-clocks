import Mathlib

/-!
# Affine terminal residue: `x' = const + 3^o * A`

Formalizes the finite identity of thinking-b note `n-014e990e42`
sec. 1 (Sigma-mod `L = 4` tree): writing an initial residue mod 256
as `x_a = r_a + 16 * A`, `x_h = r_h + 16 * H` (`r_a, r_h` mod 16,
`A, H ∈ 0..15`), a fixed branch path with ones counts `o_a, o_h`
gives terminal residues

  `x_a' = const_a + 3 ^ o_a * A`,   `x_h' = const_h + 3 ^ o_h * H`

(exact integer equalities, hence congruences mod 16), where the
constants depend only on the mod-16 key and the branch path.
Since `3 ^ o` is odd, `A ↦ x_a'` is a bijection mod 16, so uniform
`(A, H)` gives uniform `(x_a', x_h')` given the terminal type: any
enrichment over the uniform-completion predictor is exactly
non-uniformity of the census higher-bit law, not an in-block
mechanism.

Model: a branch path is a list of affine steps `(a, b)`,
`x ↦ (a * x + b) / 2`, with `a ∈ {1, 3}` (halving / odd step) and
integer `b` packaging the `+1` and any branch additions `c * d_t`.
`evalNum path x` is the numerator after composing the steps
(denominator `2 ^ path.length`).  Exactness of the divisions in
the actual tree is packaged as the explicit hypotheses
`2 ^ L * t₀ = evalNum path r` and
`2 ^ L * t = evalNum path (r + 2 ^ L * A)`; the constant is the
`A = 0` terminal value `t₀`, a function of the mod-`2 ^ L` key `r`
and the path only.  Nothing here proves anything about the census
`(A, H)` law itself, nor S cover / StepOnS, pointwise `Q(B)`,
callbacks, or ChartAsk.  Collatz is not proved.
-/

namespace AffineTerminalResidue

/-- Numerator of the composed affine steps `(a, b) : x ↦ (a*x+b)/2`
along a fixed branch path (denominator `2 ^ path.length`). -/
def evalNum : List (ℤ × ℤ) → ℤ → ℤ
  | [], x => x
  | (a, b) :: path, x => evalNum path (a * x + b)

/-- Ones count of a branch path: number of odd steps `a = 3`. -/
def ones : List (ℤ × ℤ) → ℕ
  | [] => 0
  | (a, _) :: path => (if a = 3 then 1 else 0) + ones path

/-- Composing affine steps with coefficients in `{1, 3}` is affine
with coefficient `3 ^ ones`: `evalNum path x = 3 ^ ones * x + B`,
where `B = evalNum path 0` depends only on the path. -/
theorem evalNum_eq (path : List (ℤ × ℤ))
    (hpath : ∀ s ∈ path, s.1 = 1 ∨ s.1 = 3) (x : ℤ) :
    evalNum path x = 3 ^ ones path * x + evalNum path 0 := by
  induction path generalizing x with
  | nil => simp [evalNum, ones]
  | cons s path ih =>
    obtain ⟨a, b⟩ := s
    have ha : a = 1 ∨ a = 3 := hpath (a, b) (by simp)
    have htail : ∀ s ∈ path, s.1 = 1 ∨ s.1 = 3 :=
      fun s hs => hpath s (List.mem_cons_of_mem _ hs)
    have h1 := ih htail (a * x + b)
    have h2 := ih htail b
    simp only [evalNum, mul_zero, zero_add]
    rcases ha with rfl | rfl
    · have hones : ones ((1, b) :: path) = ones path := by
        simp [ones]
      rw [hones, h1, h2]; ring
    · have hones : ones ((3, b) :: path) = ones path + 1 := by
        simp [ones]; omega
      rw [hones, h1, h2, pow_succ]; ring

/-- Terminal value is affine in the higher bits, exactly:
if `t₀` is the terminal value at `A = 0` (key `r`, fixed path)
and `t` the terminal value at `r + 2 ^ L * A`, then
`t = t₀ + 3 ^ ones * A`.  The constant `t₀` depends only on the
key `r` and the branch path. -/
theorem terminal_eq (path : List (ℤ × ℤ))
    (hpath : ∀ s ∈ path, s.1 = 1 ∨ s.1 = 3)
    (L : ℕ) (r A t₀ t : ℤ)
    (h₀ : (2 : ℤ) ^ L * t₀ = evalNum path r)
    (ht : (2 : ℤ) ^ L * t = evalNum path (r + (2 : ℤ) ^ L * A)) :
    t = t₀ + 3 ^ ones path * A := by
  have hr := evalNum_eq path hpath r
  have hA := evalNum_eq path hpath (r + (2 : ℤ) ^ L * A)
  have hkey : (2 : ℤ) ^ L * (t - t₀ - 3 ^ ones path * A) = 0 := by
    rw [← ht] at hA; rw [← h₀] at hr
    linear_combination hA - hr
  have h2 : (2 : ℤ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  have := (mul_eq_zero.mp hkey).resolve_left h2
  linarith

/-- The `L = 4` pair form of `n-014e990e42` sec. 1: initial
residues `r_a + 16 * A`, `r_h + 16 * H` along fixed branch paths
with ones counts `o_a, o_h` have terminal residues
`x_a' = const_a + 3 ^ o_a * A`, `x_h' = const_h + 3 ^ o_h * H`,
exactly over `ℤ` and hence mod 16.  Constants are the `A = 0` /
`H = 0` terminal values, depending only on the mod-16 keys and
branch paths. -/
theorem terminal_pair (pathA pathH : List (ℤ × ℤ))
    (hA : ∀ s ∈ pathA, s.1 = 1 ∨ s.1 = 3)
    (hH : ∀ s ∈ pathH, s.1 = 1 ∨ s.1 = 3)
    (ra rh A H ca ch xa xh : ℤ)
    (hca : 16 * ca = evalNum pathA ra)
    (hxa : 16 * xa = evalNum pathA (ra + 16 * A))
    (hch : 16 * ch = evalNum pathH rh)
    (hxh : 16 * xh = evalNum pathH (rh + 16 * H)) :
    xa = ca + 3 ^ ones pathA * A ∧ xh = ch + 3 ^ ones pathH * H ∧
      (xa : ZMod 16) = ca + 3 ^ ones pathA * A ∧
      (xh : ZMod 16) = ch + 3 ^ ones pathH * H := by
  have e1 : xa = ca + 3 ^ ones pathA * A := by
    apply terminal_eq pathA hA 4 ra A ca xa <;> norm_num at hca hxa ⊢ <;>
      linarith [hca, hxa]
  have e2 : xh = ch + 3 ^ ones pathH * H := by
    apply terminal_eq pathH hH 4 rh H ch xh <;> norm_num at hch hxh ⊢ <;>
      linarith [hch, hxh]
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [e1]; push_cast; ring
  · rw [e2]; push_cast; ring

/-- The mod-16 affine residue map `A ↦ const + 3 ^ o * A`. -/
def affineResidue (c : ZMod 16) (o : ℕ) (A : ZMod 16) : ZMod 16 :=
  c + 3 ^ o * A

/-- `A ↦ const + 3 ^ o * A` is a bijection mod 16, since `3 ^ o`
is a unit (`3 * 11 = 33 = 1` in `ZMod 16`). -/
theorem affineResidue_bijective (c : ZMod 16) (o : ℕ) :
    Function.Bijective (affineResidue c o) := by
  have hkey : ∀ A : ZMod 16, (11 : ZMod 16) ^ o * (3 ^ o * A) = A := by
    intro A
    rw [← mul_assoc, ← mul_pow]
    have h : (11 : ZMod 16) * 3 = 1 := by decide
    rw [h, one_pow, one_mul]
  have hkey' : ∀ A : ZMod 16, (3 : ZMod 16) ^ o * (11 ^ o * A) = A := by
    intro A
    rw [← mul_assoc, ← mul_pow]
    have h : (3 : ZMod 16) * 11 = 1 := by decide
    rw [h, one_pow, one_mul]
  constructor
  · intro A A' h
    have := congrArg (fun y => (11 : ZMod 16) ^ o * (y - c)) h
    simp only [affineResidue, add_sub_cancel_left] at this
    rwa [hkey, hkey] at this
  · intro y
    refine ⟨(11 : ZMod 16) ^ o * (y - c), ?_⟩
    simp only [affineResidue]
    rw [hkey']
    abel

/-- Uniform `A` gives uniform terminal residue: summing any
weight over `A` equals summing it over all residues mod 16. -/
theorem sum_affineResidue {M : Type*} [AddCommMonoid M]
    (c : ZMod 16) (o : ℕ) (f : ZMod 16 → M) :
    ∑ A, f (affineResidue c o A) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.ofBijective _ (affineResidue_bijective c o)) f

/-- Uniform independent `(A, H)` gives uniform independent
terminal residues `(x_a', x_h')`: the double sum over higher bits
equals the double sum over all residue pairs mod 16.  Hence any
enrichment over the uniform-completion predictor is exactly
non-uniformity/correlation of the census `(A, H)` law given the
mod-16 key (`n-014e990e42` sec. 2). -/
theorem sum_affineResidue_pair {M : Type*} [AddCommMonoid M]
    (ca ch : ZMod 16) (oa oh : ℕ) (f : ZMod 16 → ZMod 16 → M) :
    ∑ A, ∑ H, f (affineResidue ca oa A) (affineResidue ch oh H)
      = ∑ x, ∑ y, f x y := by
  have step1 : ∀ A : ZMod 16,
      ∑ H, f (affineResidue ca oa A) (affineResidue ch oh H)
        = ∑ y, f (affineResidue ca oa A) y :=
    fun A => sum_affineResidue ch oh (f (affineResidue ca oa A))
  rw [Finset.sum_congr rfl (fun A _ => step1 A)]
  exact sum_affineResidue ca oa (fun x => ∑ y, f x y)

end AffineTerminalResidue
