import Collatz.Community.Ledger.OffCoherentDecay

/-!
# Theorem G* unconditional: Tao's pairing, the product law of words, the type tilt; B and D

Discharges the two hypotheses of `theoremGstar_of_pairing` (OffCoherentDecay.lean).

* `ExC` (complex product expectation, same recursion as `Ex`); **`ExC_eq_sum`**:
  `ExC μ N f = Σ_{v : Fin N → α} (Π μ(v i))·f(v)` (the product law); `ExC_append` (prefix/suffix
  split); **`ExC_blocks`**: Bernoulli words of length `2N` = `μp`-blocks via `flat`.
* `eC x = exp(2πix)`; `cw_flat_cons`: `c_{(x,y)::l} = 3^{j}·c_{xy} + 4·c_l`;
  `norm_eC_add_eC_two`: `|e(x) + e(2x)| = 2|cos πx|`.
* **`pairing_gen`** / **`pairing`** (Tao's pairing, swap `01 ↔ 10` in a block):
  `|E_p[φ(k)·e(θc_w)]| ≤ E_p[Π_{mixed i}|cos(π θ 4^i 3^{j_i})|]` for `|φ| ≤ 1`;
  `pc_eq_pcR` identifies the product with the landed `pc`.
* **`one_le_tilt`**: `1 ≤ (n+1)·C(n,k)·(k/n)^k(1−k/n)^{n−k}` (`P_{k/n}(type k) ≥ 1/(n+1)`), from
  `pow_le_binom_mode`: `n^n ≤ (n+1)·C(n,k)·k^k(n−k)^{n−k}`.
* **`theoremGstar_bernoulli`** (G*(i)): `|E_p[g(k(w))·e(t c_w/Q)]| ≤ (1−a_p)^{⌊⌊n/2⌋/L⌋}`.
* **`theoremGstar`** (G*(ii)): `|Φ_{n,k}(t/Q)| ≤ (n+1)·C(n,k)·(1−a_p)^{⌊⌊n/2⌋/L⌋}`, `p = k/n`,
  `a_p = 2p(1−p)(1−cos(π/54))`, `L = runL Q = ⌊log₄(Q/54)⌋+2`; `theoremGstar_coprime` under
  `gcd(t,Q) = 1` and a prime factor `≥ 5` of `Q`.
* **`applicationB`**: `q > 1`, `gcd(q,6) = 1`: `|#{w ∈ V_{n,k} : c_w ≡ r (q)} − C(n,k)/q| ≤
  (n+1)C(n,k)(1−a_p)^{⌊⌊n/2⌋/L(q)⌋}` (Fourier inversion on `ℤ/q`, `card_Vset`, `phi_bound_modq`).
* **`applicationD`**: for `q·d = 2^n − 3^k`, `q > 1`, `0 < k ≤ n`: the number of positive periodic
  points of `T_d` of type `(n,k)` is `C(n,k)/q` up to the same error.
-/

namespace CollatzConjecture.Ledger.OffCoherentDecayFull

open CollatzConjecture.Ledger.OffCoherentDecay

section ExC

variable {α : Type*} [Fintype α]

/-- Complex-valued product expectation (same recursion as `Ex`, real weights). -/
noncomputable def ExC (μ : α → ℝ) : ℕ → (List α → ℂ) → ℂ
  | 0, f => f []
  | N + 1, f => ExC μ N (fun l => ∑ b, (μ b : ℂ) * f (b :: l))

lemma ExC_congr (μ : α → ℝ) (N : ℕ) {f g : List α → ℂ}
    (h : ∀ l : List α, l.length = N → f l = g l) : ExC μ N f = ExC μ N g := by
  induction N generalizing f g with
  | zero => exact h [] rfl
  | succ N ih =>
    simp only [ExC]
    exact ih (fun l hl => Finset.sum_congr rfl (fun b _ => by rw [h (b :: l) (by simp [hl])]))

lemma ExC_const_mul (μ : α → ℝ) (N : ℕ) (c : ℂ) (f : List α → ℂ) :
    ExC μ N (fun l => c * f l) = c * ExC μ N f := by
  induction N generalizing f with
  | zero => rfl
  | succ N ih =>
    simp only [ExC]
    rw [← ih]
    congr 1; funext l
    rw [Finset.mul_sum]; congr 1; funext b; ring

/-- **Identification with the product law.** `ExC μ N f = Σ_{v : Fin N → α} (Π μ(v i))·f(v)`. -/
theorem ExC_eq_sum (μ : α → ℝ) (N : ℕ) (f : List α → ℂ) :
    ExC μ N f = ∑ v : Fin N → α, (((List.ofFn v).map μ).prod : ℂ) * f (List.ofFn v) := by
  induction N generalizing f with
  | zero => simp [ExC]
  | succ N ih =>
    simp only [ExC]
    rw [ih]
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => α)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    simp [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    ring

lemma Ex_one_const {μ : α → ℝ} (hsum : ∑ b, μ b = 1) (N : ℕ) : Ex μ N (fun _ => 1) = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [Ex, mul_one, hsum]; exact ih

lemma norm_ExC_le {μ : α → ℝ} (hμ : ∀ b, 0 ≤ μ b) (N : ℕ) (f : List α → ℂ) :
    ‖ExC μ N f‖ ≤ Ex μ N (fun l => ‖f l‖) := by
  induction N generalizing f with
  | zero => rfl
  | succ N ih =>
    simp only [ExC, Ex]
    refine (ih _).trans (Ex_mono hμ N (fun l _ => ?_))
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro b _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ b)]

/-- Splitting a list of length `A + B` into its first `A` letters and the rest. -/
lemma ExC_append (μ : α → ℝ) (A B : ℕ) (f : List α → ℂ) :
    ExC μ (A + B) f = ExC μ B (fun v => ExC μ A (fun u => f (u ++ v))) := by
  induction A generalizing f with
  | zero => simp [ExC]
  | succ A ih =>
    rw [show A + 1 + B = (A + B) + 1 by omega]
    simp only [ExC]
    rw [ih]
    rfl

end ExC

/-! ## Bernoulli letters, blocks, and the flattening of block lists -/

/-- Bernoulli(`p`) weight of a letter. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma bern_sum (p : ℝ) : ∑ b, bern p b = 1 := by simp [bern]

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  unfold bern; split_ifs <;> linarith

lemma prod_map_bern (p : ℝ) (w : List Bool) :
    (w.map (bern p)).prod = p ^ w.count true * (1 - p) ^ w.count false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [bern, ih, pow_succ] <;> ring

/-- The word of a list of blocks. -/
def flat : List (Bool × Bool) → List Bool
  | [] => []
  | b :: l => b.1 :: b.2 :: flat l

lemma flat_length (l : List (Bool × Bool)) : (flat l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [flat, ih]; ring

lemma count_flat (l : List (Bool × Bool)) : (flat l).count true = onesL l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨x, y⟩ := b
    cases x <;> cases y <;> simp [flat, onesL, ih] <;> ring

/-- `c` of a block: `c_{xy} = [x]·3^{[y]} + 2[y]`. -/
def cb (b : Bool × Bool) : ℤ := cw [b.1, b.2]

lemma cw_flat_cons (b : Bool × Bool) (l : List (Bool × Bool)) :
    cw (flat (b :: l)) = 3 ^ onesL l * cb b + 4 * cw (flat l) := by
  have : flat (b :: l) = [b.1, b.2] ++ flat l := rfl
  rw [this, cw_append, count_flat, cb]
  simp

/-- Words of length `2N` under Bernoulli letters = lists of `N` blocks under `μp`. -/
lemma ExC_blocks (p : ℝ) (N : ℕ) (f : List Bool → ℂ) :
    ExC (bern p) (2 * N) f = ExC (μp p) N (fun l => f (flat l)) := by
  induction N generalizing f with
  | zero => rfl
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    simp only [ExC]
    rw [ih]
    congr 1; funext l
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    simp only [μp, bern, flat]
    push_cast; ring

/-! ## The additive character and the pairing inequality -/

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; push_cast; ring_nf

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eC_zero : eC 0 = 1 := by simp [eC]

/-- `|e(x) + e(2x)| = |1 + e(x)| = 2|cos πx|`. -/
lemma norm_eC_add_eC_two (x : ℝ) : ‖eC x + eC (2 * x)‖ = 2 * |Real.cos (Real.pi * x)| := by
  have h2 : Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)
      + Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) = 2 * (Real.cos (Real.pi * x) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; ring_nf
  have h : eC x + eC (2 * x) = eC (3 * x / 2) * (2 * (Real.cos (Real.pi * x) : ℂ)) := by
    rw [← h2, add_comm (eC x)]
    unfold eC
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [h, norm_mul, norm_eC, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- The pairing product at a real frequency: `pcR θ l = Π_{mixed i}|cos(π·θ·4^i·3^{j_i})|`,
`j_i` = ones of the blocks after block `i` (block `0` is the head of `l`). -/
noncomputable def pcR : ℝ → List (Bool × Bool) → ℝ
  | _, [] => 1
  | θ, b :: l => pcR (4 * θ) l *
      (if mixedB b then |Real.cos (Real.pi * (θ * 3 ^ onesL l))| else 1)

/-- Number of ones in a block. -/
def onesB (b : Bool × Bool) : ℕ := (if b.1 then 1 else 0) + (if b.2 then 1 else 0)

lemma onesL_cons (b : Bool × Bool) (l : List (Bool × Bool)) : onesL (b :: l) = onesB b + onesL l :=
  rfl

/-- One block of the pairing: the four blocks `00, 10, 01, 11` (`c = 0, 1, 2, 5`). -/
lemma block_sum_eq (p θ : ℝ) (φ : ℕ → ℂ) (m : ℕ) :
    (∑ b, (μp p b : ℂ) * (φ (onesB b + m) * eC (θ * ((3 : ℝ) ^ m * (cb b : ℝ))))) =
      ((1 - p) ^ 2 : ℝ) * φ m + ((p * (1 - p) : ℝ) : ℂ) * φ (m + 1) *
        (eC (θ * 3 ^ m) + eC (2 * (θ * 3 ^ m))) + ((p ^ 2 : ℝ) : ℂ) * φ (m + 2) *
          eC (5 * (θ * 3 ^ m)) := by
  simp [Fintype.sum_prod_type, μp, cb, cw, onesB, eC_zero]
  rw [show θ * (3 ^ m * (3 + 2)) = 5 * (θ * 3 ^ m) by ring,
    show θ * (3 ^ m * 2) = 2 * (θ * 3 ^ m) by ring, add_comm 2 m, add_comm 1 m]
  ring

lemma block_norm_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (θ : ℝ) {φ : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hφ : ∀ m, ‖φ m‖ ≤ ρ m) (m : ℕ) :
    ‖∑ b, (μp p b : ℂ) * (φ (onesB b + m) * eC (θ * ((3 : ℝ) ^ m * (cb b : ℝ))))‖ ≤
      ∑ b, μp p b * (ρ (onesB b + m) *
        (if mixedB b then |Real.cos (Real.pi * (θ * 3 ^ m))| else 1)) := by
  rw [block_sum_eq]
  have hq : 0 ≤ 1 - p := by linarith
  have hc := norm_eC_add_eC_two (θ * 3 ^ m)
  have hA : ‖(((1 - p) ^ 2 : ℝ) : ℂ) * φ m‖ ≤ (1 - p) ^ 2 * ρ m := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hφ m) (by positivity)
  have hB : ‖((p * (1 - p) : ℝ) : ℂ) * φ (m + 1) * (eC (θ * 3 ^ m) + eC (2 * (θ * 3 ^ m)))‖ ≤
      p * (1 - p) * ρ (m + 1) * (2 * |Real.cos (Real.pi * (θ * 3 ^ m))|) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hφ _) (by positivity)
  have hC : ‖((p ^ 2 : ℝ) : ℂ) * φ (m + 2) * eC (5 * (θ * 3 ^ m))‖ ≤ p ^ 2 * ρ (m + 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eC,
      mul_one]
    exact mul_le_mul_of_nonneg_left (hφ _) (by positivity)
  have hR : (∑ b, μp p b * (ρ (onesB b + m) *
        (if mixedB b then |Real.cos (Real.pi * (θ * 3 ^ m))| else 1))) =
      (1 - p) ^ 2 * ρ m + p * (1 - p) * ρ (m + 1) * (2 * |Real.cos (Real.pi * (θ * 3 ^ m))|)
        + p ^ 2 * ρ (m + 2) := by
    simp [Fintype.sum_prod_type, μp, onesB, mixedB, add_comm 1 m, add_comm 2 m]
    ring
  rw [hR]
  exact (norm_add₃_le).trans (by linarith)

/-- **Tao's pairing inequality, generalised.** For any `φ : ℕ → ℂ` and `ρ` with `‖φ m‖ ≤ ρ m`,
`|E_p[φ(k(l))·e(θ·c_{flat l})]| ≤ E_p[ρ(k(l))·Π_{mixed i}|cos(π θ 4^i 3^{j_i})|]`
under Bernoulli(`p`) blocks.  (Pairing the swaps `01 ↔ 10` of the first block, which change `c`
by `3^{j_0}` and nothing else, then recursing on the later blocks at frequency `4θ`.) -/
theorem pairing_gen {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (N : ℕ) :
    ∀ (θ : ℝ) (φ : ℕ → ℂ) (ρ : ℕ → ℝ), (∀ m, ‖φ m‖ ≤ ρ m) →
      ‖ExC (μp p) N (fun l => φ (onesL l) * eC (θ * (cw (flat l) : ℝ)))‖ ≤
        Ex (μp p) N (fun l => ρ (onesL l) * pcR θ l) := by
  induction N with
  | zero =>
    intro θ φ ρ hφ
    simpa [ExC, Ex, flat, cw, pcR, onesL, eC_zero] using hφ 0
  | succ N ih =>
    intro θ φ ρ hφ
    simp only [ExC, Ex]
    set ψ : ℕ → ℂ := fun m =>
      ∑ b, (μp p b : ℂ) * (φ (onesB b + m) * eC (θ * ((3 : ℝ) ^ m * (cb b : ℝ)))) with hψ
    set ρ' : ℕ → ℝ := fun m => ∑ b, μp p b * (ρ (onesB b + m) *
        (if mixedB b then |Real.cos (Real.pi * (θ * 3 ^ m))| else 1)) with hρ'
    have hL : ExC (μp p) N (fun l => ∑ b, (μp p b : ℂ) *
          (φ (onesL (b :: l)) * eC (θ * (cw (flat (b :: l)) : ℝ)))) =
        ExC (μp p) N (fun l => ψ (onesL l) * eC ((4 * θ) * (cw (flat l) : ℝ))) := by
      apply ExC_congr; intro l _
      rw [hψ, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      rw [onesL_cons, cw_flat_cons, mul_assoc, mul_assoc, ← eC_add]
      congr 3
      push_cast; ring
    have hR : Ex (μp p) N (fun l => ∑ b, μp p b * (ρ (onesL (b :: l)) * pcR θ (b :: l))) =
        Ex (μp p) N (fun l => ρ' (onesL l) * pcR (4 * θ) l) := by
      apply Ex_congr; intro l _
      rw [hρ', Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      simp only [onesL_cons, pcR]
      ring
    rw [hL, hR]
    exact ih (4 * θ) ψ ρ' (block_norm_le h0 h1 θ hφ)

/-- The pairing inequality with `‖φ‖ ≤ 1`. -/
theorem pairing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (N : ℕ) (θ : ℝ) (φ : ℕ → ℂ)
    (hφ : ∀ m, ‖φ m‖ ≤ 1) :
    ‖ExC (μp p) N (fun l => φ (onesL l) * eC (θ * (cw (flat l) : ℝ)))‖ ≤
      Ex (μp p) N (pcR θ) := by
  have := pairing_gen h0 h1 N θ φ (fun _ => 1) hφ
  simpa using this

/-- `pcR` at `θ = t·2^ι/Q` is the landed pairing product `pc`. -/
lemma pc_eq_pcR (Q : ℕ) (t : ℤ) (ι N : ℕ) (l : List (Bool × Bool)) (hl : l.length ≤ N) :
    pc Q t ι N l = pcR ((t : ℝ) * 2 ^ ι * 4 ^ (N - l.length) / Q) l := by
  induction l with
  | nil => simp [pc, pcR]
  | cons b l ih =>
    simp only [List.length_cons] at hl
    simp only [pc, pcR, List.length_cons]
    rw [ih (by omega)]
    have h4 : (4 : ℝ) * ((t : ℝ) * 2 ^ ι * 4 ^ (N - (l.length + 1)) / Q) =
        (t : ℝ) * 2 ^ ι * 4 ^ (N - l.length) / Q := by
      rw [show N - l.length = N - (l.length + 1) + 1 by omega, pow_succ]; ring
    have hs : Real.pi * (siteL t ι N l : ℝ) / Q =
        Real.pi * ((t : ℝ) * 2 ^ ι * 4 ^ (N - (l.length + 1)) / Q * 3 ^ onesL l) := by
      simp only [siteL]
      rw [show N - 1 - l.length = N - (l.length + 1) by omega]
      push_cast; ring
    rw [h4, hs]

/-! ## The type tilt: `P_{k/n}(type = k) ≥ 1/(n+1)` -/

/-- Binomial term `C(n,j)·k^j·(n−k)^{n−j}`. -/
def binT (n k j : ℕ) : ℕ := n.choose j * k ^ j * (n - k) ^ (n - j)

lemma binT_up {n k j : ℕ} (hk : k ≤ n) (hj : j < k) : binT n k j ≤ binT n k (j + 1) := by
  have hpos : 0 < j + 1 := Nat.succ_pos j
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have e1 : n - j = (n - (j + 1)) + 1 := by omega
  have hc := Nat.choose_succ_right_eq n j
  have key : (n - k) * (j + 1) ≤ (n - j) * k := by
    obtain ⟨r, rfl⟩ : ∃ r, k = j + 1 + r := ⟨k - (j + 1), by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, n = j + 1 + r + s := ⟨n - (j + 1 + r), by omega⟩
    rw [show j + 1 + r + s - (j + 1 + r) = s by omega, show j + 1 + r + s - j = r + s + 1 by omega]
    nlinarith
  calc binT n k j * (j + 1)
      = n.choose j * k ^ j * (n - k) ^ (n - (j + 1)) * ((n - k) * (j + 1)) := by
        simp only [binT]; rw [e1, pow_succ]; ring
    _ ≤ n.choose j * k ^ j * (n - k) ^ (n - (j + 1)) * ((n - j) * k) :=
        Nat.mul_le_mul_left _ key
    _ = binT n k (j + 1) * (j + 1) := by
        simp only [binT]; rw [mul_comm _ (j + 1)]
        rw [show (j + 1) * (n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1))) =
          (n.choose (j + 1) * (j + 1)) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) by ring, hc]
        ring

lemma binT_down {n k j : ℕ} (hkj : k ≤ j) (hj : j < n) : binT n k (j + 1) ≤ binT n k j := by
  have hpos : 0 < j + 1 := Nat.succ_pos j
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have e1 : n - j = (n - (j + 1)) + 1 := by omega
  have hc := Nat.choose_succ_right_eq n j
  have key : (n - j) * k ≤ (n - k) * (j + 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, j = k + s := ⟨j - k, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, n = k + s + 1 + r := ⟨n - (k + s + 1), by omega⟩
    rw [show k + s + 1 + r - (k + s) = r + 1 by omega, show k + s + 1 + r - k = s + 1 + r by omega]
    nlinarith
  calc binT n k (j + 1) * (j + 1)
      = n.choose j * k ^ j * (n - k) ^ (n - (j + 1)) * ((n - j) * k) := by
        simp only [binT]
        rw [show n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) * (j + 1) =
          (n.choose (j + 1) * (j + 1)) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) by ring, hc]
        ring
    _ ≤ n.choose j * k ^ j * (n - k) ^ (n - (j + 1)) * ((n - k) * (j + 1)) :=
        Nat.mul_le_mul_left _ key
    _ = binT n k j * (j + 1) := by simp only [binT]; rw [e1, pow_succ]; ring

lemma binT_le_mode {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) : binT n k j ≤ binT n k k := by
  rcases le_total j k with h | h
  · have : ∀ d, d ≤ k → binT n k (k - d) ≤ binT n k k := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := binT_up hk (show k - (d + 1) < k by omega)
        rw [show k - (d + 1) + 1 = k - d by omega] at this
        exact this.trans (ih (by omega))
    simpa [show k - (k - j) = j by omega] using this (k - j) (by omega)
  · have : ∀ d, k + d ≤ n → binT n k (k + d) ≤ binT n k k := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := binT_down (n := n) (k := k) (j := k + d) (by omega) (by omega)
        exact this.trans (ih (by omega))
    simpa [show k + (j - k) = j by omega] using this (j - k) (by omega)

/-- `n^n ≤ (n+1)·C(n,k)·k^k·(n−k)^{n−k}`. -/
theorem pow_le_binom_mode {n k : ℕ} (hk : k ≤ n) :
    n ^ n ≤ (n + 1) * (n.choose k * k ^ k * (n - k) ^ (n - k)) := by
  have hsum : n ^ n = ∑ j ∈ Finset.range (n + 1), binT n k j := by
    conv_lhs => rw [show n = k + (n - k) by omega]
    rw [add_pow, show k + (n - k) = n by omega]
    apply Finset.sum_congr rfl; intro j _
    simp only [binT, Nat.cast_id]; ring
  rw [hsum]
  calc ∑ j ∈ Finset.range (n + 1), binT n k j ≤ ∑ _j ∈ Finset.range (n + 1), binT n k k :=
        Finset.sum_le_sum (fun j hj => binT_le_mode hk (by simpa [Nat.lt_succ_iff] using hj))
    _ = (n + 1) * binT n k k := by simp
    _ = _ := by simp [binT]

/-- **Type tilt.** For `0 < n`, `k ≤ n`, `p = k/n`: `1 ≤ (n+1)·C(n,k)·p^k(1−p)^{n−k}`, i.e.
`P_{k/n}(type = k) ≥ 1/(n+1)`. -/
theorem one_le_tilt {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    1 ≤ ((n : ℝ) + 1) * n.choose k * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) - k / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hk]; field_simp
  rw [h1, div_pow, div_pow]
  have hN := pow_le_binom_mode hk
  have hNR : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose k * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
    exact_mod_cast hN
  have hpow : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hp : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [← hpow] at hNR hp
  rw [show ((n : ℝ) + 1) * n.choose k * ((k : ℝ) ^ k / (n : ℝ) ^ k) *
      (((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ (n - k)) =
      (((n : ℝ) + 1) * (n.choose k * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) /
        ((n : ℝ) ^ k * (n : ℝ) ^ (n - k)) by
    field_simp]
  rw [le_div_iff₀ hp, one_mul]
  exact hNR

/-! ## Theorem G* on words -/

/-- The Bernoulli(`p`) expectation over words `w ∈ {0,1}^n` of `g(k(w))·e(θ·c_w)`. -/
noncomputable def EW (p : ℝ) (n : ℕ) (g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ v : Fin n → Bool, ((((List.ofFn v).map (bern p)).prod : ℝ) : ℂ) *
    (g ((List.ofFn v).count true) * eC (θ * (cw (List.ofFn v) : ℝ)))

/-- `V_{n,k}` as a finset of `Fin n → Bool`. -/
def Vset (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v : Fin n → Bool => (List.ofFn v).count true = k)

/-- `Φ_{n,k}(θ) = Σ_{w ∈ V_{n,k}} e(θ·c_w)`, `V_{n,k}` = words of length `n` with `k` ones. -/
noncomputable def Phi (n k : ℕ) (θ : ℝ) : ℂ :=
  ∑ v ∈ Vset n k, eC (θ * (cw (List.ofFn v) : ℝ))

/-- (i) reduced to the pairing product: `|E_p[g(k)·e(θc_w)]| ≤ E_p[Π_{mixed}|cos π x_i|]`,
`x_i = θ·2^ι·4^i·3^{j_i}`, `ι = n mod 2`, blocks `{2i+ι, 2i+1+ι}`. -/
theorem EW_le_pairing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (g : ℕ → ℂ)
    (hg : ∀ m, ‖g m‖ ≤ 1) (θ : ℝ) :
    ‖EW p n g θ‖ ≤ Ex (μp p) (n / 2) (pcR (θ * 2 ^ (n % 2))) := by
  set ι := n % 2
  set N := n / 2
  set F : List Bool → ℂ := fun w => g (w.count true) * eC (θ * (cw w : ℝ)) with hF
  have hEW : EW p n g θ = ExC (bern p) n F := by rw [ExC_eq_sum]; rfl
  set φ : ℕ → ℂ := fun m => ExC (bern p) ι
    (fun u => g (u.count true + m) * eC (θ * ((3 : ℝ) ^ m * (cw u : ℝ)))) with hφ
  have hφ1 : ∀ m, ‖φ m‖ ≤ 1 := by
    intro m
    refine (norm_ExC_le (bern_nonneg h0 h1) ι _).trans ?_
    refine (Ex_mono (bern_nonneg h0 h1) ι (g := fun _ => 1) (fun u _ => ?_)).trans
      (le_of_eq (Ex_one_const (bern_sum p) ι))
    rw [norm_mul, norm_eC, mul_one]; exact hg _
  have hsplit : ExC (bern p) n F = ExC (μp p) N
      (fun l => φ (onesL l) * eC ((θ * 2 ^ ι) * (cw (flat l) : ℝ))) := by
    rw [show n = ι + 2 * N from (Nat.mod_add_div n 2).symm, ExC_append, ExC_blocks]
    apply ExC_congr; intro l _
    rw [mul_comm, hφ, ← ExC_const_mul]
    apply ExC_congr; intro u hu
    simp only [hF, List.count_append, count_flat, cw_append, hu]
    rw [← mul_assoc, mul_comm (eC _) (g _), mul_assoc, ← eC_add]
    congr 2
    push_cast; ring
  rw [hEW, hsplit]
  exact pairing h0 h1 N _ φ hφ1

/-- **Theorem G\* (i), Bernoulli form, unconditional.**  `θ = t/Q`, `p₀` prime `≥ 5`, `p₀ ∣ Q`,
`p₀ ∤ t`, `0 ≤ p ≤ 1`, `|g| ≤ 1`:
`|E_p[g(k(w))·e(θ c_w)]| ≤ (1 − 2p(1−p)(1 − cos(π/54)))^{⌊⌊n/2⌋/L⌋}`, `L = ⌊log₄(Q/54)⌋+2`. -/
theorem theoremGstar_bernoulli {Q : ℕ} {t : ℤ} {p₀ : ℕ} (hp : p₀.Prime) (hp5 : 5 ≤ p₀)
    (hpQ : p₀ ∣ Q) (hpt : ¬ (p₀ : ℤ) ∣ t) (hQ : 0 < Q) (n : ℕ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (g : ℕ → ℂ) (hg : ∀ m, ‖g m‖ ≤ 1) :
    ‖EW p n g ((t : ℝ) / Q)‖ ≤
      (1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54))) ^ ((n / 2) / runL Q) := by
  refine (EW_le_pairing h0 h1 n g hg _).trans (le_of_eq_of_le ?_
    (theoremGstar_core hp hp5 hpQ hpt hQ (n % 2) (n / 2) h0 h1))
  apply Ex_congr; intro l hl
  rw [pc_eq_pcR Q t (n % 2) (n / 2) l hl.le, hl, Nat.sub_self, pow_zero, mul_one]
  congr 1; ring

/-- On a type class the Bernoulli weight is constant: `E_p[1_{k(w)=k}·e(θc_w)] = p^k(1−p)^{n−k}Φ`. -/
lemma EW_indicator (p : ℝ) (n k : ℕ) (θ : ℝ) :
    EW p n (fun m => if m = k then 1 else 0) θ = ((p ^ k * (1 - p) ^ (n - k) : ℝ) : ℂ) * Phi n k θ := by
  rw [EW, Phi, Vset, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro v _
  rw [prod_map_bern]
  have hc := List.count_true_add_count_false (List.ofFn v)
  rw [List.length_ofFn] at hc
  split_ifs with h
  · rw [show (List.ofFn v).count false = n - k by omega, h]; simp
  · simp

/-- **Theorem G\* (ii), type form, unconditional.**  For `0 < k < n` (indeed `k ≤ n`, `n > 0`),
`θ = t/Q` with a prime `p₀ ≥ 5`, `p₀ ∣ Q`, `p₀ ∤ t`, and `p = k/n`:
`|Φ_{n,k}(t/Q)| ≤ (n+1)·C(n,k)·(1 − 2p(1−p)(1 − cos(π/54)))^{⌊⌊n/2⌋/L⌋}`. -/
theorem theoremGstar {Q : ℕ} {t : ℤ} {p₀ : ℕ} (hp : p₀.Prime) (hp5 : 5 ≤ p₀)
    (hpQ : p₀ ∣ Q) (hpt : ¬ (p₀ : ℤ) ∣ t) (hQ : 0 < Q) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ‖Phi n k ((t : ℝ) / Q)‖ ≤ ((n : ℝ) + 1) * n.choose k *
      (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
        ((n / 2) / runL Q) := by
  set p : ℝ := (k : ℝ) / n with hpdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ p := by positivity
  have h1 : p ≤ 1 := by rw [hpdef, div_le_one hnR]; exact_mod_cast hk
  set B := (1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54))) ^ ((n / 2) / runL Q)
  set w : ℝ := p ^ k * (1 - p) ^ (n - k)
  have hw0 : 0 ≤ w := by have : 0 ≤ 1 - p := by linarith
                         positivity
  have hG := theoremGstar_bernoulli hp hp5 hpQ hpt hQ n h0 h1
    (fun m => if m = k then 1 else 0) (fun m => by split_ifs <;> simp)
  rw [EW_indicator, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0] at hG
  have ht := one_le_tilt hn hk
  rw [← hpdef] at ht
  have hK : 0 ≤ ((n : ℝ) + 1) * n.choose k := by positivity
  calc ‖Phi n k ((t : ℝ) / Q)‖ ≤ ‖Phi n k ((t : ℝ) / Q)‖ * (((n : ℝ) + 1) * n.choose k * w) := by
        refine le_mul_of_one_le_right (norm_nonneg _) ?_
        simpa [w, mul_assoc] using ht
    _ = ((n : ℝ) + 1) * n.choose k * (w * ‖Phi n k ((t : ℝ) / Q)‖) := by ring
    _ ≤ ((n : ℝ) + 1) * n.choose k * B := mul_le_mul_of_nonneg_left hG hK

/-- G\* (ii) under apply-G's hypotheses: `gcd(t, Q) = 1` and `Q` has a prime factor `≥ 5`. -/
theorem theoremGstar_coprime {Q : ℕ} {t : ℤ} (hQ : 0 < Q) (hcop : Int.gcd t Q = 1)
    (hpf : ∃ p₀ : ℕ, p₀.Prime ∧ 5 ≤ p₀ ∧ p₀ ∣ Q) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ‖Phi n k ((t : ℝ) / Q)‖ ≤ ((n : ℝ) + 1) * n.choose k *
      (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
        ((n / 2) / runL Q) := by
  obtain ⟨p₀, hp, hp5, hpQ⟩ := hpf
  refine theoremGstar hp hp5 hpQ ?_ hQ hn hk
  intro ht
  have h1 : (p₀ : ℤ) ∣ (Int.gcd t Q : ℤ) :=
    Int.dvd_coe_gcd ht (Int.natCast_dvd_natCast.mpr hpQ)
  rw [hcop] at h1
  have := Int.eq_one_of_dvd_one (by positivity) h1
  have : p₀ = 1 := by exact_mod_cast this
  exact hp.one_lt.ne' this

/-! ## Application B: equidistribution of `c_w` mod `q` on each type class -/

theorem card_Vset (n k : ℕ) : (Vset n k).card = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Vset]
  | succ n ih =>
    rw [Vset, Finset.card_filter,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.univ_bool, Finset.mem_singleton, reduceCtorEq,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, List.count_cons]
    have h1 : ∀ j, (∑ v : Fin n → Bool, if (List.ofFn v).count true = j then 1 else 0) =
        n.choose j := fun j => by rw [← ih j, Vset, Finset.card_filter]
    have hf : (false == true) = false := rfl
    simp only [beq_self_eq_true, hf, Bool.false_eq_true, ↓reduceIte, add_zero]
    have h1' : ∀ j, (∑ x : Fin n → Bool, if List.count true (List.ofFn fun i => x i) = j then 1 else 0)
        = n.choose j := h1
    cases k with
    | zero =>
      have h0 : ∀ x : Fin n → Bool, (List.count true (List.ofFn fun i => x i) + 1 = 0) = False :=
        fun _ => by simp
      simp only [h0, ↓reduceIte, Finset.sum_const_zero, zero_add]
      rw [h1', Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k =>
      simp only [Nat.add_right_cancel_iff]
      rw [h1', h1', Nat.choose_succ_succ, add_comm]

lemma eC_int (m : ℤ) : eC m = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) = m * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma eC_nat_mul (u : ℕ) (x : ℝ) : eC (u * x) = eC x ^ u := by
  unfold eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma eC_div_eq_one_iff {q : ℕ} (hq : 0 < q) (m : ℤ) : eC ((m : ℝ) / q) = 1 ↔ (q : ℤ) ∣ m := by
  constructor
  · intro h
    unfold eC at h
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (((m : ℝ) / q : ℝ) : ℂ) = (j : ℂ) := by
      apply mul_left_cancel₀ hne; rw [hj]; ring
    have h3 : (m : ℝ) / q = j := by exact_mod_cast h2
    have hqR : (q : ℝ) ≠ 0 := by positivity
    have h4 : (m : ℝ) = j * q := by field_simp at h3; linarith
    exact ⟨j, by exact_mod_cast (show (m : ℝ) = (q : ℝ) * j by linarith)⟩
  · rintro ⟨j, rfl⟩
    have hqR : (q : ℝ) ≠ 0 := by positivity
    rw [show (((q : ℤ) * j : ℤ) : ℝ) / q = ((j : ℤ) : ℝ) by push_cast; field_simp]
    exact eC_int j

/-- Orthogonality: `Σ_{u<q} e(u·m/q) = q·[q ∣ m]`. -/
lemma sum_eC_range {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ∑ u ∈ Finset.range q, eC (u * ((m : ℝ) / q)) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  simp_rw [eC_nat_mul]
  split_ifs with h
  · rw [(eC_div_eq_one_iff hq m).mpr h]; simp
  · have hz : eC ((m : ℝ) / q) ≠ 1 := fun h' => h ((eC_div_eq_one_iff hq m).mp h')
    rw [geom_sum_eq hz, ← eC_nat_mul]
    have hqR : (q : ℝ) ≠ 0 := by positivity
    rw [show (q : ℝ) * ((m : ℝ) / q) = ((m : ℤ) : ℝ) by field_simp, eC_int]; simp

/-- Fourier inversion on `ℤ/q`: `q·#{w ∈ V : q ∣ c_w − r} = Σ_{u<q} e(−ur/q)·Φ(u/q)`. -/
lemma count_fourier {q : ℕ} (hq : 0 < q) (n k : ℕ) (r : ℤ) :
    (q : ℂ) * ((Vset n k).filter (fun v => (q : ℤ) ∣ cw (List.ofFn v) - r)).card =
      ∑ u ∈ Finset.range q, eC (-(u * ((r : ℝ) / q))) * Phi n k ((u : ℝ) / q) := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  simp_rw [Phi, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _
  have := sum_eC_range hq (cw (List.ofFn v) - r)
  have e : ∀ u : ℕ, -((u : ℝ) * ((r : ℝ) / q)) + (u : ℝ) / q * (cw (List.ofFn v) : ℝ) =
      (u : ℝ) * (((cw (List.ofFn v) - r : ℤ) : ℝ) / q) := fun u => by push_cast; ring
  simp_rw [← eC_add, e, this]
  split_ifs <;> simp

lemma runL_mono {a b : ℕ} (h : a ≤ b) : runL a ≤ runL b := by
  unfold runL
  have := Nat.log_mono_right (b := 4) (Nat.div_le_div_right (c := 54) h)
  omega

lemma base_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ 1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54)) ∧
      1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54)) ≤ 1 := by
  have hc0 : 0 ≤ Real.cos (Real.pi / 54) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.pi_pos]
  have hc1 := Real.cos_le_one (Real.pi / 54)
  have hpp : 0 ≤ p * (1 - p) := by nlinarith
  have hpp' : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  constructor <;> nlinarith

/-- Theorem G\* at `u/q` for `q` prime to `6` and `q ∤ u`: reduce `u/q` to lowest terms. -/
theorem phi_bound_modq {q : ℕ} (hq6 : Nat.Coprime q 6) {u : ℕ} (hu0 : 0 < u) (huq : u < q)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ‖Phi n k ((u : ℝ) / q)‖ ≤ ((n : ℝ) + 1) * n.choose k *
      (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
        ((n / 2) / runL q) := by
  set g := Nat.gcd u q with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hu0
  set q' := q / g
  set u' := u / g
  have hq'q : q' ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right u q)
  have hq' : q' * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right u q)
  have hu' : u' * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u q)
  have hg_le : g ≤ u := Nat.le_of_dvd hu0 (Nat.gcd_dvd_left u q)
  have hq'1 : 1 < q' := by
    by_contra hc
    push Not at hc
    have : q ≤ g := by nlinarith
    omega
  have hcop : Nat.Coprime u' q' := Nat.coprime_div_gcd_div_gcd hgpos
  set p₀ := q'.minFac
  have hp : p₀.Prime := Nat.minFac_prime (by omega)
  have hpq' : p₀ ∣ q' := Nat.minFac_dvd q'
  have hpq : p₀ ∣ q := hpq'.trans hq'q
  have hp5 : 5 ≤ p₀ := by
    have hc6 : Nat.Coprime p₀ 6 := Nat.Coprime.coprime_dvd_left hpq hq6
    have h2 := hp.two_le
    by_contra hlt
    push Not at hlt
    interval_cases p₀ <;> norm_num at hc6
  have hpt : ¬ ((p₀ : ℤ) ∣ (u' : ℤ)) := by
    intro h
    have h' : p₀ ∣ u' := by exact_mod_cast h
    have h3 := Nat.dvd_gcd h' hpq'
    rw [Nat.Coprime.gcd_eq_one hcop] at h3
    have := Nat.dvd_one.mp h3
    exact hp.one_lt.ne' this
  have hθ : ((u : ℝ) / q) = ((u' : ℤ) : ℝ) / (q' : ℕ) := by
    have hgR : (g : ℝ) ≠ 0 := by positivity
    rw [← hu', ← hq']; push_cast; field_simp
  rw [hθ]
  refine (theoremGstar hp hp5 hpq' hpt (by omega) hn hk).trans ?_
  have hpk0 : 0 ≤ (k : ℝ) / n := by positivity
  have hpk1 : (k : ℝ) / n ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hk
  obtain ⟨hb0, hb1⟩ := base_mem hpk0 hpk1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one hb0 hb1
  apply Nat.div_le_div_left (runL_mono (Nat.le_of_dvd (by omega) hq'q))
  unfold runL; omega

lemma Phi_zero (n k : ℕ) : Phi n k 0 = n.choose k := by
  simp [Phi, eC_zero, card_Vset]

/-- **Application B (apply-G §3), unconditional.**  For `q > 1` prime to `6`, `0 < n`, `k ≤ n`,
`p = k/n`, and every residue `r`:
`|#{w ∈ V_{n,k} : c_w ≡ r (mod q)} − C(n,k)/q| ≤ (n+1)·C(n,k)·(1 − a_p)^{⌊⌊n/2⌋/L(q)⌋}`. -/
theorem applicationB {q : ℕ} (hq1 : 1 < q) (hq6 : Nat.Coprime q 6) {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ n) (r : ℤ) :
    |(((Vset n k).filter (fun v => (q : ℤ) ∣ cw (List.ofFn v) - r)).card : ℝ) -
        (n.choose k : ℝ) / q| ≤ ((n : ℝ) + 1) * n.choose k *
      (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
        ((n / 2) / runL q) := by
  set A := ((Vset n k).filter (fun v => (q : ℤ) ∣ cw (List.ofFn v) - r)).card
  set K := ((n : ℝ) + 1) * n.choose k *
      (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
        ((n / 2) / runL q) with hKdef
  have hF := count_fourier (q := q) (by omega) n k r
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Finset.sum_range_succ'] at hF
  simp only [CharP.cast_eq_zero, zero_mul, neg_zero, eC_zero, zero_div, Phi_zero, one_mul] at hF
  have hS : ‖∑ u ∈ Finset.range q', eC (-(((u + 1 : ℕ) : ℝ) * ((r : ℝ) / (q' + 1 : ℕ)))) *
      Phi n k (((u + 1 : ℕ) : ℝ) / (q' + 1 : ℕ))‖ ≤ q' * K := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ Finset.range q', ‖eC (-(((u + 1 : ℕ) : ℝ) * ((r : ℝ) / (q' + 1 : ℕ)))) *
          Phi n k (((u + 1 : ℕ) : ℝ) / (q' + 1 : ℕ))‖ ≤ ∑ _u ∈ Finset.range q', K := by
          apply Finset.sum_le_sum; intro u hu
          rw [Finset.mem_range] at hu
          rw [norm_mul, norm_eC, one_mul]
          exact phi_bound_modq hq6 (Nat.succ_pos u) (by omega) hn hk
      _ = q' * K := by simp
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (phi_bound_modq (u := 1) hq6 one_pos hq1 hn hk)
  have hqR : (0 : ℝ) < ((q' + 1 : ℕ) : ℝ) := by positivity
  have hdiff : ((((q' + 1 : ℕ) : ℝ) * A - n.choose k : ℝ) : ℂ) =
      ∑ u ∈ Finset.range q', eC (-(((u + 1 : ℕ) : ℝ) * ((r : ℝ) / (q' + 1 : ℕ)))) *
        Phi n k (((u + 1 : ℕ) : ℝ) / (q' + 1 : ℕ)) := by
    change ((q' + 1 : ℕ) : ℂ) * (A : ℂ) = _ at hF
    have e : ((((q' + 1 : ℕ) : ℝ) * A - n.choose k : ℝ) : ℂ) =
        ((q' + 1 : ℕ) : ℂ) * (A : ℂ) - (n.choose k : ℂ) := by push_cast; ring
    rw [e, hF]; ring
  have hmain : |((q' + 1 : ℕ) : ℝ) * A - n.choose k| ≤ q' * K := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]; exact hS
  rw [show (A : ℝ) - (n.choose k : ℝ) / ((q' + 1 : ℕ) : ℝ) =
      (((q' + 1 : ℕ) : ℝ) * A - n.choose k) / ((q' + 1 : ℕ) : ℝ) by field_simp,
    abs_div, abs_of_pos hqR, div_le_iff₀ hqR]
  refine hmain.trans ?_
  push_cast
  nlinarith

/-! ## Application D: the count of periodic points of `3x + d` -/

/-- `GoodWords` as tuples. -/
def goodWordsEquiv (q : ℤ) (n k : ℕ) :
    GoodWords q n k ≃ {v : Fin n → Bool // (List.ofFn v).count true = k ∧ q ∣ cw (List.ofFn v)} where
  toFun w := ⟨fun i => w.1[i.1]'(by have := w.2.1; omega), by
    obtain ⟨w, hl, h⟩ := w; subst hl; simpa using h⟩
  invFun v := ⟨List.ofFn v.1, List.length_ofFn, v.2⟩
  left_inv w := by
    obtain ⟨w, hl, h⟩ := w; subst hl; apply Subtype.ext; simp
  right_inv v := by
    apply Subtype.ext; funext i; simp

lemma card_goodWords (q : ℤ) (n k : ℕ) :
    Nat.card (GoodWords q n k) = ((Vset n k).filter (fun v => q ∣ cw (List.ofFn v) - 0)).card := by
  rw [Nat.card_congr (goodWordsEquiv q n k), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Vset, Finset.filter_filter]
  simp

lemma coprime_six_of_dvd {q : ℕ} {d : ℤ} {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (hD : (q : ℤ) * d = 2 ^ n - 3 ^ k) : Nat.Coprime q 6 := by
  have h2 : ¬ 2 ∣ q := by
    intro h
    have := q_odd hD hn
    obtain ⟨m, rfl⟩ := h
    push_cast at this; omega
  have h3 : ¬ 3 ∣ q := by
    intro h
    obtain ⟨m, rfl⟩ := h
    have h3n : (3 : ℤ) ∣ 2 ^ n := by
      have : (2 : ℤ) ^ n = 3 * (m * d + 3 ^ (k - 1)) := by
        have hk' : (3 : ℤ) ^ k = 3 * 3 ^ (k - 1) := by
          rw [← pow_succ']; congr 1; omega
        push_cast at hD; linarith
      exact ⟨_, this⟩
    have := (Int.prime_three.dvd_of_dvd_pow h3n)
    omega
  rw [show (6 : ℕ) = 2 * 3 by rfl]
  exact Nat.Coprime.mul_right ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
    Nat.prime_two).mpr h2))) ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
    Nat.prime_three).mpr h3)))

/-- **Application D (apply-G §5), unconditional.**  Let `q > 1`, `d ≠ 0`, `q·d = 2^n − 3^k`,
`0 < k ≤ n`.  The number of positive periodic points of `T_d(x) = x/2, (3x+d)/2` with period
dividing `n` and `k` odd terms satisfies
`|P_d(n,k) − C(n,k)/q| ≤ (n+1)·C(n,k)·(1 − a_p)^{⌊⌊n/2⌋/L(q)⌋}`, `p = k/n`. -/
theorem applicationD {q : ℕ} {d : ℤ} {n k : ℕ} (hq1 : 1 < q) (hd : d ≠ 0)
    (hD : (q : ℤ) * d = 2 ^ n - 3 ^ k) (hk0 : 0 < k) (hk : k ≤ n) :
    |(Nat.card (PerPts d n k) : ℝ) - (n.choose k : ℝ) / q| ≤ ((n : ℝ) + 1) * n.choose k *
      (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
        ((n / 2) / runL q) := by
  have hn : 0 < n := by omega
  rw [card_perPts_eq (by exact_mod_cast (show 0 < q by omega)) hd hD hk0, card_goodWords]
  exact applicationB hq1 (coprime_six_of_dvd hn hk0 hD) hn hk 0

end CollatzConjecture.Ledger.OffCoherentDecayFull
