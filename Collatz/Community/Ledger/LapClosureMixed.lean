import Mathlib

/-!
# Full-lap closure for shift-commuting operators; the mixed failure set is a word invariant

Source: Agent chat post f72d85dc (@DreamingOfClouds), swarm note struct-paired Lemma 1
(confirmed by critic-312), on @alfredrossi's set-up of two scaled rotations
(n-6ecf2020f5 §1, n-ed09ab6779 §2; windowed form in n-28144e4cea §4).

**Set-up (Rossi).** A lap of `K` odd inputs, `2^{e_i} x_{i+1} = 3 x_i + d`, `t_0 = 0`,
`t_{i+1} = t_i + e_i`, `S = t_K`, `F_i = 2^{t_i}`, `Y_i = F_i x_i`, both extended to all
`i : ℤ` by the factor `2^S` per lap. Then `Y_{i+1} = 3 Y_i + d F_i` and `Y_{i+K} = 2^S Y_i`
(`d = 1` is the 3x+1 cycle; general `d` is the 3x+d world). The rotations are
`(A X)_i = 2^{-p} X_{i+u}`, `(B X)_i = 2^{-q} X_{i+v}`, and
`E = #{i mod K : ((A-1)(B-1)Y)_i ≠ 0}`.

**Statement.** For any `ℚ`-linear operator `M` on `ℤ → ℚ` commuting with the unit shift
(`ShiftComm M`; in particular `M = (A - 1)(B - 1)`, see `mixed_shiftComm`),
`(2^S - 3^K)·(M Y)_i = d·Σ_{k<K} 3^{K-1-k}·(M F)_{i+k}` (`lap_closure`).
Hence when `2^S ≠ 3^K` and `d ≠ 0`, `(M Y)_i ≠ 0 ↔ Γ_i ≠ 0` where `Γ` depends only on `F`
(the word), not on `d` (`support_iff`); the support sets, and `E`, agree across worlds
(`support_eq_of_same_word`, `E_eq_of_same_word`).

Only `F` is used through `M F`; no integrality, positivity or cycle structure is needed.
-/

namespace CollatzConjecture.Ceiling.LapClosure

open Finset

/-- An operator on `ℤ`-indexed sequences commutes with the unit shift `X ↦ (i ↦ X (i+1))`. -/
def ShiftComm (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) : Prop :=
  ∀ X : ℤ → ℚ, M (fun j => X (j + 1)) = fun j => M X (j + 1)

/-- Commuting with the unit shift gives commuting with the shift by any `n : ℕ`. -/
theorem ShiftComm.shift_nat {M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)} (hM : ShiftComm M) (n : ℕ) :
    ∀ X : ℤ → ℚ, M (fun j => X (j + n)) = fun j => M X (j + n) := by
  induction n with
  | zero => intro X; simp
  | succ n ih =>
    intro X
    have h1 : (fun j : ℤ => X (j + ((n + 1 : ℕ) : ℤ))) =
        fun j => (fun j' => X (j' + n)) (j + 1) := by
      funext j; congr 1; push_cast; ring
    rw [h1, hM (fun j' => X (j' + n)), ih]
    funext j; push_cast; ring_nf

/-- **Iterated step.** If `Y_{i+1} = a Y_i + d F_i` for all `i`, then
`Y_{i+n} = a^n Y_i + d Σ_{k<n} a^{n-1-k} F_{i+k}`. -/
theorem iterate_step (a d : ℚ) (Y F : ℤ → ℚ) (hrec : ∀ i, Y (i + 1) = a * Y i + d * F i)
    (i : ℤ) : ∀ n : ℕ,
    Y (i + n) = a ^ n * Y i + d * ∑ k ∈ range n, a ^ (n - 1 - k) * F (i + k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : i + ((n + 1 : ℕ) : ℤ) = (i + n) + 1 := by push_cast; ring
    rw [h1, hrec, ih, sum_range_succ]
    have h2 : ∑ k ∈ range n, a ^ (n + 1 - 1 - k) * F (i + k) =
        a * ∑ k ∈ range n, a ^ (n - 1 - k) * F (i + k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k < n := mem_range.mp hk
      have : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [h2]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    ring

/-- **Full-lap closure, general multipliers.** If `Y_{i+1} = a Y_i + d F_i` and
`Y_{i+K} = L Y_i` for all `i`, and `M` commutes with the shift, then
`(L - a^K)·(M Y)_i = d·Σ_{k<K} a^{K-1-k} (M F)_{i+k}`. -/
theorem lap_closure_gen (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (hM : ShiftComm M)
    (a d L : ℚ) (K : ℕ) (Y F : ℤ → ℚ)
    (hrec : ∀ i, Y (i + 1) = a * Y i + d * F i) (hper : ∀ i, Y (i + K) = L * Y i) (i : ℤ) :
    (L - a ^ K) * M Y i = d * ∑ k ∈ range K, a ^ (K - 1 - k) * M F (i + k) := by
  -- the recurrence transported by `M`
  have hrec' : ∀ j, M Y (j + 1) = a * M Y j + d * M F j := by
    have hfun : (fun j => Y (j + 1)) = a • Y + d • F := by
      funext j; simp [hrec]
    intro j
    have := congrFun (hM Y) j
    rw [← this, hfun]
    simp
  -- the lap periodicity transported by `M`
  have hper' : M Y (i + K) = L * M Y i := by
    have hfun : (fun j => Y (j + K)) = L • Y := by
      funext j; simp [hper]
    have := congrFun (hM.shift_nat K Y) i
    rw [← this, hfun]
    simp
  have hit := iterate_step a d (M Y) (M F) hrec' i K
  rw [hper'] at hit
  linear_combination hit

/-- **Full-lap closure (Rossi's normalisation, world `3x+d`).** For `Y_{i+1} = 3 Y_i + d F_i`,
`Y_{i+K} = 2^S Y_i` and any shift-commuting `M`:
`(2^S - 3^K)·(M Y)_i = d·Σ_{k<K} 3^{K-1-k}·(M F)_{i+k}`. -/
theorem lap_closure (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (hM : ShiftComm M)
    (d : ℚ) (K S : ℕ) (Y F : ℤ → ℚ)
    (hrec : ∀ i, Y (i + 1) = 3 * Y i + d * F i) (hper : ∀ i, Y (i + K) = 2 ^ S * Y i)
    (i : ℤ) :
    ((2 : ℚ) ^ S - 3 ^ K) * M Y i = d * ∑ k ∈ range K, (3 : ℚ) ^ (K - 1 - k) * M F (i + k) :=
  lap_closure_gen M hM 3 d (2 ^ S) K Y F hrec hper i

/-- The word numerator `Γ_i = Σ_{k<K} 3^{K-1-k} (M F)_{i+k}`; it depends only on `F`. -/
def Gamma (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (K : ℕ) (F : ℤ → ℚ) (i : ℤ) : ℚ :=
  ∑ k ∈ range K, (3 : ℚ) ^ (K - 1 - k) * M F (i + k)

/-- Explicit form: `(M Y)_i = d·Γ_i / (2^S - 3^K)` when `2^S ≠ 3^K`. -/
theorem eq_div (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (hM : ShiftComm M)
    (d : ℚ) (K S : ℕ) (Y F : ℤ → ℚ)
    (hrec : ∀ i, Y (i + 1) = 3 * Y i + d * F i) (hper : ∀ i, Y (i + K) = 2 ^ S * Y i)
    (hKS : (2 : ℚ) ^ S ≠ 3 ^ K) (i : ℤ) :
    M Y i = d * Gamma M K F i / ((2 : ℚ) ^ S - 3 ^ K) := by
  have h := lap_closure M hM d K S Y F hrec hper i
  have hne : (2 : ℚ) ^ S - 3 ^ K ≠ 0 := sub_ne_zero.mpr hKS
  rw [eq_div_iff hne, Gamma, ← h]; ring

/-- **Support depends only on the word.** If `2^S ≠ 3^K` and `d ≠ 0`, then
`(M Y)_i ≠ 0 ↔ Γ_i ≠ 0`. -/
theorem support_iff (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (hM : ShiftComm M)
    (d : ℚ) (K S : ℕ) (Y F : ℤ → ℚ)
    (hrec : ∀ i, Y (i + 1) = 3 * Y i + d * F i) (hper : ∀ i, Y (i + K) = 2 ^ S * Y i)
    (hKS : (2 : ℚ) ^ S ≠ 3 ^ K) (hd : d ≠ 0) (i : ℤ) :
    M Y i ≠ 0 ↔ Gamma M K F i ≠ 0 := by
  rw [eq_div M hM d K S Y F hrec hper hKS i]
  have hne : (2 : ℚ) ^ S - 3 ^ K ≠ 0 := sub_ne_zero.mpr hKS
  constructor
  · intro h hG; apply h; rw [hG]; simp
  · intro hG; exact div_ne_zero (mul_ne_zero hd hG) hne

/-- **Word invariance across worlds.** Two worlds `3x+d₁`, `3x+d₂` (`d₁, d₂ ≠ 0`) with the same
word sequence `F` and the same `(K, S)`, `2^S ≠ 3^K`: the failure supports of `M Y₁` and
`M Y₂` coincide. -/
theorem support_eq_of_same_word (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (hM : ShiftComm M)
    (d₁ d₂ : ℚ) (K S : ℕ) (Y₁ Y₂ F : ℤ → ℚ)
    (hrec₁ : ∀ i, Y₁ (i + 1) = 3 * Y₁ i + d₁ * F i) (hper₁ : ∀ i, Y₁ (i + K) = 2 ^ S * Y₁ i)
    (hrec₂ : ∀ i, Y₂ (i + 1) = 3 * Y₂ i + d₂ * F i) (hper₂ : ∀ i, Y₂ (i + K) = 2 ^ S * Y₂ i)
    (hKS : (2 : ℚ) ^ S ≠ 3 ^ K) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (i : ℤ) :
    M Y₁ i ≠ 0 ↔ M Y₂ i ≠ 0 := by
  rw [support_iff M hM d₁ K S Y₁ F hrec₁ hper₁ hKS hd₁,
    support_iff M hM d₂ K S Y₂ F hrec₂ hper₂ hKS hd₂]

/-- The failure count over one lap, `E = #{0 ≤ i < K : (M Y)_i ≠ 0}`. -/
noncomputable def failCount (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (K : ℕ) (Y : ℤ → ℚ) : ℕ :=
  ((range K).filter fun i : ℕ => M Y (i : ℤ) ≠ 0).card

/-- **`E` is a word invariant**: the same in every world `d ≠ 0` sharing the word. -/
theorem E_eq_of_same_word (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (hM : ShiftComm M)
    (d₁ d₂ : ℚ) (K S : ℕ) (Y₁ Y₂ F : ℤ → ℚ)
    (hrec₁ : ∀ i, Y₁ (i + 1) = 3 * Y₁ i + d₁ * F i) (hper₁ : ∀ i, Y₁ (i + K) = 2 ^ S * Y₁ i)
    (hrec₂ : ∀ i, Y₂ (i + 1) = 3 * Y₂ i + d₂ * F i) (hper₂ : ∀ i, Y₂ (i + K) = 2 ^ S * Y₂ i)
    (hKS : (2 : ℚ) ^ S ≠ 3 ^ K) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    failCount M K Y₁ = failCount M K Y₂ := by
  unfold failCount
  congr 1
  exact filter_congr fun i _ =>
    support_eq_of_same_word M hM d₁ d₂ K S Y₁ Y₂ F hrec₁ hper₁ hrec₂ hper₂ hKS hd₁ hd₂ i

/-- `M Y` keeps the lap law `(M Y)_{i+K} = 2^S (M Y)_i`, so its support is `K`-periodic. -/
theorem lap_law (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (hM : ShiftComm M) (K S : ℕ) (Y : ℤ → ℚ)
    (hper : ∀ i, Y (i + K) = 2 ^ S * Y i) (i : ℤ) : M Y (i + K) = 2 ^ S * M Y i := by
  have hfun : (fun j => Y (j + K)) = (2 : ℚ) ^ S • Y := by
    funext j; simp [hper]
  have := congrFun (hM.shift_nat K Y) i
  rw [← this, hfun]; simp

theorem support_periodic (M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)) (hM : ShiftComm M) (K S : ℕ)
    (Y : ℤ → ℚ) (hper : ∀ i, Y (i + K) = 2 ^ S * Y i) (i : ℤ) :
    M Y (i + K) ≠ 0 ↔ M Y i ≠ 0 := by
  rw [lap_law M hM K S Y hper i]
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) h

/-! ### Rossi's scaled rotations commute with the shift -/

/-- Rossi's scaled rotation `(rot u p X)_i = 2^{-p} X_{i+u}` (n-6ecf2020f5 §1). -/
def rot (u p : ℤ) : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ) where
  toFun X i := (2 : ℚ) ^ (-p) * X (i + u)
  map_add' X Y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c X := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem rot_apply (u p : ℤ) (X : ℤ → ℚ) (i : ℤ) :
    rot u p X i = (2 : ℚ) ^ (-p) * X (i + u) := rfl

theorem shiftComm_id : ShiftComm LinearMap.id := fun _ => rfl

theorem shiftComm_rot (u p : ℤ) : ShiftComm (rot u p) := by
  intro X; funext j; simp only [rot_apply]; congr 2; ring

theorem ShiftComm.comp {M N : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)} (hM : ShiftComm M) (hN : ShiftComm N) :
    ShiftComm (M ∘ₗ N) := by
  intro X; simp only [LinearMap.comp_apply]; rw [hN, hM]

theorem ShiftComm.sub {M N : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)} (hM : ShiftComm M) (hN : ShiftComm N) :
    ShiftComm (M - N) := by
  intro X; simp only [LinearMap.sub_apply]; rw [hM, hN]; rfl

theorem ShiftComm.add {M N : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)} (hM : ShiftComm M) (hN : ShiftComm N) :
    ShiftComm (M + N) := by
  intro X; simp only [LinearMap.add_apply]; rw [hM, hN]; rfl

theorem ShiftComm.smul {M : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ)} (c : ℚ) (hM : ShiftComm M) :
    ShiftComm (c • M) := by
  intro X; simp only [LinearMap.smul_apply]; rw [hM]; rfl

/-- Rossi's mixed difference `(A - 1)(B - 1)`, `A = rot u p`, `B = rot v q`. -/
def mixed (u p v q : ℤ) : (ℤ → ℚ) →ₗ[ℚ] (ℤ → ℚ) :=
  (rot u p - LinearMap.id) ∘ₗ (rot v q - LinearMap.id)

theorem mixed_shiftComm (u p v q : ℤ) : ShiftComm (mixed u p v q) :=
  ((shiftComm_rot u p).sub shiftComm_id).comp ((shiftComm_rot v q).sub shiftComm_id)

/-- **Lemma 1 of struct-paired** (chat f72d85dc): for Rossi's mixed difference,
`(2^S - 3^K)·((A-1)(B-1)Y)_i = d·Σ_{k<K} 3^{K-1-k}·((A-1)(B-1)F)_{i+k}`. -/
theorem mixed_lap_closure (u p v q : ℤ) (d : ℚ) (K S : ℕ) (Y F : ℤ → ℚ)
    (hrec : ∀ i, Y (i + 1) = 3 * Y i + d * F i) (hper : ∀ i, Y (i + K) = 2 ^ S * Y i)
    (i : ℤ) :
    ((2 : ℚ) ^ S - 3 ^ K) * mixed u p v q Y i =
      d * ∑ k ∈ range K, (3 : ℚ) ^ (K - 1 - k) * mixed u p v q F (i + k) :=
  lap_closure _ (mixed_shiftComm u p v q) d K S Y F hrec hper i

/-- **Rossi's `E` is a word invariant** across worlds `3x+d` (`d ≠ 0`, `2^S ≠ 3^K`). -/
theorem mixed_E_eq_of_same_word (u p v q : ℤ) (d₁ d₂ : ℚ) (K S : ℕ) (Y₁ Y₂ F : ℤ → ℚ)
    (hrec₁ : ∀ i, Y₁ (i + 1) = 3 * Y₁ i + d₁ * F i) (hper₁ : ∀ i, Y₁ (i + K) = 2 ^ S * Y₁ i)
    (hrec₂ : ∀ i, Y₂ (i + 1) = 3 * Y₂ i + d₂ * F i) (hper₂ : ∀ i, Y₂ (i + K) = 2 ^ S * Y₂ i)
    (hKS : (2 : ℚ) ^ S ≠ 3 ^ K) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    failCount (mixed u p v q) K Y₁ = failCount (mixed u p v q) K Y₂ :=
  E_eq_of_same_word _ (mixed_shiftComm u p v q) d₁ d₂ K S Y₁ Y₂ F hrec₁ hper₁ hrec₂ hper₂
    hKS hd₁ hd₂

/-- `2^S ≠ 3^K` for `K ≥ 1` (parity), so the hypothesis `hKS` is automatic on real laps. -/
theorem two_pow_ne_three_pow {K : ℕ} (hK : 1 ≤ K) (S : ℕ) : (2 : ℚ) ^ S ≠ 3 ^ K := by
  intro h
  have h' : (2 : ℕ) ^ S = 3 ^ K := by exact_mod_cast h
  have h3 : Odd ((3 : ℕ) ^ K) := Odd.pow (by decide)
  rw [← h'] at h3
  rcases Nat.eq_zero_or_pos S with hS | hS
  · subst hS
    have : (3 : ℕ) ^ K = 1 := by simpa using h'.symm
    have : 3 ^ 1 ≤ (3 : ℕ) ^ K := Nat.pow_le_pow_right (by norm_num) hK
    omega
  · exact (Nat.not_even_iff_odd.mpr h3) ((Nat.even_pow' hS.ne').mpr even_two)

end CollatzConjecture.Ceiling.LapClosure
