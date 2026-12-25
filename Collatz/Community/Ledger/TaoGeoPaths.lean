import Mathlib

/-! # Path expectations over iid geometric steps, and Tao's stopping decomposition (§6)

`GE k F h` is the expectation of `F` over the history (newest first) after `k` further iid
`Geom(2)` steps (`P(a = b) = 2^{-b}`, `b ≥ 1`).

For a history `w = (a_k, …, a_1)` let `Nn w = 2^{|w|} F_k`, the numerator of Tao's offset
`Σ_j 3^{j-1} 2^{-a_{[1,j]}}`. `stop_decomp` splits an expectation over `n` steps at the first time
the sum reaches a level `Λ`; the stopped prefix is *good* if `Nn w + 2^{|w|} < 3^n`.
Tao's deviation events (6.2) are replaced by one fractional moment, `√3 · E 2^{-a/2} < 1`
(`GE_sqrt_le`), so all error terms are explicit. -/

namespace CollatzConjecture.TaoGeo
open Real Classical

/-- The law `Geom(2)` on `{1, 2, …}`. -/
noncomputable def gw (b : ℕ) : ℝ := if b = 0 then 0 else (1 / 2) ^ b

lemma gw_nonneg (b : ℕ) : 0 ≤ gw b := by unfold gw; split_ifs <;> positivity
lemma gw_pos {b : ℕ} (hb : 1 ≤ b) : gw b = (1 / 2) ^ b := by unfold gw; rw [if_neg (by omega)]

lemma hasSum_gw_mgf {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 2) :
    HasSum (fun b => gw b * z ^ b) (z / (2 - z)) := by
  have A := hasSum_geometric_of_lt_one (r := z / 2) (by positivity) (by linarith)
  have C : HasSum (fun b : ℕ => if b = 0 then (1:ℝ) else 0) 1 := hasSum_ite_eq 0 1
  convert A.sub C using 1
  · funext b; unfold gw; split_ifs with h
    · subst h; simp
    · rw [sub_zero, ← mul_pow]; ring_nf
  · have : (2 - z) ≠ 0 := by linarith
    field_simp; ring

lemma hasSum_gw : HasSum gw 1 := by
  have := hasSum_gw_mgf (z := 1) (by norm_num) (by norm_num)
  norm_num at this; exact this

/-- One-step expectation. -/
noncomputable def Eg (f : ℕ → ℝ) : ℝ := ∑' b, gw b * f b

lemma summable_gw {f : ℕ → ℝ} {C : ℝ} (hf : ∀ b, 1 ≤ b → |f b| ≤ C) :
    Summable fun b => gw b * f b :=
  Summable.of_norm_bounded (g := fun b => gw b * C) (hasSum_gw.summable.mul_right C) (fun b => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [gw]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (gw_nonneg b)]
    exact mul_le_mul_of_nonneg_left (hf b hb) (gw_nonneg b))

lemma Eg_mono_s {f g : ℕ → ℝ} (hfg : ∀ b, 1 ≤ b → f b ≤ g b)
    (hf : Summable fun b => gw b * f b) (hg : Summable fun b => gw b * g b) : Eg f ≤ Eg g :=
  Summable.tsum_le_tsum (fun b => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [gw]
    exact mul_le_mul_of_nonneg_left (hfg b hb) (gw_nonneg b)) hf hg

lemma Eg_const (c : ℝ) : Eg (fun _ => c) = c := by
  unfold Eg; rw [tsum_mul_right, hasSum_gw.tsum_eq, one_mul]

lemma Eg_smul (c : ℝ) (f : ℕ → ℝ) : Eg (fun b => c * f b) = c * Eg f := by
  unfold Eg; rw [← tsum_mul_left]; congr 1; funext b; ring

lemma Eg_congr {f g : ℕ → ℝ} (h : ∀ b, 1 ≤ b → f b = g b) : Eg f = Eg g := by
  unfold Eg; congr 1; funext b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [gw]
  rw [h b hb]

lemma Eg_abs {f : ℕ → ℝ} {C : ℝ} (hf : ∀ b, 1 ≤ b → |f b| ≤ C) : |Eg f| ≤ C := by
  have s := summable_gw hf
  have sc : Summable fun b => gw b * C := hasSum_gw.summable.mul_right C
  have sn : Summable fun b => gw b * (-C) := hasSum_gw.summable.mul_right (-C)
  rw [abs_le]
  constructor
  · have := Eg_mono_s (fun b hb => (abs_le.mp (hf b hb)).1) sn s
    rwa [Eg_const] at this
  · have := Eg_mono_s (fun b hb => (abs_le.mp (hf b hb)).2) s sc
    rwa [Eg_const] at this

/-- `E F` after `k` more iid geometric steps, history newest first. -/
noncomputable def GE : ℕ → (List ℕ → ℝ) → List ℕ → ℝ
  | 0, F, h => F h
  | k + 1, F, h => Eg fun b => GE k F (b :: h)

/-- Admissible continuations: length `k`, all steps `≥ 1`. -/
def Adm (k : ℕ) (l : List ℕ) : Prop := l.length = k ∧ ∀ b ∈ l, 1 ≤ b

lemma Adm.snoc {k b : ℕ} {l : List ℕ} (h : Adm k l) (hb : 1 ≤ b) : Adm (k + 1) (l ++ [b]) :=
  ⟨by simp [h.1], fun c hc => by
    rcases List.mem_append.mp hc with h' | h'
    · exact h.2 c h'
    · rw [List.mem_singleton.mp h']; exact hb⟩

lemma GE_shift : ∀ (k : ℕ) (F : List ℕ → ℝ) (h : List ℕ),
    GE k F h = GE k (fun l => F (l ++ h)) [] := by
  intro k
  induction k with
  | zero => intro F h; simp [GE]
  | succ k ih =>
    intro F h
    simp only [GE]
    congr 1; funext b
    rw [ih, ih _ [b]]
    simp only [List.append_assoc, List.singleton_append]

lemma GE_add (k2 : ℕ) (F : List ℕ → ℝ) : ∀ (k1 : ℕ) (h : List ℕ),
    GE (k1 + k2) F h = GE k1 (GE k2 F) h := by
  intro k1
  induction k1 with
  | zero => intro h; simp [GE]
  | succ k ih =>
    intro h
    rw [show k + 1 + k2 = (k + k2) + 1 by omega]
    simp only [GE]; simp_rw [ih]

/-- Peel off the newest step. -/
lemma GE_last (k : ℕ) (F : List ℕ → ℝ) (h : List ℕ) :
    GE (k + 1) F h = GE k (fun l => Eg fun b => F (b :: l)) h := GE_add 1 F k h

lemma GE_abs_gen {C : ℝ} : ∀ (k : ℕ) (F : List ℕ → ℝ) (h : List ℕ),
    (∀ l, Adm k l → |F (l ++ h)| ≤ C) → |GE k F h| ≤ C := by
  intro k
  induction k with
  | zero => intro F h hF; simpa [GE] using hF [] ⟨rfl, by simp⟩
  | succ k ih =>
    intro F h hF
    exact Eg_abs (fun b hb => ih F (b :: h) (fun l hl => by
      have := hF _ (hl.snoc hb); simpa using this))

lemma GE_abs {k : ℕ} {F : List ℕ → ℝ} {C : ℝ} (hF : ∀ l, Adm k l → |F l| ≤ C) :
    |GE k F []| ≤ C := GE_abs_gen k F [] (fun l hl => by simpa using hF l hl)

lemma GE_mono_gen {C : ℝ} {F G : List ℕ → ℝ} : ∀ (k : ℕ) (h : List ℕ),
    (∀ l, Adm k l → |F (l ++ h)| ≤ C) → (∀ l, Adm k l → |G (l ++ h)| ≤ C) →
    (∀ l, Adm k l → F (l ++ h) ≤ G (l ++ h)) → GE k F h ≤ GE k G h := by
  intro k
  induction k with
  | zero => intro h _ _ hFG; simpa [GE] using hFG [] ⟨rfl, by simp⟩
  | succ k ih =>
    intro h hF hG hFG
    have aux : ∀ {H : List ℕ → ℝ} {P : ℝ → Prop} , (∀ l, Adm (k + 1) l → P (H (l ++ h))) →
        ∀ b, 1 ≤ b → ∀ l, Adm k l → P (H (l ++ b :: h)) := fun {H P} hH b hb l hl => by
      have := hH _ (hl.snoc hb); simpa using this
    exact Eg_mono_s (fun b hb => ih (b :: h) (aux (P := fun x => |x| ≤ C) hF b hb)
        (aux (P := fun x => |x| ≤ C) hG b hb) (fun l hl => by
          have := hFG _ (hl.snoc hb); simpa using this))
      (summable_gw fun b hb => GE_abs_gen k F _ (aux (P := fun x => |x| ≤ C) hF b hb))
      (summable_gw fun b hb => GE_abs_gen k G _ (aux (P := fun x => |x| ≤ C) hG b hb))

lemma GE_mono {k : ℕ} {F G : List ℕ → ℝ} {C : ℝ} (hF : ∀ l, Adm k l → |F l| ≤ C)
    (hG : ∀ l, Adm k l → |G l| ≤ C) (hFG : ∀ l, Adm k l → F l ≤ G l) : GE k F [] ≤ GE k G [] :=
  GE_mono_gen k [] (fun l hl => by simpa using hF l hl) (fun l hl => by simpa using hG l hl)
    (fun l hl => by simpa using hFG l hl)

lemma GE_congr_gen {F G : List ℕ → ℝ} : ∀ (k : ℕ) (h : List ℕ),
    (∀ l, Adm k l → F (l ++ h) = G (l ++ h)) → GE k F h = GE k G h := by
  intro k
  induction k with
  | zero => intro h hFG; simpa [GE] using hFG [] ⟨rfl, by simp⟩
  | succ k ih =>
    intro h hFG
    exact Eg_congr (fun b hb => ih _ (fun l hl => by
      have := hFG _ (hl.snoc hb); simpa using this))

lemma GE_congr {k : ℕ} {F G : List ℕ → ℝ} (h : ∀ l, Adm k l → F l = G l) :
    GE k F [] = GE k G [] := GE_congr_gen k [] (fun l hl => by simpa using h l hl)

lemma GE_smul (c : ℝ) (F : List ℕ → ℝ) : ∀ (k : ℕ) (h : List ℕ),
    GE k (fun l => c * F l) h = c * GE k F h := by
  intro k
  induction k with
  | zero => intro h; rfl
  | succ k ih => intro h; simp only [GE]; simp_rw [ih]; exact Eg_smul c _

lemma GE_const (c : ℝ) : ∀ (k : ℕ) (h : List ℕ), GE k (fun _ => c) h = c := by
  intro k
  induction k with
  | zero => intro h; rfl
  | succ k ih => intro h; simp only [GE]; simp_rw [ih]; exact Eg_const c

lemma Eg_add {f g : ℕ → ℝ} {C D : ℝ} (hf : ∀ b, 1 ≤ b → |f b| ≤ C) (hg : ∀ b, 1 ≤ b → |g b| ≤ D) :
    Eg (fun b => f b + g b) = Eg f + Eg g := by
  unfold Eg; rw [← (summable_gw hf).tsum_add (summable_gw hg)]; congr 1; funext b; ring

lemma GE_add_gen {F G : List ℕ → ℝ} {C D : ℝ} : ∀ (k : ℕ) (h : List ℕ),
    (∀ l, Adm k l → |F (l ++ h)| ≤ C) → (∀ l, Adm k l → |G (l ++ h)| ≤ D) →
    GE k (fun l => F l + G l) h = GE k F h + GE k G h := by
  intro k
  induction k with
  | zero => intro h _ _; rfl
  | succ k ih =>
    intro h hF hG
    have hF' : ∀ b, 1 ≤ b → ∀ l, Adm k l → |F (l ++ b :: h)| ≤ C := fun b hb l hl => by
      have := hF _ (hl.snoc hb); simpa using this
    have hG' : ∀ b, 1 ≤ b → ∀ l, Adm k l → |G (l ++ b :: h)| ≤ D := fun b hb l hl => by
      have := hG _ (hl.snoc hb); simpa using this
    simp only [GE]
    rw [Eg_congr (fun b hb => ih (b :: h) (hF' b hb) (hG' b hb))]
    exact Eg_add (fun b hb => GE_abs_gen k F _ (hF' b hb)) (fun b hb => GE_abs_gen k G _ (hG' b hb))

lemma GE_add_fun {k : ℕ} {F G : List ℕ → ℝ} {C D : ℝ} (hF : ∀ l, Adm k l → |F l| ≤ C)
    (hG : ∀ l, Adm k l → |G l| ≤ D) :
    GE k (fun l => F l + G l) [] = GE k F [] + GE k G [] :=
  GE_add_gen k [] (fun l hl => by simpa using hF l hl) (fun l hl => by simpa using hG l hl)

lemma GE_sum {ι : Type*} (s : Finset ι) {F : ι → List ℕ → ℝ} {C : ℝ} {k : ℕ}
    (hF : ∀ i ∈ s, ∀ l, Adm k l → |F i l| ≤ C) :
    GE k (fun h => ∑ i ∈ s, F i h) [] = ∑ i ∈ s, GE k (F i) [] := by
  induction s using Finset.induction_on with
  | empty => simpa using GE_const 0 k []
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [GE_add_fun (C := C) (D := s.card * C) (hF a (Finset.mem_insert_self a s)) (fun l hl => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i hi => hF i (Finset.mem_insert_of_mem hi) l hl).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]),
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

/-- A single history has probability `≤ 2^{-|w|}`. -/
lemma GE_single : ∀ (k : ℕ) (w : List ℕ),
    GE k (fun l => if l = w then 1 else 0) [] ≤ (1 / 2 : ℝ) ^ w.sum := by
  intro k
  induction k with
  | zero =>
    intro w; simp only [GE]; split_ifs with h
    · rw [← h]; simp
    · positivity
  | succ k ih =>
    intro w
    rw [GE_last]
    cases w with
    | nil => simp only [reduceCtorEq, if_false, Eg_const, GE_const]; positivity
    | cons a w =>
      have e : ∀ l : List ℕ, Eg (fun b => if b :: l = a :: w then (1:ℝ) else 0) =
          gw a * (if l = w then 1 else 0) := fun l => by
        unfold Eg
        rw [tsum_eq_single a (fun b hb => by simp [hb])]
        simp
      simp_rw [e]
      rw [GE_smul, List.sum_cons, pow_add]
      refine mul_le_mul ?_ (ih w) ?_ (by positivity)
      · unfold gw; split_ifs <;> [positivity; exact le_rfl]
      · have := GE_mono (k := k) (F := fun _ => 0) (G := fun l => if l = w then 1 else 0) (C := 1)
          (fun _ _ => by simp) (fun l _ => by split_ifs <;> simp)
          (fun l _ => by split_ifs <;> simp)
        rwa [GE_const] at this

/-! ### The offset and its fractional moments -/

/-- `2^{|w|} · Σ_j 3^{j-1} 2^{-a_{[1,j]}}` for the history `w` (newest first). -/
def Nn : List ℕ → ℕ
  | [] => 0
  | b :: h => 2 ^ b * Nn h + 3 ^ h.length

/-- The real offset. -/
noncomputable def Fr (h : List ℕ) : ℝ := (Nn h : ℝ) / 2 ^ h.sum

lemma Fr_nonneg (h : List ℕ) : 0 ≤ Fr h := by unfold Fr; positivity

/-- `√(3^k / 2^{|h|})`. -/
noncomputable def Dd (h : List ℕ) : ℝ := √3 ^ h.length * (√2)⁻¹ ^ h.sum

lemma Dd_nonneg (h : List ℕ) : 0 ≤ Dd h := by unfold Dd; positivity

lemma Dd_cons (b : ℕ) (h : List ℕ) : Dd (b :: h) = √3 * Dd h * (√2)⁻¹ ^ b := by
  unfold Dd; simp only [List.length_cons, List.sum_cons]; ring

lemma sq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
lemma sq3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)

lemma Dd_sq (h : List ℕ) : Dd h ^ 2 = 3 ^ h.length / 2 ^ h.sum := by
  unfold Dd
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm h.length, mul_comm h.sum, pow_mul, pow_mul, sq3,
    inv_pow, sq2, inv_pow, div_eq_mul_inv]

lemma Fr_cons (b : ℕ) (h : List ℕ) : Fr (b :: h) = Fr h + (Dd h * (√2)⁻¹ ^ b) ^ 2 := by
  rw [mul_pow, Dd_sq, ← pow_mul, mul_comm b 2, pow_mul, inv_pow, sq2]
  unfold Fr; simp only [Nn, List.sum_cons]; push_cast; rw [pow_add, inv_pow]; field_simp

lemma sqrt_Fr_cons (b : ℕ) (h : List ℕ) : √(Fr (b :: h)) ≤ √(Fr h) + Dd h * (√2)⁻¹ ^ b := by
  have hx : 0 ≤ Dd h * (√2)⁻¹ ^ b := mul_nonneg (Dd_nonneg h) (by positivity)
  rw [Fr_cons]
  apply sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_sqrt (Fr_nonneg h), mul_nonneg (sqrt_nonneg (Fr h)) hx]

/-- `r = E 2^{-a/2}`. -/
noncomputable def rr : ℝ := (√2)⁻¹ / (2 - (√2)⁻¹)

lemma sqrt2_bounds : 1.414 < √2 ∧ √2 < 1.415 :=
  ⟨by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩

lemma rr_eq : rr = 1 / (2 * √2 - 1) := by
  have := sqrt2_bounds
  unfold rr
  have h1 : √2 ≠ 0 := by positivity
  have h2 : 2 * √2 - 1 ≠ 0 := by linarith
  have h3 : 2 - (√2)⁻¹ ≠ 0 := by
    have : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  field_simp

lemma rr_pos : 0 < rr := by
  rw [rr_eq]; have := sqrt2_bounds; exact one_div_pos.mpr (by linarith)

lemma rr_le : rr ≤ 0.548 := by
  rw [rr_eq, div_le_iff₀ (by linarith [sqrt2_bounds.1])]; linarith [sqrt2_bounds.1]

lemma Eg_inv : Eg (fun b => (√2)⁻¹ ^ b) = rr :=
  (hasSum_gw_mgf (by positivity) (by
    have : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [sqrt2_bounds.1])
    linarith)).tsum_eq

lemma inv_pow_abs (b : ℕ) : |(√2)⁻¹ ^ b| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [sqrt2_bounds.1]))

lemma sqrt3_rr : √3 * rr ≤ 1 := by
  have h3 : √3 ≤ 1.7321 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have := rr_le; have := rr_pos
  nlinarith [sqrt_nonneg 3]

lemma Dd_bound {k : ℕ} {l : List ℕ} (h : Adm k l) : |Dd l| ≤ √3 ^ k := by
  rw [abs_of_nonneg (Dd_nonneg l)]; unfold Dd; rw [h.1]
  exact mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans (inv_pow_abs _))

lemma GE_Dd (k : ℕ) : GE k Dd [] ≤ 1 := by
  have : GE k Dd [] = (√3 * rr) ^ k := by
    induction k with
    | zero => simp [GE, Dd]
    | succ k ih =>
      rw [GE_last]
      have e : ∀ l : List ℕ, Eg (fun b => Dd (b :: l)) = (√3 * rr) * Dd l := fun l => by
        simp_rw [Dd_cons]; rw [Eg_smul, Eg_inv]; ring
      simp_rw [e]; rw [GE_smul, ih]; ring
  rw [this]
  exact pow_le_one₀ (mul_nonneg (by positivity) rr_pos.le) sqrt3_rr

lemma Fr_bound : ∀ {k : ℕ} {l : List ℕ}, Adm k l → |√(Fr l)| ≤ k * √3 ^ k := by
  intro k
  induction k with
  | zero => intro l h; have : l = [] := List.length_eq_zero_iff.mp h.1; subst this; simp [Fr, Nn]
  | succ k ih =>
    intro l h
    cases l with
    | nil => exact absurd h.1 (by simp)
    | cons b l =>
      have hl : Adm k l := ⟨by simpa using h.1, fun c hc => h.2 c (by simp [hc])⟩
      have h1 := ih hl
      rw [abs_of_nonneg (sqrt_nonneg _)] at h1 ⊢
      have h2 : Dd l * (√2)⁻¹ ^ b ≤ √3 ^ k :=
        (mul_le_of_le_one_right (Dd_nonneg l) ((le_abs_self _).trans (inv_pow_abs b))).trans
          ((le_abs_self _).trans (Dd_bound hl))
      have h3 : √3 ^ k ≤ √3 ^ (k + 1) :=
        pow_le_pow_right₀ (by rw [one_le_sqrt]; norm_num) (by omega)
      have := sqrt_Fr_cons b l
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) k)]

/-- **The fractional moment**: `E √(F_k) ≤ k`. -/
theorem GE_sqrt_le (k : ℕ) : GE k (fun l => √(Fr l)) [] ≤ k := by
  induction k with
  | zero => simp [GE, Fr, Nn]
  | succ k ih =>
    rw [GE_last]
    have hstep : ∀ l, Adm k l → Eg (fun b => √(Fr (b :: l))) ≤ √(Fr l) + Dd l := fun l hl => by
      have b1 : ∀ b : ℕ, |√(Fr l) + Dd l * (√2)⁻¹ ^ b| ≤ √(Fr l) + Dd l := fun b => by
        have h0 := Dd_nonneg l
        have h1 : Dd l * (√2)⁻¹ ^ b ≤ Dd l :=
          mul_le_of_le_one_right h0 ((le_abs_self _).trans (inv_pow_abs b))
        rw [abs_of_nonneg (by positivity)]; linarith
      refine (le_abs_self _).trans (Eg_abs fun b _ => ?_)
      rw [abs_of_nonneg (sqrt_nonneg _)]
      exact (sqrt_Fr_cons b l).trans ((le_abs_self _).trans (b1 b))
    have hB1 : ∀ l, Adm k l → |√(Fr l)| ≤ k * √3 ^ k := fun l hl => Fr_bound hl
    have hB2 : ∀ l, Adm k l → |Dd l| ≤ √3 ^ k := fun l hl => Dd_bound hl
    calc GE k (fun l => Eg fun b => √(Fr (b :: l))) []
        ≤ GE k (fun l => √(Fr l) + Dd l) [] := by
          have hc : ∀ l, Adm k l → |√(Fr l) + Dd l| ≤ k * √3 ^ k + √3 ^ k := fun l hl =>
            (abs_add_le _ _).trans (add_le_add (hB1 l hl) (hB2 l hl))
          refine GE_mono (fun l hl => ?_) hc hstep
          have h0 : 0 ≤ Eg (fun b => √(Fr (b :: l))) :=
            tsum_nonneg fun b => mul_nonneg (gw_nonneg b) (sqrt_nonneg _)
          rw [abs_of_nonneg h0]
          exact (hstep l hl).trans ((le_abs_self _).trans (hc l hl))
      _ = GE k (fun l => √(Fr l)) [] + GE k Dd [] := GE_add_fun hB1 hB2
      _ ≤ _ := by push_cast; linarith [GE_Dd k]

/-! ### The stopping decomposition -/

/-- The prefix `w` has just reached the level `Λ`. -/
def Stp (Λ : ℕ) : List ℕ → Prop
  | [] => False
  | b :: h => h.sum < Λ ∧ Λ ≤ h.sum + b

/-- A stopped prefix is good at scale `3^n`. -/
def Gd (n Λ : ℕ) (w : List ℕ) : Prop := Stp Λ w ∧ Nn w + 2 ^ w.sum < 3 ^ n

lemma Eg_sqrt2 : HasSum (fun b => gw b * √2 ^ b) (√2 / (2 - √2)) :=
  hasSum_gw_mgf (by positivity) (by linarith [sqrt2_bounds.2])

/-- One-step overshoot: below the level, a bad stop has probability `≤ (3(√F + 1) + D)/T`. -/
lemma bad_step {n Λ : ℕ} {T : ℝ} (hT : 0 < T) (hΛ : (2 : ℝ) ^ Λ * T ^ 2 ≤ 3 ^ n) (h : List ℕ) :
    Eg (fun b => if Stp Λ (b :: h) ∧ ¬ Gd n Λ (b :: h) then 1 else 0) ≤
      (3 * (√(Fr h) + 1) + Dd h) / T := by
  by_cases hs : h.sum < Λ
  swap
  · have : (fun b => if Stp Λ (b :: h) ∧ ¬ Gd n Λ (b :: h) then (1:ℝ) else 0) = fun _ => 0 := by
      funext b; rw [if_neg]; exact fun hh => hs hh.1.1
    rw [this, Eg_const]
    have := Dd_nonneg h; positivity
  have hD := Dd_nonneg h
  have hp : ∀ b : ℕ, (if Stp Λ (b :: h) ∧ ¬ Gd n Λ (b :: h) then (1:ℝ) else 0) ≤
      (√(Fr h) + 1) / T * √2 ^ b + Dd h / T := fun b => by
    split_ifs with hc
    swap
    · positivity
    have hbad : (3 : ℝ) ^ n ≤ Nn (b :: h) + 2 ^ (b :: h).sum := by
      have : 3 ^ n ≤ Nn (b :: h) + 2 ^ (b :: h).sum := by
        by_contra hlt; exact hc.2 ⟨hc.1, by omega⟩
      exact_mod_cast this
    have e : (Nn (b :: h) : ℝ) + 2 ^ (b :: h).sum =
        2 ^ h.sum * (2 ^ b * (Fr h + 1) + Dd h ^ 2) := by
      rw [Dd_sq]; unfold Fr; simp only [Nn, List.sum_cons]; push_cast; rw [pow_add]; field_simp; ring
    have h2 : (2 : ℝ) ^ h.sum * T ^ 2 ≤ 2 ^ h.sum * (2 ^ b * (Fr h + 1) + Dd h ^ 2) := by
      rw [← e]
      refine le_trans ?_ (hΛ.trans hbad)
      gcongr
      · norm_num
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    have h4 : T ≤ √2 ^ b * (√(Fr h) + 1) + Dd h := by
      apply le_of_sq_le_sq _ (by positivity)
      have s1 : (√2 ^ b) ^ 2 = 2 ^ b := by rw [← pow_mul, mul_comm, pow_mul, sq2]
      have s2 := sq_sqrt (Fr_nonneg h)
      have p1 : 0 ≤ √2 ^ b * (√(Fr h) + 1) * Dd h := by positivity
      have p2 : 0 ≤ (2:ℝ) ^ b * √(Fr h) := by positivity
      calc T ^ 2 ≤ 2 ^ b * (Fr h + 1) + Dd h ^ 2 := h3
        _ ≤ (√2 ^ b) ^ 2 * (√(Fr h) + 1) ^ 2 + 2 * (√2 ^ b * (√(Fr h) + 1) * Dd h) + Dd h ^ 2 := by
            rw [s1]; nlinarith
        _ = _ := by ring
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hT]; linarith
  have hs2 : Summable fun b => gw b * ((√(Fr h) + 1) / T * √2 ^ b + Dd h / T) := by
    have := (Eg_sqrt2.summable.mul_left ((√(Fr h) + 1) / T)).add
      (hasSum_gw.summable.mul_right (Dd h / T))
    exact this.congr fun b => by ring
  have hs1 : Summable fun b => gw b *
      (if Stp Λ (b :: h) ∧ ¬ Gd n Λ (b :: h) then (1:ℝ) else 0) :=
    summable_gw (C := 1) fun b _ => by split_ifs <;> simp
  refine (Eg_mono_s (fun b _ => hp b) hs1 hs2).trans ?_
  have hE : Eg (fun b => (√(Fr h) + 1) / T * √2 ^ b + Dd h / T) =
      (√(Fr h) + 1) / T * (√2 / (2 - √2)) + 1 * (Dd h / T) := by
    have := (Eg_sqrt2.mul_left ((√(Fr h) + 1) / T)).add (hasSum_gw.mul_right (Dd h / T))
    unfold Eg; rw [← this.tsum_eq]; congr 1; funext b; ring
  rw [hE, one_mul]
  have h3 : √2 / (2 - √2) ≤ 3 := by
    rw [div_le_iff₀ (by linarith [sqrt2_bounds.2])]; linarith [sqrt2_bounds.2]
  have : 0 ≤ (√(Fr h) + 1) / T := by positivity
  have e3 : (3 * (√(Fr h) + 1) + Dd h) / T = (√(Fr h) + 1) / T * 3 + Dd h / T := by ring
  rw [e3]
  linarith [mul_le_mul_of_nonneg_left h3 this]

lemma bad_prob {n Λ : ℕ} {T : ℝ} (hT : 0 < T) (hΛ : (2 : ℝ) ^ Λ * T ^ 2 ≤ 3 ^ n) (k : ℕ) :
    GE (k + 1) (fun w => if Stp Λ w ∧ ¬ Gd n Λ w then 1 else 0) [] ≤ (3 * k + 4) / T := by
  rw [GE_last]
  have b1 : ∀ l, Adm k l → |3 / T * √(Fr l)| ≤ 3 / T * (k * √3 ^ k) := fun l hl => by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / T)]
    exact mul_le_mul_of_nonneg_left (Fr_bound hl) (by positivity)
  have b2 : ∀ l, Adm k l → |1 / T * Dd l| ≤ 1 / T * √3 ^ k := fun l hl => by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / T)]
    exact mul_le_mul_of_nonneg_left (Dd_bound hl) (by positivity)
  have b3 : ∀ l, Adm k l → |3 / T * √(Fr l) + 1 / T * Dd l| ≤
      3 / T * (k * √3 ^ k) + 1 / T * √3 ^ k := fun l hl =>
    (abs_add_le _ _).trans (add_le_add (b1 l hl) (b2 l hl))
  have b4 : ∀ l, Adm k l → |(3 / T * √(Fr l) + 1 / T * Dd l) + 3 / T| ≤
      3 / T * (k * √3 ^ k) + 1 / T * √3 ^ k + 3 / T + 1 := fun l hl =>
    (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 3 / T)]; linarith [b3 l hl])
  calc _ ≤ GE k (fun l => (3 / T * √(Fr l) + 1 / T * Dd l) + 3 / T) [] := by
        refine GE_mono (fun l hl => ?_) b4 (fun l hl => (bad_step hT hΛ l).trans (le_of_eq (by ring)))
        refine (Eg_abs (C := 1) fun b _ => by split_ifs <;> simp).trans ?_
        have : 0 ≤ 3 / T * (k * √3 ^ k) + 1 / T * √3 ^ k + 3 / T := by positivity
        linarith
    _ = (3 / T * GE k (fun l => √(Fr l)) [] + 1 / T * GE k Dd []) + 3 / T := by
        rw [GE_add_fun b3 (D := 3 / T) (fun l _ => by rw [abs_of_nonneg (by positivity)]),
          GE_add_fun b1 b2, GE_smul, GE_smul, GE_const]
    _ ≤ (3 / T * k + 1 / T * 1) + 3 / T := by
        gcongr
        · exact GE_sqrt_le k
        · exact GE_Dd k
    _ = _ := by ring

/-- The walk is rarely below `Λ` after `K` steps. -/
lemma alive_prob (Λ K : ℕ) :
    GE K (fun w => if w.sum < Λ then 1 else 0) [] ≤ √2 ^ Λ * rr ^ K := by
  have e : GE K (fun w => (√2)⁻¹ ^ w.sum) [] = rr ^ K := by
    induction K with
    | zero => simp [GE]
    | succ K ih =>
      rw [GE_last]
      have : ∀ l : List ℕ, Eg (fun b => (√2)⁻¹ ^ (b :: l).sum) = rr * (√2)⁻¹ ^ l.sum := fun l => by
        simp_rw [List.sum_cons, pow_add, mul_comm (_ ^ _) ((√2)⁻¹ ^ l.sum)]
        rw [Eg_smul, Eg_inv]; ring
      simp_rw [this]; rw [GE_smul, ih]; ring
  rw [← e, ← GE_smul]
  have h1 : (1:ℝ) ≤ √2 := by linarith [sqrt2_bounds.1]
  refine GE_mono (C := √2 ^ Λ) (fun l _ => ?_) (fun l _ => ?_) (fun l _ => ?_)
  · split_ifs
    · simpa using one_le_pow₀ h1
    · simp
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √2 ^ Λ)]
    exact mul_le_of_le_one_right (by positivity) (inv_pow_abs _)
  · split_ifs with h
    · rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ h1 h.le
    · positivity

/-- **The stopping decomposition.** For `|F| ≤ 1`, `E F` over `n` steps is, up to explicit errors,
the sum over `k < K` of the contributions of the good prefixes of length `k+1`. -/
theorem stop_decomp {n Λ : ℕ} {T : ℝ} (hT : 0 < T) (hΛ : (2 : ℝ) ^ Λ * T ^ 2 ≤ 3 ^ n) (hΛ0 : 0 < Λ)
    {F : List ℕ → ℝ} (hF : ∀ l, |F l| ≤ 1) : ∀ K ≤ n,
    |GE n F []| ≤ ∑ k ∈ Finset.range K,
      (|GE (k + 1) (fun w => if Gd n Λ w then GE (n - (k + 1)) F w else 0) []| + (3 * k + 4) / T) +
      √2 ^ Λ * rr ^ K := by
  have hΦ : ∀ j w, |GE j F w| ≤ 1 := fun j w => GE_abs_gen j F w (fun l _ => hF _)
  have key : ∀ K ≤ n, |GE n F []| ≤ ∑ k ∈ Finset.range K,
      (|GE (k + 1) (fun w => if Gd n Λ w then GE (n - (k + 1)) F w else 0) []| + (3 * k + 4) / T) +
      |GE K (fun w => if w.sum < Λ then GE (n - K) F w else 0) []| := by
    intro K
    induction K with
    | zero => intro _; simp [GE, hΛ0]
    | succ K ih =>
      intro hK
      refine (ih (by omega)).trans ?_
      rw [Finset.sum_range_succ, add_assoc, add_assoc]
      gcongr
      set Φ := GE (n - (K + 1)) F
      have hb1 : ∀ (P : List ℕ → Prop) [DecidablePred P] (l : List ℕ), |if P l then Φ l else 0| ≤ 1 := fun P _ l => by
        split_ifs
        · exact hΦ _ _
        · simp
      have e1 : GE K (fun w => if w.sum < Λ then GE (n - K) F w else 0) [] =
          GE (K + 1) (fun w => if w.tail.sum < Λ then Φ w else 0) [] := by
        rw [GE_last]
        refine congrArg (fun G => GE K G []) (funext fun w => ?_)
        by_cases hw : w.sum < Λ
        · simp only [List.tail_cons, hw, if_true]
          rw [show n - K = (n - (K + 1)) + 1 by omega]; rfl
        · simp only [List.tail_cons, hw, if_false, Eg_const]
      have e2 : GE (K + 1) (fun w => if w.tail.sum < Λ then Φ w else 0) [] =
          GE (K + 1) (fun w => if Gd n Λ w then Φ w else 0) [] +
          (GE (K + 1) (fun w => if Stp Λ w ∧ ¬ Gd n Λ w then Φ w else 0) [] +
          GE (K + 1) (fun w => if w.sum < Λ then Φ w else 0) []) := by
        rw [← GE_add_fun (fun l _ => hb1 (fun l => Stp Λ l ∧ ¬ Gd n Λ l) l)
            (fun l _ => hb1 (fun l => l.sum < Λ) l),
          ← GE_add_fun (D := 2) (fun l _ => hb1 (Gd n Λ) l) (fun l _ => (abs_add_le _ _).trans
            (by linarith [hb1 (fun l => Stp Λ l ∧ ¬ Gd n Λ l) l, hb1 (fun l => l.sum < Λ) l]))]
        refine GE_congr (fun l hl => ?_)
        cases l with
        | nil => exact absurd hl.1 (by simp)
        | cons b h =>
          simp only [List.tail_cons, List.sum_cons]
          by_cases h1 : h.sum < Λ
          · by_cases h2 : b + h.sum < Λ
            · have hS : ¬ Stp Λ (b :: h) := fun hh => by have := hh.2; omega
              have hG : ¬ Gd n Λ (b :: h) := fun hh => hS hh.1
              simp [h1, h2, hS, hG]
            · have hS : Stp Λ (b :: h) := ⟨h1, by omega⟩
              by_cases hG : Gd n Λ (b :: h) <;> simp [h1, h2, hS, hG]
          · have h2 : ¬ b + h.sum < Λ := by omega
            have hS : ¬ Stp Λ (b :: h) := fun hh => h1 hh.1
            have hG : ¬ Gd n Λ (b :: h) := fun hh => hS hh.1
            simp [h1, h2, hS, hG]
      have e3 : |GE (K + 1) (fun w => if Stp Λ w ∧ ¬ Gd n Λ w then Φ w else 0) []| ≤
          (3 * K + 4) / T := by
        have p : ∀ w, |if Stp Λ w ∧ ¬ Gd n Λ w then Φ w else 0| ≤
            if Stp Λ w ∧ ¬ Gd n Λ w then 1 else 0 := fun w => by
          split_ifs
          · exact hΦ _ _
          · simp
        have q : ∀ w, |if Stp Λ w ∧ ¬ Gd n Λ w then (1:ℝ) else 0| ≤ 1 := fun w => by
          split_ifs <;> simp
        have hbp := bad_prob hT hΛ K
        rw [abs_le]
        constructor
        · have := GE_mono (k := K + 1) (C := 1)
            (F := fun w => (-1) * (if Stp Λ w ∧ ¬ Gd n Λ w then (1:ℝ) else 0))
            (fun l _ => by rw [abs_mul]; simpa using q l)
            (fun l _ => (p l).trans ((le_abs_self _).trans (q l)))
            (fun l _ => by have := (abs_le.mp (p l)).1; linarith)
          rw [GE_smul] at this; linarith
        · exact (GE_mono (C := 1) (fun l _ => (p l).trans ((le_abs_self _).trans (q l)))
            (fun l _ => q l) (fun l _ => (le_abs_self _).trans (p l))).trans hbp
      rw [e1, e2]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (GE (K + 1) (fun w => if Stp Λ w ∧ ¬ Gd n Λ w then Φ w else 0) [])
        (GE (K + 1) (fun w => if w.sum < Λ then Φ w else 0) [])
      linarith
  intro K hK
  refine (key K hK).trans ?_
  gcongr
  have p : ∀ w : List ℕ, |if w.sum < Λ then GE (n - K) F w else 0| ≤
      if w.sum < Λ then 1 else 0 := fun w => by
    split_ifs
    · exact hΦ _ _
    · simp
  have q : ∀ w : List ℕ, |if w.sum < Λ then (1:ℝ) else 0| ≤ 1 := fun w => by split_ifs <;> simp
  refine le_trans ?_ (alive_prob Λ K)
  rw [abs_le]
  constructor
  · have := GE_mono (k := K) (C := 1) (F := fun w => (-1) * (if w.sum < Λ then (1:ℝ) else 0))
      (fun l _ => by rw [abs_mul]; simpa using q l)
      (fun l _ => (p l).trans ((le_abs_self _).trans (q l)))
      (fun l _ => by have := (abs_le.mp (p l)).1; linarith)
    rw [GE_smul] at this; linarith
  · exact GE_mono (C := 1) (fun l _ => (p l).trans ((le_abs_self _).trans (q l)))
      (fun l _ => q l) (fun l _ => (le_abs_self _).trans (p l))

end CollatzConjecture.TaoGeo
