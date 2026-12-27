import Collatz.Basic

/-!
# Counting differences on a schedule of one- and two-step clocks

The alphabet on a short clock and its successor has three letters.
The seven ordered differences are encoded by twice the first difference
plus the second. A single representative in each head class suffices.
-/

namespace CollatzConjecture.CatalanSidon

variable {ι : Type}

/-- The head agrees within each pair. The remaining code records their difference. -/
def Packs (f : ι → ℕ → ℤ) (i L P Q : ℕ) : Prop :=
  ∃ (head : ι → Fin P) (tail : ι → ι → Fin Q), ∀ x y z w,
    head x = head y → head z = head w → tail x y = tail z w →
    ∀ t, i ≤ t → t < i + L → f x t - f y t = f z t - f w t

variable {f : ι → ℕ → ℤ} {i L M P Q R S : ℕ}

theorem Packs.join (u : Packs f i L P Q) (v : Packs f (i + L) M R S) :
    Packs f i (L + M) (P * R) (Q * S) := by
  obtain ⟨h₁, t₁, hu⟩ := u
  obtain ⟨h₂, t₂, hv⟩ := v
  refine ⟨fun x => finProdFinEquiv (h₁ x, h₂ x),
    fun x y => finProdFinEquiv (t₁ x y, t₂ x y), ?_⟩
  intro x y z w h₁₂ h₃₄ ht t hti htL
  have hxy := finProdFinEquiv.injective h₁₂
  have hzw := finProdFinEquiv.injective h₃₄
  have htw := finProdFinEquiv.injective ht
  by_cases hh : t < i + L
  · exact hu x y z w (congrArg Prod.fst hxy) (congrArg Prod.fst hzw)
      (congrArg Prod.fst htw) t hti hh
  · exact hv x y z w (congrArg Prod.snd hxy) (congrArg Prod.snd hzw)
      (congrArg Prod.snd htw) t (by omega) (by omega)

theorem one_head (h : ∀ x, 1 ≤ f x i ∧ f x i ≤ 2) : Packs f i 1 2 1 := by
  refine ⟨fun x => ⟨(f x i - 1).toNat, by have := h x; omega⟩, fun _ _ => 0, ?_⟩
  intro x y z w hxy hzw _ t hi ht
  have hx := h x
  have hy := h y
  have hz := h z
  have hw := h w
  have h₁ : (f x i - 1).toNat = (f y i - 1).toNat := congrArg Fin.val hxy
  have h₂ : (f z i - 1).toNat = (f w i - 1).toNat := congrArg Fin.val hzw
  rw [show t = i by omega]
  omega

theorem one_diff (h : ∀ x, 1 ≤ f x i ∧ f x i ≤ 2) : Packs f i 1 1 3 := by
  refine ⟨fun _ => 0, fun x y => ⟨(f x i - f y i + 1).toNat,
    by have := h x; have := h y; omega⟩, ?_⟩
  intro x y z w _ _ hxy t hi ht
  have hx := h x
  have hy := h y
  have hz := h z
  have hw := h w
  have he : (f x i - f y i + 1).toNat = (f z i - f w i + 1).toNat := congrArg Fin.val hxy
  rw [show t = i by omega]
  omega

theorem two_head (h : ∀ x, 1 ≤ f x i ∧ f x i ≤ f x (i+1) ∧ f x (i+1) ≤ 2) :
    Packs f i 2 3 1 := by
  refine ⟨fun x => ⟨(f x i + f x (i+1) - 2).toNat, by have := h x; omega⟩,
    fun _ _ => 0, ?_⟩
  intro x y z w hxy hzw _ t hi ht
  have hx := h x
  have hy := h y
  have hz := h z
  have hw := h w
  have h₁ : (f x i + f x (i+1) - 2).toNat = (f y i + f y (i+1) - 2).toNat :=
    congrArg Fin.val hxy
  have h₂ : (f z i + f z (i+1) - 2).toNat = (f w i + f w (i+1) - 2).toNat :=
    congrArg Fin.val hzw
  rcases show t = i ∨ t = i+1 by omega with rfl | rfl <;> omega

private theorem seven {a b c d : ℤ} (hu : 1 ≤ a ∧ a ≤ b ∧ b ≤ 2)
    (hv : 1 ≤ c ∧ c ≤ d ∧ d ≤ 2) :
    (a-c = 0 ∨ b-d = 0 ∨ a-c = b-d) ∧ -1 ≤ a-c ∧ a-c ≤ 1 ∧ -1 ≤ b-d ∧ b-d ≤ 1 := by
  omega

theorem two_diff (h : ∀ x, 1 ≤ f x i ∧ f x i ≤ f x (i+1) ∧ f x (i+1) ≤ 2) :
    Packs f i 2 1 7 := by
  let code (x y : ι) := 2 * (f x i - f y i) + (f x (i+1) - f y (i+1)) + 3
  have hcode (x y : ι) : 0 ≤ code x y ∧ code x y < 7 := by
    have := seven (h x) (h y)
    unfold code
    omega
  refine ⟨fun _ => 0, fun x y => ⟨(code x y).toNat, by have := hcode x y; omega⟩, ?_⟩
  intro x y z w _ _ hxy t hi ht
  have he : (code x y).toNat = (code z w).toNat := congrArg Fin.val hxy
  have he' : code x y = code z w := by
    have := hcode x y
    have := hcode z w
    omega
  have hp := seven (h x) (h y)
  have hq := seven (h z) (h w)
  unfold code at he'
  rcases show t = i ∨ t = i+1 by omega with rfl | rfl <;> omega

private theorem clockBounds (clock step : ℕ → ℕ)
    (hc : ∀ i, clock (i+1) = clock i + step i)
    (hs : ∀ i, step i = 1 ∨ step i = 2)
    (hn : ∀ i, step i = 1 → step (i+1) = 2)
    (L i : ℕ) (hend : 0 < L → step (i+L-1) = 2) :
    clock (i+L) ≤ clock i + 2*L ∧ 2*clock i + 3*L ≤ 2*clock (i+L) := by
  induction L using Nat.strong_induction_on generalizing i with
  | ind L ih =>
    by_cases hzero : L = 0
    · simp [hzero]
    have hh := hc i
    rcases hs i with h1 | h2
    · have hl : 2 ≤ L := by
        by_contra! hl
        have hh' := hend (by omega)
        rw [show i+L-1 = i by omega] at hh'
        omega
      have hlen : i+2+(L-2) = i+L := by omega
      have hh' : clock (i+2) = clock (i+1) + step (i+1) := hc (i+1)
      have he := hn i h1
      have hb := ih (L-2) (by omega) (i+2) (by intro _; rw [hlen]; exact hend (by omega))
      rw [hlen] at hb
      omega
    · have hlen : i+1+(L-1) = i+L := by omega
      have hb := ih (L-1) (by omega) (i+1) (by intro _; rw [hlen]; exact hend (by omega))
      rw [hlen] at hb
      omega

/-- Each internal short clock is paired with the long clock that follows it. -/
theorem packClocks (f : ι → ℕ → ℤ) (clock step : ℕ → ℕ)
    (hc : ∀ i, clock (i+1) = clock i + step i)
    (hs : ∀ i, step i = 1 ∨ step i = 2)
    (hn : ∀ i, step i = 1 → step (i+1) = 2)
    (hf : ∀ i x, 1 ≤ f x i ∧ f x i ≤ 2)
    (hm : ∀ i, step i = 1 → ∀ x, f x i ≤ f x (i+1))
    (L i a b c d : ℕ)
    (hend : 0 < L → step (i+L-1) = 2)
    (hcost : clock (i+L) + a + c = clock i + 2*L)
    (hsize : 2*(a+c) + b + d = L) :
    Packs f i L (3^a * 2^b) (7^c * 3^d) := by
  induction L using Nat.strong_induction_on generalizing i a b c d with
  | ind L ih =>
    by_cases hzero : L = 0
    · subst L
      rw [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega, show d = 0 by omega]
      simp only [pow_zero, mul_one]
      exact ⟨fun _ => 0, fun _ _ => 0, by intros; omega⟩
    have hh := hc i
    rcases hs i with h1 | h2
    · have hl : 2 ≤ L := by
        by_contra! hl
        have hh' := hend (by omega)
        rw [show i+L-1 = i by omega] at hh'
        omega
      have hh' : clock (i+2) = clock (i+1) + step (i+1) := hc (i+1)
      have he := hn i h1
      have hq : ∀ x, 1 ≤ f x i ∧ f x i ≤ f x (i+1) ∧ f x (i+1) ≤ 2 :=
        fun x => ⟨(hf i x).1, hm i h1 x, (hf (i+1) x).2⟩
      have hlen : i+2+(L-2) = i+L := by omega
      have hcl : clock (i+2+(L-2)) = clock (i+L) := congrArg clock hlen
      have he' : 0 < L-2 → step (i+2+(L-2)-1) = 2 := by
        intro _
        rw [hlen]
        exact hend (by omega)
      have hbounds := clockBounds clock step hc hs hn (L-2) (i+2) he'
      by_cases ha : a = 0
      · have hu := ih (L-2) (by omega) (i+2) a b (c-1) d he' (by omega) (by omega)
        have ht := (two_diff hq).join hu
        rw [show 2+(L-2) = L by omega, one_mul, ← mul_assoc,
          ← pow_succ', show c-1+1 = c by omega] at ht
        exact ht
      · have hu := ih (L-2) (by omega) (i+2) (a-1) b c d he' (by omega) (by omega)
        have ht := (two_head hq).join hu
        rw [show 2+(L-2) = L by omega, one_mul, ← mul_assoc,
          ← pow_succ', show a-1+1 = a by omega] at ht
        exact ht
    · have hlen : i+1+(L-1) = i+L := by omega
      have hcl : clock (i+1+(L-1)) = clock (i+L) := congrArg clock hlen
      have he' : 0 < L-1 → step (i+1+(L-1)-1) = 2 := by
        intro _
        rw [hlen]
        exact hend (by omega)
      have hbounds := clockBounds clock step hc hs hn (L-1) (i+1) he'
      by_cases hb : b = 0
      · have hu := ih (L-1) (by omega) (i+1) a b c (d-1) he' (by omega) (by omega)
        have ht := (one_diff (hf i)).join hu
        rw [show 1+(L-1) = L by omega, one_mul, mul_left_comm (3 : ℕ) (7^c),
          ← pow_succ', show d-1+1 = d by omega] at ht
        exact ht
      · have hu := ih (L-1) (by omega) (i+1) a (b-1) c d he' (by omega) (by omega)
        have ht := (one_head (hf i)).join hu
        rw [show 1+(L-1) = L by omega, one_mul, mul_left_comm (2 : ℕ) (3^a),
          ← pow_succ', show b-1+1 = b by omega] at ht
        exact ht

/-- Keep a single representative in each occupied head class. -/
theorem Packs.bound [Fintype ι] [Nonempty ι] (h : Packs f 0 L P Q)
    (unique : ∀ x y z w, x ≠ y → z ≠ w →
      (∀ t < L, f x t - f y t = f z t - f w t) → x = z) :
    Fintype.card ι ≤ P + Q := by
  classical
  obtain ⟨head, tail, code⟩ := h
  let pick (x : ι) := Function.invFun head (head x)
  have hp (x : ι) : head x = head (pick x) :=
    (Function.invFun_eq ⟨x, rfl⟩).symm
  let index (x : ι) : Fin P ⊕ Fin Q :=
    if x = pick x then Sum.inl (head x) else Sum.inr (tail x (pick x))
  have hi : Function.Injective index := by
    intro x y hxy
    unfold index at hxy
    split_ifs at hxy with hx hy hy
    · have he := Sum.inl.inj hxy
      exact hx.trans ((congrArg (Function.invFun head) he).trans hy.symm)
    · exact unique _ _ _ _ hx hy (fun t ht =>
        code _ _ _ _ (hp x) (hp y) (Sum.inr.inj hxy) t (Nat.zero_le _) (by omega))
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective index hi

#print axioms packClocks
#print axioms Packs.bound

end CollatzConjecture.CatalanSidon
