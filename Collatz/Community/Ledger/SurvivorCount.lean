import Mathlib

/-!
# Survivor count for the backward two-level map

`survOrb c t x` iterates `x ↦ ⌊2^(c t) * x / 3⌋`. A number *survives* `H` steps
if no iterate before step `H` is divisible by `3`. In a primitive two-level cycle,
every history class of ranks with `H` common preceding clocks consists of
survivors (note n-9b6e8b9a53, Lemma 1). This file proves Lemma 2 there:
an interval of length `3^n` contains at most `2^n` survivors of `n` steps.
-/

namespace CollatzConjecture.SurvivorCount

/-- Orbit of `x ↦ ⌊2^(c t) * x / 3⌋` under the clock word `c`. -/
def survOrb (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x => (2^(c t) * survOrb c t x) / 3

/-- `x` survives `H` steps: no iterate before step `H` is divisible by `3`. -/
def Survives (c : ℕ → ℕ) (H x : ℕ) : Prop := ∀ t < H, ¬ 3 ∣ survOrb c t x

/-- One step loses one power of `3` of congruence. -/
theorem div3_modEq (m k u v : ℕ) (h : u ≡ v [MOD 3^(k+1)]) :
    m * u / 3 ≡ m * v / 3 [MOD 3^k] := by
  have key : ∀ w, m * w / 3 ≡ m * (w % 3^(k+1)) / 3 [MOD 3^k] := by
    intro w
    have hw : m * w = m * (w % 3^(k+1)) + 3 * (3^k * (m * (w / 3^(k+1)))) := by
      conv_lhs => rw [← Nat.mod_add_div w (3^(k+1))]
      ring
    have : m * w / 3 = m * (w % 3^(k+1)) / 3 + 3^k * (m * (w / 3^(k+1))) := by
      rw [hw, Nat.add_mul_div_left _ _ (by norm_num : 0 < 3)]
    rw [this]
    exact Nat.add_mul_mod_self_left _ _ _
  calc m * u / 3 ≡ m * (u % 3^(k+1)) / 3 [MOD 3^k] := key u
    _ = m * (v % 3^(k+1)) / 3 := by rw [h]
    _ ≡ m * v / 3 [MOD 3^k] := (key v).symm

/-- Orbit congruences: `t` steps lose `t` powers of `3`. -/
theorem survOrb_modEq (c : ℕ → ℕ) (t : ℕ) :
    ∀ k x y, x ≡ y [MOD 3^(t+k)] → survOrb c t x ≡ survOrb c t y [MOD 3^k] := by
  induction t with
  | zero => intro k x y h; simpa [survOrb] using h
  | succ t ih =>
    intro k x y h
    have h' : survOrb c t x ≡ survOrb c t y [MOD 3^(k+1)] :=
      ih (k+1) x y (by rwa [show t + (k+1) = t + 1 + k by omega])
    exact div3_modEq _ k _ _ h'

/-- Survival for `n` steps depends only on the residue mod `3^n`. -/
theorem survives_mod {c : ℕ → ℕ} {n x : ℕ} (h : Survives c n x) :
    Survives c n (x % 3^n) := by
  intro t ht hd
  apply h t ht
  have e : x ≡ x % 3^n [MOD 3^(t + (n - t))] := by
    rw [show t + (n - t) = n by omega]
    exact (Nat.mod_modEq x _).symm
  have e2 := survOrb_modEq c t (n - t) x (x % 3^n) e
  have e3 : survOrb c t x ≡ survOrb c t (x % 3^n) [MOD 3] :=
    Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) e2
  exact (Nat.ModEq.dvd_iff e3 (dvd_refl 3)).mpr hd

/-- Shift of the orbit by one step. -/
theorem survOrb_succ (c : ℕ → ℕ) (t : ℕ) : ∀ x,
    survOrb c (t+1) x = survOrb (fun s => c (s+1)) t (2^(c 0) * x / 3) := by
  induction t with
  | zero => intro x; simp [survOrb]
  | succ t ih =>
    intro x
    show (2^(c (t+1)) * survOrb c (t+1) x) / 3 = _
    rw [ih x]; rfl

theorem survives_succ {c : ℕ → ℕ} {n x : ℕ} (h : Survives c (n+1) x) :
    ¬ 3 ∣ x ∧ Survives (fun s => c (s+1)) n (2^(c 0) * x / 3) := by
  refine ⟨fun hd => h 0 (by omega) (by simpa [survOrb] using hd), ?_⟩
  intro t ht hd
  exact h (t+1) (by omega) (by rwa [survOrb_succ])

/-- Residue count: at most `2^n` residues mod `3^n` survive `n` steps. -/
theorem survivors_range_card_le (n : ℕ) : ∀ (c : ℕ → ℕ) [DecidablePred (Survives c n)],
    ((Finset.range (3^n)).filter (Survives c n)).card ≤ 2^n := by
  induction n with
  | zero =>
    intro c _
    calc _ ≤ (Finset.range (3^0)).card := Finset.card_filter_le _ _
      _ = 2^0 := by simp
  | succ n ih =>
    intro c _
    classical
    set c' : ℕ → ℕ := fun s => c (s+1)
    let T := ((Finset.range 3).filter (fun r => ¬ 3 ∣ r)) ×ˢ
      ((Finset.range (3^n)).filter (Survives c' n))
    have hT : T.card ≤ 2^(n+1) := by
      rw [Finset.card_product]
      have h2 : ((Finset.range 3).filter (fun r => ¬ 3 ∣ r)).card = 2 := by decide
      rw [h2, pow_succ]
      have := ih c'
      omega
    refine le_trans (Finset.card_le_card_of_injOn
      (fun x => (x % 3, (2^(c 0) * x / 3) % 3^n)) ?_ ?_) hT
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      obtain ⟨h3, hs⟩ := survives_succ hx.2
      simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ (by norm_num), ?_⟩, Nat.mod_lt _ (by positivity), survives_mod hs⟩
      intro hd; exact h3 ((Nat.dvd_iff_mod_eq_zero ..).mpr
        (Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ (by norm_num))))
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hr : 2^(c 0) * x % 3 = 2^(c 0) * y % 3 := by
        rw [Nat.mul_mod, h1, ← Nat.mul_mod]
      have hq : 3 * (2^(c 0) * x / 3) ≡ 3 * (2^(c 0) * y / 3) [MOD 3^(n+1)] := by
        rw [pow_succ']; exact Nat.ModEq.mul_left' 3 h2
      have hm : 2^(c 0) * x ≡ 2^(c 0) * y [MOD 3^(n+1)] := by
        have := hq.add_right (2^(c 0) * x % 3)
        rwa [Nat.div_add_mod, hr, Nat.div_add_mod] at this
      have hcop : Nat.gcd (3^(n+1)) (2^(c 0)) = 1 :=
        Nat.Coprime.pow _ _ (by norm_num)
      have hxy := Nat.ModEq.cancel_left_of_coprime hcop hm
      unfold Nat.ModEq at hxy
      rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hxy

/-- **Survivor count.** At most `2^n` integers in any interval of length `3^n`
survive `n` steps of `x ↦ ⌊2^(c t) x / 3⌋` avoiding multiples of `3`. -/
theorem survivors_card_le (c : ℕ → ℕ) (n a : ℕ) [DecidablePred (Survives c n)] :
    ((Finset.Ico a (a + 3^n)).filter (Survives c n)).card ≤ 2^n := by
  refine le_trans (Finset.card_le_card_of_injOn (fun x => x % 3^n) ?_ ?_)
    (survivors_range_card_le n c)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by positivity), survives_mod hx.2⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
    simp only at hxy
    rcases le_total x y with hle | hle
    · have hd : (y - x) % 3^n = 0 := Nat.sub_mod_eq_zero_of_mod_eq hxy.symm
      have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
      omega
    · have hd : (x - y) % 3^n = 0 := Nat.sub_mod_eq_zero_of_mod_eq hxy
      have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
      omega

end CollatzConjecture.SurvivorCount
