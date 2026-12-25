import Mathlib
import Collatz.Community.Ledger.TaoGoodCount
import Collatz.Community.Ledger.TaoEpisodes

/-! # Damping ≤ ρ^g₀ + episode bound + P(few episodes and few white visits)

Combines `Qrec_good_count` with `episodes_good` (good := white test point at `(x+1, y+3)`):
every episode that ends well lands on a white test point, which is counted as a white visit
at the next step, so `Ew ≤ Gc + 1`. What remains of Case 3 of Tao's Prop 7.8 is the bound on
`P(fewer than m episodes and fewer than g₀ white visits)` (Tao's Lemma 7.10). -/

namespace CollatzConjecture.TaoWalk
open Real Classical

section
variable (W : ℤ → ℤ → Prop) (B : ℤ → ℤ → ℤ → ℤ → Prop) (x y : ℤ)

lemma Ew_le_Gc : ∀ h : List ℕ, Ew (fun a c => W (a + 1) (c + 3)) B x y h ≤
    Gc W x y h + if W ((pos x y h).1 + 1) ((pos x y h).2 + 3) then 1 else 0 := by
  intro h
  induction h with
  | nil => simp [Ew]
  | cons b h ih =>
    simp only [Ew, Gc]
    rw [pos_cons]
    simp only
    split_ifs <;> simp_all <;> omega

end

theorem Qrec_episode_bound {W : ℤ → ℤ → Prop} {B : ℤ → ℤ → ℤ → ℤ → Prop} {L : ℤ → ℤ → ℤ}
    {R : ℕ} {X1 : ℤ} (x y : ℤ)
    (hin : ∀ a c, a ≤ X1 → ¬ W (a + 1) (c + 3) → B a c a c)
    (hcons : ∀ a c a' c', a ≤ X1 → ¬ W (a + 1) (c + 3) → B a c a' c' →
      ¬ W (a' + 1) (c' + 3) ∧ B a' c' = B a c ∧ L a' c' = L a c)
    (htop : ∀ a c a' c', a ≤ X1 → ¬ W (a + 1) (c + 3) → B a c a' c' → c' ≤ L a c)
    (hexit : ∀ a c (b : ℕ), a < X1 → ¬ W (a + 1) (c + 3) → ¬ B a c (a + 1) (c + b) →
      c + b ≤ L a c + R → W (a + 1 + 1) (c + b + 3))
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α / β + α * ((R + 1) * (1 / 2) ^ R) ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (m g0 k : ℕ) (hk : x + k ≤ X1) :
    Qrec (wt W lam) (fun _ _ => 1) k x y ≤ (1 - (1 - exp (-lam)) / 4) ^ g0 +
      (α⁻¹) ^ m * β ^ (g0 + 1) +
      PE k (fun h => if Ep (fun a c => W (a + 1) (c + 3)) B x y h < m ∧ Gc W x y h < g0
        then 1 else 0) [] := by
  have h1 := Qrec_good_count W x y hlam g0 k
  have h2 := episodes_good (good := fun a c => W (a + 1) (c + 3)) (B := B) (L := L) (R := R)
    (X1 := X1) x y hin hcons htop hexit hα hβ hαβ m (g0 + 1) k hk
  set IE : List ℕ → ℝ := fun h => if m ≤ Ep (fun a c => W (a + 1) (c + 3)) B x y h ∧
    Ew (fun a c => W (a + 1) (c + 3)) B x y h < g0 + 1 then 1 else 0
  set IR : List ℕ → ℝ := fun h => if Ep (fun a c => W (a + 1) (c + 3)) B x y h < m ∧
    Gc W x y h < g0 then 1 else 0
  have hb : ∀ h, |(if Gc W x y h < g0 then (1:ℝ) else 0)| ≤ 2 := fun h => by
    split_ifs <;> norm_num
  have hIE : ∀ h, |IE h| ≤ 2 := fun h => by simp only [IE]; split_ifs <;> norm_num
  have hIR : ∀ h, |IR h| ≤ 2 := fun h => by simp only [IR]; split_ifs <;> norm_num
  have hmono : PE k (fun h => if Gc W x y h < g0 then (1:ℝ) else 0) [] ≤
      PE k (fun h => IE h + IR h) [] := by
    refine PE_mono (C := 4) (fun h => (hb h).trans (by norm_num))
      (fun h => (abs_add_le _ _).trans (by linarith [hIE h, hIR h])) (fun h => ?_) []
    have hE : Ew (fun a c => W (a + 1) (c + 3)) B x y h ≤ Gc W x y h + 1 :=
      (Ew_le_Gc W B x y h).trans (by split_ifs <;> omega)
    simp only [IE, IR]
    by_cases hg : Gc W x y h < g0
    · rw [if_pos hg]
      by_cases hm : m ≤ Ep (fun a c => W (a + 1) (c + 3)) B x y h
      · rw [if_pos ⟨hm, by omega⟩]; split_ifs <;> norm_num
      · rw [if_neg (fun hc => hm hc.1), if_pos ⟨by omega, hg⟩]; norm_num
    · rw [if_neg hg]; split_ifs <;> norm_num
  rw [PE_add_fun hIE hIR] at hmono
  linarith

end CollatzConjecture.TaoWalk
