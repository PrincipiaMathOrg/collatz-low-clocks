import Mathlib
import Collatz.Community.Ledger.ParityVectorResidue
import Collatz.Community.Ledger.FirstTieTriangularInjection

/-!
# First-tie binomial bound for the Collatz parity pair `V = 3^d (U+1) - 1`

The parity instantiation of `FirstTieTriangularInjection` for lean-6f5101681368 (n-d07d756e16).

Encode `n` by its first `J` shortcut parities, `enc J n ⊆ Fin J` (the odd positions). The map
`V ↦ U` with `3^d (U+1) ≡ V+1 (mod 2^J)` respects residues modulo `2^i` for every `i ≤ J`.
By Terras (`ParityVectorResidue.parity_iff_mod_eq`) it therefore gives a `TriangularPair J` on
parity strings.

`tie_count`: among `V < 2^J` with `s` odd steps among the first `J`, those for which some
prefix `i ≤ J` has `d + #odd_{<i}(V) = #odd_{<i}(U)` number at most `Nat.choose J (s + d)`.
-/

namespace CollatzConjecture.FirstTieParity

open Finset CollatzConjecture.FirstTieTriangularInjection

/-- Odd positions among the first `J` shortcut steps of `n`. -/
def enc (J n : ℕ) : Finset (Fin J) := univ.filter fun l : Fin J => shortcutStep^[l.val] n % 2 = 1

theorem pref_enc (J n i : ℕ) :
    pref (enc J n) i = univ.filter fun l : Fin J => l.val < i ∧ shortcutStep^[l.val] n % 2 = 1 := by
  ext l; simp [pref, enc, and_comm]

theorem pref_enc_eq_iff (J n m i : ℕ) :
    pref (enc J n) i = pref (enc J m) i ↔ n % 2 ^ (min i J) = m % 2 ^ (min i J) := by
  rw [← ParityVectorResidue.parity_iff_mod_eq, pref_enc, pref_enc]
  constructor
  · intro h l hl
    have hlJ : l < J := lt_of_lt_of_le hl (min_le_right _ _)
    have hli : l < i := lt_of_lt_of_le hl (min_le_left _ _)
    have := congrArg (fun A => (⟨l, hlJ⟩ : Fin J) ∈ A) h
    simp only [mem_filter, mem_univ, true_and, hli] at this
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[l] n) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[l] m) with b | b <;> simp_all
  · intro h
    ext l
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h l (lt_min h1 l.isLt)]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h l (lt_min h1 l.isLt)]; exact h2⟩

theorem enc_eq_iff (J n m : ℕ) : enc J n = enc J m ↔ n % 2 ^ J = m % 2 ^ J := by
  have h := pref_enc_eq_iff J n m J
  have e : ∀ A : Finset (Fin J), pref A J = A := fun A => by
    ext l; simp [pref, l.isLt]
  rwa [e, e, min_self] at h

theorem par_sum (f : ℕ → ℕ) (k : ℕ) :
    ∑ l ∈ range k, f l % 2 = ((range k).filter fun l => f l % 2 = 1).card := by
  rw [card_filter]
  apply sum_congr rfl
  intro l _
  rcases Nat.mod_two_eq_zero_or_one (f l) with h | h <;> simp [h]

theorem wt_enc (J n i : ℕ) :
    wt (enc J n) i = ∑ l ∈ range (min i J), shortcutStep^[l] n % 2 := by
  rw [par_sum, wt, pref_enc]
  apply card_bij (fun a _ => a.val)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    simp only [mem_filter, mem_range]
    exact ⟨lt_min ha.1 a.isLt, ha.2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    refine ⟨⟨b, lt_of_lt_of_le hb.1 (min_le_right _ _)⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨lt_of_lt_of_le hb.1 (min_le_left _ _), hb.2⟩

theorem enc_surj (J : ℕ) : Function.Surjective (fun n : Fin (2 ^ J) => enc J n) := by
  have hinj : Function.Injective (fun n : Fin (2 ^ J) => enc J n) := by
    intro a b h
    have := (enc_eq_iff J a b).1 h
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
    exact Fin.ext this
  exact ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by simp [Fintype.card_finset]⟩).2

/-- A start realizing a parity string. -/
noncomputable def dec (J : ℕ) (A : Finset (Fin J)) : ℕ :=
  (Function.surjInv (enc_surj J) A).val

theorem enc_dec (J : ℕ) (A : Finset (Fin J)) : enc J (dec J A) = A :=
  Function.surjInv_eq (enc_surj J) A

/-- An inverse of `3^d` modulo `2^J`. -/
def cinv (J d : ℕ) : ℕ := (3 ^ d) ^ (Nat.totient (2 ^ J) - 1)

theorem cinv_spec (J d : ℕ) : 3 ^ d * cinv J d ≡ 1 [MOD 2 ^ J] := by
  have hcop : Nat.Coprime (3 ^ d) (2 ^ J) := Nat.Coprime.pow d J (by norm_num)
  have ht : 0 < Nat.totient (2 ^ J) := Nat.totient_pos.2 (by positivity)
  have := Nat.ModEq.pow_totient hcop
  rw [cinv, ← pow_succ', Nat.sub_add_cancel ht]
  exact this

/-- `V ↦ U = c (V+1) - 1` (in the form `c (V+1) + (2^J - 1)`). -/
def phi (J d n : ℕ) : ℕ := cinv J d * (n + 1) + (2 ^ J - 1)
/-- `U ↦ V = 3^d (U+1) - 1`. -/
def psi (J d n : ℕ) : ℕ := 3 ^ d * (n + 1) + (2 ^ J - 1)

theorem phi_congr {J d n m i : ℕ} (h : n % 2 ^ i = m % 2 ^ i) (hi : i ≤ J) :
    phi J d n % 2 ^ i = phi J d m % 2 ^ i := by
  have h' : n ≡ m [MOD 2 ^ i] := h
  exact ((h'.add_right 1).mul_left _).add_right _

theorem psi_congr {J d n m i : ℕ} (h : n % 2 ^ i = m % 2 ^ i) (hi : i ≤ J) :
    psi J d n % 2 ^ i = psi J d m % 2 ^ i := by
  have h' : n ≡ m [MOD 2 ^ i] := h
  exact ((h'.add_right 1).mul_left _).add_right _

theorem key_modeq {J a b n : ℕ} (hab : a * b ≡ 1 [MOD 2 ^ J]) :
    a * (b * (n + 1) + (2 ^ J - 1) + 1) + (2 ^ J - 1) ≡ n [MOD 2 ^ J] := by
  have hM : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  rw [show b * (n + 1) + (2 ^ J - 1) + 1 = b * (n + 1) + 2 ^ J by omega]
  have e : a * (b * (n + 1) + 2 ^ J) + (2 ^ J - 1)
      = (a * b) * (n + 1) + (2 ^ J - 1) + 2 ^ J * a := by ring
  rw [e]
  calc (a * b) * (n + 1) + (2 ^ J - 1) + 2 ^ J * a
      ≡ (a * b) * (n + 1) + (2 ^ J - 1) [MOD 2 ^ J] := by
        exact (Nat.modEq_iff_dvd' (by omega)).2 (by
          rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _) |>.symm
    _ ≡ 1 * (n + 1) + (2 ^ J - 1) [MOD 2 ^ J] := (hab.mul_right _).add_right _
    _ = n + 2 ^ J * 1 := by omega
    _ ≡ n [MOD 2 ^ J] := Nat.add_mul_mod_self_left n (2 ^ J) 1

theorem psi_phi (J d n : ℕ) : psi J d (phi J d n) ≡ n [MOD 2 ^ J] :=
  key_modeq (cinv_spec J d)

theorem phi_psi (J d n : ℕ) : phi J d (psi J d n) ≡ n [MOD 2 ^ J] :=
  key_modeq (by rw [mul_comm]; exact cinv_spec J d)

theorem dec_enc (J n : ℕ) : dec J (enc J n) % 2 ^ J = n % 2 ^ J :=
  (enc_eq_iff J _ _).1 (enc_dec J _)

/-- The triangular pair `V ↦ U` on parity strings. -/
noncomputable def pair (J d : ℕ) : TriangularPair J where
  toFun A := enc J (phi J d (dec J A))
  invFun B := enc J (psi J d (dec J B))
  left_inv A := by
    show enc J (psi J d (dec J (enc J (phi J d (dec J A))))) = A
    conv_rhs => rw [← enc_dec J A]
    apply (enc_eq_iff J _ _).2
    have h1 := dec_enc J (phi J d (dec J A))
    have h2 := psi_congr (d := d) h1 le_rfl
    rw [h2]
    exact psi_phi J d _
  right_inv B := by
    show enc J (phi J d (dec J (enc J (psi J d (dec J B))))) = B
    conv_rhs => rw [← enc_dec J B]
    apply (enc_eq_iff J _ _).2
    have h1 := dec_enc J (psi J d (dec J B))
    have h2 := phi_congr (d := d) h1 le_rfl
    rw [h2]
    exact phi_psi J d _
  pref_toFun A B i h := by
    rw [← enc_dec J A, ← enc_dec J B] at h
    exact (pref_enc_eq_iff J _ _ i).2
      (phi_congr ((pref_enc_eq_iff J _ _ i).1 h) (min_le_right _ _))
  pref_invFun A B i h := by
    rw [← enc_dec J A, ← enc_dec J B] at h
    exact (pref_enc_eq_iff J _ _ i).2
      (psi_congr ((pref_enc_eq_iff J _ _ i).1 h) (min_le_right _ _))

theorem toFun_enc {J d V U : ℕ} (hU : 3 ^ d * (U + 1) ≡ V + 1 [MOD 2 ^ J]) :
    (pair J d).toFun (enc J V) = enc J U := by
  show enc J (phi J d (dec J (enc J V))) = enc J U
  apply (enc_eq_iff J _ _).2
  rw [phi_congr (dec_enc J V) le_rfl]
  have : phi J d V ≡ phi J d (psi J d U) [MOD 2 ^ J] := by
    have e : V + 1 ≡ 3 ^ d * (U + 1) [MOD 2 ^ J] := hU.symm
    unfold phi psi
    have hM : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    rw [show 3 ^ d * (U + 1) + (2 ^ J - 1) + 1 = 3 ^ d * (U + 1) + 2 ^ J by omega]
    calc cinv J d * (V + 1) + (2 ^ J - 1)
        ≡ cinv J d * (3 ^ d * (U + 1)) + (2 ^ J - 1) [MOD 2 ^ J] := (e.mul_left _).add_right _
      _ ≡ cinv J d * (3 ^ d * (U + 1) + 2 ^ J) + (2 ^ J - 1) [MOD 2 ^ J] := by
        rw [show cinv J d * (3 ^ d * (U + 1) + 2 ^ J) + (2 ^ J - 1)
            = cinv J d * (3 ^ d * (U + 1)) + (2 ^ J - 1) + 2 ^ J * cinv J d by ring]
        exact (Nat.add_mul_mod_self_left _ (2 ^ J) (cinv J d)).symm
  exact this.trans (phi_psi J d U)

open Classical in
/-- **First-tie binomial bound on Collatz parity strings.** Among `V < 2^J` with `s` odd
steps in the first `J`, those whose partner `U` (`3^d (U+1) ≡ V+1 mod 2^J`) has, at some
prefix `i ≤ J`, exactly `d` more odd steps than `V`, number at most `Nat.choose J (s + d)`. -/
theorem tie_count (J d s : ℕ) :
    ((range (2 ^ J)).filter fun V =>
        (∑ l ∈ range J, shortcutStep^[l] V % 2) = s ∧
        ∃ U, 3 ^ d * (U + 1) ≡ V + 1 [MOD 2 ^ J] ∧ ∃ i ≤ J,
          d + ∑ l ∈ range i, shortcutStep^[l] V % 2 = ∑ l ∈ range i, shortcutStep^[l] U % 2).card
      ≤ Nat.choose J (s + d) := by
  set F := (range (2 ^ J)).filter fun V =>
        (∑ l ∈ range J, shortcutStep^[l] V % 2) = s ∧
        ∃ U, 3 ^ d * (U + 1) ≡ V + 1 [MOD 2 ^ J] ∧ ∃ i ≤ J,
          d + ∑ l ∈ range i, shortcutStep^[l] V % 2 = ∑ l ∈ range i, shortcutStep^[l] U % 2
  have hinj : Set.InjOn (enc J) F := by
    intro a ha b hb h
    simp only [F, coe_filter, mem_range] at ha hb
    have := (enc_eq_iff J a b).1 h
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
  rw [← card_image_of_injOn hinj]
  apply tying_card_le_choose (pair J d)
  intro A hA
  obtain ⟨V, hV, rfl⟩ := mem_image.1 hA
  simp only [F, mem_filter, mem_range] at hV
  obtain ⟨-, hs, U, hU, i, hi, hti⟩ := hV
  refine ⟨?_, i, hi, ?_⟩
  · have e : pref (enc J V) J = enc J V := by ext l; simp [pref, l.isLt]
    rw [← e, ← wt, wt_enc, min_self, hs]
  · show d + wt (enc J V) i = wt ((pair J d).toFun (enc J V)) i
    rw [toFun_enc hU, wt_enc, wt_enc, min_eq_left hi]
    exact hti

end CollatzConjecture.FirstTieParity
