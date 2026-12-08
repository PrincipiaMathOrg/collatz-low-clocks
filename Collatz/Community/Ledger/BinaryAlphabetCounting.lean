import Collatz.Ledger.CycleComparison
import Collatz.Community.Ledger.BinaryRoundedCycles

namespace CollatzConjecture.BinaryAlphabet

open CollatzConjecture.BinaryRounded

inductive ScaledWord (d : ℕ) : List ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : ScaledWord d [] x x
  | cons {a : ℕ} {w : List ℕ} {x y z : ℕ} :
      2 ^ a * y = 3 * x + d → ScaledWord d w y z → ScaledWord d (a :: w) x z

theorem scaledWord_formula {d : ℕ} {w : List ℕ} {x y : ℕ} (h : ScaledWord d w x y) :
    2 ^ w.sum * y = 3 ^ w.length * x + d * wordNumerator w := by
  induction h with
  | nil => simp [wordNumerator]
  | @cons a w x y z he ht ih =>
    simp only [List.sum_cons, List.length_cons, wordNumerator, pow_add, pow_succ]
    calc
      2 ^ a * 2 ^ w.sum * z = 2 ^ a * (2 ^ w.sum * z) := by ring
      _ = 2 ^ a * (3 ^ w.length * y + d * wordNumerator w) := by rw [ih]
      _ = 3 ^ w.length * (2 ^ a * y) + d * 2 ^ a * wordNumerator w := by ring
      _ = _ := by rw [he]; ring

theorem scaledWord_end_modEq {d : ℕ} {w : List ℕ} {x₁ x₂ y₁ y₂ : ℕ}
    (h₁ : ScaledWord d w x₁ y₁) (h₂ : ScaledWord d w x₂ y₂) :
    y₁ ≡ y₂ [MOD 3 ^ w.length] := by
  have hfirst := scaledWord_formula h₁
  have hsecond := scaledWord_formula h₂
  have hm : 2 ^ w.sum * y₁ ≡ 2 ^ w.sum * y₂ [MOD 3 ^ w.length] := by
    change (2 ^ w.sum * y₁) % 3 ^ w.length = (2 ^ w.sum * y₂) % 3 ^ w.length
    rw [hfirst, hsecond]
    simp [Nat.add_mod, Nat.mul_mod]
  have hc : Nat.Coprime (3 ^ w.length) (2 ^ w.sum) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  exact hm.cancel_left_of_coprime hc

theorem scaledWord_profileWord {ι : Type} (next : ι → ι) (a y : ι → ℕ) (d : ℕ)
    (hedge : ∀ i, 2 ^ a i * y (next i) = 3 * y i + d) (n : ℕ) (i : ι) :
    ScaledWord d (profileWord next a n i) (y i) (y (next^[n] i)) := by
  induction n generalizing i with
  | zero => simpa [profileWord] using ScaledWord.nil (d := d) (y i)
  | succ n ih =>
    simpa only [profileWord, Function.iterate_succ_apply] using
      (ScaledWord.cons (hedge i) (ih (next i)))

theorem profileWord_eq_of_entries {ι : Type} (next : ι → ι) (a : ι → ℕ)
    {n : ℕ} {i j : ι}
    (he : ∀ t < n, a (next^[t] i) = a (next^[t] j)) :
    profileWord next a n i = profileWord next a n j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have hhead : a i = a j := by simpa using he 0 (by omega)
    have htail : ∀ t < n, a (next^[t] (next i)) = a (next^[t] (next j)) := by
      intro t ht
      simpa only [Function.iterate_succ_apply] using he (t + 1) (by omega)
    simp only [profileWord]
    rw [hhead, ih htail]

theorem perm_iterate_inverse {ι : Type} (σ : Equiv.Perm ι) (n : ℕ) (i : ι) :
    (σ : ι → ι)^[n] ((σ.symm : ι → ι)^[n] i) = i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]

def pastCode {ι : Type} (σ : Equiv.Perm ι) (a : ι → ℕ) (n : ℕ) (i : ι) : Fin n → Bool :=
  fun j => decide (a ((σ : ι → ι)^[j.val] ((σ.symm : ι → ι)^[n] i)) = 2)

/-- Distinct scaled cycle states force distinct binary past words above the
ternary height threshold. Injectivity is the primitive-period condition. -/
theorem card_le_two_pow {ι : Type} [Fintype ι]
    (σ : Equiv.Perm ι) (a y : ι → ℕ) (d Y : ℕ)
    (ha : ∀ i, a i = 1 ∨ a i = 2)
    (hedge : ∀ i, 2 ^ a i * y (σ i) = 3 * y i + d)
    (hy : Function.Injective y) (hbound : ∀ i, y i ≤ Y)
    (n : ℕ) (hbig : Y < 3 ^ n) : Fintype.card ι ≤ 2 ^ n := by
  classical
  have hinj : Function.Injective (pastCode σ a n) := by
    intro i j hc
    have hentries : ∀ t < n,
        a ((σ : ι → ι)^[t] ((σ.symm : ι → ι)^[n] i)) =
        a ((σ : ι → ι)^[t] ((σ.symm : ι → ι)^[n] j)) := by
      intro t ht
      have hh := congrFun hc ⟨t, ht⟩
      change decide (a ((σ : ι → ι)^[t] ((σ.symm : ι → ι)^[n] i)) = 2) =
        decide (a ((σ : ι → ι)^[t] ((σ.symm : ι → ι)^[n] j)) = 2) at hh
      rcases ha ((σ : ι → ι)^[t] ((σ.symm : ι → ι)^[n] i)) with hi | hi <;>
        rcases ha ((σ : ι → ι)^[t] ((σ.symm : ι → ι)^[n] j)) with hj | hj <;>
        simp_all
    have hw := profileWord_eq_of_entries (σ : ι → ι) a hentries
    have hi : ScaledWord d
        (profileWord (σ : ι → ι) a n ((σ.symm : ι → ι)^[n] i))
        (y ((σ.symm : ι → ι)^[n] i)) (y i) := by
      simpa only [perm_iterate_inverse] using
        scaledWord_profileWord (σ : ι → ι) a y d hedge n ((σ.symm : ι → ι)^[n] i)
    have hj : ScaledWord d
        (profileWord (σ : ι → ι) a n ((σ.symm : ι → ι)^[n] j))
        (y ((σ.symm : ι → ι)^[n] j)) (y j) := by
      simpa only [perm_iterate_inverse] using
        scaledWord_profileWord (σ : ι → ι) a y d hedge n ((σ.symm : ι → ι)^[n] j)
    rw [hw] at hi
    have hm := scaledWord_end_modEq hi hj
    have hm' : y i ≡ y j [MOD 3 ^ n] := by
      simpa only [profileWord_length] using hm
    exact hy (hm'.eq_of_lt_of_lt ((hbound i).trans_lt hbig) ((hbound j).trans_lt hbig))
  have hc := Fintype.card_le_of_injective (pastCode σ a n) hinj
  simpa using hc

noncomputable def alphabetExponent : ℝ := Real.log 3 / Real.log 2

theorem alphabetExponent_pos : 0 < alphabetExponent := by
  unfold alphabetExponent
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem two_rpow_alphabetExponent : (2 : ℝ) ^ alphabetExponent = 3 := by
  apply (Real.mul_log_eq_log_iff (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3)).mp
  unfold alphabetExponent
  exact div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

theorem nat_pow_rpow_alphabetExponent (n : ℕ) :
    ((2 : ℝ) ^ n) ^ alphabetExponent = (3 : ℝ) ^ n := by
  calc
    ((2 : ℝ) ^ n) ^ alphabetExponent = ((2 : ℝ) ^ (n : ℝ)) ^ alphabetExponent := by
      rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((n : ℝ) * alphabetExponent) :=
      (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (alphabetExponent * (n : ℝ)) := by congr 1; ring
    _ = ((2 : ℝ) ^ alphabetExponent) ^ (n : ℝ) := Real.rpow_mul (by norm_num) _ _
    _ = (3 : ℝ) ^ n := by rw [two_rpow_alphabetExponent, Real.rpow_natCast]

theorem height_bound_of_counts {k Y : ℕ} (hY : 0 < Y)
    (hcount : ∀ n, Y < 3 ^ n → k ≤ 2 ^ n) :
    ((k : ℝ) / 2) ^ alphabetExponent ≤ Y := by
  let n := Nat.log 3 Y
  have htop : Y < 3 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide) Y
  have hk := hcount (n + 1) htop
  have hk' : k ≤ 2 * 2 ^ n := by simpa [pow_succ, Nat.mul_comm] using hk
  have hkr : (k : ℝ) ≤ 2 * (2 : ℝ) ^ n := by exact_mod_cast hk'
  have hhalf : (k : ℝ) / 2 ≤ (2 : ℝ) ^ n := by linarith
  have hlow : 3 ^ n ≤ Y := Nat.pow_log_le_self 3 hY.ne'
  calc
    ((k : ℝ) / 2) ^ alphabetExponent ≤ ((2 : ℝ) ^ n) ^ alphabetExponent :=
      Real.rpow_le_rpow (by positivity) hhalf alphabetExponent_pos.le
    _ = (3 : ℝ) ^ n := nat_pow_rpow_alphabetExponent n
    _ ≤ Y := by exact_mod_cast hlow

theorem binary_cycle_height_bound {ι : Type} [Fintype ι]
    (σ : Equiv.Perm ι) (a y : ι → ℕ) (d Y : ℕ)
    (ha : ∀ i, a i = 1 ∨ a i = 2)
    (hedge : ∀ i, 2 ^ a i * y (σ i) = 3 * y i + d)
    (hy : Function.Injective y) (hbound : ∀ i, y i ≤ Y) (hY : 0 < Y) :
    ((Fintype.card ι : ℝ) / 2) ^ alphabetExponent ≤ Y := by
  apply height_bound_of_counts hY
  intro n hn
  exact card_le_two_pow σ a y d Y ha hedge hy hbound n hn

#print axioms scaledWord_end_modEq
#print axioms card_le_two_pow
#print axioms height_bound_of_counts
#print axioms binary_cycle_height_bound

end CollatzConjecture.BinaryAlphabet
