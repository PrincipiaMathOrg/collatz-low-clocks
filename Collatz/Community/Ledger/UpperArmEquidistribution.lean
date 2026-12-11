import Mathlib
import Collatz.Community.Ledger.DropRunLemma
import Collatz.Community.Ledger.DropBlockMajorant
import Collatz.Community.Ledger.DropFourierBound
import Collatz.Community.Ledger.RidoutDepthBound

/-!
# Upper-arm 2-adic equidistribution (U_N), conditional only on Ridout's theorem

**What this is.** A new 2-adic equidistribution theorem for the shortcut map
`T n = n/2` (n even), `(3n+1)/2` (n odd), from the drop route (Principia findings
n-da854fcc76, `uN1/PROOF.md`). Its only hypothesis is `RidoutStatement`, which is Ridout's theorem
(1958) stated verbatim as the type of `Rat.finite_setOf_ridout` in rwst/Subspace-Theorems, where it
is formally proved. A port of that repository discharges the hypothesis. No abc and no Baker bound
is used.

**What it is not.** This is a density statement about the endpoints `T^L n` over a set of starts.
It is not a link of the Collatz chain and says nothing about individual orbits.

**The set (PROOF.md §0).** `S0 L` (`S⁰_L`) is the set of `n` with `2^{L-1} ≤ n < 2^L`,
`n ≡ 39 (mod 576)`, and the strict ballot `2^a < 3^{c_a(n)}` for every `1 ≤ a ≤ L`, where
`c_a(n) = oddCount a n` counts the odd steps among the first `a` steps of `T` from `n`.

**Results.**
* `upperArm_equidistribution` (★): for every `N` and `ε > 0` there is `L₀` such that for all
  `L ≥ L₀`, all `1 ≤ μ ≤ N` and all odd `ξ`,
  `‖Σ_{n ∈ S⁰_L} e(ξ · (T^L n mod 2^μ) / 2^μ)‖ ≤ ε · |S⁰_L|`.
* `upperArm_residue_counts` (U_N): for all large `L`, every residue class `r mod 2^N` holds
  `(1 + O(ε)) |S⁰_L| / 2^N` of the endpoints `T^L n`, `n ∈ S⁰_L`.

**Proof (assembly of landed ledger files).**
1. Words to integers (§0, §1.1): `parVec` (parity word), the 2-adic point `xpt` of
   `DropBlockMajorant`, and two inductions (`parVec_of_xpt`, `dvd_sub_xpt_parVec`) give the
   bijection `sum_S0` between `S⁰_L` and the words of `V_L = DropRunLemma.VL L` with
   `n_v ≥ 2^{L-1}`, `n_v ≡ 3 (mod 9)`, and the endpoint congruence of `DropEndpointResidue`.
2. Counting (§2, weak constants): `|V_L| ≤ 2^25 |S⁰_L|` (`card_comp_le_S0`), doubling under
   `111`/`110` (`pow_mul_card_comp_le`), and the edge words (`card_edge_interval`).
3. White blocks (§§5–7): `white_tendsto_VL_gen` (DropRunLemma's bridge for every `μ`, at level
   `9 + μ`) and `white_of_whiteP` (the run-lemma whiteness implies the majorant's whiteness).
   With `DropBlockMajorant.norm_filter_sum_le_pow` this gives `eventually_majorant`.
4. `DropFourierBound.norm_D_le` with `h = 3(a+1)`, then `H`, then `L₀`, in the paper's order.
-/

set_option autoImplicit false

namespace Collatz.UpperArmEquidistribution

open Finset CollatzConjecture CollatzConjecture.DropEndpointResidue

/-! ### 1. Parity words and the truncated 2-adic point -/

/-- The parity word of `n`: the parities of `n, T n, …, T^{L-1} n` (`true` = odd). -/
def parVec : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, n => decide (n % 2 = 1) :: parVec L (shortcutStep n)

theorem parVec_length : ∀ L n, (parVec L n).length = L
  | 0, _ => rfl
  | L + 1, n => by simp [parVec, parVec_length L]

theorem parVec_take : ∀ a L n, a ≤ L → (parVec L n).take a = parVec a n
  | 0, _, _, _ => by simp [parVec]
  | a + 1, 0, _, h => by omega
  | a + 1, L + 1, n, h => by
      simp only [parVec, List.take_succ_cons, parVec_take a L _ (by omega)]

theorem oddCount_eq_count : ∀ L n, oddCount L n = (parVec L n).count true
  | 0, _ => rfl
  | L + 1, n => by
      rw [oddCount, parVec, List.count_cons, ← oddCount_eq_count L]
      by_cases h : n % 2 = 1
      · have : ¬ Even n := by rw [Nat.even_iff]; omega
        simp [h, this]; omega
      · have : Even n := by rw [Nat.even_iff]; omega
        simp [h, this]

theorem oddCount_eq_take (a L n : ℕ) (h : a ≤ L) :
    oddCount a n = ((parVec L n).take a).count true := by
  rw [oddCount_eq_count, parVec_take a L n h]

section xpt
open CollatzConjecture.DropBlockMajorant

theorem xg_rho_succ_t (u : ℤ) : ∀ (w : List Bool) (t c : ℕ),
    xg (rho u) (t + 1) c w = 2 * xg (rho u) t c w
  | [], _, _ => by simp [xg]
  | false :: w, t, c => by simp only [xg]; exact xg_rho_succ_t u w (t + 1) c
  | true :: w, t, c => by
      simp only [xg]; rw [xg_rho_succ_t u w (t + 1) (c + 1)]; simp only [rho]; ring

theorem xg_rho_succ_c (u : ℤ) : ∀ (w : List Bool) (t c : ℕ),
    xg (rho u) t (c + 1) w = u * xg (rho u) t c w
  | [], _, _ => by simp [xg]
  | false :: w, t, c => by simp only [xg]; exact xg_rho_succ_c u w (t + 1) c
  | true :: w, t, c => by
      simp only [xg]; rw [xg_rho_succ_c u w (t + 1) (c + 1)]; simp only [rho]; ring

theorem xpt_false (u : ℤ) (w : List Bool) : xpt u (false :: w) = 2 * xpt u w := by
  simp only [xpt, xg]; exact xg_rho_succ_t u w 0 0

theorem xpt_true (u : ℤ) (w : List Bool) : xpt u (true :: w) = -u + 2 * u * xpt u w := by
  simp only [xpt, xg]
  rw [xg_rho_succ_t, xg_rho_succ_c]; simp only [rho]; ring

theorem two_pow_dvd_of_succ {P : ℕ} {a : ℤ} (h : (2 : ℤ) ^ (P + 1) ∣ a) : (2 : ℤ) ^ P ∣ a :=
  (pow_dvd_pow 2 (Nat.le_succ P)).trans h

theorem dvd_of_two_mul {P : ℕ} {a : ℤ} (h : (2 : ℤ) ^ (P + 1) ∣ 2 * a) : (2 : ℤ) ^ P ∣ a := by
  rw [pow_succ'] at h
  exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h

theorem step_odd_cast {m : ℕ} (h : m % 2 = 1) : 2 * (shortcutStep m : ℤ) = 3 * m + 1 := by
  have he : ¬ Even m := by rw [Nat.even_iff]; omega
  simp only [shortcutStep, he, ite_false]
  have : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
  exact_mod_cast this

theorem step_even_cast {m : ℕ} (h : m % 2 = 0) : 2 * (shortcutStep m : ℤ) = m := by
  have he : Even m := by rw [Nat.even_iff]; omega
  simp only [shortcutStep, he, ite_true]
  have : 2 * (m / 2) = m := by omega
  exact_mod_cast this

/-- **Forward.** If `m ≡ x(v) (mod 2^P)` with `|v| ≤ P` and `3u ≡ 1 (mod 2^P)`, then the parity word
of `m` is `v` and `2^{P-|v|} ∣ T^{|v|} m`. -/
theorem parVec_of_xpt (u : ℤ) : ∀ (v : List Bool) (P m : ℕ), v.length ≤ P →
    (2 : ℤ) ^ P ∣ 3 * u - 1 → (2 : ℤ) ^ P ∣ (m : ℤ) - xpt u v →
    parVec v.length m = v ∧ (2 : ℤ) ^ (P - v.length) ∣ ((shortcutStep^[v.length] m : ℕ) : ℤ)
  | [], P, m, _, _, hm => by simpa [parVec, xpt, xg] using hm
  | b :: w, P, m, hl, hu, hm => by
      obtain ⟨P, rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by simp at hl; omega⟩
      have hl' : w.length ≤ P := by simp at hl; omega
      have hu' := two_pow_dvd_of_succ hu
      have h2 : (2 : ℤ) ∣ 2 ^ (P + 1) := dvd_pow_self 2 (by omega)
      cases b with
      | false =>
        rw [xpt_false] at hm
        have hpar : m % 2 = 0 := by
          have := h2.trans hm
          omega
        have hs := step_even_cast hpar
        have hT : (2 : ℤ) ^ P ∣ (shortcutStep m : ℤ) - xpt u w := by
          apply dvd_of_two_mul; rw [mul_sub, hs]; exact hm
        obtain ⟨ih1, ih2⟩ := parVec_of_xpt u w P (shortcutStep m) hl' hu' hT
        refine ⟨?_, ?_⟩
        · simp [parVec, hpar, ih1]
        · simp only [List.length_cons, Function.iterate_succ_apply]
          rw [show P + 1 - (w.length + 1) = P - w.length by omega]; exact ih2
      | true =>
        rw [xpt_true] at hm
        have hodd : u % 2 = 1 := by have := h2.trans hu; omega
        have hpar : m % 2 = 1 := by
          have h3 := h2.trans hm
          obtain ⟨k, hk⟩ := h3
          have hk' : (m : ℤ) + u - 2 * (u * xpt u w) = 2 * k := by rw [← hk]; ring
          generalize u * xpt u w = Y at hk'
          omega
        have hs := step_odd_cast hpar
        have hT : (2 : ℤ) ^ P ∣ (shortcutStep m : ℤ) - xpt u w := by
          apply dvd_of_two_mul
          have e : 2 * ((shortcutStep m : ℤ) - xpt u w) =
              3 * ((m : ℤ) - (-u + 2 * u * xpt u w)) - (3 * u - 1) * (1 - 2 * xpt u w) := by
            rw [mul_sub, hs]; ring
          rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hm 3) (dvd_mul_of_dvd_left hu _)
        obtain ⟨ih1, ih2⟩ := parVec_of_xpt u w P (shortcutStep m) hl' hu' hT
        refine ⟨?_, ?_⟩
        · simp [parVec, hpar, ih1]
        · simp only [List.length_cons, Function.iterate_succ_apply]
          rw [show P + 1 - (w.length + 1) = P - w.length by omega]; exact ih2

/-- **Backward.** Every `n` is congruent mod `2^L` to the 2-adic point of its own parity word. -/
theorem dvd_sub_xpt_parVec (u : ℤ) : ∀ (L n : ℕ), (2 : ℤ) ^ L ∣ 3 * u - 1 →
    (2 : ℤ) ^ L ∣ (n : ℤ) - xpt u (parVec L n)
  | 0, _, _ => by simp
  | L + 1, n, hu => by
      have ih := dvd_sub_xpt_parVec u L (shortcutStep n) (two_pow_dvd_of_succ hu)
      by_cases hpar : n % 2 = 1
      · simp only [parVec, hpar, decide_true]
        rw [xpt_true]
        have hs := step_odd_cast hpar
        have e : (n : ℤ) - (-u + 2 * u * xpt u (parVec L (shortcutStep n))) =
            u * (2 * ((shortcutStep n : ℤ) - xpt u (parVec L (shortcutStep n)))) -
              (3 * u - 1) * n := by
          rw [mul_sub (2 : ℤ), hs]; ring
        rw [e]
        refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left hu _)
        rw [pow_succ']; exact mul_dvd_mul_left 2 ih
      · have hpar0 : n % 2 = 0 := by omega
        simp only [parVec, hpar, decide_false]
        rw [xpt_false]
        have hs := step_even_cast hpar0
        have e : (n : ℤ) - 2 * xpt u (parVec L (shortcutStep n)) =
            2 * ((shortcutStep n : ℤ) - xpt u (parVec L (shortcutStep n))) := by
          rw [mul_sub, hs]
        rw [e, pow_succ']; exact mul_dvd_mul_left 2 ih

end xpt

/-! ### 2. The set `S⁰_L` and its parametrization by the words of `V_L` -/

section words
open CollatzConjecture.DropBlockMajorant CollatzConjecture.BallotFreeBlockCount
open Collatz.DropRunLemma (pre VL)

/-- **The set `S⁰_L`** of `uN1/PROOF.md` §0: `n ∈ [2^{L-1}, 2^L)`, `n ≡ 39 (mod 576)`, and the strict
ballot `3^{c_a(n)} > 2^a` for every `1 ≤ a ≤ L`, where `c_a(n) = oddCount a n` is the number of odd
steps among the first `a` shortcut steps `T` from `n`. -/
def S0 (L : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (L - 1)) (2 ^ L)).filter
    (fun n => n % 576 = 39 ∧ ∀ a ∈ Finset.Icc 1 L, 2 ^ a < 3 ^ oddCount a n)

/-- An inverse of `3` modulo `2^P`. -/
def u3 (P : ℕ) : ℤ := (((3 : ZMod (2 ^ P))⁻¹).val : ℤ)

theorem u3_spec (P : ℕ) : (2 : ℤ) ^ P ∣ 3 * u3 P - 1 := by
  haveI : NeZero (2 ^ P) := ⟨by positivity⟩
  have hc : Nat.Coprime 3 (2 ^ P) := Nat.Coprime.pow_right _ (by norm_num)
  have h1 := ZMod.coe_mul_inv_eq_one (n := 2 ^ P) 3 hc
  have h0 : (((3 * u3 P - 1 : ℤ)) : ZMod (2 ^ P)) = 0 := by
    simp only [u3]; push_cast; rw [ZMod.natCast_zmod_val]
    push_cast at h1; rw [h1, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  exact_mod_cast this

theorem u3_spec_le {Q P : ℕ} (h : Q ≤ P) : (2 : ℤ) ^ Q ∣ 3 * u3 P - 1 :=
  (pow_dvd_pow 2 h).trans (u3_spec P)

/-- The truncated 2-adic point `x(v) mod 2^P`, as a natural number. -/
def ptX (P : ℕ) (v : List Bool) : ℕ := (xpt (u3 P) v % 2 ^ P).toNat

theorem ptX_cast (P : ℕ) (v : List Bool) : (ptX P v : ℤ) = xpt (u3 P) v % 2 ^ P := by
  unfold ptX; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem ptX_dvd (P : ℕ) (v : List Bool) : (2 : ℤ) ^ P ∣ (ptX P v : ℤ) - xpt (u3 P) v := by
  rw [ptX_cast, Int.emod_def]; exact ⟨-(xpt (u3 P) v / 2 ^ P), by ring⟩

theorem ptX_lt (P : ℕ) (v : List Bool) : ptX P v < 2 ^ P := by
  have h := Int.emod_lt_of_pos (xpt (u3 P) v) (by positivity : (0 : ℤ) < 2 ^ P)
  rw [← ptX_cast] at h; exact_mod_cast h

/-- `n_v`: the start in `[0, 2^L)` with parity word `v`. -/
def nOf (L μ : ℕ) (v : List Bool) : ℕ := ptX (L + μ) v % 2 ^ L

theorem nOf_dvd (L μ : ℕ) (v : List Bool) : (2 : ℤ) ^ L ∣ (nOf L μ v : ℤ) - xpt (u3 (L + μ)) v := by
  have h1 : (2 : ℤ) ^ L ∣ (nOf L μ v : ℤ) - ptX (L + μ) v := by
    unfold nOf; push_cast; rw [Int.emod_def]; exact ⟨-((ptX (L + μ) v : ℤ) / 2 ^ L), by ring⟩
  have h2 := (pow_dvd_pow 2 (Nat.le_add_right L μ)).trans (ptX_dvd (L + μ) v)
  have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this

theorem parVec_ptX (L μ : ℕ) (v : List Bool) (hv : v.length = L) :
    parVec L (ptX (L + μ) v) = v ∧ 2 ^ μ ∣ shortcutStep^[L] (ptX (L + μ) v) := by
  obtain ⟨h1, h2⟩ := parVec_of_xpt (u3 (L + μ)) v (L + μ) (ptX (L + μ) v) (by omega)
    (u3_spec _) (ptX_dvd _ _)
  rw [hv, show L + μ - L = μ by omega] at h2
  rw [hv] at h1
  exact ⟨h1, by exact_mod_cast h2⟩

theorem parVec_nOf (L μ : ℕ) (v : List Bool) (hv : v.length = L) : parVec L (nOf L μ v) = v := by
  have := (parVec_of_xpt (u3 (L + μ)) v L (nOf L μ v) (by omega) (u3_spec_le (by omega))
    (nOf_dvd L μ v)).1
  rwa [hv] at this

theorem nOf_lt (L μ : ℕ) (v : List Bool) : nOf L μ v < 2 ^ L := Nat.mod_lt _ (by positivity)

theorem eq_of_dvd_of_lt {a b M : ℕ} (hd : (M : ℤ) ∣ (a : ℤ) - b) (c : ℕ) (ha1 : c ≤ a)
    (ha2 : a < c + M) (hb1 : c ≤ b) (hb2 : b < c + M) : a = b := by
  have h := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> push_cast <;> omega)
  omega

theorem nOf_parVec (L μ n : ℕ) (hn : n < 2 ^ L) : nOf L μ (parVec L n) = n := by
  have h1 := nOf_dvd L μ (parVec L n)
  have h2 := dvd_sub_xpt_parVec (u3 (L + μ)) L n (u3_spec_le (by omega))
  have h3 := dvd_sub h1 h2
  rw [sub_sub_sub_cancel_right] at h3
  exact eq_of_dvd_of_lt (M := 2 ^ L) (by exact_mod_cast h3) 0 (by omega)
    (by simpa using nOf_lt L μ _) (by omega) (by simpa using hn)

theorem xpt43_pre : xpt 43 pre = -4759292761 := by
  norm_num [xpt, xg, rho, pre]

theorem parVec6_iff (n : ℕ) : parVec 6 n = pre ↔ n % 64 = 39 := by
  constructor
  · intro h
    have := dvd_sub_xpt_parVec 43 6 n (by norm_num)
    rw [h, xpt43_pre] at this
    omega
  · intro h
    exact (parVec_of_xpt 43 pre 6 n (by decide) (by norm_num)
      (by rw [xpt43_pre]; omega)).1

theorem pre_length : pre.length = 6 := rfl
theorem pre_count : pre.count true = 5 := rfl

/-- The strict ballot of `pre ++ w` at every time `1 ≤ a ≤ 6 + r`, for `w ∈ comp r 6 5`. -/
theorem ballot_pre {r : ℕ} {w : List Bool} (hw : w ∈ comp r 6 5) (a : ℕ) (ha1 : 1 ≤ a)
    (ha2 : a ≤ r + 6) : 2 ^ a < 3 ^ ((pre ++ w).take a).count true := by
  rw [List.take_append]
  by_cases h6 : a ≤ 6
  · rw [show a - pre.length = 0 by rw [pre_length]; omega, List.take_zero, List.append_nil]
    interval_cases a <;> decide
  · rw [List.take_of_length_le (by rw [pre_length]; omega), List.count_append, pre_count,
      pre_length]
    obtain ⟨-, hb⟩ := mem_comp_iff.mp hw
    have := hb (a - 6) (by omega)
    rwa [show 6 + (a - 6) = a by omega] at this

theorem length_of_mem_VL {L : ℕ} (hL : 6 ≤ L) {v : List Bool} (hv : v ∈ VL L) : v.length = L := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  rw [List.length_append, pre_length, (mem_comp.mp hw).1]; omega

/-- The filter of `V_L` that parametrizes `S⁰_L`. -/
def VS (L μ : ℕ) : Finset (List Bool) :=
  (VL L).filter (fun v => 2 ^ (L - 1) ≤ ptX (L + μ) v % 2 ^ L ∧ ptX (L + μ) v % 2 ^ L % 9 = 3)

theorem nOf_mem_S0 {L μ : ℕ} (hL : 6 ≤ L) {v : List Bool} (hv : v ∈ VS L μ) : nOf L μ v ∈ S0 L := by
  obtain ⟨hvV, h1, h9⟩ := Finset.mem_filter.mp hv
  have hlen := length_of_mem_VL hL hvV
  have hpv := parVec_nOf L μ v hlen
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvV
  have h64 : nOf L μ (pre ++ w) % 64 = 39 := by
    rw [← parVec6_iff, ← parVec_take 6 L _ hL, hpv, List.take_left' pre_length]
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, nOf_lt _ _ _⟩, ?_, ?_⟩
  · unfold nOf at h64 ⊢; omega
  · intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    rw [oddCount_eq_take a L _ ha2, hpv]
    exact ballot_pre hw a ha1 (by omega)

theorem parVec_mem_VS {L μ n : ℕ} (hL : 6 ≤ L) (hn : n ∈ S0 L) : parVec L n ∈ VS L μ := by
  obtain ⟨hI, h576, hb⟩ := Finset.mem_filter.mp hn
  obtain ⟨hI1, hI2⟩ := Finset.mem_Ico.mp hI
  have hnn := nOf_parVec L μ n hI2
  have h6 : (parVec L n).take 6 = pre := by
    rw [parVec_take 6 L n hL, parVec6_iff]; omega
  have hsplit : parVec L n = pre ++ (parVec L n).drop 6 := by
    conv_lhs => rw [← List.take_append_drop 6 (parVec L n)]
    rw [h6]
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨(parVec L n).drop 6, mem_comp_iff.mpr ⟨?_, ?_⟩, hsplit.symm⟩
    · rw [List.length_drop, parVec_length]
    · intro j hj
      have := hb (6 + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [oddCount_eq_take _ L n (by omega)] at this
      conv at this => rhs; rw [hsplit]
      rwa [show 6 + j = pre.length + j from rfl, List.take_append, List.take_of_length_le
        (by rw [pre_length]; omega), List.count_append, pre_count,
        show pre.length + j - pre.length = j by rw [pre_length]; omega] at this
  · change 2 ^ (L - 1) ≤ nOf L μ (parVec L n) ∧ nOf L μ (parVec L n) % 9 = 3
    rw [hnn]; constructor <;> omega

/-- **Parametrization.** Sums over `S⁰_L` are sums over the words `v ∈ V_L` with
`n_v ≥ 2^{L-1}` and `n_v ≡ 3 (mod 9)`, at `n_v = x(v) mod 2^L`. -/
theorem sum_S0 {β : Type*} [AddCommMonoid β] (L μ : ℕ) (hL : 6 ≤ L) (f : ℕ → β) :
    ∑ n ∈ S0 L, f n = ∑ v ∈ VS L μ, f (nOf L μ v) := by
  refine Finset.sum_nbij' (parVec L) (nOf L μ) (fun n hn => parVec_mem_VS hL hn)
    (fun v hv => nOf_mem_S0 hL hv) (fun n hn => ?_) (fun v hv => ?_) (fun n hn => ?_)
  · exact nOf_parVec L μ n (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
  · exact parVec_nOf L μ v (length_of_mem_VL hL (Finset.mem_filter.mp hv).1)
  · rw [nOf_parVec L μ n (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2]

end words

/-! ### 3. Counting: `|V_L| ≤ 2^25 |S⁰_L|`, doubling, and the edge words -/

section counting
open CollatzConjecture.DropBlockMajorant CollatzConjecture.BallotFreeBlockCount
open Collatz.DropRunLemma (pre VL)

theorem final_ballot {r t c : ℕ} {w : List Bool} (hw : w ∈ comp r t c) :
    2 ^ (t + r) < 3 ^ (c + w.count true) := by
  obtain ⟨hl, hb⟩ := mem_comp_iff.mp hw
  have := hb r le_rfl
  rwa [List.take_of_length_le (by omega)] at this

theorem two_le_card_comp_three {t c : ℕ} (h : 2 ^ t < 3 ^ c) : 2 ≤ (comp 3 t c).card := by
  have hsub : ({[true, true, true], [true, true, false]} : Finset (List Bool)) ⊆ comp 3 t c := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_comp.mpr ⟨rfl, good_111 h⟩
    · refine mem_comp.mpr ⟨rfl, ?_⟩
      simp only [good, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h, lt_step h 1, lt_step h 2, lt_shift3 h⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair (by decide)] at this

/-- **Doubling.** Appending `111` or `110` keeps the ballot: `2^a · |comp r| ≤ |comp (r + 3a)|`. -/
theorem pow_mul_card_comp_le (r t c : ℕ) : ∀ a : ℕ,
    2 ^ a * (comp r t c).card ≤ (comp (r + 3 * a) t c).card
  | 0 => by simp
  | a + 1 => by
      have ih := pow_mul_card_comp_le r t c a
      have h3 : 2 * (comp (r + 3 * a) t c).card ≤ (comp (r + 3 * a + 3) t c).card := by
        rw [card_comp_add (r + 3 * a) 3 t c]
        calc 2 * (comp (r + 3 * a) t c).card = ∑ _u ∈ comp (r + 3 * a) t c, 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun u hu => two_le_card_comp_three (final_ballot hu)
      rw [show r + 3 * (a + 1) = r + 3 * a + 3 by ring, pow_succ]
      nlinarith

theorem card_comp_le_mul (k m t c : ℕ) : (comp (k + m) t c).card ≤ 2 ^ m * (comp k t c).card := by
  rw [card_comp_add, Finset.card_eq_sum_ones, Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => by simpa using card_comp_le m _ _

theorem two_pow_mod_nine (k : ℕ) :
    2 ^ k % 9 = 1 ∨ 2 ^ k % 9 = 2 ∨ 2 ^ k % 9 = 4 ∨ 2 ^ k % 9 = 8 ∨ 2 ^ k % 9 = 7 ∨
      2 ^ k % 9 = 5 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem exists_mod9 (a k : ℕ) : ∃ t, t < 9 ∧ (a + 2 ^ k * (128 + t)) % 9 = 3 := by
  have key : ∀ a' < 9, ∀ b' < 9, (b' = 1 ∨ b' = 2 ∨ b' = 4 ∨ b' = 8 ∨ b' = 7 ∨ b' = 5) →
      ∃ t < 9, (a' + b' * (128 + t)) % 9 = 3 := by decide
  obtain ⟨t, ht, h⟩ := key (a % 9) (Nat.mod_lt _ (by norm_num)) (2 ^ k % 9)
    (Nat.mod_lt _ (by norm_num)) (two_pow_mod_nine k)
  refine ⟨t, ht, ?_⟩
  rw [Nat.add_mod, Nat.mul_mod]; rw [Nat.add_mod, Nat.mul_mod] at h
  simpa using h

/-- The word `pre ++ w ++ 1^17`. -/
def Uw (w : List Bool) : List Bool := pre ++ (w ++ List.replicate 17 true)

theorem w17_mem {L : ℕ} (hL : 31 ≤ L) {w : List Bool} (hw : w ∈ comp (L - 31) 6 5) :
    w ++ List.replicate 17 true ∈ comp (L - 14) 6 5 := by
  obtain ⟨hl, hg⟩ := mem_comp.mp hw
  refine mem_comp.mpr ⟨by simp [hl]; omega, (good_append _ _ _ _).mpr ⟨hg, good_ones _ _ _ ?_⟩⟩
  have := final_ballot hw; rwa [hl]

/-- The start attached to `w`: `n = x(pre w 1^17) mod 2^{L-8} + 2^{L-8}(128 + t)`. -/
noncomputable def tW (L : ℕ) (w : List Bool) : ℕ :=
  Classical.choose (exists_mod9 (ptX (L - 8) (Uw w)) (L - 8))

noncomputable def nW (L : ℕ) (w : List Bool) : ℕ := ptX (L - 8) (Uw w) + 2 ^ (L - 8) * (128 + tW L w)

theorem parVec_nW {L : ℕ} (hL : 31 ≤ L) {w : List Bool} (hw : w ∈ comp (L - 31) 6 5) :
    parVec (L - 8) (nW L w) = Uw w := by
  have hlen : (Uw w).length = L - 8 := by
    simp [Uw, (mem_comp.mp hw).1, pre_length]; omega
  have := (parVec_of_xpt (u3 (L - 8)) (Uw w) (L - 8) (nW L w) (by omega) (u3_spec _) ?_).1
  · rwa [hlen] at this
  · unfold nW; push_cast
    have := ptX_dvd (L - 8) (Uw w)
    rw [show ∀ a b x : ℤ, a + b - x = (a - x) + b from fun _ _ _ => by ring]
    exact dvd_add this (dvd_mul_right _ _)

theorem nW_mem_S0 {L : ℕ} (hL : 31 ≤ L) {w : List Bool} (hw : w ∈ comp (L - 31) 6 5) :
    nW L w ∈ S0 L := by
  have hpv := parVec_nW hL hw
  obtain ⟨ht, h9⟩ : tW L w < 9 ∧ (ptX (L - 8) (Uw w) + 2 ^ (L - 8) * (128 + tW L w)) % 9 = 3 := Classical.choose_spec (exists_mod9 (ptX (L - 8) (Uw w)) (L - 8))
  have hlt := ptX_lt (L - 8) (Uw w)
  have hP1 : 2 ^ (L - 1) = 2 ^ (L - 8) * 128 := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_add]; congr 1; omega
  have hP2 : 2 ^ L = 2 ^ (L - 8) * 256 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]; congr 1; omega
  have h64 : nW L w % 64 = 39 := by
    rw [← parVec6_iff, ← parVec_take 6 (L - 8) _ (by omega), hpv, Uw, List.take_left' pre_length]
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold nW; rw [hP1]; nlinarith
  · unfold nW; rw [hP2]
    have : 2 ^ (L - 8) * (128 + tW L w) ≤ 2 ^ (L - 8) * 255 := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h9' : nW L w % 9 = 3 := h9
    omega
  · intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    by_cases haL : a ≤ L - 8
    · rw [oddCount_eq_take a (L - 8) _ haL, hpv, Uw]
      exact ballot_pre (w17_mem hL hw) a ha1 (by omega)
    · have hmono : oddCount (L - 8) (nW L w) ≤ oddCount a (nW L w) := by
        rw [oddCount_eq_take (L - 8) a _ (by omega), oddCount_eq_count]
        exact (List.take_sublist _ _).count_le _
      rw [oddCount_eq_count, hpv] at hmono
      have hc : (Uw w).count true = 22 + w.count true := by
        simp [Uw, List.count_append, pre_count, List.count_replicate]; omega
      rw [hc] at hmono
      have hfb := final_ballot hw
      rw [show 6 + (L - 31) = L - 25 by omega] at hfb
      calc 2 ^ a ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) ha2
        _ = 2 ^ (L - 25) * 2 ^ 25 := by rw [← pow_add]; congr 1; omega
        _ < 3 ^ (5 + w.count true) * 3 ^ 17 := by
            apply Nat.mul_lt_mul_of_lt_of_le hfb (by norm_num) (by positivity)
        _ = 3 ^ (22 + w.count true) := by rw [← pow_add]; congr 1; omega
        _ ≤ 3 ^ oddCount a (nW L w) := Nat.pow_le_pow_right (by norm_num) hmono

/-- **Denominator (PROOF.md §2.2, weak form).** `|V_L| ≤ 2^25 · |S⁰_L|` for `L ≥ 31`. -/
theorem card_comp_le_S0 {L : ℕ} (hL : 31 ≤ L) : (comp (L - 6) 6 5).card ≤ 2 ^ 25 * (S0 L).card := by
  have h1 : (comp (L - 31) 6 5).card ≤ (S0 L).card := by
    refine Finset.card_le_card_of_injOn (nW L) (fun w hw => nW_mem_S0 hL hw) ?_
    intro w hw w' hw' h
    have e := parVec_nW hL hw
    rw [h, parVec_nW hL hw'] at e
    simp only [Uw] at e
    exact (List.append_cancel_right (List.append_cancel_left e)).symm
  have h2 := card_comp_le_mul (L - 31) 25 6 5
  rw [show L - 31 + 25 = L - 6 by omega] at h2
  calc _ ≤ 2 ^ 25 * (comp (L - 31) 6 5).card := h2
    _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- **Edge words.** At most `|comp (L-6-h) 6 5|` words of `V_L` have `n_v` in an interval of
length `2^{L-h}`. -/
theorem card_edge_interval {L μ h : ℕ} (hLh : h + 6 ≤ L) (c : ℕ) :
    ((VL L).filter (fun v => c ≤ nOf L μ v ∧ nOf L μ v < c + 2 ^ (L - h))).card ≤
      (comp (L - 6 - h) 6 5).card := by
  refine Finset.card_le_card_of_injOn (fun v => (v.drop 6).take (L - 6 - h)) ?_ ?_
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
    simp only [List.drop_left' pre_length]
    obtain ⟨hl, hb⟩ := mem_comp_iff.mp hw
    refine mem_comp_iff.mpr ⟨by simp [hl] <;> omega, fun j hj => ?_⟩
    rw [List.take_take, show min j (L - 6 - h) = j by omega]
    exact hb j (by omega)
  · intro v hv v' hv' he
    obtain ⟨hvV, hc1, hc2⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvV', hc1', hc2'⟩ := Finset.mem_filter.mp hv'
    have hlen := length_of_mem_VL (by omega) hvV
    have hlen' := length_of_mem_VL (by omega) hvV'
    have htake : ∀ x : List Bool, x ∈ VL L →
        x.take (L - h) = pre ++ (x.drop 6).take (L - 6 - h) := by
      intro x hx
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
      rw [List.drop_left' pre_length, List.take_append, List.take_of_length_le (by
        rw [pre_length]; omega), pre_length, show L - h - 6 = L - 6 - h by omega]
    have hpv : parVec (L - h) (nOf L μ v) = parVec (L - h) (nOf L μ v') := by
      rw [← parVec_take (L - h) L (nOf L μ v) (by omega),
        ← parVec_take (L - h) L (nOf L μ v') (by omega), parVec_nOf L μ v hlen,
        parVec_nOf L μ v' hlen', htake v hvV, htake v' hvV']
      simp only at he; rw [he]
    have d1 := dvd_sub_xpt_parVec (u3 (L + μ)) (L - h) (nOf L μ v) (u3_spec_le (by omega))
    have d2 := dvd_sub_xpt_parVec (u3 (L + μ)) (L - h) (nOf L μ v') (u3_spec_le (by omega))
    rw [hpv] at d1
    have d3 := dvd_sub d1 d2
    rw [sub_sub_sub_cancel_right] at d3
    have heq := eq_of_dvd_of_lt (M := 2 ^ (L - h)) (by exact_mod_cast d3) c hc1 hc2 hc1' hc2'
    rw [← parVec_nOf L μ v hlen, ← parVec_nOf L μ v' hlen', heq]

end counting

/-! ### 4. White blocks: general `μ`, and the match with the majorant's whiteness -/

section white
open Filter CollatzConjecture.DropBlockMajorant CollatzConjecture.BallotFreeBlockCount
  Collatz.AbcChain Collatz.DropRunLemma

/-- `pathOf_atLevel` for every `μ`, at level `c₀ = 9 + μ` (DropRunLemma's version needs `μ ≤ 2`). -/
theorem pathOf_atLevel_gen (L μ : ℕ) (s : ℤ) (hs : Odd s) (v : List Bool) (hv : v ∈ VL L) :
    (pathOf L μ s hs v hv).AtLevel (9 + μ) L := by
  refine ⟨?_, ?_, ?_⟩
  · show eDepth L μ 0 ≤ L + (9 + μ)
    unfold eDepth; omega
  · show L ≤ 4 * nBlocks L + (9 + μ)
    unfold nBlocks; omega
  · intro j hj
    change j < nBlocks L at hj
    show mExp v j ≤ L + (9 + μ)
    obtain ⟨w, hl, -, rfl⟩ := mem_VL hv
    rw [mExp_eq]
    unfold nBlocks at hj
    have : (w.take (4 * j)).count true ≤ 4 * j :=
      le_trans List.count_le_length (by simp)
    omega

/-- `white_tendsto_VL` for every `μ`. -/
theorem white_tendsto_VL_gen (hDB : DBPrime) (s : ℤ) (hs : Odd s) (μ : ℕ) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
      ∀ L, ∀ v ∈ VL L, W L ≤ ((range (nBlocks L)).filter
          (fun j => whiteP L μ s j (v.take (6 + 4 * j)))).card := by
  obtain ⟨W, hW, hle⟩ := white_tendsto hDB s hs (9 + μ)
  refine ⟨W, hW, fun L v hv => ?_⟩
  have h := hle L (pathOf L μ s hs v hv) (pathOf_atLevel_gen L μ s hs v hv)
  exact h.trans_eq (pathOf_whiteCount L μ s hs v hv)

theorem abs_le_abs_of_dvd {M r x : ℤ} (hM : 0 < M) (h : M ∣ x - r) (hr : 2 * |r| ≤ M) :
    |r| ≤ |x| := by
  obtain ⟨k, hk⟩ := h
  by_cases hk0 : k = 0
  · subst hk0; have : x = r := by linarith
    rw [this]
  · have h1 : M ≤ |M * k| := by
      rw [abs_mul, abs_of_pos hM]
      have := Int.one_le_abs hk0
      nlinarith
    have h2 : |x - r| ≤ |x| + |r| := abs_sub _ _
    rw [hk] at h2
    linarith

/-- **White matching.** With `9z ≡ s` and `3u ≡ 1 (mod 2^{L+μ})`, a block that is white in the
sense of `DropRunLemma.whiteP` (`2^{e_j} ≤ 128 |r_j|`) is white in the sense of
`DropBlockMajorant.white` (swap phase at distance `≥ 1/128` from `ℤ`). -/
theorem white_of_whiteP (L μ : ℕ) (s : ℤ) (z : ℕ) (hz : (2 : ℤ) ^ (L + μ) ∣ 9 * z - s) (j : ℕ)
    (hj : j < nBlocks L) (q : List Bool) (hw : whiteP L μ s j q) :
    white (u3 (L + μ)) (L + μ) z 6 j q := by
  set c := q.count true
  set e := eDepth L μ j with he_def
  set u := u3 (L + μ)
  have hP : L + μ = (6 + 4 * j + 2) + e := by
    rw [he_def]; unfold eDepth; unfold nBlocks at hj; omega
  have hu : (2 : ℤ) ^ e ∣ 3 * u - 1 := u3_spec_le (by omega)
  have hz' : (2 : ℤ) ^ e ∣ 9 * z - s := (pow_dvd_pow 2 (by omega)).trans hz
  set r := resid s (c + 5) e
  set A : ℤ := (z : ℤ) * u ^ (c + 3)
  -- `A ≡ r (mod 2^e)`
  have hA : (2 : ℤ) ^ e ∣ A - r := by
    have h1 : (2 : ℤ) ^ e ∣ 3 ^ (c + 5) * (A - r) := by
      have hc := cong_resid s (c + 5) e
      have hpow : (3 * u - 1) ∣ (3 * u) ^ (c + 3) - 1 := by
        simpa using sub_dvd_pow_sub_pow (3 * u) 1 (c + 3)
      have e1 : 3 ^ (c + 5) * (A - r) = (9 * z - s) * (3 * u) ^ (c + 3) +
          s * ((3 * u) ^ (c + 3) - 1) - (3 ^ (c + 5) * r - s) := by
        simp only [A]; ring
      rw [e1]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hz' _) (dvd_mul_of_dvd_right (hu.trans hpow) _)) hc
    have hcop : IsCoprime ((2 : ℤ) ^ e) (3 ^ (c + 5)) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    exact hcop.dvd_of_dvd_mul_left h1
  have hr2 : 2 * |r| ≤ 2 ^ e := by
    obtain ⟨a1, a2⟩ := resid_mem s (c + 5) e
    rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hw' : (2 : ℤ) ^ e ≤ 128 * |r| := hw
  unfold white Far
  intro n
  set x : ℤ := A + n * 2 ^ e
  have hx : |r| ≤ |x| := abs_le_abs_of_dvd (by positivity)
    (by have : x - r = (A - r) + n * 2 ^ e := by ring
        rw [this]; exact dvd_add hA (dvd_mul_left _ _)) hr2
  have hxr : (2 : ℝ) ^ e ≤ 128 * |(x : ℝ)| := by
    have : (2 : ℤ) ^ e ≤ 128 * |x| := by linarith
    rw [← Int.cast_abs]; exact_mod_cast this
  have key : (z : ℝ) * ((rho u (6 + 4 * j + 2) (c + 2) : ℤ) : ℝ) / ((2 ^ (L + μ) : ℕ) : ℝ) - n =
      -(x : ℝ) / 2 ^ e := by
    simp only [rho, x, A]; rw [hP]; push_cast; rw [pow_add]; field_simp; ring
  rw [key, neg_div, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e),
    le_div_iff₀ (by positivity)]
  linarith

end white

/-! ### 5. The majorant at one frequency, for all large `L` -/

section majorant
open Filter CollatzConjecture.DropBlockMajorant CollatzConjecture.BallotFreeBlockCount
  Collatz.AbcChain Collatz.DropRunLemma CollatzConjecture.DropFourierWeight

theorem η_pos : 0 < CollatzConjecture.DropBlockMajorant.η := by
  unfold CollatzConjecture.DropBlockMajorant.η
  have hpi := Real.pi_pos
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) (by positivity :
    (0 : ℝ) < Real.pi / 128)
  rw [Real.cos_zero] at this
  linarith

/-- **Decay Lemma at one frequency (§§4–7).** Under `DBPrime`, for fixed `μ` and odd `s`, every
`k`-filtered exponential sum at a `z` with `9z ≡ s (mod 2^{L+μ})` is eventually at most
`δ · |V_L|`. -/
theorem eventually_majorant (hDB : DBPrime) (μ : ℕ) (s : ℤ) (hs : Odd s) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L in atTop, ∀ z : ℕ, 9 * (z : ℤ) ≡ s [ZMOD 2 ^ (L + μ)] → ∀ p : ℕ → Prop,
      [DecidablePred p] →
      ‖∑ v ∈ (VL L).filter (fun v => p (v.count true)),
          e ((z * ptX (L + μ) v : ℝ) / (2 ^ (L + μ) : ℕ))‖ ≤ (comp (L - 6) 6 5).card * δ := by
  obtain ⟨W, hW, hle⟩ := white_tendsto_VL_gen hDB s hs μ
  have hr0 : 0 ≤ 1 - η / 64 := by linarith [η_le_one]
  have hr1 : 1 - η / 64 < 1 := by linarith [η_pos]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hW
  filter_upwards [ht.eventually (gt_mem_nhds hδ), eventually_ge_atTop 10] with L hL hL10 z hz p _
  have hz' : (2 : ℤ) ^ (L + μ) ∣ 9 * z - s := by
    have := hz.dvd; rw [← dvd_neg, neg_sub]; exact this
  refine (norm_filter_sum_le_pow pre (u3 (L + μ)) (L + μ) z (L - 6) (nBlocks L) (W L)
    (by unfold nBlocks; omega) (ptX (L + μ)) (fun v => v.count true) ?_ (fun _ _ => rfl) ?_ p).trans ?_
  · intro v _
    show (ptX (L + μ) v : ℤ) % 2 ^ (L + μ) = xpt (u3 (L + μ)) v % 2 ^ (L + μ)
    rw [ptX_cast, Int.emod_emod]
  · intro v hv
    refine (hle L v hv).trans (Finset.card_le_card fun j hj => ?_)
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, white_of_whiteP L μ s z hz' j (Finset.mem_range.mp hj.1) _ hj.2⟩
  · exact mul_le_mul_of_nonneg_left (le_of_lt hL) (by positivity)

end majorant

/-! ### 6. The theorem -/

section main
open Filter CollatzConjecture.DropBlockMajorant CollatzConjecture.BallotFreeBlockCount
  Collatz.AbcChain Collatz.DropRunLemma CollatzConjecture.DropFourierWeight
  CollatzConjecture.DropFourierBound

theorem card_VL (L : ℕ) : (VL L).card = (comp (L - 6) 6 5).card :=
  Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)

/-- **(U_N), character form (★), conditional only on Ridout's theorem.** For every `N` and
`ε > 0` there is `L₀` such that for all `L ≥ L₀`, all `1 ≤ μ ≤ N` and all odd `ξ`,
`‖Σ_{n ∈ S⁰_L} e(ξ · (T^L n mod 2^μ) / 2^μ)‖ ≤ ε · |S⁰_L|`. -/
theorem upperArm_equidistribution (hR : RidoutStatement) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ μ, 1 ≤ μ → μ ≤ N → ∀ ξ : ℤ, Odd ξ →
      ‖∑ n ∈ S0 L, e ((ξ : ℝ) * ((shortcutStep^[L] n % 2 ^ μ : ℕ) : ℝ) / 2 ^ μ)‖ ≤
        ε * (S0 L).card := by
  classical
  have hDB := dbPrime_of_ridout hR
  -- the edge width `h = 3(a+1)`
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 3 * 2 ^ 26 < ε * 2 ^ a := by
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (3 * 2 ^ 26 / ε) (by norm_num : (1 : ℝ) < 2)
    exact ⟨a, by rw [div_lt_iff₀ hε] at ha; linarith⟩
  set h := 3 * (a + 1) with hh
  -- the frequency cut `H`
  obtain ⟨H, hH2, hHbig⟩ : ∃ H : ℕ, 2 ≤ H ∧
      3 * 2 ^ 25 * 9 * 2 ^ (h + 2 * N) < ε * ((H : ℝ) - 1) := by
    obtain ⟨H0, hH0⟩ := exists_nat_gt (3 * 2 ^ 25 * 9 * 2 ^ (h + 2 * N) / ε)
    refine ⟨H0 + 2, by omega, ?_⟩
    rw [div_lt_iff₀ hε] at hH0
    push_cast; nlinarith
  -- the majorant level `δ`
  set δ : ℝ := ε / (3 * 2 ^ 25 * ((H : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  -- the finitely many `(μ, s)`
  set F := (Finset.Icc 1 N) ×ˢ ((Finset.Icc (-(H : ℤ)) H).filter Odd)
  have hev : ∀ᶠ L in atTop, ∀ ps ∈ F, ∀ z : ℕ, 9 * (z : ℤ) ≡ ps.2 [ZMOD 2 ^ (L + ps.1)] →
      ∀ p : ℕ → Prop, [DecidablePred p] →
      ‖∑ v ∈ (VL L).filter (fun v => p (v.count true)),
          e ((z * ptX (L + ps.1) v : ℝ) / (2 ^ (L + ps.1) : ℕ))‖ ≤
        (comp (L - 6) 6 5).card * δ := by
    rw [Filter.eventually_all_finset]
    intro ps hps
    exact eventually_majorant hDB ps.1 ps.2
      (Finset.mem_filter.mp (Finset.mem_product.mp hps).2).2 δ hδpos
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  refine ⟨L₁ + 31 + h, fun L hL μ hμ1 hμN ξ hξ => ?_⟩
  have hL31 : 31 ≤ L := by omega
  have hmaj := hL₁ L (by omega)
  rw [sum_S0 L μ (by omega)]
  set C := (comp (L - 6) 6 5).card with hC
  set E := (comp (L - 6 - h) 6 5).card with hE
  -- the endpoint congruence
  have hq : ∀ v ∈ VL L, ((shortcutStep^[L] (nOf L μ v) % 2 ^ μ : ℕ) : ZMod (2 ^ μ)) =
      -((3 : ZMod (2 ^ μ)) ^ (v.count true) * ((ptX (L + μ) v / 2 ^ L : ℕ) : ZMod (2 ^ μ))) := by
    intro v hv
    have hlen := length_of_mem_VL (by omega) hv
    obtain ⟨h1, h2⟩ := parVec_ptX L μ v hlen
    have := endpoint_eq_neg_pow_mul_top (L := L) (N := μ) (n := ptX (L + μ) v)
      (m := ptX (L + μ) v) rfl h2
    rw [oddCount_eq_count, h1] at this
    rw [ZMod.natCast_mod]
    exact this
  -- the edge words
  have hedge : ((VL L).filter fun v => 2 ^ (L - 1) ≤ ptX (L + μ) v % 2 ^ L ∧
      (ptX (L + μ) v % 2 ^ L < 2 ^ (L - 1) + 2 ^ (L - h) ∨
        2 ^ L - 2 ^ (L - h) < ptX (L + μ) v % 2 ^ L)).card ≤ 2 * E := by
    have hA := card_edge_interval (L := L) (μ := μ) (h := h) (by omega) (2 ^ (L - 1))
    have hB := card_edge_interval (L := L) (μ := μ) (h := h) (by omega) (2 ^ L - 2 ^ (L - h) + 1)
    unfold nOf at hA hB
    have hp1 : 2 ^ (L - h) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp0 : 0 < 2 ^ (L - h) := by positivity
    set fA := (VL L).filter (fun v => 2 ^ (L - 1) ≤ ptX (L + μ) v % 2 ^ L ∧
      ptX (L + μ) v % 2 ^ L < 2 ^ (L - 1) + 2 ^ (L - h))
    set fB := (VL L).filter (fun v => 2 ^ L - 2 ^ (L - h) + 1 ≤ ptX (L + μ) v % 2 ^ L ∧
      ptX (L + μ) v % 2 ^ L < 2 ^ L - 2 ^ (L - h) + 1 + 2 ^ (L - h))
    refine (Finset.card_le_card (t := fA ∪ fB) ?_).trans
      ((Finset.card_union_le fA fB).trans (by omega))
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
    have hlt : ptX (L + μ) v % 2 ^ L < 2 ^ L := Nat.mod_lt _ (by positivity)
    obtain ⟨hvV, h1, h2 | h2⟩ := hv
    · exact Or.inl (Finset.mem_filter.mpr ⟨hvV, h1, h2⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hvV, by omega, by omega⟩)
  -- the majorant
  have hD := norm_D_le (VL L) (ptX (L + μ)) (fun v => v.count true)
    (fun v => shortcutStep^[L] (nOf L μ v) % 2 ^ μ) L μ h H ξ hξ hμ1 (by omega) (by omega) hH2
    (fun v _ => ptX_lt _ _) hq (2 * E) hedge
    (fun z => if ∃ s : ℤ, Odd s ∧ |s| ≤ H ∧ 9 * (z : ℤ) ≡ s [ZMOD 2 ^ (L + μ)]
      then (C : ℝ) * δ else ((VL L).card : ℝ))
    (by
      intro z _ p _
      split_ifs with hex
      · obtain ⟨s, hs, hsH, hmod⟩ := hex
        exact hmaj (μ, s) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hμ1, hμN⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hsH), hs⟩⟩) z hmod p
      · refine (norm_sum_le _ _).trans ?_
        simp only [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_filter_le _ _)
    ((C : ℝ) * δ)
    (by
      intro z _ s hs hsH hmod
      rw [if_pos ⟨s, hs, hsH, hmod⟩])
  refine hD.trans ?_
  -- the arithmetic
  rw [card_VL]
  have hS0 : (0 : ℝ) ≤ (S0 L).card := by positivity
  have hCS : (C : ℝ) ≤ 2 ^ 25 * (S0 L).card := by exact_mod_cast card_comp_le_S0 hL31
  have hEC : (2 : ℝ) ^ (a + 1) * E ≤ C := by
    have := pow_mul_card_comp_le (L - 6 - h) 6 5 (a + 1)
    rw [show L - 6 - h + 3 * (a + 1) = L - 6 by omega] at this
    exact_mod_cast this
  have t1 : ((2 * E : ℕ) : ℝ) ≤ ε / 3 * (S0 L).card := by
    push_cast
    have h1 : (2 : ℝ) ^ a * E ≤ 2 ^ 24 * (S0 L).card := by rw [pow_succ] at hEC; nlinarith
    have h2 : 3 * 2 ^ 26 * ((S0 L).card : ℝ) ≤ ε * 2 ^ a * (S0 L).card :=
      mul_le_mul_of_nonneg_right ha.le hS0
    have h3 : (2 * (E : ℝ) * 3) * 2 ^ a ≤ (ε * (S0 L).card) * 2 ^ a := by nlinarith
    have := le_of_mul_le_mul_right h3 (by positivity)
    linarith
  have t2 : ((H : ℝ) + 1) / 18 * ((C : ℝ) * δ) ≤ ε / 3 * (S0 L).card := by
    have : ((H : ℝ) + 1) / 18 * ((C : ℝ) * δ) = C * ε / (54 * 2 ^ 25) := by
      rw [hδ]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have t3 : 9 * 2 ^ (h + 2 * μ - 1) / ((H : ℝ) - 1) * C ≤ ε / 3 * (S0 L).card := by
    have hH1 : (0 : ℝ) < (H : ℝ) - 1 := by
      have : (2 : ℝ) ≤ H := by exact_mod_cast hH2
      linarith
    have hpw : (2 : ℝ) ^ (h + 2 * μ - 1) ≤ 2 ^ (h + 2 * N) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have p1 : 9 * (2 : ℝ) ^ (h + 2 * μ - 1) * C ≤ 9 * 2 ^ (h + 2 * N) * (2 ^ 25 * (S0 L).card) := by
      gcongr
    have p2 : 3 * 2 ^ 25 * 9 * 2 ^ (h + 2 * N) * ((S0 L).card : ℝ) ≤
        ε * ((H : ℝ) - 1) * (S0 L).card := mul_le_mul_of_nonneg_right hHbig.le hS0
    rw [div_mul_eq_mul_div, div_le_iff₀ hH1]
    nlinarith
  linarith

end main

/-! ### 7. Corollary: residue counts mod `2^N` -/

section corollary
open CollatzConjecture.DropFourierWeight CollatzConjecture.DropFourierExpansion

theorem e_nat_mul (t : ℕ) (x : ℝ) : e (t * x) = e x ^ t := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem int_of_e_eq_one {x : ℝ} (h : e x = 1) : ∃ n : ℤ, x = n := by
  unfold e at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (x : ℂ) = n := by
    apply mul_left_cancel₀ hpi; rw [hn]; ring
  exact_mod_cast this

/-- Orthogonality: `Σ_{t < M} e(t d / M) = M · [M ∣ d]`. -/
theorem sum_e_div (M : ℕ) (hM : 0 < M) (d : ℤ) :
    ∑ t ∈ Finset.range M, e (t * d / M) = if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have : ∀ t ∈ Finset.range M, e (t * ((M * k : ℤ) : ℝ) / M) = 1 := by
      intro t _
      have : (t : ℝ) * ((M * k : ℤ) : ℝ) / M = ((t * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, e_int]
    rw [Finset.sum_congr rfl this]; simp
  · have hω : e (d / M) ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := int_of_e_eq_one h
      apply hd; refine ⟨n, ?_⟩
      have : (d : ℝ) = M * n := by field_simp at hn; linarith
      exact_mod_cast this
    have hs : ∀ t ∈ Finset.range M, e (t * d / M) = e (d / M) ^ t := by
      intro t _; rw [← e_nat_mul]; congr 1; ring
    rw [Finset.sum_congr rfl hs, geom_sum_eq hω, ← e_nat_mul]
    have : (M : ℝ) * (d / M) = ((d : ℤ) : ℝ) := by field_simp
    rw [this, e_int]; simp

theorem e_two_pow_mul (k μ ξ q : ℕ) :
    e (((2 ^ k * ξ : ℕ) : ℝ) * q / 2 ^ (k + μ)) = e ((ξ : ℤ) * ((q % 2 ^ μ : ℕ) : ℝ) / 2 ^ μ) := by
  obtain ⟨A, B, hAB, hA⟩ : ∃ A B, q = A + 2 ^ μ * B ∧ A = q % 2 ^ μ :=
    ⟨_, _, (Nat.mod_add_div q _).symm, rfl⟩
  rw [← hA, hAB]
  have : ((2 ^ k * ξ : ℕ) : ℝ) * ((A + 2 ^ μ * B : ℕ) : ℝ) / 2 ^ (k + μ) =
      (ξ : ℤ) * (A : ℝ) / 2 ^ μ + ((ξ * B : ℕ) : ℤ) := by
    rw [pow_add]; push_cast; field_simp
  rw [this, e_add, e_int, mul_one]

theorem dvd_sub_iff_mod (q r M : ℕ) (hr : r < M) : (M : ℤ) ∣ (q : ℤ) - r ↔ q % M = r := by
  rw [← Int.modEq_iff_dvd]; unfold Int.ModEq
  have h1 : ((r : ℤ) % M) = r := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : ((q : ℤ) % M) = ((q % M : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, h2]; omega

/-- **Corollary: the residue classes mod `2^N` (U_N).** Conditional only on Ridout: for every `N`
and `ε > 0`, for all large `L` and every residue `r < 2^N`,
`| #{n ∈ S⁰_L : T^L n ≡ r (mod 2^N)} - |S⁰_L|/2^N | ≤ ε · |S⁰_L|/2^N`, i.e. each class has
`(1 + o(1)) |S⁰_L| / 2^N` elements. -/
theorem upperArm_residue_counts (hR : Collatz.AbcChain.RidoutStatement) (N : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ r : ℕ, r < 2 ^ N →
      |(((S0 L).filter (fun n => shortcutStep^[L] n % 2 ^ N = r)).card : ℝ) -
          (S0 L).card / 2 ^ N| ≤ ε * (S0 L).card / 2 ^ N := by
  classical
  obtain ⟨L₀, hL₀⟩ := upperArm_equidistribution hR N (ε / 2 ^ N) (by positivity)
  refine ⟨L₀, fun L hL r hr => ?_⟩
  set M : ℕ := 2 ^ N with hMdef
  have hM0 : 0 < M := by positivity
  have hMR : (M : ℝ) = 2 ^ N := by rw [hMdef]; push_cast; rfl
  set S := S0 L
  set q : ℕ → ℕ := fun n => shortcutStep^[L] n
  set G : ℕ → ℂ := fun t => ∑ n ∈ S, e (t * (((q n : ℤ) - r : ℤ) : ℝ) / M)
  -- orthogonality
  have hsum : ∑ t ∈ Finset.range M, G t = (M : ℂ) * ((S.filter (fun n => q n % M = r)).card : ℂ) := by
    simp only [G]
    rw [Finset.sum_comm]
    have : ∀ n ∈ S, ∑ t ∈ Finset.range M, e (t * (((q n : ℤ) - r : ℤ) : ℝ) / M) =
        if q n % M = r then (M : ℂ) else 0 := by
      intro n _
      rw [sum_e_div M hM0, if_congr (dvd_sub_iff_mod (q n) r M hr) rfl rfl]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have he0 : e 0 = 1 := by simpa using e_int 0
  have hG0 : G 0 = (S.card : ℂ) := by simp [G, he0]
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [hM', Finset.sum_range_succ', hG0, ← hM'] at hsum
  -- each nonzero frequency
  have hGt : ∀ t ∈ Finset.range M', ‖G (t + 1)‖ ≤ ε / 2 ^ N * S.card := by
    intro t ht
    have ht' : t + 1 < M := by have := Finset.mem_range.mp ht; omega
    obtain ⟨k, ξ, hξ, hkξ⟩ := Nat.exists_eq_two_pow_mul_odd (n := t + 1) (by omega)
    have hk : k < N := by
      by_contra hk; push_neg at hk
      have : 2 ^ N ≤ 2 ^ k * ξ :=
        (Nat.pow_le_pow_right (by norm_num) hk).trans (Nat.le_mul_of_pos_right _ hξ.pos)
      omega
    obtain ⟨μ, rfl⟩ : ∃ μ, N = k + μ := ⟨N - k, by omega⟩
    have hsplit : ∀ n ∈ S, e (((t + 1 : ℕ) : ℝ) * (((q n : ℤ) - r : ℤ) : ℝ) / M) =
        e (-(((t + 1 : ℕ) : ℝ) * r / M)) * e ((ξ : ℤ) * ((q n % 2 ^ μ : ℕ) : ℝ) / 2 ^ μ) := by
      intro n _
      rw [← e_two_pow_mul k μ ξ (q n), ← hkξ, ← e_add, hMR]
      congr 1; push_cast; ring
    have hG : G (t + 1) = e (-(((t + 1 : ℕ) : ℝ) * r / M)) *
        ∑ n ∈ S, e ((ξ : ℤ) * ((shortcutStep^[L] n % 2 ^ μ : ℕ) : ℝ) / 2 ^ μ) := by
      simp only [G]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← hsplit n hn]
    rw [hG, norm_mul, norm_e, one_mul]
    exact hL₀ L hL μ (by omega) (by omega) ξ ((Int.odd_natCast ξ).mpr hξ)
  -- assemble
  have hkey : (((S.filter (fun n => q n % M = r)).card : ℝ) - S.card / M : ℝ) =
      (1 / (M : ℂ)) * ∑ t ∈ Finset.range M', G (t + 1) := by
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    push_cast
    field_simp
    linear_combination hsum.symm
  have hnorm : ‖∑ t ∈ Finset.range M', G (t + 1)‖ ≤ M' * (ε / 2 ^ N * S.card) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum hGt
    simpa using this
  have hM'le : (M' : ℝ) ≤ M := by rw [hM']; push_cast; linarith
  have habs : |(((S.filter (fun n => q n % M = r)).card : ℝ) - S.card / M)| =
      ‖(1 / (M : ℂ)) * ∑ t ∈ Finset.range M', G (t + 1)‖ := by
    rw [← hkey, Complex.norm_real, Real.norm_eq_abs]
  rw [← hMR] at ⊢
  rw [habs, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right hMpos]
  refine hnorm.trans ?_
  rw [← hMR]
  have hS : (0 : ℝ) ≤ S.card := by positivity
  have : (M' : ℝ) * (ε / M * S.card) ≤ M * (ε / M * S.card) :=
    mul_le_mul_of_nonneg_right hM'le (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp

end corollary

end Collatz.UpperArmEquidistribution
