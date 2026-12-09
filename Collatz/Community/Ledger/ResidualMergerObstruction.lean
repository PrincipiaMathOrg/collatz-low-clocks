import Collatz.Ledger.ProtectedShortcutClocks

/-!
# An all-clock obstruction to same-offset affine merger templates

The concrete residual input below and every smaller same-cofactor rise seed
reach one. Their conserved odd/even balances nevertheless exclude mergers
whose homogeneous affine coefficients match, at every pair of clocks.
Prime-power factorization extends this to every smaller integer coefficient
in a visitor `A * cofactor - 1`. Coprimality of the cofactor to six then gives
an equivalent obstruction for every smaller numerical visitor, including
possible rational same-offset coefficients.

This refutes that affine-template grammar. It does not refute actual mergers
or prove the remaining mixed-descent family.
-/

namespace CollatzConjecture.ResidualMerger
open Function

/-- The odd/even balance is additive along a shortcut trajectory. -/
def balance (h n : ℕ) : ℤ := 2 * (shortcutOddCount h n : ℤ) - h

private theorem step_one : shortcutStep 1 = 2 := by decide
private theorem step_two : shortcutStep 2 = 1 := by decide

private theorem count_add (f i n : ℕ) :
    shortcutOddCount (f+i) n = shortcutOddCount f n +
      shortcutOddCount i (shortcutStep^[f] n) := by
  induction f generalizing n with
  | zero => simp [shortcutOddCount]
  | succ f ih =>
    simp only [Nat.succ_add, shortcutOddCount, ih, iterate_succ_apply]
    omega

theorem balance_add (f i n : ℕ) :
    balance (f+i) n = balance f n + balance i (shortcutStep^[f] n) := by
  simp only [balance, count_add, Nat.cast_add]
  ring

private theorem one_cycle (h : ℕ) :
    ∀ v : ℕ, v=1 ∨ v=2 →
      2 * shortcutOddCount h v + v = h + shortcutStep^[h] v := by
  induction h with
  | zero => intro v hv; simp [shortcutOddCount]
  | succ h ih =>
    intro v hv
    rcases hv with rfl | rfl
    · have he := ih 2 (Or.inr rfl)
      simp only [shortcutOddCount, iterate_succ_apply, step_one,
        ite_eq_right (by decide : ¬ Even (1:ℕ))]
      omega
    · have he := ih 1 (Or.inl rfl)
      simp only [shortcutOddCount, iterate_succ_apply, step_two,
        ite_eq_left (by decide : Even (2:ℕ))]
      omega

private theorem one_mem (h : ℕ) :
    shortcutStep^[h] 1 = 1 ∨ shortcutStep^[h] 1 = 2 := by
  induction h with
  | zero => exact Or.inl rfl
  | succ h ih =>
    rw [iterate_succ_apply']
    rcases ih with he | he
    · rw [he, step_one]; exact Or.inr rfl
    · rw [he, step_two]; exact Or.inl rfl

/-- The balance at a visit to one is independent of the chosen visit. -/
theorem balance_hit_one_eq {x N M : ℕ}
    (hx : shortcutStep^[N] x = 1) (hy : shortcutStep^[M] x = 1) :
    balance N x = balance M x := by
  have hN := count_add N M x
  have hM := count_add M N x
  rw [hx] at hN
  rw [hy, Nat.add_comm M N] at hM
  have ep : shortcutStep^[M] 1 = shortcutStep^[N] 1 := by
    calc
      _ = shortcutStep^[M] (shortcutStep^[N] x) := by rw [hx]
      _ = shortcutStep^[N] (shortcutStep^[M] x) := by
        rw [← iterate_add_apply, Nat.add_comm M N, iterate_add_apply]
      _ = _ := by rw [hy]
  have cM := one_cycle M 1 (Or.inl rfl)
  have cN := one_cycle N 1 (Or.inl rfl)
  dsimp [balance]
  omega

private theorem tail_hits_one {x N : ℕ} (hx : shortcutStep^[N] x = 1) (f : ℕ) :
    ∃ L, shortcutStep^[L] (shortcutStep^[f] x) = 1 := by
  have h : shortcutStep^[N] (shortcutStep^[f] x) = shortcutStep^[f] 1 := by
    rw [← iterate_add_apply, Nat.add_comm N f, iterate_add_apply, hx]
  rcases one_mem f with he | he
  · exact ⟨N, h.trans he⟩
  · refine ⟨N+1, ?_⟩
    rw [iterate_succ_apply', h, he, step_two]

/-- Any merger, at arbitrary clocks, preserves the difference of balances. -/
theorem balance_difference_of_merger {x y N M f i : ℕ}
    (hx : shortcutStep^[N] x = 1) (hy : shortcutStep^[M] y = 1)
    (he : shortcutStep^[f] x = shortcutStep^[i] y) :
    balance f x - balance i y = balance N x - balance M y := by
  obtain ⟨L, hL⟩ := tail_hits_one hx f
  have hitx : shortcutStep^[f+L] x = 1 := by
    rw [Nat.add_comm f L, iterate_add_apply]
    exact hL
  have hity : shortcutStep^[i+L] y = 1 := by
    rw [Nat.add_comm i L, iterate_add_apply, ← he]
    exact hL
  have a := balance_hit_one_eq hx hitx
  have b := balance_hit_one_eq hy hity
  rw [balance_add, he] at a
  rw [balance_add] at b
  omega

/-- Equal homogeneous slopes force this normalized balance equality. -/
theorem normalized_balance_eq {x y N M f i F G : ℕ}
    (hx : shortcutStep^[N] x = 1) (hy : shortcutStep^[M] y = 1)
    (he : shortcutStep^[f] x = shortcutStep^[i] y)
    (hc : f+G = i+F) (ho : shortcutOddCount f x = shortcutOddCount i y) :
    balance N x + F = balance M y + G := by
  have h := balance_difference_of_merger hx hy he
  dsimp [balance] at h ⊢
  omega

private theorem powers_three_two_unique {a b c d : ℕ}
    (h : 3^a * 2^b = 3^c * 2^d) : a = c ∧ b = d := by
  have not_lt {a b c d : ℕ} (he : 3^a * 2^b = 3^c * 2^d) : ¬ a < c := by
    intro hlt
    have hp : 2^b = 3^(c-a) * 2^d := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^a)
      calc
        _ = 3^c * 2^d := he
        _ = _ := by rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    have hd : 3 ∣ (2:ℕ)^b := by
      rw [hp]
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    exact (by decide : ¬ (3:ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
  have hac : a = c := by have h₁ := not_lt h; have h₂ := not_lt h.symm; omega
  subst c
  have hbd : (2:ℕ)^b = 2^d := Nat.eq_of_mul_eq_mul_left (by positivity) h
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mpr hl
    omega
  · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mpr hl
    omega

def cofactor : ℕ := 4083247
def input : ℕ := 16724979711
def riseSeed (G : ℕ) : ℕ := 2^G * cofactor - 1

private def landingClock (G : ℕ) : ℕ :=
  [84, 85, 78, 79, 115, 116, 220, 221, 222, 223, 224, 225].getD G 0

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem input_certificate :
    shortcutStep^[169] input = 1 ∧ balance 169 input = 1 := by
  decide +kernel

private theorem seed_certificates : ∀ G : Fin 12,
    shortcutStep^[landingClock G.val] (riseSeed G.val) = 1 ∧
      balance (landingClock G.val) (riseSeed G.val) + G.val ≠ 13 := by
  decide +kernel

/-- This input satisfies the native divisibilities and the difficult mod-four case. -/
theorem input_is_residual :
    1 < input ∧ input + 1 = 2^12 * cofactor ∧
    3^12 ∣ input ∧ 3^11 * cofactor % 4 = 1 ∧ MixedShortcutCandidate input := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact mixedShortcutCandidate_of_dvd (by decide) (by decide)

/-- The obstruction input itself is convergent. -/
theorem input_reaches_one : shortcutStep^[169] input = 1 := input_certificate.1

/-- Actual orbit mergers remain possible: the half-size visitor reaches one
at its own independent clock. This controls the scope of the obstruction. -/
theorem input_has_actual_smaller_merger :
    ∃ z, 0 < z ∧ z < input ∧ shortcutStep^[169] input = shortcutStep^[225] z := by
  refine ⟨riseSeed 11, by decide, by decide, ?_⟩
  rw [input_reaches_one]
  exact (seed_certificates ⟨11, by decide⟩).1.symm

/-- All terminal clocks are quantified. No shortened pure-rise seed can
meet this input while also matching its homogeneous affine coefficient. -/
theorem no_homogeneous_pure_rise_merger (G : ℕ) (hG : G < 12) (f i : ℕ)
    (he : shortcutStep^[f] input = shortcutStep^[i] (riseSeed G))
    (hs : 3^(shortcutOddCount f input) * 2^(12+i) =
      3^(shortcutOddCount i (riseSeed G)) * 2^(G+f)) : False := by
  obtain ⟨ho, hc⟩ := powers_three_two_unique hs
  have hclock : f+G = i+12 := by omega
  have cert := seed_certificates ⟨G,hG⟩
  have hp := normalized_balance_eq input_certificate.1 cert.1 he hclock ho
  rw [input_certificate.2] at hp
  norm_num at hp
  exact cert.2 hp.symm

private theorem count_of_allOdd {d n : ℕ} (h : AllOddShortcutPrefix d n) :
    shortcutOddCount d n = d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    have hn : ¬ Even n := h 0 (by omega)
    have ht : AllOddShortcutPrefix d (shortcutStep n) := by
      intro j hj
      simpa only [iterate_succ_apply] using h (j+1) (by omega)
    simp only [shortcutOddCount, ite_eq_right hn, ih ht]

private theorem rise_to_smooth (G d : ℕ) :
    shortcutStep^[d] (riseSeed (G+d)) = 2^G * 3^d * cofactor - 1 ∧
      shortcutOddCount d (riseSeed (G+d)) = d := by
  have hp : 0 < (2:ℕ)^(G+d) * cofactor := by dsimp [cofactor]; positivity
  have hbase : riseSeed (G+d) + 1 = 2^(G+d) * cofactor := by
    dsimp [riseSeed]
    omega
  have hd : 2^d ∣ riseSeed (G+d) + 1 := by
    rw [hbase, pow_add]
    exact ⟨2^G * cofactor, by ring⟩
  have ha := allOddShortcutPrefix_of_dvd_add_one hd
  have hs := shortcutIterate_add_one_of_allOdd ha
  have he : shortcutStep^[d] (riseSeed (G+d)) + 1 = 2^G * 3^d * cofactor := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^d)
    rw [hs, hbase, pow_add]
    ring
  exact ⟨by omega, count_of_allOdd ha⟩

/-- Allowing any smaller 2,3-smooth cofactor does not evade the obstruction. -/
theorem no_homogeneous_smooth_merger (G d f i : ℕ)
    (hsmall : 2^G * 3^d < (2:ℕ)^12)
    (he : shortcutStep^[f] input = shortcutStep^[i] (2^G * 3^d * cofactor - 1))
    (hs : 3^(shortcutOddCount f input) * 2^(12+i) =
      2^G * 3^d * 3^(shortcutOddCount i (2^G * 3^d * cofactor - 1)) * 2^f) :
    False := by
  have hle : (2:ℕ)^(G+d) ≤ 2^G * 3^d := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have hG : G+d < 12 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt_of_le_of_lt hle hsmall)
  obtain ⟨ht, hc⟩ := rise_to_smooth G d
  have hmeet : shortcutStep^[f] input = shortcutStep^[d+i] (riseSeed (G+d)) := by
    rw [Nat.add_comm d i, iterate_add_apply, ht]
    exact he
  have hcnt : shortcutOddCount (d+i) (riseSeed (G+d)) =
      d + shortcutOddCount i (2^G * 3^d * cofactor - 1) := by
    rw [count_add, ht, hc]
  apply no_homogeneous_pure_rise_merger (G+d) hG f (d+i) hmeet
  rw [hcnt]
  convert congrArg (fun v : ℕ => 2^d * v) hs using 1 <;>
    simp only [pow_add] <;> ring

/-- Every smaller integer coefficient in the same-offset grammar is covered:
coefficient equality itself forces that coefficient to be 2,3-smooth. -/
theorem no_homogeneous_integer_merger (A f i : ℕ) (hA : A < 2^12)
    (he : shortcutStep^[f] input = shortcutStep^[i] (A * cofactor - 1))
    (hs : 3^(shortcutOddCount f input) * 2^(12+i) =
      A * 3^(shortcutOddCount i (A * cofactor - 1)) * 2^f) : False := by
  have hd : A ∣ 3^(shortcutOddCount f input) * 2^(12+i) :=
    ⟨3^(shortcutOddCount i (A * cofactor - 1)) * 2^f, by rw [hs]; ring⟩
  obtain ⟨u, v, hu, hv, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨d, _, hdu⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hu
  obtain ⟨G, _, hGv⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hv
  have hform : A = 2^G * 3^d := by rw [heq, hdu, hGv]; ring
  apply no_homogeneous_smooth_merger G d f i
  · simpa only [← hform] using hA
  · simpa only [← hform] using he
  · simpa only [← hform, Nat.mul_assoc] using hs

/-- In fact every smaller numerical visitor is excluded from the same-offset
homogeneous grammar. The input's cofactor is prime to six, so coefficient
matching forces the visitor's shifted start to contain that whole cofactor. -/
theorem no_shifted_homogeneous_merger (z f i : ℕ) (hz : z < input)
    (he : shortcutStep^[f] input = shortcutStep^[i] z)
    (hs : 3^(shortcutOddCount f input) * (input+1) * 2^i =
      3^(shortcutOddCount i z) * (z+1) * 2^f) : False := by
  have hb : input + 1 = 2^12 * cofactor := by decide
  have hp : 0 < cofactor := by decide
  have hd : cofactor ∣ 3^(shortcutOddCount i z) * (z+1) * 2^f := by
    rw [← hs, hb]
    exact ⟨3^(shortcutOddCount f input) * 2^12 * 2^i, by ring⟩
  have hc₂ : Nat.Coprime cofactor (2^f) :=
    (by decide : Nat.Coprime cofactor 2).pow_right f
  have hc₃ : Nat.Coprime cofactor (3^(shortcutOddCount i z)) :=
    (by decide : Nat.Coprime cofactor 3).pow_right _
  obtain ⟨A, hA⟩ := hc₃.dvd_of_dvd_mul_left (hc₂.dvd_of_dvd_mul_right hd)
  have hseed : z = A * cofactor - 1 := by rw [Nat.mul_comm] at hA; omega
  have hsmall : A < 2^12 := by
    have hbound : A * cofactor < 2^12 * cofactor := by
      rw [Nat.mul_comm A cofactor, ← hA, ← hb]
      omega
    exact Nat.lt_of_mul_lt_mul_right hbound
  have hcoeff : 3^(shortcutOddCount f input) * 2^(12+i) =
      A * 3^(shortcutOddCount i z) * 2^f := by
    apply Nat.eq_of_mul_eq_mul_right hp
    calc
      _ = 3^(shortcutOddCount f input) * (input+1) * 2^i := by
        rw [hb, pow_add]
        ring
      _ = 3^(shortcutOddCount i z) * (z+1) * 2^f := hs
      _ = _ := by rw [hA]; ring
  apply no_homogeneous_integer_merger A f i hsmall
  · simpa only [← hseed] using he
  · simpa only [← hseed] using hcoeff

/-- A numerical merger at this input never extends to its full dyadic block,
for any smaller positive integer same-offset visitor coefficient. The block
increment may include an arbitrary positive factor, so it can preserve the
source's ternary congruence as well. -/
theorem same_offset_merger_not_block_stable (A f i D : ℕ)
    (hpos : 0 < A) (hA : A < 2^12) (hD : 0 < D)
    (he : shortcutStep^[f] input = shortcutStep^[i] (A * cofactor - 1)) :
    shortcutStep^[f] (2^12 * (cofactor + D * 2^(f+i)) - 1) ≠
      shortcutStep^[i] (A * (cofactor + D * 2^(f+i)) - 1) := by
  intro hnext
  have hx : 2^12 * (cofactor + D * 2^(f+i)) - 1 =
      input + 2^f * (D * 2^(12+i)) := by
    have hb : (2:ℕ)^12 * cofactor = input + 1 := by decide
    have hd : 2^12 * (cofactor + D * 2^(f+i)) =
        2^12 * cofactor + 2^f * (D * 2^(12+i)) := by
      simp only [pow_add]
      ring
    rw [hd, hb]
    omega
  have hy : A * (cofactor + D * 2^(f+i)) - 1 =
      (A * cofactor - 1) + 2^i * (D * A * 2^f) := by
    have hp : 0 < A * cofactor := by dsimp [cofactor]; positivity
    have hd : A * (cofactor + D * 2^(f+i)) =
        A * cofactor + 2^i * (D * A * 2^f) := by
      rw [pow_add]
      ring
    rw [hd]
    omega
  rw [hx, hy, shortcutIterate_add_pow, shortcutIterate_add_pow, he,
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at hnext
  have hs : 3^(shortcutOddCount f input) * 2^(12+i) =
      A * 3^(shortcutOddCount i (A * cofactor - 1)) * 2^f := by
    apply Nat.eq_of_mul_eq_mul_left hD
    nlinarith [hnext]
  exact no_homogeneous_integer_merger A f i hA he hs

#print axioms input_is_residual
#print axioms input_has_actual_smaller_merger
#print axioms balance_difference_of_merger
#print axioms no_homogeneous_integer_merger
#print axioms no_shifted_homogeneous_merger
#print axioms same_offset_merger_not_block_stable

end CollatzConjecture.ResidualMerger
