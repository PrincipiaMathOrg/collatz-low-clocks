import Collatz.Ledger.MixedResiduesMore

/-! Exact source-diameter input for the paired-landing converse audit.
The questioned O(B log B/x) pullback was posed by kolpakovalexander.
GPT-6.1-Sol gives the stronger all-height integer bound below. This is a
proved counting link, not the residual-cover theorem or Collatz convergence. -/
namespace CollatzConjecture.FirstMinimumSourceDiameter
open Function
set_option autoImplicit false
set_option maxHeartbeats 400000

private def branch (n : ℕ) : ℕ := if Even n then 1 else 3

private theorem two_step (n : ℕ) :
    2*shortcutStep n=branch n*n+(if Even n then 0 else 1) := by
  unfold shortcutStep branch
  split_ifs with he
  · have hm := Nat.even_iff.mp he
    omega
  · have hm := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    omega

private theorem local_lower (n : ℕ) : branch n*n≤2*shortcutStep n := by
  rw [two_step]
  omega

private theorem local_upper (x n : ℕ) (hn : x≤n) :
    3*x*2*shortcutStep n≤(3*x+1)*branch n*n := by
  rw [show 3*x*2*shortcutStep n=3*x*(2*shortcutStep n) by ring,two_step]
  unfold branch
  split_ifs <;> (try simp only [mul_one,add_zero]) <;> nlinarith

theorem slope_pos (h n : ℕ) : 0<shortcutSlope h n := by
  induction h generalizing n with
  | zero => simp [shortcutSlope]
  | succ h ih =>
      change 0<(if Even n then 1 else 3)*shortcutSlope h (shortcutStep n)
      apply Nat.mul_pos
      · split_ifs <;> decide
      · exact ih _

theorem slope_is_three_power (h n : ℕ) : ∃ k≤h, shortcutSlope h n=3^k := by
  induction h generalizing n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ h ih =>
      obtain ⟨k,hk,hpow⟩ := ih (shortcutStep n)
      by_cases he : Even n
      · exact ⟨k,by omega,by simp [shortcutSlope,he,hpow]⟩
      · exact ⟨k+1,by omega,by simp [shortcutSlope,he,hpow,pow_succ,mul_comm]⟩

theorem affine_lower (h n : ℕ) : shortcutSlope h n*n≤2^h*shortcutStep^[h] n := by
  induction h generalizing n with
  | zero => simp [shortcutSlope]
  | succ h ih =>
      have hp := ih (shortcutStep n)
      calc
        shortcutSlope (h+1) n*n = shortcutSlope h (shortcutStep n)*(branch n*n) := by
          rw [shortcutSlope]; unfold branch; ring
        _ ≤ shortcutSlope h (shortcutStep n)*(2*shortcutStep n) :=
          Nat.mul_le_mul_left _ (local_lower n)
        _=2*(shortcutSlope h (shortcutStep n)*shortcutStep n) := by ring
        _≤2*(2^h*shortcutStep^[h] (shortcutStep n)) := Nat.mul_le_mul_left 2 hp
        _=2^(h+1)*shortcutStep^[h+1] n := by rw [pow_succ,iterate_succ_apply]; ring

theorem corrected_affine_upper (x h n : ℕ)
    (hmin : ∀ i<h, x ≤ shortcutStep^[i] n) :
    (3*x)^h*2^h*shortcutStep^[h] n≤(3*x+1)^h*shortcutSlope h n*n := by
  induction h generalizing n with
  | zero => simp [shortcutSlope]
  | succ h ih =>
      have hn : x≤n := hmin 0 (by omega)
      have ht : ∀ i<h, x ≤ shortcutStep^[i] (shortcutStep n) := by
        intro i hi
        simpa only [iterate_succ_apply] using hmin (i+1) (by omega)
      have hp := ih (shortcutStep n) ht
      calc
        (3*x)^(h+1)*2^(h+1)*shortcutStep^[h+1] n =
            (3*x*2)*((3*x)^h*2^h*shortcutStep^[h] (shortcutStep n)) := by
              rw [pow_succ,pow_succ,iterate_succ_apply]; ring
        _≤(3*x*2)*((3*x+1)^h*shortcutSlope h (shortcutStep n)*shortcutStep n) :=
          Nat.mul_le_mul_left _ hp
        _=((3*x+1)^h*shortcutSlope h (shortcutStep n))*(3*x*2*shortcutStep n) := by ring
        _≤((3*x+1)^h*shortcutSlope h (shortcutStep n))*((3*x+1)*branch n*n) :=
          Nat.mul_le_mul_left _ (local_upper x n hn)
        _=(3*x+1)^(h+1)*shortcutSlope (h+1) n*n := by
          rw [pow_succ,shortcutSlope]; unfold branch; ring

/-- Integer reciprocal Bernoulli inequality; no small h/x assumption. -/
private theorem reciprocal_bernoulli (a h : ℕ) :
    (a+1)*(a+1)^h≤(a+1)*a^h+h*(a+1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
      have hm := Nat.mul_le_mul_left (a+1) ih
      have hp : a^h≤(a+1)^h := pow_le_pow_left' (by omega) h
      have hmp := Nat.mul_le_mul_left (a+1) hp
      rw [pow_succ,pow_succ]
      nlinarith only [hm,hmp]

private theorem ratio_diameter (a h u v : ℕ)
    (hratio : a^h*v≤(a+1)^h*u) : (a+1)*(v-u)≤h*v := by
  have hp : 0<(a+1)^h := by positivity
  have hb := Nat.mul_le_mul_right v (reciprocal_bernoulli a h)
  have hm := Nat.mul_le_mul_left (a+1) hratio
  have hc : (a+1)^h*((a+1)*v)≤(a+1)^h*((a+1)*u+h*v) := by
    nlinarith only [hb,hm]
  have hs := Nat.le_of_mul_le_mul_left hc hp
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Same endpoint, same clock and same homogeneous odd count. Only the
smaller-source path needs the lower floor; the other path can be arbitrary. -/
theorem source_diameter (x h u v : ℕ)
    (hu : shortcutStep^[h] u=x) (hv : shortcutStep^[h] v=x)
    (hslope : shortcutSlope h u=shortcutSlope h v)
    (hmin : ∀ i<h, x ≤ shortcutStep^[i] u) :
    (3*x+1)*(v-u)≤h*v := by
  have hlo := affine_lower h v
  have hhi := corrected_affine_upper x h u hmin
  rw [hu] at hhi
  rw [hv,←hslope] at hlo
  have hc : shortcutSlope h u*((3*x)^h*v) ≤ shortcutSlope h u*((3*x+1)^h*u) := by
    calc
      shortcutSlope h u*((3*x)^h*v)=(3*x)^h*(shortcutSlope h u*v) := by ring
      _≤(3*x)^h*(2^h*x) := Nat.mul_le_mul_left _ hlo
      _≤(3*x+1)^h*shortcutSlope h u*u := by simpa only [mul_assoc] using hhi
      _=shortcutSlope h u*((3*x+1)^h*u) := by ring
  exact ratio_diameter (3*x) h u v (Nat.le_of_mul_le_mul_left hc (slope_pos h u))

theorem bounded_source_diameter (B x h u v : ℕ) (hvB : v≤B)
    (hu : shortcutStep^[h] u=x) (hv : shortcutStep^[h] v=x)
    (hslope : shortcutSlope h u=shortcutSlope h v)
    (hmin : ∀ i<h, x ≤ shortcutStep^[i] u) :
    (3*x+1)*(v-u)≤B*h := by
  exact (source_diameter x h u v hu hv hslope hmin).trans
    (by simpa only [mul_comm] using Nat.mul_le_mul_left h hvB)

/-- Actual finite source-fiber count. This is the missing rounding-safe
input to summing exceptional strict minima in dyadic bands. -/
theorem source_fiber_card (S : Finset ℕ) (B x h slope : ℕ)
    (hB : ∀ n∈S, n≤B) (hend : ∀ n∈S, shortcutStep^[h] n=x)
    (hsl : ∀ n∈S, shortcutSlope h n=slope)
    (hmin : ∀ n∈S, ∀ i<h, x ≤ shortcutStep^[i] n) :
    S.card≤B*h/(3*x+1)+1 := by
  by_cases hempty : S=∅
  · simp [hempty]
  have hnon : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  let u := S.min' hnon
  let v := S.max' hnon
  have hu : u∈S := Finset.min'_mem S hnon
  have hv : v∈S := Finset.max'_mem S hnon
  have hd := bounded_source_diameter B x h u v (hB v hv) (hend u hu) (hend v hv)
    ((hsl u hu).trans (hsl v hv).symm) (hmin u hu)
  have hsub : S⊆Finset.Icc u v := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨S.min'_le n hn,S.le_max' n hn⟩
  have hcard := Finset.card_le_card hsub
  have huv : u≤v := S.min'_le v hv
  have hdiv : v-u≤B*h/(3*x+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<3*x+1)).mpr
    simpa only [mul_comm] using hd
  rw [Nat.card_Icc] at hcard
  omega

#print axioms source_diameter
#print axioms bounded_source_diameter
#print axioms source_fiber_card
end CollatzConjecture.FirstMinimumSourceDiameter
