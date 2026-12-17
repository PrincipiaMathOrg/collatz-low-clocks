import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shield-donor scaling cap and slope forcing (abstract core)

Formalizes jackrichardson's note `n-684b9da5f3`, §§1, 3, 4.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

Contents:

* Finite counting form of the scaling cap: the integers `z < N` in one
  residue class modulo `k ≥ 1` number at most `N / k + 1`, so their
  proportion is at most `1 / k + 1 / N`.  Hence any admitted density
  `d ≤ 1 / k` beating `814 / 177147` forces `k ≤ 217`
  (`814 * 218 = 177452 > 177147`).
* Slope forcing: constant-parity-word slope equality
  `3 ^ o_q * S / 2 ^ q = 3 ^ o_p * t / 2 ^ p` gives
  `S / t = (2 : ℚ) ^ (q - p) * 3 ^ (o_p - o_q)` (integer exponents),
  and an admitted `h`-density bound `dh * (S / 288) ≤ dz` gives
  `dh ≤ dz / (S / 288)`.  Parity constancy forcing `2 ^ q ∣ S` is kept
  as an explicit hypothesis; it yields `S / 288 ≥ 2 ^ q / 288`.
  Depth-12 illustration: `(814 / 177147) / 4458050224128 < 23 / 10 ^ 16`
  with `4458050224128 = 2 ^ 23 * 3 ^ 12`.
* The density-1 Shield candidate `C z = 424 + 576 * z` satisfies
  `C z % 9 = 1` and `C z = 40 + 64 * (6 + 9 * z)`, so the landed
  `shield_226_buyer_40_64` statement (Shield at every `40 + 64 * w`,
  with Shield → Foot → Keep), taken here as explicit hypotheses,
  gives Shield/Foot/Keep at every `C z`.

Connection to Collatz: this serves `noDivergentOrbit`/`noNontrivialCycle`
via row-314 `Q(B)`, `B = 82 + 288 * h`, at
`Row314ResidualBuyerRank.rank`.  It caps the cheapest wider-donor
candidate: scaling beyond `k = 217` cannot beat `814 / 177147`, and
large contact clocks force a large buyer slope, dividing the admitted
density.  Explicit remaining links: identification of the abstract
density/slope quantities with an actual donor/buyer contact equation,
the landed Shield/Foot/Keep definitions themselves, contact existence
at large clocks, `Certificate old`, both callbacks, ChartAsk.
-/

namespace ShieldDonorScaling

/-- Finite counting bound: one residue class modulo `k` meets
`[0, N)` in at most `N / k + 1` points. -/
theorem count_residue_le (a k N : ℕ) (_hk : 0 < k) :
    (Finset.filter (fun z => z % k = a % k) (Finset.range N)).card
      ≤ N / k + 1 := by
  have hcard : (Finset.range (N / k + 1)).card = N / k + 1 :=
    Finset.card_range _
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun z => z / k)
  · intro z hz
    have hz' := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hz'.le))
  · intro x hx y hy hxy
    have hxr := (Finset.mem_filter.mp hx).2
    have hyr := (Finset.mem_filter.mp hy).2
    have hx' : x = k * (x / k) + x % k := (Nat.div_add_mod x k).symm
    have hy' : y = k * (y / k) + y % k := (Nat.div_add_mod y k).symm
    change x / k = y / k at hxy
    rw [hx', hy', hxy, hxr, hyr]

/-- Proportion form: at most `1 / k + 1 / N` of `[0, N)` lies in one
residue class modulo `k`. -/
theorem proportion_residue_le (a k N : ℕ) (hk : 0 < k) (hN : 0 < N) :
    ((Finset.filter (fun z => z % k = a % k) (Finset.range N)).card : ℚ)
        / N ≤ 1 / k + 1 / N := by
  have h1 : ((Finset.filter (fun z => z % k = a % k)
      (Finset.range N)).card : ℚ) ≤ N / k + 1 := by
    have h := count_residue_le a k N hk
    have h2 : ((N / k : ℕ) : ℚ) ≤ (N : ℚ) / k := by
      rw [le_div_iff₀ (by exact_mod_cast hk : (0 : ℚ) < k)]
      have h3 : (N / k) * k ≤ N := Nat.div_mul_le_self N k
      have h4 : (((N / k) * k : ℕ) : ℚ) ≤ N := by exact_mod_cast h3
      push_cast at h4
      exact h4
    calc ((Finset.filter (fun z => z % k = a % k)
          (Finset.range N)).card : ℚ)
        ≤ ((N / k + 1 : ℕ) : ℚ) := by exact_mod_cast h
      _ = ((N / k : ℕ) : ℚ) + 1 := by push_cast; ring
      _ ≤ (N : ℚ) / k + 1 := by linarith
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hN']
  calc ((Finset.filter (fun z => z % k = a % k)
        (Finset.range N)).card : ℚ)
      ≤ (N : ℚ) / k + 1 := h1
    _ = (1 / k + 1 / N) * N := by field_simp

/-- Scaling cap: beating `814 / 177147` with density at most `1 / k`
forces `k ≤ 217`. -/
theorem scaling_cap {d : ℚ} {k : ℕ} (hk : 0 < k)
    (hd : d ≤ 1 / k) (hbeat : 814 / 177147 < d) : k ≤ 217 := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have h : (814 : ℚ) / 177147 < 1 / k := lt_of_lt_of_le hbeat hd
  rw [lt_div_iff₀ hk'] at h
  have h' : (814 : ℚ) * k < 177147 := by linarith
  have hnat : 814 * k < 177147 := by exact_mod_cast h'
  omega

/-- Slope forcing from constant-parity-word slope equality, in
integer-exponent form. -/
theorem slope_ratio {S t p q op oq : ℕ} (ht : t ≠ 0)
    (h : (3 : ℚ) ^ oq * S / 2 ^ q = 3 ^ op * t / 2 ^ p) :
    (S : ℚ) / t = (2 : ℚ) ^ ((q : ℤ) - p) * 3 ^ ((op : ℤ) - oq) := by
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  have h2p : (2 : ℚ) ^ p ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2q : (2 : ℚ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3op : (3 : ℚ) ^ op ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3oq : (3 : ℚ) ^ oq ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0)]
  simp only [zpow_natCast]
  field_simp
  field_simp at h
  linarith [h]

/-- Admitted `h`-density is the admitted `z`-density divided by the
buyer `h`-slope `S / 288`, given the explicit product bound. -/
theorem h_density_le {dh dz S : ℚ} (hS : 0 < S)
    (h : dh * (S / 288) ≤ dz) : dh ≤ dz / (S / 288) := by
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < S / 288)]
  exact h

/-- Parity constancy forcing `2 ^ q ∣ S` (explicit hypothesis) makes
the buyer `h`-slope at least `2 ^ q / 288`. -/
theorem h_slope_ge {S q : ℕ} (hS : 0 < S) (hdvd : 2 ^ q ∣ S) :
    (2 : ℚ) ^ q / 288 ≤ S / 288 := by
  have h : 2 ^ q ≤ S := Nat.le_of_dvd hS hdvd
  have h' : ((2 ^ q : ℕ) : ℚ) ≤ S := by exact_mod_cast h
  push_cast at h'
  linarith

/-- Depth-12 illustration from the note. -/
theorem depth12_density_lt :
    (814 : ℚ) / 177147 / 4458050224128 < 23 / 10 ^ 16 := by
  norm_num

theorem depth12_slope_factor : 4458050224128 = 2 ^ 23 * 3 ^ 12 := by
  norm_num

/-- The density-1 Shield candidate. -/
def C (z : ℕ) : ℕ := 424 + 576 * z

theorem C_mod_nine (z : ℕ) : C z % 9 = 1 := by
  unfold C
  omega

theorem C_eq (z : ℕ) : C z = 40 + 64 * (6 + 9 * z) := by
  unfold C
  ring

/-- Shield/Foot/Keep at every `C z`, from the landed
`shield_226_buyer_40_64` statement and Shield → Foot → Keep taken as
explicit hypotheses. -/
theorem C_shield_foot_keep {Shield Foot Keep : ℕ → Prop}
    (hShield : ∀ w, Shield (40 + 64 * w))
    (hSF : ∀ x, Shield x → Foot x)
    (hFK : ∀ x, Foot x → Keep x) (z : ℕ) :
    Shield (C z) ∧ Foot (C z) ∧ Keep (C z) := by
  have h := hShield (6 + 9 * z)
  rw [← C_eq z] at h
  exact ⟨h, hSF _ h, hFK _ (hSF _ h)⟩

end ShieldDonorScaling

#print axioms ShieldDonorScaling.count_residue_le
#print axioms ShieldDonorScaling.proportion_residue_le
#print axioms ShieldDonorScaling.scaling_cap
#print axioms ShieldDonorScaling.slope_ratio
#print axioms ShieldDonorScaling.h_density_le
#print axioms ShieldDonorScaling.h_slope_ge
#print axioms ShieldDonorScaling.depth12_density_lt
#print axioms ShieldDonorScaling.C_shield_foot_keep
