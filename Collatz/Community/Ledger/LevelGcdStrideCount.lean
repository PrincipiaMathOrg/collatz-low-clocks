import Mathlib
import Collatz.Community.Ledger.LevelSwitchCount

/-!
# Stride level count for any `gcd(S, K)` (C3 of n-dd7be756f8)

@mali's C3 (n-dd7be756f8 §3): for an `L`-level cycle and `w` with `w S ≡ g (mod K)`,
`g = gcd(S, K)`, `K ≤ (T_w + g)(l + 1)` where `T_w` counts level changes along the stride `w` and
`3^l` bounds the states. For `g = 1` this is the shape of `LevelSwitchCount.level_switch_count`
(Dingus204 for @mali), whose window and covering lemmas are reused.

* `stride_level_count`: for any `w` with `w S mod K = d`, `0 < d < K`,
  `K ≤ #{m < K | h m ≠ h (m + w) ∨ K ≤ m S mod K + d} · (l + 1)`.
* `wrap_card_le`: for `d = g = gcd(S, K) < K`, at most `g` times `m < K` wrap
  (`K ≤ m S mod K + g`).
* `gcd_stride_level_count`: `K ≤ (#{m < K | h m ≠ h (m + w)} + g) · (l + 1)` for such `w`;
  `exists_stride` supplies one (`Nat.exists_mul_mod_eq_gcd`).

Proof: if neither `n` nor `n + 1` wraps and the levels agree at `n, n + w` and at `n + 1, n + 1 + w`,
the template gaps at `n` and `n + w` agree (`floor_step`), so `e n = e (n + w)`. Gap windows at `i`
and `i + w` differ (`exists_diff`, `K ∤ w`), so every `i < K` is within `l + 1` of a bad time.

Does **not** prove `noNontrivialCycle`; it bounds `K` by level changes for `gcd(S, K) > 1`.
-/

namespace CollatzConjecture.LevelGcdStrideCount

open Finset LevelSwitchCount

/-- **Stride count with wraps.** -/
theorem stride_level_count {K S l d w : ℕ} (hK : 2 ≤ K) (hd0 : 0 < d) (hdK : d < K)
    (hwS : w * S % K = d) {x e h : ℕ → ℕ}
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hl : ∀ i, x i < 3 ^ l) :
    K ≤ ((range K).filter (fun m => h m ≠ h (m + w) ∨ K ≤ m * S % K + d)).card * (l + 1) := by
  have hK0 : 0 < K := by omega
  have hwK : w % K ≠ 0 := by
    intro h0
    rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod] at hwS
    omega
  have hper : Function.Periodic h K := hhp
  have hhmod : ∀ a b, a % K = b % K → h a = h b := fun a b hab => by
    rw [← hper.map_mod_nat a, hab, hper.map_mod_nat b]
  have hshift : ∀ n, (n + w) * S % K = (n * S % K + d) % K := by
    intro n
    have : (n + w) * S ≡ n * S % K + d [MOD K] := by
      rw [add_mul]
      exact Nat.ModEq.add (Nat.mod_modEq _ _).symm (by unfold Nat.ModEq; rw [hwS, Nat.mod_eq_of_lt hdK])
    exact this
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, ∀ n, D n = (n + 1) * S / K - n * S / K := ⟨_, fun _ => rfl⟩
  have he' : ∀ n, e n + h (n + 1) = D n + h n := fun n => by rw [hD]; exact he n
  have hF : ∀ n, K * D n + (n + 1) * S % K = S + n * S % K := fun n => by
    rw [hD]; exact floor_step hK0 n
  set Bad : ℕ → Prop := fun m => h m ≠ h (m + w) ∨ K ≤ m * S % K + d with hBad
  have hG : ∀ n, e n ≠ e (n + w) → Bad n ∨ Bad (n + 1) := by
    intro n hne
    by_contra hcon
    simp only [hBad, not_or, not_le, ne_eq, not_not] at hcon
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hcon
    have hw0 : (n + w) * S % K = n * S % K + d := by rw [hshift, Nat.mod_eq_of_lt a2]
    have hw1 : (n + w + 1) * S % K = (n + 1) * S % K + d := by
      rw [show n + w + 1 = n + 1 + w by ring, hshift, Nat.mod_eq_of_lt b2]
    have hFw := hF (n + w)
    rw [hw0, hw1] at hFw
    have hFn := hF n
    have hDK : K * D (n + w) = K * D n := by omega
    have hDeq : D (n + w) = D n := Nat.eq_of_mul_eq_mul_left hK0 hDK
    have e1 := he' n
    have e2 := he' (n + w)
    rw [show n + w + 1 = n + 1 + w by ring, ← b1, ← a1, hDeq] at e2
    exact hne (by omega)
  have hBadmod : ∀ m, Bad m → m % K ∈ (range K).filter
      (fun m => h m ≠ h (m + w) ∨ K ≤ m * S % K + d) := by
    intro m hm
    rw [mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hK0, ?_⟩
    rcases hm with hm | hm
    · left
      rwa [hhmod (m % K) m (Nat.mod_mod _ _), hhmod (m % K + w) (m + w) (by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])]
    · right
      rwa [show m % K * S % K = m * S % K by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]]
  apply cover_count (q := 1)
  intro i hi
  obtain ⟨k, hk, hne⟩ := exists_diff hinj hstep hl hwK i
  have hne' : e (i + k) ≠ e (i + k + w) := by rwa [show i + k + w = i + w + k by ring]
  rcases hG (i + k) hne' with hb | hb
  · exact ⟨(i + k) % K, hBadmod _ hb, k, by omega,
      recover (by omega) hi (by rw [mul_one, Nat.mod_mod])⟩
  · exact ⟨(i + k + 1) % K, hBadmod _ hb, k + 1, by omega,
      recover (by omega) hi (by rw [mul_one, Nat.mod_mod, add_assoc])⟩

/-- **At most `g` wrap times** for `d = g = gcd(S, K) < K`. -/
theorem wrap_card_le {K S : ℕ} (hK : 0 < K) (hgK : Nat.gcd S K < K) :
    ((range K).filter (fun m => K ≤ m * S % K + Nat.gcd S K)).card ≤ Nat.gcd S K := by
  set g := Nat.gcd S K with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right S hK
  obtain ⟨P, hP⟩ := Nat.gcd_dvd_right S K
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_left S K
  replace hP : K = g * P := hP
  replace hs' : S = g * s' := hs'
  have hP0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0, mul_zero] at hP; omega
    · exact h0
  have hcop : Nat.Coprime P s' := by
    have := Nat.coprime_div_gcd_div_gcd (m := S) (n := K) hg0
    rwa [← hgdef, hP, Nat.mul_div_cancel_left _ hg0, hs', Nat.mul_div_cancel_left _ hg0,
      Nat.coprime_comm] at this
  -- every wrap time has residue `K - g`
  have hres : ∀ m, K ≤ m * S % K + g → m * S % K = K - g := by
    intro m hm
    have hlt := Nat.mod_lt (m * S) hK
    have hdvd : g ∣ m * S % K := (Nat.dvd_mod_iff (Nat.gcd_dvd_right S K)).2
      (Dvd.dvd.mul_left (Nat.gcd_dvd_left S K) m)
    obtain ⟨a, ha⟩ := hdvd
    rw [ha] at hm hlt ⊢
    rw [hP] at hm hlt ⊢
    have h1 : a < P := Nat.lt_of_mul_lt_mul_left hlt
    have h2 : P ≤ a + 1 := by
      have : g * P ≤ g * (a + 1) := by rw [mul_add, mul_one]; exact hm
      exact Nat.le_of_mul_le_mul_left this hg0
    have : a = P - 1 := by omega
    subst this
    rw [Nat.mul_sub, mul_one]
  apply le_trans (Finset.card_le_card_of_injOn (fun m => m / P) (t := range g) _ _)
  · simp
  · intro m hm
    have hm' := Finset.mem_coe.1 hm
    rw [mem_filter, mem_range] at hm'
    apply Finset.mem_coe.2
    rw [mem_range, Nat.div_lt_iff_lt_mul hP0]
    rw [hP] at hm'
    exact hm'.1
  · intro m1 hm1 m2 hm2 hq
    replace hm1 := Finset.mem_coe.1 hm1
    replace hm2 := Finset.mem_coe.1 hm2
    rw [mem_filter, mem_range] at hm1 hm2
    simp only at hq
    have r1 := hres m1 hm1.2
    have r2 := hres m2 hm2.2
    have hmod : m1 * S ≡ m2 * S [MOD K] := by unfold Nat.ModEq; rw [r1, r2]
    have hd := (Nat.modEq_iff_dvd.1 hmod)
    rw [hP, hs'] at hd
    push_cast at hd
    have hd2 : ((g : ℤ) * P) ∣ (g : ℤ) * ((s' : ℤ) * ((m2 : ℤ) - m1)) := by
      have e : (m2 : ℤ) * (g * s') - m1 * (g * s') = g * (s' * (m2 - m1)) := by ring
      rwa [e] at hd
    have hd3 : (P : ℤ) ∣ (s' : ℤ) * ((m2 : ℤ) - m1) :=
      Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hg0.ne') hd2
    have hcopZ : IsCoprime (P : ℤ) (s' : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
    have hd4 : (P : ℤ) ∣ (m2 : ℤ) - m1 := hcopZ.dvd_of_dvd_mul_left hd3
    have e1 := Nat.div_add_mod m1 P
    have e2 := Nat.div_add_mod m2 P
    have l1 := Nat.mod_lt m1 hP0
    have l2 := Nat.mod_lt m2 hP0
    rw [hq] at e1
    have hdiff : (m2 : ℤ) - m1 = ((m2 % P : ℕ) : ℤ) - ((m1 % P : ℕ) : ℤ) := by
      have : (m1 : ℤ) = (P : ℤ) * ((m2 / P : ℕ) : ℤ) + ((m1 % P : ℕ) : ℤ) := by exact_mod_cast e1.symm
      have : (m2 : ℤ) = (P : ℤ) * ((m2 / P : ℕ) : ℤ) + ((m2 % P : ℕ) : ℤ) := by exact_mod_cast e2.symm
      linarith
    rw [hdiff] at hd4
    have habs : |((m2 % P : ℕ) : ℤ) - ((m1 % P : ℕ) : ℤ)| < (P : ℤ) := by
      rw [abs_lt]; constructor <;> push_cast <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hd4 habs
    omega

/-- A stride with `w S mod K = gcd(S, K)`. -/
theorem exists_stride {K S : ℕ} (hgK : Nat.gcd S K < K) : ∃ w, w * S % K = Nat.gcd S K := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hgK
  exact ⟨m, by rw [mul_comm]; exact hm⟩

/-- **C3**: `K ≤ (T_w + g)(l + 1)` for `w S ≡ g = gcd(S, K) (mod K)`, `g < K`. -/
theorem gcd_stride_level_count {K S l w : ℕ} (hK : 2 ≤ K) (hgK : Nat.gcd S K < K)
    (hwS : w * S % K = Nat.gcd S K) {x e h : ℕ → ℕ}
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hl : ∀ i, x i < 3 ^ l) :
    K ≤ (((range K).filter (fun m => h m ≠ h (m + w))).card + Nat.gcd S K) * (l + 1) := by
  have hg0 : 0 < Nat.gcd S K := Nat.gcd_pos_of_pos_right S (by omega)
  have hmain := stride_level_count hK hg0 hgK hwS hinj hstep hhp he hl
  have hunion : (range K).filter (fun m => h m ≠ h (m + w) ∨ K ≤ m * S % K + Nat.gcd S K) =
      (range K).filter (fun m => h m ≠ h (m + w)) ∪
        (range K).filter (fun m => K ≤ m * S % K + Nat.gcd S K) := Finset.filter_or _ _ _
  rw [hunion] at hmain
  have hc := Finset.card_union_le ((range K).filter (fun m => h m ≠ h (m + w)))
    ((range K).filter (fun m => K ≤ m * S % K + Nat.gcd S K))
  have hw := wrap_card_le (S := S) (by omega : 0 < K) hgK
  calc K ≤ _ := hmain
    _ ≤ (((range K).filter (fun m => h m ≠ h (m + w))).card + Nat.gcd S K) * (l + 1) :=
        Nat.mul_le_mul_right _ (by omega)

end CollatzConjecture.LevelGcdStrideCount
