import Collatz.Community.Ledger.SparseDigitPath
import Collatz.Community.Ledger.SparseReverseClock

namespace CollatzConjecture.SparseHeightUniformCount

open Function SparseReverseBlocks Row314ReverseTernary SparseReverseObstruction
open SparseReversePaid (Paid)
open SparseReverseClock (Mixed mixed_paid low)
open TriplingMersenneSupport (S)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem inverse_residue (w p d : ℕ) :
    ∃ r < 3^d, ∀ s : ℕ, 3^d ∣ w + 2^p * (r + 3^d * s) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨0, by norm_num, fun s => by simp⟩
  · have gt : 1 < 3^d := Nat.one_lt_pow hd (by decide)
    have cop : Nat.Coprime (2^p) (3^d) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop gt
    let r := u * (3^d - w % 3^d) % 3^d
    refine ⟨r, Nat.mod_lt _ (by positivity), fun s => ?_⟩
    have rel : r + 3^d * s ≡ u * (3^d - w % 3^d) [MOD 3^d] := by
      unfold Nat.ModEq r
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have eq : 2^p * u ≡ 1 [MOD 3^d] := by
      unfold Nat.ModEq; rw [hu, Nat.mod_eq_of_lt gt]
    have hit := rel.mul_left (2^p)
    rw [← Nat.mul_assoc] at hit
    have h := (hit.trans (eq.mul_right _)).add_left w
    apply (h.dvd_iff (dvd_refl _)).mpr
    rw [one_mul]
    have t := Nat.mod_lt w (by positivity : 0 < 3^d)
    have sm := Nat.mod_add_div w (3^d)
    exact ⟨w / 3^d + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

theorem price_exp {g H : ℕ} (hg : 2 * g ≤ 5 * H + 22) :
    9 * 196609 * 2^(g + (2*H+56) + 1) < 3^((H+4) + (2*H+56)) := by
  have hconst : 1769481^2 * 2^136 < 3^120 := by norm_num
  have hsq : (9 * 196609 * 2^(g + (2*H+56) + 1))^2
      < (3^((H+4) + (2*H+56)))^2 := by
    have e1 : (9 * 196609 * 2^(g + (2*H+56) + 1))^2
        = 1769481^2 * 2^(2*g + 4*H + 114) := by
      rw [mul_pow, ← pow_mul,
        show (g + (2*H+56) + 1) * 2 = 2*g + 4*H + 114 by omega]
    have e2 : (3^((H+4) + (2*H+56)))^2 = 3^120 * 729^H := by
      rw [← pow_mul, show ((H+4) + (2*H+56)) * 2 = 120 + 6*H by omega,
        pow_add, pow_mul]
      ring_nf
    rw [e1, e2]
    calc 1769481^2 * 2^(2*g + 4*H + 114)
        ≤ 1769481^2 * 2^(9*H + 136) := by
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_right (by decide)
          omega
      _ = (1769481^2 * 2^136) * 512^H := by
          rw [pow_add, pow_mul]; ring
      _ < 3^120 * 512^H := by
          apply Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ ≤ 3^120 * 729^H := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by decide) _
  by_contra h
  push Not at h
  exact absurd (Nat.pow_le_pow_left h 2) (not_le.mpr hsq)

theorem score89 : SparseDigitPath.score 89 = 2 := by decide

theorem short_of_phase {H g y0 n B : ℕ}
    (hg : 2 * g ≤ 5 * H + 22)
    (hy0unit : y0 % 3 ≠ 0)
    (hbound : 3^(H+4) * y0 ≤ 2^g * 89)
    (htravel : ∀ v : ℕ, shortcutStep^[g] (y0 + 2^g * v) = 89 + 3^(H+4) * v)
    (hX : 9 * B - 1 = 89 + 16 * 3^(H+4) * n)
    (hphase : ∃ u : ℕ, y0 + 1 + 2^(g+4) * n = 3^(2*H+56) * u) :
    ∃ U : ℕ, 0 < U ∧ 196609 * U < B ∧
      shortcutStep^[g+(2*H+56)] U = 9 * B - 1 := by
  set d := 2*H+56 with hd
  set Z := y0 + 2^(g+4) * n with hZ
  obtain ⟨u, hu⟩ := hphase
  have hZu : Z + 1 = 3^d * u := by omega
  have hu_pos : 0 < u := by
    by_contra h; rw [show u = 0 by omega, mul_zero] at hZu; omega
  set U := 2^d * u - 1 with hU
  have hU_pos : 0 < U := by
    have h1 : 1 < 2^d * u :=
      (Nat.one_lt_pow (by omega : d ≠ 0) (by decide : 1 < (2:ℕ))).trans_le
        (Nat.le_mul_of_pos_right _ hu_pos)
    omega
  have hZpos : 0 < Z := by
    have hy0 : y0 ≠ 0 := by rintro rfl; simp at hy0unit
    omega
  have htravelZ : shortcutStep^[g] Z = 9 * B - 1 := by
    have h1 : Z = y0 + 2^g * (16 * n) := by
      unfold Z; rw [pow_add 2 g 4]; ring
    rw [h1, htravel, hX]; ring
  have hhit : shortcutStep^[g+d] U = 9 * B - 1 := by
    rw [hU, iterate_add_apply, (Row314HeavyEscape.ascent d u hu_pos).1, ← hZu,
      Nat.add_sub_cancel, htravelZ]
  have hprice : 196609 * U < B := by
    have hZbound : 3^(H+4) * Z ≤ 2^g * (9 * B - 1) := by
      have e : 3^(H+4) * Z = 3^(H+4) * y0 + 2^g * (16 * 3^(H+4) * n) := by
        unfold Z; rw [pow_add 2 g 4]; ring
      rw [e, hX]
      calc 3^(H+4) * y0 + 2^g * (16 * 3^(H+4) * n)
          ≤ 2^g * 89 + 2^g * (16 * 3^(H+4) * n) :=
            Nat.add_le_add_right hbound _
        _ = 2^g * (89 + 16 * 3^(H+4) * n) := by ring
    have hmain : 3^((H+4)+d) * (9 * 196609 * U)
        < 3^((H+4)+d) * (9 * B - 1) := by
      calc 3^((H+4)+d) * (9 * 196609 * U)
          < 3^((H+4)+d) * (9 * 196609 * (2^d * u)) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            apply Nat.mul_lt_mul_of_pos_left _ (by norm_num)
            omega
        _ = 9 * 196609 * 2^d * (3^(H+4) * (Z+1)) := by
            rw [pow_add, hZu]; ring
        _ ≤ 9 * 196609 * 2^d * (2 * (2^g * (9 * B - 1))) := by
            apply Nat.mul_le_mul_left
            calc 3^(H+4) * (Z+1) ≤ 3^(H+4) * (2 * Z) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = 2 * (3^(H+4) * Z) := by ring
              _ ≤ 2 * (2^g * (9 * B - 1)) := Nat.mul_le_mul_left _ hZbound
        _ = (9 * 196609 * 2^(g+d+1)) * (9 * B - 1) := by
            rw [pow_add, pow_add]; ring
        _ < 3^((H+4)+d) * (9 * B - 1) := by
            apply Nat.mul_lt_mul_of_pos_right _ (by omega)
            exact price_exp hg
    have h9 : 9 * 196609 * U < 9 * B - 1 :=
      Nat.lt_of_mul_lt_mul_left hmain
    omega
  exact ⟨U, hU_pos, hprice, hhit⟩

theorem size_of_fit {H k : ℕ} (fit : Fits (4*H+56) k) :
    buyer k < 2^(24*H+446) := by
  have htower : tower k < width (4*H+56) * 3^((4*H+56)+5) := fit.2.2
  have hBlt : buyer k < tower k := by unfold tower buyer; omega
  have hwidth : width (4*H+56) = 2^(16*H+324) := by
    unfold width
    rw [show 4*(4*H+56)+100 = 16*H+324 by omega]
  have hpow : (3:ℕ)^((4*H+56)+5) ≤ 2^(8*H+122) := by
    have e : (8*H+122) = 2 * (4*H+61) := by omega
    rw [e, pow_mul, show (4*H+56) + 5 = 4*H+61 by omega]
    exact Nat.pow_le_pow_left (by norm_num) _
  calc buyer k < tower k := hBlt
    _ < width (4*H+56) * 3^((4*H+56)+5) := htower
    _ = 2^(16*H+324) * 3^((4*H+56)+5) := by rw [hwidth]
    _ ≤ 2^(16*H+324) * 2^(8*H+122) :=
        Nat.mul_le_mul_left _ hpow
    _ = 2^(24*H+446) := by rw [← pow_add, show 16*H+324+(8*H+122) = 24*H+446 by omega]

theorem member_of_fit {H g y0 r0 r j : ℕ}
    (hg : 2 * g ≤ 5 * H + 22)
    (hy0unit : y0 % 3 ≠ 0)
    (hbound : 3^(H+4) * y0 ≤ 2^g * 89)
    (htravel : ∀ v : ℕ, shortcutStep^[g] (y0 + 2^g * v) = 89 + 3^(H+4) * v)
    (hphase : ∀ s : ℕ, 3^(2*H+56) ∣ y0 + 1 + 2^(g+4) * (r0 + 3^(2*H+56) * s))
    (fit : Fits (4*H+56)
      (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * j))) :
    buyer (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * j)) < 2^(24*H+446) ∧
    S (buyer (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * j))) ∧
    Paid (buyer (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * j))) ∧
    Blocked H (buyer (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * j))) := by
  set k := 3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * j) with hk
  set n := r0 + 3^(2*H+56) * (r + width (4*H+56) * j) with hn
  have hkform : k = 3^H * n := by
    unfold k n
    rw [show (3:ℕ)^(3*H+56) = 3^H * 3^(2*H+56) by
      rw [← pow_add, show H+(2*H+56) = 3*H+56 by omega]]
    ring
  set B := buyer k with hB
  have hX : 9 * B - 1 = 89 + 16 * 3^(H+4) * n := by
    have e1 : 9 * B - 1 = 89 + 1296 * k := by
      show 9 * buyer k - 1 = 89 + 1296 * k
      unfold buyer; omega
    rw [e1, hkform, pow_add]; ring
  have hblocked : Blocked H B :=
    blocked (show H ≤ 4*H+56 by omega) ⟨n, hkform⟩ fit
  have hS : S B := SparseReversePaid.member hblocked
  obtain ⟨u, hu⟩ := hphase (r + width (4*H+56) * j)
  rw [← hn] at hu
  obtain ⟨U, hU_pos, hprice, hhit⟩ :=
    short_of_phase hg hy0unit hbound htravel hX ⟨u, hu⟩
  have hMixed : Mixed B :=
    ⟨(low fit).1, (low fit).2, U, g+(2*H+56), hU_pos, hprice, hhit⟩
  have hPaid : Paid B := mixed_paid hS hMixed
  exact ⟨size_of_fit fit, hS, hPaid, hblocked⟩

theorem injection (H : ℕ) :
    ∃ f : Fin (3^H) → {B : ℕ // B < 2^(24*H+446) ∧ S B ∧ Paid B ∧ Blocked H B},
      Function.Injective f := by
  obtain ⟨g, y0, hy0unit, hcost, hbound, htravel⟩ :=
    SparseDigitPath.read (H+4) 89 (by decide)
  rw [score89] at hcost
  have hg : 2 * g ≤ 5 * H + 22 := by omega
  obtain ⟨r0, hr0, hphase⟩ := inverse_residue (y0+1) (g+4) (2*H+56)
  have hA : 3^H * r0 < 3^(3*H+56) := by
    calc 3^H * r0 < 3^H * 3^(2*H+56) :=
          Nat.mul_lt_mul_of_pos_left hr0 (by positivity)
      _ = 3^(3*H+56) := by rw [← pow_add, show H+(2*H+56) = 3*H+56 by omega]
  obtain ⟨r, hfits⟩ := impose hA (show 3*H+56 ≤ 4*H+56 by omega)
  have hNM : (4*H+56) - (3*H+56) = H := by omega
  refine ⟨fun j => ⟨buyer (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * (j : ℕ))),
    member_of_fit hg hy0unit hbound htravel hphase
      (hfits (j : ℕ) (by rw [hNM]; exact j.isLt))⟩, ?_⟩
  intro i j hij
  have hBeq : buyer (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * (i : ℕ)))
      = buyer (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * (j : ℕ))) :=
    congrArg Subtype.val hij
  have hmono : StrictMono
      (fun t : ℕ => buyer (3^H * r0 + 3^(3*H+56) * (r + width (4*H+56) * t))) := by
    intro a b hab
    unfold buyer
    apply Nat.add_lt_add_left
    apply Nat.mul_lt_mul_of_pos_left _ (by norm_num)
    apply Nat.add_lt_add_left
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    apply Nat.add_lt_add_left
    exact Nat.mul_lt_mul_of_pos_left hab (by unfold width; positivity)
  exact Fin.ext (hmono.injective hBeq)

#print axioms inverse_residue
#print axioms price_exp
#print axioms short_of_phase
#print axioms size_of_fit
#print axioms member_of_fit
#print axioms injection

end CollatzConjecture.SparseHeightUniformCount
