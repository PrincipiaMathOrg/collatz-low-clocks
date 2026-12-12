import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.CollatzArbitraryDepthFootprint

/-! A single seed-11 donor gives an odd-period progression at every footprint depth. -/

namespace CollatzConjecture.FootprintOddPeriod

open CollatzArbitraryDepthFootprint (InFootH3)
open Row224HeightThreeAboveFourCerts (H3Node IsH3ToH3Gate allH3Nodes h3Nodes1)
open ThreeHeightSixGateCertificates (Gate value)

private def node11 : H3Node := h3Nodes1[2]'(by decide)
private def donor11 : Gate := node11.gates[13]'(by decide)

private theorem node11_mem : node11 ∈ allH3Nodes := by
  simp only [allH3Nodes, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.getElem_mem (by decide))))

private theorem donor11_mem : donor11 ∈ node11.gates :=
  List.getElem_mem (by decide)

theorem seed11_donor (u : ℕ) :
    IsH3ToH3Gate (244 + 576 * (11 + 36 * u)) (244 + 576 * (56216 + 177147 * u)) := by
  refine ⟨node11, node11_mem, donor11, donor11_mem, u, ?_, ?_, by decide, by decide⟩
  · change 244 + 576 * (11 + 36 * u) = 6580 + 20736 * u
    omega
  · change 244 + 576 * (56216 + 177147 * u) = 32380660 + 102036672 * u
    omega

private theorem progression_inter (r a : ℕ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hc : n.Coprime m) : ∃ k v : ℕ, 0 < v ∧ r + n * k = a + m * v := by
  obtain ⟨y, hyr, hya⟩ := Nat.chineseRemainder hc r a
  let jump := (r + a + 1) * n * m
  have hjump : r + a + 1 ≤ jump :=
    (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_right _ hm)
  have hmodn : jump ≡ 0 [MOD n] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨(r + a + 1) * m, by dsimp [jump]; ring⟩
  have hmodm : jump ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨(r + a + 1) * n, by dsimp [jump]; ring⟩
  have hnr : r ≡ y + jump [MOD n] := by simpa only [Nat.add_zero] using (hyr.add hmodn).symm
  have hma : a ≡ y + jump [MOD m] := by simpa only [Nat.add_zero] using (hya.add hmodm).symm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add (by omega)).mp hnr
  obtain ⟨v, hv⟩ := (Nat.modEq_iff_exists_eq_add (by omega)).mp hma
  refine ⟨k, v, Nat.pos_of_ne_zero ?_, hk.symm.trans hv⟩
  intro hv0
  simp only [hv0, Nat.mul_zero, Nat.add_zero] at hv
  omega

private theorem bounded_progression_residue (r z : ℕ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hc : n.Coprime m) (hz : z < m) : ∃ k < m, (r + n * k) % m = z := by
  obtain ⟨k, v, _, heq⟩ := progression_inter r z hn hm hc
  have hmod : (r + n * (k % m)) % m = (r + n * k) % m :=
    ((Nat.mod_modEq k m).mul_left n).add_left r
  refine ⟨k % m, Nat.mod_lt _ hm, ?_⟩
  rw [hmod, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

/-- An odd-period progression meets a prescribed residue modulo `2 ^ e` before its
parameter itself reaches `2 ^ e`. -/
theorem exists_progression_modEq (r p e z : ℕ) (hp : 0 < p) (hco : p.Coprime 2)
    (hz : z < 2 ^ e) : ∃ k < 2 ^ e, (r + p * k) % (2 ^ e) = z :=
  bounded_progression_residue r z hp (Nat.two_pow_pos e) (hco.pow_right e) hz

/-- The source parameter of seed 11 has an odd-period progression at each depth. -/
theorem seed11_progression (d : ℕ) :
    ∃ r : ℕ, r ≤ 19683 ^ d ∧
      ∀ k : ℕ, InFootH3 d (244 + 576 * (11 + 36 * (r + 19683 ^ d * k))) := by
  induction d with
  | zero =>
    refine ⟨0, Nat.zero_le _, fun k => ?_⟩
    change (244 + 576 * (11 + 36 * (0 + 19683 ^ 0 * k))) % 576 = 244
    omega
  | succ d ih =>
    obtain ⟨r, hrbound, hr⟩ := ih
    have hco : Nat.Coprime (19683 ^ d) 4 := (by decide : Nat.Coprime 19683 4).pow_left d
    obtain ⟨k₀, hk₀, hmod⟩ :=
      bounded_progression_residue r 1 (Nat.pow_pos (by decide)) (by decide : 0 < 4) hco (by decide)
    let v₀ := (r + 19683 ^ d * k₀) / 4
    have heq : r + 19683 ^ d * k₀ = 1 + 4 * v₀ := by
      change r + 19683 ^ d * k₀ = 1 + 4 * ((r + 19683 ^ d * k₀) / 4)
      omega
    have hv₀ : v₀ + 1 ≤ 19683 ^ d := by
      have hsmall := Nat.mul_le_mul_left (19683 ^ d) (show k₀ ≤ 3 by omega)
      omega
    have hstart : 6482 + 19683 * v₀ ≤ 19683 ^ (d + 1) := by
      rw [pow_succ]
      have hsmall := Nat.mul_le_mul_left 19683 hv₀
      omega
    refine ⟨6482 + 19683 * v₀, hstart, fun k => ?_⟩
    have caller := hr (k₀ + 4 * k)
    have halign : r + 19683 ^ d * (k₀ + 4 * k) = 1 + 4 * (v₀ + 19683 ^ d * k) := by
      calc
        _ = (r + 19683 ^ d * k₀) + 4 * (19683 ^ d * k) := by ring
        _ = _ := by rw [heq]; ring
    rw [halign] at caller
    have htarget : 11 + 36 * (6482 + 19683 * v₀ + 19683 ^ (d + 1) * k) =
        56216 + 177147 * (1 + 4 * (v₀ + 19683 ^ d * k)) := by
      rw [pow_succ]
      ring
    rw [htarget]
    exact Or.inl ⟨_, caller, seed11_donor _⟩

/-- Every footprint contains a full progression in `t` whose step is coprime to 2. -/
theorem odd_progression (d : ℕ) :
    ∃ r p : ℕ, r ≤ 2 * p ∧ p ≤ 3 ^ (9 * d + 2) ∧ 0 < p ∧ p.Coprime 2 ∧
      ∀ k, InFootH3 d (244 + 576 * (r + p * k)) := by
  cases d with
  | zero =>
    refine ⟨0, 1, by decide, by decide, by decide, by decide, fun k => ?_⟩
    change (244 + 576 * (0 + 1 * k)) % 576 = 244
    omega
  | succ d =>
    obtain ⟨r, hrbound, hr⟩ := seed11_progression d
    have hco : Nat.Coprime (177147 * 19683 ^ d) 2 :=
      (by decide : Nat.Coprime 177147 2).mul_left ((by decide : Nat.Coprime 19683 2).pow_left d)
    have hstart : 56216 + 177147 * r ≤ 2 * (177147 * 19683 ^ d) := by
      have hpos : 1 ≤ 19683 ^ d := Nat.one_le_pow d 19683 (by decide)
      omega
    have hpbound : 177147 * 19683 ^ d ≤ 3 ^ (9 * (d + 1) + 2) := by
      rw [show (177147 : ℕ) = 3 ^ 11 by decide, show (19683 : ℕ) = 3 ^ 9 by decide,
        ← pow_mul, ← pow_add, show 11 + 9 * d = 9 * (d + 1) + 2 by omega]
    refine ⟨56216 + 177147 * r, 177147 * 19683 ^ d,
      hstart, hpbound, Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), hco, fun k => ?_⟩
    have ht : 56216 + 177147 * r + 177147 * 19683 ^ d * k =
        56216 + 177147 * (r + 19683 ^ d * k) := by ring
    rw [ht]
    exact Or.inl ⟨_, hr k, seed11_donor _⟩

/-- Every deepest footprint meets each dyadic congruence for the anchor `a = 1`
at arbitrarily large indices. -/
theorem arbitrarily_large_a1_congruent (d g T : ℕ) :
    ∃ t w : ℕ, T ≤ t ∧ 0 < w ∧ InFootH3 d (244 + 576 * t) ∧ 35 + 81 * t = 1 + 2 ^ g * w := by
  obtain ⟨r, p, _, _, hp, hp2, hr⟩ := odd_progression d
  let R := r + p * T
  have hco : Nat.Coprime (81 * p) (2 ^ g) :=
    ((by decide : Nat.Coprime 81 2).mul_left hp2).pow_right g
  obtain ⟨k, w, hw, heq⟩ := progression_inter (35 + 81 * R) 1
    (Nat.mul_pos (by decide) hp) (Nat.two_pow_pos g) hco
  refine ⟨r + p * (T + k), w, ?_, hw, hr (T + k), ?_⟩
  · have hT := Nat.le_mul_of_pos_left T hp
    have hstep := Nat.mul_le_mul_left p (Nat.le_add_right T k)
    omega
  · calc
      _ = (35 + 81 * R) + (81 * p) * k := by dsimp [R]; ring
      _ = _ := heq

#print axioms seed11_donor
#print axioms seed11_progression
#print axioms odd_progression
#print axioms exists_progression_modEq
#print axioms arbitrarily_large_a1_congruent

end CollatzConjecture.FootprintOddPeriod
