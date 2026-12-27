import Mathlib

/-! # The two-orientation cell-28 tower: one dyadic cofactor residue per address

Part lean-836fcb9b3109. With `A = 27·3^j`, `D = 512·4^j` or `1024·4^j`, `S = 2^31`,
`U = 2^(31+d)`, `F = 4065589829`, `X0 = 458780416876107908`, `X1 = 3^40`, the tower
condition `X0 + X1 t = 11 + D m`, `A m = F + S w`, `w ≡ r (mod 2^d)` holds exactly on one
residue class `t ≡ τ (mod D U)` above an explicit threshold. Here `m0` and `τ` are the
modular-inverse residues `A m0 ≡ F + S r (mod U)` and `X1 τ + X0 ≡ 11 + D m0 (mod D U)`,
and `exists_m0`, `exists_tau` give such residues below their moduli. -/

namespace CollatzConjecture.CellTwentyEightTowerResidue

/-- Abstract form: any `A` prime to `U = S·2^d` and any `X1` prime to `D·U`. -/
theorem core {A D S U X0 X1 F t r d m0 tau : ℕ}
    (hU : U = S * 2^d) (hD : 0 < D)
    (hA : Nat.Coprime A U) (hX : Nat.Coprime X1 (D*U))
    (hm0 : A*m0 ≡ F + S*r [MOD U])
    (htau : X1*tau + X0 ≡ 11 + D*m0 [MOD D*U])
    (h11 : 11 ≤ X0) (hr : r < 2^d) :
    (∃ m w, X0 + X1*t = 11 + D*m ∧ A*m = F + S*w ∧ w % 2^d = r) ↔
      (t ≡ tau [MOD D*U] ∧ D*(F + S*r) ≤ A*(X0 + X1*t - 11)) := by
  constructor
  · rintro ⟨m, w, e1, e2, e3⟩
    have split : w = r + 2^d*(w/2^d) := by
      rw [← e3]; exact (Nat.mod_add_div w (2^d)).symm
    have am : A*m ≡ F + S*r [MOD U] := by
      have h : A*m = F + S*r + U*(w/2^d) := by
        rw [e2, hU]; conv_lhs => rw [split]
        ring
      unfold Nat.ModEq
      rw [h, Nat.add_mul_mod_self_left]
    have mm : m ≡ m0 [MOD U] :=
      Nat.ModEq.cancel_left_of_coprime hA.symm.gcd_eq_one (am.trans hm0.symm)
    have Dm : D*m ≡ D*m0 [MOD D*U] := Nat.ModEq.mul_left' D mm
    have chain : X1*t + X0 ≡ X1*tau + X0 [MOD D*U] := by
      have e : X1*t + X0 = 11 + D*m := by omega
      rw [e]
      exact (Nat.ModEq.add_left 11 Dm).trans htau.symm
    have tt : X1*t ≡ X1*tau [MOD D*U] := Nat.ModEq.add_right_cancel' X0 chain
    refine ⟨Nat.ModEq.cancel_left_of_coprime hX.symm.gcd_eq_one tt, ?_⟩
    have rw_ : r ≤ w := by rw [← e3]; exact Nat.mod_le w _
    have e4 : X0 + X1*t - 11 = D*m := by omega
    rw [e4]
    calc D*(F + S*r) ≤ D*(F + S*w) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left S rw_) F)
      _ = D*(A*m) := by rw [e2]
      _ = A*(D*m) := by ring
  · rintro ⟨tt, ineq⟩
    obtain ⟨N, hN⟩ : ∃ N, N = X0 + X1*t - 11 := ⟨_, rfl⟩
    rw [← hN] at ineq
    have eN : X0 + X1*t = 11 + N := by omega
    have c1 : 11 + N ≡ 11 + D*m0 [MOD D*U] := by
      rw [← eN, show X0 + X1*t = X1*t + X0 by ring]
      exact (Nat.ModEq.add_right X0 (Nat.ModEq.mul_left X1 tt)).trans htau
    have c2 : N ≡ D*m0 [MOD D*U] := Nat.ModEq.add_left_cancel' 11 c1
    have dvd : D ∣ N := by
      have h := Nat.ModEq.of_mul_right U c2
      exact Nat.modEq_zero_iff_dvd.mp
        (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D m0)))
    obtain ⟨m, hm⟩ := dvd
    have mm : m ≡ m0 [MOD U] :=
      Nat.ModEq.mul_left_cancel' hD.ne' (by rw [← hm]; exact c2)
    have am : A*m ≡ F + S*r [MOD U] := (Nat.ModEq.mul_left A mm).trans hm0
    have big : F + S*r ≤ A*m := by
      have h : D*(F + S*r) ≤ D*(A*m) := by
        rw [hm] at ineq
        calc D*(F + S*r) ≤ A*(D*m) := ineq
          _ = D*(A*m) := by ring
      exact Nat.le_of_mul_le_mul_left h hD
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' big).mp am.symm
    refine ⟨m, r + 2^d*q, by omega, ?_, ?_⟩
    · have h : A*m = (A*m - (F + S*r)) + (F + S*r) := (Nat.sub_add_cancel big).symm
      rw [h, hq, hU]
      ring
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- A residue `x < n` with `k x ≡ c (mod n)` whenever `k` is prime to `n > 1`. -/
theorem solve {k n : ℕ} (c : ℕ) (hk : Nat.Coprime k n) (hn : 1 < n) :
    ∃ x < n, k*x ≡ c [MOD n] := by
  have : NeZero n := ⟨by omega⟩
  let u := ZMod.unitOfCoprime k hk
  refine ⟨((u⁻¹ : (ZMod n)ˣ) * (c : ZMod n)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have hu : (k : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    rw [← ZMod.coe_unitOfCoprime k hk]; exact Units.mul_inv u
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, hu, one_mul]

def F : ℕ := 4065589829
def X0 : ℕ := 458780416876107908
def X1 : ℕ := 3^40

theorem coprimeA (j d : ℕ) : Nat.Coprime (27*3^j) (2^(31+d)) := by
  rw [show 27*3^j = 3^(j+3) by ring]
  exact Nat.Coprime.pow _ _ (by norm_num)

theorem D_pow {j D : ℕ} (hD : D = 512*4^j ∨ D = 1024*4^j) : ∃ e, D = 2^e := by
  rcases hD with h | h
  · exact ⟨9+2*j, by rw [h, pow_add, pow_mul]; norm_num⟩
  · exact ⟨10+2*j, by rw [h, pow_add, pow_mul]; norm_num⟩

theorem coprimeX {j D : ℕ} (hD : D = 512*4^j ∨ D = 1024*4^j) (d : ℕ) :
    Nat.Coprime X1 (D*2^(31+d)) := by
  obtain ⟨e, rfl⟩ := D_pow hD
  rw [← pow_add]
  exact Nat.Coprime.pow _ _ (by norm_num)

theorem exists_m0 (j d r : ℕ) :
    ∃ m0 < 2^(31+d), 27*3^j*m0 ≡ F + 2^31*r [MOD 2^(31+d)] :=
  solve _ (coprimeA j d) (Nat.one_lt_two_pow (by omega))

theorem exists_tau {j D : ℕ} (hD : D = 512*4^j ∨ D = 1024*4^j) (d m0 : ℕ) :
    ∃ tau < D*2^(31+d), X1*tau + X0 ≡ 11 + D*m0 [MOD D*2^(31+d)] := by
  obtain ⟨e, he⟩ := D_pow hD
  have big : 1 < D*2^(31+d) := by
    rw [he, ← pow_add]; exact Nat.one_lt_two_pow (by omega)
  obtain ⟨x, hx, hxc⟩ := solve (11 + D*m0 + (D*2^(31+d) - 1)*X0) (coprimeX hD d) big
  refine ⟨x, hx, ?_⟩
  have fold : (D*2^(31+d) - 1)*X0 + X0 = D*2^(31+d)*X0 := by
    rw [Nat.sub_one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left X0 (by omega))
  calc X1*x + X0 ≡ 11 + D*m0 + (D*2^(31+d) - 1)*X0 + X0 [MOD D*2^(31+d)] :=
        Nat.ModEq.add_right X0 hxc
    _ = 11 + D*m0 + D*2^(31+d)*X0 := by rw [Nat.add_assoc, fold]
    _ ≡ 11 + D*m0 [MOD D*2^(31+d)] := by
        unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]

/-- The cell-28 tower at address `r mod 2^d`: one residue class of `t` modulo `D·2^(31+d)`,
above the explicit threshold. -/
theorem tower (j d r t m0 tau D : ℕ) (hr : r < 2^d)
    (hD : D = 512*4^j ∨ D = 1024*4^j)
    (hm0 : 27*3^j*m0 ≡ F + 2^31*r [MOD 2^(31+d)])
    (htau : X1*tau + X0 ≡ 11 + D*m0 [MOD D*2^(31+d)]) :
    (∃ m w, X0 + X1*t = 11 + D*m ∧ 27*3^j*m = F + 2^31*w ∧ w % 2^d = r) ↔
      (t ≡ tau [MOD D*2^(31+d)] ∧ D*(F + 2^31*r) ≤ 27*3^j*(X0 + X1*t - 11)) := by
  obtain ⟨e, he⟩ := D_pow hD
  exact core (S := 2^31) (by rw [pow_add]) (by rw [he]; positivity) (coprimeA j d)
    (coprimeX hD d) hm0 htau (by unfold X0; norm_num) hr

#print axioms core
#print axioms solve
#print axioms exists_m0
#print axioms exists_tau
#print axioms tower

end CollatzConjecture.CellTwentyEightTowerResidue
