import Collatz.Community.Ledger.OneFamilySparseCharacterWords

namespace CollatzConjecture.OneFamilySparseCharacterTower

def amount (t : ℕ) := 195808117095+2^39*t

private theorem degree_eq (t : ℕ) : 2^27*degree t=15548057+amount t := by
  unfold degree amount
  omega

private theorem trit (k : ℕ) : 3^(k+24)=3^(k+14)*59049 := by
  rw [show k+24=(k+14)+10 by omega,pow_add]
  rfl

private theorem prime_powers (i j : ℕ) : (3^i).Coprime (2^j) :=
  ((by decide : Nat.Coprime 3 2).pow_left i).pow_right j

theorem phase_iff (k t : ℕ) : (∃ u s, Phase k t u s) ↔
    2^k*amount t ≡ 3^(k+14)*51463 [MOD 3^(k+24)] := by
  constructor
  · rintro ⟨u,s,hd,hu⟩
    have eqn : amount t=3^(k+14)*u := by rw [degree_eq] at hd; omega
    rw [trit,eqn,Nat.mul_left_comm]
    apply Nat.ModEq.mul_left'
    change (2^k*u)%59049=51463%59049
    rw [hu,Nat.add_mul_mod_self_left]
  · intro h
    rw [trit] at h
    have ha : 2^k*amount t ≡ 0 [MOD 3^(k+14)] := by
      have small := h.of_dvd (dvd_mul_right (3^(k+14)) 59049)
      exact small.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
    obtain ⟨u,hu⟩ := (prime_powers (k+14) k).dvd_of_dvd_mul_left
      (Nat.modEq_zero_iff_dvd.mp ha)
    rw [hu,Nat.mul_left_comm] at h
    have hh := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (Nat.pow_pos (by decide) : 0<3^(k+14))) h
    change (2^k*u)%59049=51463%59049 at hh
    exact ⟨u,(2^k*u)/59049,by rw [degree_eq,hu],by omega⟩

private theorem progression {a m : ℕ} (ha : 0<a) (hm : 0 < m) (co : a.Coprime m)
    (b s : ℕ) : ∃ r < m, ∀ t, (b+a*t ≡ s [MOD m]) ↔ t%m=r := by
  let root := Nat.chineseRemainder co b s
  let z := root.val + a*(m*(b+1))
  have za : z ≡ root.val [MOD a] := by
    change (root.val+a*(m*(b+1)))%a=root.val%a
    rw [Nat.add_mul_mod_self_left]
  have zm : z ≡ root.val [MOD m] := by
    change (root.val+a*(m*(b+1)))%m=root.val%m
    rw [Nat.mul_left_comm,Nat.add_mul_mod_self_left]
  have zb : b≤z := by
    have big := Nat.le_mul_of_pos_left (b+1) hm
    have big' := Nat.le_mul_of_pos_left (m*(b+1)) ha
    dsimp [z];omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' zb).mp (za.trans root.property.1).symm
  have zq : b+a*q=z := by omega
  have hq' : b+a*q ≡ s [MOD m] := zq ▸ zm.trans root.property.2
  refine ⟨q%m,Nat.mod_lt _ hm,fun t => ⟨?_,?_⟩⟩
  · intro y
    exact Nat.ModEq.cancel_left_of_coprime co.symm
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) (y.trans hq'.symm))
  · intro y
    exact ((Nat.ModEq.mul_left a (show t ≡ q [MOD m] from y)).add_left b).trans hq'

theorem pure_class (k : ℕ) : ∃ r<3^(k+24), ∀ t,
    (∃ u s, Phase k t u s) ↔ t%3^(k+24)=r := by
  obtain ⟨r,lt,law⟩ := progression (Nat.pow_pos (by decide) : 0<2^(k+39))
    (Nat.pow_pos (by decide) : 0<3^(k+24)) (prime_powers (k+24) (k+39)).symm
    (2^k*195808117095) (3^(k+14)*51463)
  refine ⟨r,lt,fun t => (phase_iff k t).trans ?_⟩
  have form : 2^k*amount t=2^k*195808117095+2^(k+39)*t := by
    unfold amount
    rw [pow_add]
    ring
  rw [form]
  exact law t

end CollatzConjecture.OneFamilySparseCharacterTower
