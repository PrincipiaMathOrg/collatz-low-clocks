import Collatz.Community.Ledger.MonksWords

/-! The complete power-of-two generation input for arithmetic-progression
sufficiency, proved for every power of three. -/

namespace CollatzConjecture.Monks

theorem order_two_ternary (n : ℕ) :
    orderOf (ZMod.unitOfCoprime 2
      ((show Nat.Coprime 2 3 by decide).pow_right (n + 1))) = 2 * 3 ^ n := by
  let u : (ZMod (3 ^ (n + 1)))ˣ := ZMod.unitOfCoprime 2
    ((show Nat.Coprime 2 3 by decide).pow_right (n + 1))
  change orderOf u = _
  have hu : (u : ZMod (3 ^ (n + 1))) = 2 := ZMod.coe_unitOfCoprime _ _
  have h2 : 2 ∣ orderOf u := by
    let f : ZMod (3 ^ (n + 1)) →+* ZMod 3 :=
      ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3)
    have hmap := orderOf_map_dvd (f.toMonoidHom.comp (Units.coeHom _)) u
    have ho : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hh : (f.toMonoidHom.comp (Units.coeHom _)) u = (2 : ZMod 3) := by
      change f (u : ZMod (3 ^ (n + 1))) = 2
      rw [hu, map_ofNat]
    simpa only [hh, ho] using hmap
  have h4 : orderOf (u ^ 2) = 3 ^ n := by
    rw [← orderOf_units]
    change orderOf ((u : ZMod (3 ^ (n + 1))) ^ 2) = _
    rw [hu]
    convert ZMod.orderOf_one_add_prime (by decide : Nat.Prime 3) (by decide) n using 1; norm_num
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) h2] at h4
  have hd := Nat.div_mul_cancel h2
  rw [h4] at hd
  omega

theorem two_generates_ternary_units (r : ℕ) (u : (ZMod (3 ^ r))ˣ) :
    ∃ k : ℕ, (2 : ZMod (3 ^ r)) ^ k = u := by
  cases r with
  | zero => refine ⟨0, ?_⟩; change (1 : ZMod 1) = _; exact Subsingleton.elim _ _
  | succ n =>
      let v : (ZMod (3 ^ (n + 1)))ˣ := ZMod.unitOfCoprime 2
        ((show Nat.Coprime 2 3 by decide).pow_right (n + 1))
      have ho : orderOf v = Fintype.card (ZMod (3 ^ (n + 1)))ˣ := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
        simpa [v, Nat.mul_comm] using order_two_ternary n
      let f : Fin (orderOf v) → (ZMod (3 ^ (n + 1)))ˣ := fun k => v ^ (k : ℕ)
      have hi : Function.Injective f := by
        intro a b hab
        exact Fin.ext (pow_injOn_Iio_orderOf a.isLt b.isLt hab)
      have hs : Function.Surjective f := by
        exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, by simpa using ho⟩).surjective
      obtain ⟨k, hk⟩ := hs u
      refine ⟨k, ?_⟩
      have hc := congrArg (fun z : (ZMod (3 ^ (n + 1)))ˣ => (z : ZMod (3 ^ (n + 1)))) hk
      simpa [f, v, ZMod.coe_unitOfCoprime] using hc

theorem two_power_modEq (r z : ℕ) (hz : ¬3 ∣ z) :
    ∃ k : ℕ, Nat.ModEq (3 ^ r) (2 ^ k) z := by
  have hc : Nat.Coprime z (3 ^ r) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hz).symm.pow_right r
  obtain ⟨k, hk⟩ := two_generates_ternary_units r (ZMod.unitOfCoprime z hc)
  refine ⟨k, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa [ZMod.coe_unitOfCoprime] using hk

theorem two_power_unit_multiple (r x y bound : ℕ)
    (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) :
    ∃ k : ℕ, bound ≤ k ∧ Nat.ModEq (3 ^ r) (2 ^ k * x) y := by
  have hcx : Nat.Coprime x (3 ^ r) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hx).symm.pow_right r
  have hcy : Nat.Coprime y (3 ^ r) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hy).symm.pow_right r
  let u : (ZMod (3 ^ r))ˣ := ZMod.unitOfCoprime x hcx
  let v : (ZMod (3 ^ r))ˣ := ZMod.unitOfCoprime y hcy
  obtain ⟨k, hk⟩ := two_generates_ternary_units r (v * u⁻¹)
  let t : (ZMod (3 ^ r))ˣ := ZMod.unitOfCoprime 2
    ((show Nat.Coprime 2 3 by decide).pow_right r)
  have ht : 0 < orderOf t := orderOf_pos t
  refine ⟨k + orderOf t * bound, ?_, ?_⟩
  · have hh : bound ≤ orderOf t * bound := by simpa using Nat.mul_le_mul_right bound ht
    omega
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have hp : (2 : ZMod (3 ^ r)) ^ (orderOf t * bound) = 1 := by
    have h := congrArg (fun z : (ZMod (3 ^ r))ˣ => (z : ZMod (3 ^ r))) (pow_orderOf_eq_one t)
    have h' : (2 : ZMod (3 ^ r)) ^ orderOf t = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one,
        show (t : ZMod (3 ^ r)) = 2 from ZMod.coe_unitOfCoprime _ _] using h
    rw [pow_mul, h', one_pow]
  rw [pow_add, hp, mul_one, hk]
  change (v : ZMod (3 ^ r)) * ↑(u⁻¹) * ↑u = ↑v
  simp [mul_assoc]

end CollatzConjecture.Monks

/-! Finite modular control by positive inverse branch words. -/

namespace CollatzConjecture.Monks

variable {R : Type*} [CommRing R]

def evenPerm (u : Rˣ) : Equiv.Perm R where
  toFun x := (u : R) * x
  invFun x := (↑u⁻¹ : R) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

def oddPerm (u v : Rˣ) : Equiv.Perm R where
  toFun x := (↑v⁻¹ : R) * ((u : R) * x - 1)
  invFun x := (↑u⁻¹ : R) * ((v : R) * x + 1)
  left_inv x := by simp [mul_sub, ← mul_assoc]
  right_inv x := by simp [mul_add, ← mul_assoc]

def wordPerm (u v : Rˣ) : List Bool → Equiv.Perm R
  | [] => 1
  | false :: w => evenPerm u * wordPerm u v w
  | true :: w => oddPerm u v * wordPerm u v w

theorem wordPerm_append (u v : Rˣ) (a b : List Bool) :
    wordPerm u v (a ++ b) = wordPerm u v a * wordPerm u v b := by
  induction a with
  | nil => simp [wordPerm]
  | cons c a ih => cases c <;> simp [wordPerm, ih, mul_assoc]

theorem wordPerm_wordPow (u v : Rˣ) (w : List Bool) (k : ℕ) :
    wordPerm u v (wordPow w k) = wordPerm u v w ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow, wordPerm_append, ih, pow_succ']

theorem wordPerm_replicate (u v : Rˣ) (c : Bool) (k : ℕ) :
    wordPerm u v (List.replicate k c) =
      (if c then oddPerm u v else evenPerm u) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => cases c <;> simp [List.replicate_succ, wordPerm, ih, pow_succ']

theorem wordPerm_equation (u v : Rˣ) (hu : (u : R) = 2) (hv : (v : R) = 3)
    (w : List Bool) (x : R) :
    (3 : R) ^ oddCount w * wordPerm u v w x + (correction w : R) = 2 ^ w.length * x := by
  induction w with
  | nil => simp [wordPerm, oddCount, correction]
  | cons c w ih =>
      cases c with
      | false =>
          simp only [wordPerm, Equiv.Perm.mul_apply, evenPerm, Equiv.coe_fn_mk,
            oddCount, correction, Nat.cast_mul, Nat.cast_ofNat, List.length_cons, pow_succ, hu]
          linear_combination 2 * ih
      | true =>
          have hh : (3 : R) * (↑v⁻¹ : R) = 1 := by rw [← hv]; simp
          simp only [wordPerm, Equiv.Perm.mul_apply, oddPerm, Equiv.coe_fn_mk,
            oddCount, correction, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat, List.length_cons, pow_succ, hu]
          linear_combination 2 * ih + (3 : R) ^ oddCount w *
            ((2 : R) * wordPerm u v w x - 1) * hh

theorem Path.residue {m : ℕ} (u v : (ZMod m)ˣ)
    (hu : (u : ZMod m) = 2) (hv : (v : ZMod m) = 3)
    {w : List Bool} {a x : ℕ} (h : Path w a x) :
    (a : ZMod m) = wordPerm u v w (x : ZMod m) := by
  have he := congrArg (fun z : ℕ => (z : ZMod m)) h.equation
  push_cast at he
  have hw := wordPerm_equation u v hu hv w (x : ZMod m)
  have hc : (3 : ZMod m) ^ oddCount w * (a : ZMod m) =
      3 ^ oddCount w * wordPerm u v w (x : ZMod m) := by
    linear_combination he - hw
  have hc' := congrArg (fun z : ZMod m => (↑(v⁻¹) : ZMod m) ^ oddCount w * z) hc
  simpa [← hv, ← mul_assoc, ← mul_pow] using hc'

theorem finite_inverse_power {G : Type*} [Group G] [Finite G] (g : G) :
    g ^ (orderOf g - 1) = g⁻¹ := by
  apply (mul_left_injective g)
  change g ^ (orderOf g - 1) * g = g⁻¹ * g
  rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]

theorem exists_translation_word {m : ℕ} [NeZero m]
    (u v : (ZMod m)ˣ) (hu : (u : ZMod m) = 2) (hv : (v : ZMod m) = 3) :
    ∃ w : List Bool, 0 < oddCount w ∧ ∀ x : ZMod m, wordPerm u v w x = x + 1 := by
  let E := evenPerm u
  let O := oddPerm u v
  let c : List Bool := true :: false ::
    (List.replicate (orderOf O - 1) true ++ List.replicate (orderOf E - 1) false)
  have hc : wordPerm u v c = O * E * O⁻¹ * E⁻¹ := by
    simp only [c, wordPerm, wordPerm_append, wordPerm_replicate,
      ite_true, Bool.false_eq_true, ite_false, finite_inverse_power, mul_assoc, E, O]
  have ho (y : ZMod m) : (3 : ZMod m) * O y = 2 * y - 1 := by
    change 3 * (↑v⁻¹ * (↑u * y - 1)) = _
    rw [← hv, ← mul_assoc]
    simp [hu]
  have he (y : ZMod m) : E y = 2 * y := by simp [E, evenPerm, hu]
  have hcval (x : ZMod m) : wordPerm u v c x = x + (↑v⁻¹ : ZMod m) := by
    rw [hc]
    let a := E⁻¹ x
    let b := O⁻¹ a
    have ha : 2 * a = x := by rw [← he]; exact E.apply_symm_apply x
    have hb : 2 * b = 3 * a + 1 := by
      have h := ho b
      rw [show O b = a from O.apply_symm_apply a] at h
      linear_combination -h
    change O (E b) = x + ↑v⁻¹
    apply (v.isUnit.mul_right_inj).mp
    rw [hv, ho, he]
    have hv' : (3 : ZMod m) * (↑v⁻¹ : ZMod m) = 1 := by rw [← hv]; simp
    linear_combination 2 * hb + 3 * ha - hv'
  refine ⟨wordPow c 3, ?_, ?_⟩
  · simp [oddCount_wordPow, c, oddCount]
  · intro x
    simp only [wordPow, wordPerm_append, wordPerm, mul_one, Equiv.Perm.mul_apply,
      hcval]
    have hv' : (3 : ZMod m) * (↑v⁻¹ : ZMod m) = 1 := by rw [← hv]; simp
    linear_combination hv'

theorem translation_word_power {m : ℕ} (u v : (ZMod m)ˣ) (w : List Bool)
    (hw : ∀ x : ZMod m, wordPerm u v w x = x + 1) (k : ℕ) (x : ZMod m) :
    wordPerm u v (wordPow w k) x = x + (k : ZMod m) := by
  induction k with
  | zero => simp [wordPow, wordPerm]
  | succ k ih =>
      rw [wordPow, wordPerm_append, Equiv.Perm.mul_apply, ih, hw]
      push_cast
      ring

theorem zero_control_odd (m a : ℕ) (hm : 0 < m) (hm2 : ¬2 ∣ m) (hm3 : ¬3 ∣ m) :
    ∃ w : List Bool, 0 < oddCount w ∧ m ∣ 3 ^ oddCount w * a + correction w := by
  let : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2)
  let v := ZMod.unitOfCoprime 3 ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm3)
  have hu : (u : ZMod m) = 2 := ZMod.coe_unitOfCoprime _ _
  have hv : (v : ZMod m) = 3 := ZMod.coe_unitOfCoprime _ _
  obtain ⟨t, ht, htrans⟩ := exists_translation_word u v hu hv
  refine ⟨wordPow t (a + m), ?_, ?_⟩
  · rw [oddCount_wordPow]; exact Nat.mul_pos (by omega) ht
  · rw [← ZMod.natCast_eq_zero_iff]
    have he := wordPerm_equation u v hu hv (wordPow t (a + m)) 0
    rw [translation_word_power u v t htrans] at he
    simpa using he

end CollatzConjecture.Monks

/-! Integral realization of modular inverse words, with prescribed ternary
residue and arbitrarily large positive starting point. -/

namespace CollatzConjecture.Monks

theorem zero_control (m a : ℕ) (hm : 0 < m) (hm3 : ¬3 ∣ m) :
    ∃ w : List Bool, 0 < oddCount w ∧ m ∣ 3 ^ oddCount w * a + correction w := by
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
      by_cases hm2 : 2 ∣ m
      · let b := m / 2
        have hb : 0 < b := by dsimp [b]; omega
        have hbm : b < m := Nat.div_lt_self hm (by decide)
        have heq : m = 2 * b := (Nat.mul_div_cancel' hm2).symm
        have hb3 : ¬3 ∣ b := fun h => hm3 (heq ▸ dvd_mul_of_dvd_right h 2)
        by_cases ha : Even a
        · obtain ⟨w, hw, hd⟩ := ih b hbm (a / 2) hb hb3
          refine ⟨false :: w, hw, ?_⟩
          have hae : a = 2 * (a / 2) := by rw [Nat.even_iff] at ha; omega
          rw [heq, oddCount, correction, hae]
          convert Nat.mul_dvd_mul_left 2 hd using 1; ring
        · obtain ⟨w, hw, hd⟩ := ih b hbm ((3 * a + 1) / 2) hb hb3
          refine ⟨true :: w, by simp [oddCount], ?_⟩
          have hae : 2 * ((3 * a + 1) / 2) = 3 * a + 1 := by
            rw [Nat.even_iff] at ha; omega
          have hs := congrArg (fun z : ℕ => 3 ^ oddCount w * z) hae
          have hh : 3 ^ oddCount (true :: w) * a + correction (true :: w) =
              2 * (3 ^ oddCount w * ((3 * a + 1) / 2) + correction w) := by
            simp only [oddCount, correction, pow_succ]
            nlinarith only [hs]
          rw [heq, hh]
          exact Nat.mul_dvd_mul_left 2 hd
      · exact zero_control_odd m a hm hm2 hm3

theorem realize_word (w : List Bool) (hw : 0 < oddCount w)
    (x : ℕ) (hx : 0 < x) (hx3 : ¬3 ∣ x) (q r L : ℕ) :
    ∃ k a : ℕ, L < a ∧ Path w a (2 ^ k * x) ∧ Nat.ModEq (3 ^ r) a q := by
  let h := oddCount w
  let c := correction w
  let H := 3 ^ h
  have hH : 0 < H := by dsimp [H]; positivity
  have hc : ¬3 ∣ c := correction_not_dvd_three w hw
  have hX : ¬3 ∣ 2 ^ w.length * x := by
    intro hd
    rcases (show Nat.Prime 3 by decide).dvd_mul.mp hd with hd | hd
    · exact (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow hd)
    · exact hx3 hd
  have hq : ¬3 ∣ H * q + c := by
    have hh : 3 ∣ H * q := dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.ne_of_gt hw)) q
    exact fun hd => hc ((Nat.dvd_add_iff_right hh).mpr hd)
  obtain ⟨k, hk, hmod⟩ := two_power_unit_multiple (h + r)
    (2 ^ w.length * x) (H * q + c) (H * (L + 1) + c) hX hq
  let N := 2 ^ k * (2 ^ w.length * x)
  have hNgrow : H * (L + 1) + c < N := by
    have hp : k < 2 ^ k := Nat.lt_two_pow_self
    have hfac : 1 ≤ 2 ^ w.length * x := Nat.succ_le_iff.mpr (by positivity)
    have hn : 2 ^ k ≤ N := by
      dsimp [N]
      simpa using Nat.mul_le_mul_left (2 ^ k) hfac
    omega
  have hcN : c ≤ N := by omega
  have hdiv : H ∣ N - c := by
    have hm : Nat.ModEq H N c := by
      have hm := hmod.of_dvd (pow_dvd_pow 3 (Nat.le_add_right h r))
      exact hm.trans (by simp [Nat.ModEq, H, Nat.add_mod])
    exact (Nat.modEq_iff_dvd' hcN).mp hm.symm
  let a := (N - c) / H
  have he : H * a + c = N := by
    dsimp [a]
    rw [Nat.mul_div_cancel' hdiv]
    omega
  have ha : L < a := by nlinarith only [he, hNgrow, hH]
  have hpath : Path w a (2 ^ k * x) := by
    apply path_of_equation w a _ (by omega)
    change H * a + c = _
    rw [he]
    dsimp [N]
    ring
  refine ⟨k, a, ha, hpath, ?_⟩
  have hmod' : Nat.ModEq (H * 3 ^ r) (H * a + c) (H * q + c) := by
    simpa only [H, pow_add, he] using hmod
  exact Nat.ModEq.mul_left_cancel' hH.ne' (hmod'.add_right_cancel' c)

end CollatzConjecture.Monks

/-! Actual ordinary-map predecessors, including a ternary unit divisible by
every specified modulus coprime to three. -/

namespace CollatzConjecture.Monks

open Function

def Precedes (a x : ℕ) : Prop := ∃ j : ℕ, collatzStep^[j] a = x

theorem Precedes.trans {a x y : ℕ} (hax : Precedes a x) (hxy : Precedes x y) :
    Precedes a y := by
  obtain ⟨i, hi⟩ := hax
  obtain ⟨j, hj⟩ := hxy
  exact ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩

theorem Path.precedes {w : List Bool} {a x : ℕ} (h : Path w a x) : Precedes a x := by
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate w.length a
  exact ⟨j, hj.trans h.iterate⟩

theorem two_power_precedes (x k : ℕ) : Precedes (2 ^ k * x) x :=
  ⟨k, iterate_collatzStep_two_pow_mul x k⟩

theorem exists_unit_forward (n : ℕ) (hn : 0 < n) :
    ∃ x : ℕ, 0 < x ∧ ¬3 ∣ x ∧ Precedes n x := by
  suffices hs : ∃ j x : ℕ, 0 < x ∧ ¬3 ∣ x ∧ shortcutStep^[j] n = x by
    obtain ⟨j, x, hx, hx3, hj⟩ := hs
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
    exact ⟨x, hx, hx3, i, hi.trans hj⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn3 : 3 ∣ n
      · by_cases he : Even n
        · have hp : 0 < n / 2 := by rw [Nat.even_iff] at he; omega
          have hl : n / 2 < n := Nat.div_lt_self hn (by decide)
          obtain ⟨j, x, hx, hx3, hj⟩ := ih (n / 2) hl hp
          refine ⟨j + 1, x, hx, hx3, ?_⟩
          rw [iterate_succ_apply, shortcutStep, ite_eq_left he, hj]
        · let x := (3 * n + 1) / 2
          have hx : 0 < x := by dsimp [x]; omega
          have heq : 2 * x = 3 * n + 1 := by
            dsimp [x]; rw [Nat.even_iff] at he; omega
          have hx3 : ¬3 ∣ x := by
            intro hd
            have hd' : 3 ∣ 3 * n + 1 := heq ▸ dvd_mul_of_dvd_right hd 2
            have h1 : 3 ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right 3 n)).mpr hd'
            norm_num at h1
          exact ⟨1, x, hx, hx3, by simp [shortcutStep, he, x]⟩
      · exact ⟨0, n, hn, hn3, rfl⟩

theorem unit_predecessor_multiple_odd (m x : ℕ)
    (hm : 0 < m) (hm2 : ¬2 ∣ m) (hm3 : ¬3 ∣ m)
    (hx : 0 < x) (hx3 : ¬3 ∣ x) :
    ∃ z : ℕ, 0 < z ∧ m ∣ z ∧ ¬3 ∣ z ∧ Precedes z x := by
  let : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2)
  let v := ZMod.unitOfCoprime 3 ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm3)
  have hu : (u : ZMod m) = 2 := ZMod.coe_unitOfCoprime _ _
  have hv : (v : ZMod m) = 3 := ZMod.coe_unitOfCoprime _ _
  obtain ⟨t, ht, htrans⟩ := exists_translation_word u v hu hv
  let w := [true] ++ wordPow t m
  have hw : 0 < oddCount w := by simp [w, oddCount]
  obtain ⟨k, a, ha, hpath, _⟩ := realize_word w hw x hx hx3 0 0 0
  let l := (2 ^ k * x) % m
  have hl : l < m := Nat.mod_lt _ hm
  have hw' : w = ([true] ++ wordPow t l) ++ wordPow t (m - l) := by
    rw [List.append_assoc, ← wordPow_add, Nat.add_sub_of_le hl.le]
  rw [hw', path_append_iff] at hpath
  obtain ⟨z, hpref, hsuf⟩ := hpath
  have hz : 0 < z := hpref.target_pos ha
  have hz3 : ¬3 ∣ z := hpref.target_unit_three (by simp [oddCount])
  have hzmod := hsuf.residue u v hu hv
  rw [translation_word_power u v t htrans] at hzmod
  have hz0 : (z : ZMod m) = 0 := by
    rw [hzmod, Nat.cast_sub hl.le]
    have hlcast : (l : ZMod m) = (2 ^ k * x : ℕ) := ZMod.natCast_mod _ _
    rw [hlcast]
    simp
  exact ⟨z, hz, (ZMod.natCast_eq_zero_iff z m).mp hz0, hz3,
    hsuf.precedes.trans (two_power_precedes x k)⟩

theorem unit_predecessor_multiple (m x : ℕ)
    (hm : 0 < m) (hm3 : ¬3 ∣ m) (hx : 0 < x) (hx3 : ¬3 ∣ x) :
    ∃ z : ℕ, 0 < z ∧ m ∣ z ∧ ¬3 ∣ z ∧ Precedes z x := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      by_cases hm2 : 2 ∣ m
      · let b := m / 2
        have hb : 0 < b := by dsimp [b]; omega
        have hbm : b < m := Nat.div_lt_self hm (by decide)
        have heq : m = 2 * b := (Nat.mul_div_cancel' hm2).symm
        have hb3 : ¬3 ∣ b := fun h => hm3 (heq ▸ dvd_mul_of_dvd_right h 2)
        obtain ⟨z, hz, hdz, hz3, hzx⟩ := ih b hbm hb hb3
        refine ⟨2 * z, by omega, ?_, ?_, ?_⟩
        · rw [heq]; exact Nat.mul_dvd_mul_left 2 hdz
        · exact fun hd => hz3 ((show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left hd)
        · exact (show Precedes (2 * z) z from
            by simpa using two_power_precedes z 1).trans hzx
      · exact unit_predecessor_multiple_odd m x hm hm2 hm3 hx hx3

end CollatzConjecture.Monks

namespace CollatzConjecture.Monks

open Function

theorem residue_predecessor (B A x L : ℕ) (hB : 0 < B)
    (hx : 0 < x) (hx3 : ¬3 ∣ x) :
    ∃ a : ℕ, L < a ∧ Nat.ModEq B a A ∧ Precedes a x := by
  obtain ⟨e, m, hm3, hBm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB.ne' 3 (by decide)
  have hm : 0 < m := by nlinarith [pow_pos (by decide : 0 < (3 : ℕ)) e]
  obtain ⟨z, hz, hmz, hz3, hzx⟩ := unit_predecessor_multiple m x hm hm3 hx hx3
  obtain ⟨w, hw, hctrl⟩ := zero_control m A hm hm3
  obtain ⟨k, a, ha, hpath, htern⟩ := realize_word w hw z hz hz3 A e L
  have hma : m ∣ 3 ^ oddCount w * a + correction w := by
    rw [hpath.equation]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hmz _) _
  have hrest : Nat.ModEq m a A := by
    have he : Nat.ModEq m (3 ^ oddCount w * a) (3 ^ oddCount w * A) :=
      (hma.modEq_zero_nat.trans hctrl.zero_modEq_nat).add_right_cancel' (correction w)
    have hco : Nat.Coprime m (3 ^ oddCount w) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm3).symm.pow_right _
    exact Nat.ModEq.cancel_left_of_coprime hco he
  have hco : Nat.Coprime (3 ^ e) m :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm3).pow_left e
  refine ⟨a, ha, ?_, hpath.precedes.trans ((two_power_precedes z k).trans hzx)⟩
  rw [hBm]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨htern, hrest⟩

/-- Every positive orbit merges with an arbitrarily large member of the
specified progression; the clocks are ordinary Collatz clocks. -/
theorem progression_merger_above (A B n L : ℕ) (hB : 0 < B) (hn : 0 < n) :
    ∃ k i j : ℕ, L < A + B * k ∧
      collatzStep^[i] n = collatzStep^[j] (A + B * k) := by
  obtain ⟨x, hx, hx3, hnx⟩ := exists_unit_forward n hn
  obtain ⟨a, ha, hmod, hax⟩ := residue_predecessor B A x (max A L) hB hx hx3
  have hAa : A ≤ a := by omega
  have hd : B ∣ a - A := hmod.symm.dvd'
  obtain ⟨k, hk⟩ := hd
  have hae : a = A + B * k := by omega
  obtain ⟨i, hi⟩ := hnx
  obtain ⟨j, hj⟩ := hax
  exact ⟨k, i, j, by omega, by rw [← hae]; exact hi.trans hj.symm⟩

end CollatzConjecture.Monks
