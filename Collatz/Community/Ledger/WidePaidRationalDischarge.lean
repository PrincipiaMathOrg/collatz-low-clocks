import Collatz.Community.Ledger.RationalSubspaceDischarge
import Collatz.Community.Ledger.CZRational23

/-! The rational two-prime Corvaja–Zannier bound from the landed Subspace Theorem. -/

/-! The two-coordinate specialization used for the rational `{2,3}`-unit estimate. -/

namespace CollatzConjecture.WidePaidRationalCover

open Finset HV06Subspace HV06RationalSubspace

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem pnorm_pow_dvd {p : ℕ} [Fact p.Prime]
    (hp : pnorm p (p : ℚ) = ((p : ℝ)⁻¹)) {k : ℕ} {a : ℤ}
    (hd : (p : ℤ)^k ∣ a) : pnorm p (a : ℚ) ≤ ((p : ℝ)^k)⁻¹ := by
  obtain ⟨b,rfl⟩ := hd
  push_cast
  rw [pnorm_mul, pnorm_pow, hp, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (pnorm_int_le p b)

private theorem coordinate_product_bound {ε A δ : ℝ} (hε : 0 < ε)
    {U V : ℤ} {i j : ℕ} (hA : 2 ≤ A) (hδ : δ < A^(-ε))
    (hU : 0 < U) (hV : V ≠ 0) (hUV : |(V : ℝ)| ≤ U) (hsize : (U : ℝ) ≤ 2*A)
    (h3 : (3 : ℤ)^j ∣ U) (h2 : (2 : ℤ)^i ∣ U+V)
    (hmul : (U : ℝ)*|(V : ℝ)| ≤ 2*δ*((2 : ℝ)^i*3^j)) :
    rawProduct (fun _ : Fin 2 => 1) 1 (![U,V] : Fin 2 → ℤ)
      ≤ 2*(sourceSize (![U,V] : Fin 2 → ℤ))^(-ε/2) := by
  have hVq : (V : ℚ) ≠ 0 := by exact_mod_cast hV
  have hcancel := (pnorm_pos 2 hVq).ne'
  have hraw :
      rawProduct (fun _ : Fin 2 => 1) 1 (![U,V] : Fin 2 → ℤ) =
        (|(U : ℝ)| * |(V : ℝ)|) * (pnorm 2 ((U : ℚ)+V)*pnorm 2 (U : ℚ))*
          (pnorm 3 (U : ℚ)*pnorm 3 (V : ℚ)) := by
    simp only [rawProduct, Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
    rw [← mul_assoc (pnorm 2 ((U : ℚ)+V)), mul_div_cancel_right₀ _ hcancel]
  have hu : (0 : ℝ) < U := by exact_mod_cast hU
  rw [hraw, abs_of_pos hu]
  have hdyadic : pnorm 2 ((U : ℚ)+V) ≤ ((2 : ℝ)^i)⁻¹ := by
    simpa using pnorm_pow_dvd (p := 2) (by simpa only [Nat.cast_ofNat, one_div] using pnorm_two_two) h2
  have hternary : pnorm 3 (U : ℚ) ≤ ((3 : ℝ)^j)⁻¹ :=
    pnorm_pow_dvd (p := 3) (by simpa only [Nat.cast_ofNat, one_div] using pnorm_three_three) h3
  have hlocal : pnorm 2 ((U : ℚ)+V)*pnorm 2 (U : ℚ) ≤ ((2 : ℝ)^i)⁻¹ :=
    (mul_le_of_le_one_right (pnorm_nonneg _ _) (pnorm_int_le _ U)).trans hdyadic
  have hlocal' : pnorm 3 (U : ℚ)*pnorm 3 (V : ℚ) ≤ ((3 : ℝ)^j)⁻¹ :=
    (mul_le_of_le_one_right (pnorm_nonneg _ _) (pnorm_int_le _ V)).trans hternary
  have hp : (0 : ℝ) < (2 : ℝ)^i*3^j := by positivity
  have hsize_eq : sourceSize (![U,V] : Fin 2 → ℤ) = (U : ℝ) := by
    unfold sourceSize
    apply le_antisymm
    · apply ciSup_le
      intro k
      fin_cases k
      · simpa [abs_of_pos hu]
      · simpa using hUV
    · simpa [abs_of_pos hu] using
        (le_ciSup (f := fun k : Fin 2 => |((![U,V] : Fin 2 → ℤ) k : ℝ)|)
          (Finite.bddAbove_range _) (0 : Fin 2))
  rw [hsize_eq]
  have hpowers : (U : ℝ)^(-ε/2) ≥ A^(-ε) := by
    have hA0 : 0 ≤ A := by linarith
    have hUA : (U : ℝ) ≤ A^2 :=
      hsize.trans (by nlinarith [mul_nonneg hA0 (sub_nonneg.mpr hA)])
    calc
      A^(-ε) = (A^2)^(-ε/2) := by
        rw [← Real.rpow_natCast_mul hA0 2]
        congr 1 <;> ring
      _ ≤ (U : ℝ)^(-ε/2) := Real.rpow_le_rpow_of_nonpos hu hUA (by linarith)
  calc
    _ ≤ (U : ℝ)* |(V : ℝ)| * ((2 : ℝ)^i)⁻¹*((3 : ℝ)^j)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlocal (by positivity)) hlocal'
        (mul_nonneg (pnorm_nonneg _ _) (pnorm_nonneg _ _)) (by positivity)
    _ = ((U : ℝ)* |(V : ℝ)|) / ((2 : ℝ)^i*3^j) := by rw [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ 2*δ := (div_le_iff₀ hp).mpr hmul
    _ ≤ 2*(U : ℝ)^(-ε/2) := by linarith

/-- All integer points in the numerical range used by the rational two-prime
approximation obey one of finitely many nonzero rational relations. -/
theorem finite_coordinate_relations
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Finset (ℚ × ℚ), (∀ r ∈ R, r ≠ (0,0)) ∧
      ∀ {U V : ℤ} {i j : ℕ} {A δ : ℝ},
        2 ≤ A → δ < A^(-ε) →
        0 < U → V ≠ 0 → |(V : ℝ)| ≤ U → (U : ℝ) ≤ 2*A →
        (3 : ℤ)^j ∣ U → (2 : ℤ)^i ∣ U+V →
        (U : ℝ)*|(V : ℝ)| ≤ 2*δ*((2 : ℝ)^i*3^j) →
        ∃ r ∈ R, r.1*(U : ℚ) + r.2*(V : ℚ) = 0 := by
  classical
  obtain ⟨T,hT,hcover⟩ := finite_integer_cover (fun _ : Fin 2 => (1 : ℚ)) 1
    one_ne_zero 2 (by norm_num) (ε/2) (by linarith)
  choose coeff hcoeff hvanish using fun S : ↥T => proper_subspace_form (hT S.1 S.2)
  let relation (S : ↥T) : ℚ × ℚ := (coeff S 0, coeff S 1)
  refine ⟨T.attach.image relation, ?_, ?_⟩
  · intro r hr hzero
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hr
    apply hcoeff S
    funext k
    fin_cases k
    · exact congrArg Prod.fst hzero
    · exact congrArg Prod.snd hzero
  intro U V i j A δ hA hδ hU hV hUV hsize h3 h2 hmul
  have hV' : (![U,V] : Fin 2 → ℤ) 1 ≠ 0 := hV
  have hbound : rawProduct (fun _ : Fin 2 => 1) 1 (![U,V] : Fin 2 → ℤ)
      ≤ 2*(sourceSize (![U,V] : Fin 2 → ℤ))^(-(ε/2)) := by
    simpa only [neg_div] using coordinate_product_bound hε hA hδ hU hV hUV hsize h3 h2 hmul
  obtain ⟨S,hS,hpoint⟩ := hcover (![U,V] : Fin 2 → ℤ) hV' hbound
  let W : ↥T := ⟨S,hS⟩
  refine ⟨relation W, Finset.mem_image.mpr ⟨W, Finset.mem_attach _ _, rfl⟩, ?_⟩
  simpa [relation, Fin.sum_univ_two] using
    hvanish W (fun k => ((![U,V] : Fin 2 → ℤ) k : ℚ)) hpoint

end CollatzConjecture.WidePaidRationalCover

/-! Integer coordinates for the rational two-prime approximation exceptions. -/
namespace CollatzConjecture.CorvajaZannier
private theorem split_powers {A D : ℕ} (ap : 1 < A) (dp : 1 < D)
    (cop : Nat.Coprime A D) (au : IsUnit23 A) (du : IsUnit23 D) :
    ∃ i j : ℕ, (A=3^j ∧ D=2^i) ∨ (D=3^j ∧ A=2^i) := by
  obtain ⟨a,b,rfl⟩ := au
  obtain ⟨c,d,rfl⟩ := du
  have clash (q l r : ℕ) (h : 1 < q) (hl : q ∣ l) (hr : q ∣ r) (hc : Nat.Coprime l r) : False := by have hd := Nat.dvd_gcd hl hr; rw [hc.gcd_eq_one, Nat.dvd_one] at hd; omega
  have two : a = 0 ∨ c = 0 := by by_contra! hn; exact clash 2 _ _ (by decide) (dvd_mul_of_dvd_left (dvd_pow_self _ hn.1) _) (dvd_mul_of_dvd_left (dvd_pow_self _ hn.2) _) cop
  have three : b = 0 ∨ d = 0 := by by_contra! hn; exact clash 3 _ _ (by decide) (dvd_mul_of_dvd_right (dvd_pow_self _ hn.1) _) (dvd_mul_of_dvd_right (dvd_pow_self _ hn.2) _) cop
  rcases two with rfl | rfl <;> rcases three with rfl | rfl
  · simp at ap
  · exact ⟨c,b,Or.inl ⟨by simp,by simp⟩⟩
  · exact ⟨a,d,Or.inr ⟨by simp,by simp⟩⟩
  · simp at dp

private theorem coordinate_geometry {X Y U V : ℤ} {D δ : ℝ} (dpos : 0 < D)
    (size : D < (X:ℝ)) (distance : |(Y:ℝ)-X| = D*δ) (half : δ ≤ 1/2)
    (orient : (U=X ∧ V=Y-X) ∨ (U=Y ∧ V=X-Y)) :
    0 < U ∧ |(V:ℝ)/(U:ℝ)|/2 ≤ δ ∧ |(V:ℝ)| ≤ U ∧
      (U:ℝ) ≤ 2*X ∧ |(V:ℝ)| = D*δ := by
  have v : |(V:ℝ)| = D*δ := by rcases orient with ⟨_,rfl⟩|⟨_,rfl⟩ <;> push_cast <;> first | exact distance | exact (abs_sub_comm _ _).trans distance
  have diff := abs_le.mp (distance.le.trans (mul_le_mul_of_nonneg_left half dpos.le))
  have bounds : D/2 < (U:ℝ) ∧ (U:ℝ) ≤ 2*X := by rcases orient with ⟨rfl,_⟩|⟨rfl,_⟩ <;> constructor <;> linarith [diff.1,diff.2]
  have up : (0:ℝ) < U := by linarith [bounds.1]
  have dp : 0 ≤ δ := nonneg_of_mul_nonneg_right (v ▸ abs_nonneg (V:ℝ)) dpos
  refine ⟨by exact_mod_cast up, ?_, ?_, bounds.2, v⟩
  · rw [abs_div, abs_of_pos up, div_div, div_le_iff₀ (by positivity), v]; nlinarith [mul_nonneg dp (sub_nonneg.mpr bounds.1.le)]
  · rw [v]; nlinarith [mul_le_mul_of_nonneg_left half dpos.le,bounds.1]

private theorem select_coordinates {A D h : ℕ} (k : ℤ) {i j : ℕ}
    (split : (A=3^j ∧ D=2^i) ∨ (D=3^j ∧ A=2^i)) :
    let X : ℤ := h*A
    let Y : ℤ := k*D
    ∃ U V : ℤ, ((U=X ∧ V=Y-X) ∨ (U=Y ∧ V=X-Y)) ∧
      (3:ℤ)^j ∣ U ∧ (2:ℤ)^i ∣ U+V ∧
        (2:ℝ)^i*3^j=(A:ℝ)*D := by
  dsimp only
  rcases split with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · push_cast
    refine ⟨(h:ℤ)*3^j,k*2^i-h*3^j,Or.inl ⟨rfl,rfl⟩,⟨h,by ring⟩,⟨k,by ring⟩,by ring⟩
  · push_cast
    refine ⟨k*3^j,(h:ℤ)*2^i-k*3^j,Or.inr ⟨rfl,rfl⟩,⟨k,by ring⟩,⟨h,by ring⟩,by ring⟩

/-- Multiplying the exceptional distance by its multiplier leaves a bound in the single height parameter. -/
theorem exception_scaled {ε : ℝ} {p : ℚ × ℕ} (bad : Exception ε p) :
    (p.2:ℝ)*distNearestInt ((p.2:ℝ)*(p.1:ℝ)) <
      ((p.2:ℝ)*height p.1)^(-ε) := by
  have hp : (0:ℝ) < p.2 := by exact_mod_cast (show 0 < p.2 from bad.2.1)
  have H := one_le_height p.1
  have est := mul_lt_mul_of_pos_left bad.2.2.2.2 hp
  apply est.trans_eq
  rw [Real.mul_rpow hp.le (by linarith),show -1-ε = -1+ -ε by ring, Real.rpow_add hp, Real.rpow_neg_one]; field_simp

/-- Orient the integer numerator and the rounded multiple of the denominator so that the
first coordinate is divisible by the full power of three and the sum by the full power of two. -/
theorem exceptional_coordinates {ε : ℝ} (he : 0 < ε) {p : ℚ × ℕ} (bad : Exception ε p) :
    ∃ U V : ℤ, ∃ i j : ℕ, 0 < U ∧ V ≠ 0 ∧
      |(V:ℝ)/(U:ℝ)|/2 ≤ distNearestInt ((p.2:ℝ)*(p.1:ℝ)) ∧
      |(V:ℝ)| ≤ U ∧ (U:ℝ) ≤ 2*((p.2:ℝ)*height p.1) ∧
      2 ≤ (p.2:ℝ)*height p.1 ∧ (3:ℤ)^j ∣ U ∧ (2:ℤ)^i ∣ U+V ∧
      (U:ℝ)*|(V:ℝ)| ≤ 2*(p.2:ℝ)*distNearestInt ((p.2:ℝ)*(p.1:ℝ))*((2:ℝ)^i*3^j) := by
  obtain ⟨α,h⟩ := p
  let A := α.num.natAbs
  let D := α.den
  let x := (h:ℝ)*(α:ℝ)
  let δ := distNearestInt x
  let k := round x
  let X : ℤ := (h:ℤ)*A
  let Y : ℤ := k*D
  have unit : IsRational23 α := bad.1
  have dp : 0 < D := α.den_pos
  have dr : (0:ℝ) < D := by exact_mod_cast dp
  have dq : (0:ℚ) < D := by exact_mod_cast dp
  have hp : 1 ≤ h := bad.2.1
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have aeq : (A:ℤ) = α.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr unit.1).le
  have valQ : α = (A:ℚ)/D := by have e := α.num_div_den.symm; rw [←aeq,Int.cast_natCast] at e; exact e
  have hq : (h:ℚ)*α = X/D := by rw [valQ]; dsimp [X]; push_cast; ring
  have xr : x = (X:ℝ)/D := by simpa only [x,Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,Rat.cast_intCast] using congrArg (fun q : ℚ => (q:ℝ)) hq
  have sizeQ : (D:ℚ) < X := by have e := bad.2.2.1; change 1 < (h:ℚ)*α at e; rw [hq,lt_div_iff₀ dq,one_mul] at e; exact e
  have size : (D:ℝ) < X := by exact_mod_cast sizeQ
  have nonint : ((h:ℚ)*α).den ≠ 1 := bad.2.2.2.1
  have Dlarge : 1 < D := by
    by_contra! e
    have ed : D=1 := by omega
    exact nonint (by rw [hq,ed]; simp)
  have ne : Y ≠ X := by
    intro e
    have eq : (k:ℚ)*D=(X:ℚ) := by exact_mod_cast e
    exact nonint (by rw [hq,(div_eq_iff dq.ne').mpr eq.symm]; simp)
  have dx : (D:ℝ)*x = X := by rw [xr]; field_simp
  have distance : |(Y:ℝ)-X| = D*δ := by
    rw [abs_sub_comm]
    change |(X:ℝ)-Y| = D*|x-(k:ℝ)|
    conv_rhs => rw [←abs_of_pos dr,←abs_mul]
    congr 1
    dsimp only [Y]
    push_cast
    linarith only [dx]
  have lower : (1:ℝ) ≤ D*δ := by rw [←distance,←Int.cast_sub,←Int.cast_abs]; exact_mod_cast (show (1:ℤ) ≤ |Y-X| by have z := abs_pos.mpr (sub_ne_zero.mpr ne); omega)
  have half : δ ≤ 1/2 := abs_sub_round x
  have dnn : 0 ≤ δ := abs_nonneg _
  have H := one_le_height α
  have small : (h:ℝ)*δ < 1 := (exception_scaled bad).trans_le (Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le h1 H) (by linarith))
  have ap : 1 < A := by
    by_contra! lo
    have q : (A:ℝ) ≤ 1 := by exact_mod_cast lo
    have ex : (X:ℝ) ≤ h := by
      dsimp only [X]
      push_cast
      simpa using mul_le_mul_of_nonneg_left q (by linarith : (0:ℝ) ≤ h)
    linarith [mul_le_mul_of_nonneg_right (size.le.trans ex) dnn]
  obtain ⟨i,j,split⟩ := split_powers ap Dlarge α.reduced unit.2.1 unit.2.2
  obtain ⟨U,V,choice,h3,h2,powers⟩ := select_coordinates (h:=h) k split
  change (U=X ∧ V=Y-X) ∨ (U=Y ∧ V=X-Y) at choice
  obtain ⟨up,ratio,vle,ule,ve⟩ := coordinate_geometry dr size distance half choice
  have nv : V ≠ 0 := by
    rcases choice with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact sub_ne_zero.mpr ne
    · exact sub_ne_zero.mpr ne.symm
  have Xr : (X:ℝ) = (h:ℝ)*A := by simp [X]
  have Aheight : (A:ℝ) ≤ height α := by exact_mod_cast (le_max_left A D)
  have scale : (2:ℝ) ≤ (h:ℝ)*height α := by
    have hd : (2:ℝ) ≤ height α := by
      exact_mod_cast ((show 2 ≤ D from Dlarge).trans (le_max_right A D))
    exact hd.trans (by simpa using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (height α)))
  refine ⟨U,V,i,j,up,nv,ratio,vle,?_,scale,h3,h2,?_⟩
  · rw [Xr] at ule
    exact ule.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Aheight (Nat.cast_nonneg h)) (by norm_num))
  · change (U:ℝ)*|(V:ℝ)| ≤ 2*(h:ℝ)*δ*((2:ℝ)^i*3^j)
    rw [ve,powers]
    rw [Xr] at ule
    nlinarith only [mul_le_mul_of_nonneg_right ule (mul_nonneg dr.le dnn)]


end CollatzConjecture.CorvajaZannier

/-! Turn a finite set of rational line relations into a finite set of exceptions. -/
namespace CollatzConjecture.CorvajaZannier

private noncomputable def relationGap (r : ℚ × ℚ) : ℝ :=
  |((r.1 / r.2 : ℚ) : ℝ)| / 2

private theorem relation_gap {r : ℚ × ℚ} (hr : r ≠ (0, 0))
    {U V : ℤ} (hU : 0 < U) (hV : V ≠ 0)
    (equation : r.1 * (U : ℚ) + r.2 * (V : ℚ) = 0) :
    0 < relationGap r ∧ relationGap r = |(V : ℝ) / (U : ℝ)| / 2 := by
  have hUq : (U : ℚ) ≠ 0 := by exact_mod_cast hU.ne'
  have hVq : (V : ℚ) ≠ 0 := by exact_mod_cast hV
  have ha : r.1 ≠ 0 := by
    intro ha
    have hb : r.2 * (V : ℚ) = 0 := by simpa [ha] using equation
    exact hr (Prod.ext ha ((mul_eq_zero.mp hb).resolve_right hVq))
  have hb : r.2 ≠ 0 := by
    intro hb
    have ha : r.1 * (U : ℚ) = 0 := by simpa [hb] using equation
    exact hr (Prod.ext ((mul_eq_zero.mp ha).resolve_right hUq) hb)
  have ratio : (V : ℚ) / U = -(r.1 / r.2) := by
    field_simp
    linarith only [equation]
  have realRatio : (V : ℝ) / U = -((r.1 / r.2 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast] using
      congrArg (fun q : ℚ => (q : ℝ)) ratio
  refine ⟨div_pos (abs_pos.mpr (by exact_mod_cast div_ne_zero ha hb)) (by norm_num), ?_⟩
  simp only [relationGap, realRatio, abs_neg]

private theorem exception_height_lt {ε δ : ℝ} (hε : 0 < ε)
    {p : ℚ × ℕ} (hp : Exception ε p) (hδ : 0 < δ)
    (lower : δ ≤ distNearestInt ((p.2 : ℝ) * (p.1 : ℝ))) :
    (height p.1 : ℝ) * (p.2 : ℝ) < δ ^ ((-ε)⁻¹) := by
  have hH : 0 < (height p.1 : ℝ) := zero_lt_one.trans_le (one_le_height p.1)
  have hh₁ : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp.2.1
  have hh : (0 : ℝ) < p.2 := zero_lt_one.trans_le hh₁
  have scaledLower : δ ≤ (p.2 : ℝ) * distNearestInt ((p.2 : ℝ) * (p.1 : ℝ)) :=
    lower.trans (le_mul_of_one_le_left (hδ.le.trans lower) hh₁)
  have scaledUpper : (p.2 : ℝ) * distNearestInt ((p.2 : ℝ) * (p.1 : ℝ)) <
      ((height p.1 : ℝ) * (p.2 : ℝ)) ^ (-ε) := by
    simpa only [mul_comm (p.2 : ℝ) (height p.1 : ℝ)] using exception_scaled hp
  exact (Real.lt_rpow_inv_iff_of_neg (mul_pos hH hh) hδ (neg_lt_zero.mpr hε)).2
    (scaledLower.trans_lt scaledUpper)

private theorem finite_height_mul_le (B : ℝ) :
    {p : ℚ × ℕ | 1 ≤ p.2 ∧ (height p.1 : ℝ) * (p.2 : ℝ) ≤ B}.Finite := by
  let n := ⌈B⌉₊
  let codes := (Finset.Icc (-(n : ℤ)) (n : ℤ)).product
    ((Finset.range (n + 1)).product (Finset.range (n + 1)))
  refine (codes.finite_toSet.image (fun t => ((t.1 : ℚ) / (t.2.1 : ℚ), t.2.2))).subset ?_
  intro p hp
  refine ⟨(p.1.num, p.1.den, p.2), ?_, Prod.ext p.1.num_div_den rfl⟩
  have hprod : height p.1 * p.2 ≤ n := by exact_mod_cast hp.2.trans (Nat.le_ceil B)
  have hH : height p.1 ≤ n := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_one.trans_le hp.1)).trans hprod
  have h₁ : 1 ≤ height p.1 := p.1.den_pos.trans_le (le_max_right ..)
  have hh : p.2 ≤ n := (Nat.le_mul_of_pos_left _ (Nat.zero_lt_one.trans_le h₁)).trans hprod
  have hnum : |p.1.num| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_max_left p.1.num.natAbs p.1.den).trans hH
  change (p.1.num, p.1.den, p.2) ∈ codes
  exact Finset.mk_mem_product (Finset.mem_Icc.mpr (abs_le.mp hnum))
    (Finset.mk_mem_product (Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right ..).trans hH)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hh)))

/-- A finite family of rational lines controlling the rounding error gives finitely many
exceptional pairs for the given positive exponent. -/
theorem finite_exceptions_of_relations {ε : ℝ} (hε : 0 < ε)
    (relations : Finset (ℚ × ℚ)) (nonzero : ∀ r ∈ relations, r ≠ (0, 0))
    (cover : ∀ p : ℚ × ℕ, Exception ε p →
      ∃ U V : ℤ, 0 < U ∧ V ≠ 0 ∧
        |(V : ℝ) / (U : ℝ)| / 2 ≤ distNearestInt ((p.2 : ℝ) * (p.1 : ℝ)) ∧
        ∃ r ∈ relations, r.1 * (U : ℚ) + r.2 * (V : ℚ) = 0) :
    CZRational23With ε := by
  change {p : ℚ × ℕ | Exception ε p}.Finite
  let box (r : ℚ × ℚ) : Set (ℚ × ℕ) :=
    {p | 1 ≤ p.2 ∧ (height p.1 : ℝ) * (p.2 : ℝ) ≤ (relationGap r) ^ ((-ε)⁻¹)}
  have finite : (⋃ r ∈ (relations : Set (ℚ × ℚ)), box r).Finite :=
    relations.finite_toSet.biUnion fun r _ => finite_height_mul_le _
  refine finite.subset ?_
  intro p hp
  obtain ⟨U, V, hU, hV, lower, r, hr, equation⟩ := cover p hp
  obtain ⟨positive, gap⟩ := relation_gap (nonzero r hr) hU hV equation
  have close : relationGap r ≤ distNearestInt ((p.2 : ℝ) * (p.1 : ℝ)) := gap.le.trans lower
  exact Set.mem_iUnion₂.mpr ⟨r, hr, hp.2.1, (exception_height_lt hε hp positive close).le⟩

/-- The rational two-prime approximation bound follows from the landed rational
Subspace Theorem for every positive exponent. -/
theorem rational23With {ε : ℝ} (hε : 0 < ε) : CZRational23With ε := by
  obtain ⟨relations, nonzero, related⟩ := WidePaidRationalCover.finite_coordinate_relations hε
  apply finite_exceptions_of_relations hε relations nonzero
  intro p bad
  obtain ⟨U, V, i, j, positive, nonvanishing, lower, le, upper, scale, ternary, dyadic, product⟩ :=
    exceptional_coordinates hε bad
  refine ⟨U, V, positive, nonvanishing, lower, ?_⟩
  apply related (i := i) (j := j) scale (exception_scaled bad) positive nonvanishing le upper ternary dyadic
  simpa only [mul_assoc] using product

/-- The exponent used by the wide-family count. -/
theorem rational23 : CZRational23 :=
  rational23With (by norm_num)

#print axioms rational23With
#print axioms rational23

end CollatzConjecture.CorvajaZannier
