import Collatz.Community.Ledger.ExactJoin

/-!
# Exact joins at the precision boundary

For positive excess, the last inverse odd step strictly underspends its
allowance. The resulting strict size bound permits equality in the digit
precision test. The abstract criterion with a non-strict size bound still
requires strict precision.
-/

namespace CollatzConjecture.JoinWeak
open ExactJoin

variable {q R r k t m y : ℕ} {w : List Bool} {Q X B : ℝ}

theorem error_pos (q : ℕ) (w : List Bool) : 0 < error q w := by
  induction w using List.reverseRecOn with
  | nil => simp [error,offset]
  | append_singleton u b ih =>
    rw [error_snoc]
    have gp : 0 < gain q u := by unfold gain; positivity
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> positivity

/-- Remove trailing doubles, then charge the last odd at its actual
preceding gain. No legality assumption is used. -/
theorem error_strict (positive : 1 ≤ r) (odds : w.count true = q+r)
    (proper : ProperBound q w Q) :
    0 < error q w ∧ error q w < 1+(r:ℝ)*Q/2 := by
  refine ⟨error_pos q w,?_⟩
  induction w using List.reverseRecOn with
  | nil => simp at odds; omega
  | append_singleton u b ih =>
    have sub : ProperBound q u Q := by
      rintro v s a rfl
      exact proper v (s++[b]) a (by simp)
    rw [error_snoc]
    cases b with
    | false =>
      simp at odds
      simpa using ih odds sub
    | true =>
      simp at odds
      have hi := (error_bound sub).2
      rw [Nat.sub_eq_zero_of_le (by omega : q ≤ u.count true),pow_zero] at hi
      have last : gain q u < Q := proper u [] true rfl
      have eq : r = u.count true-q+1 := by omega
      simp only [ite_true,eq]
      push_cast
      linarith only [hi,last]

theorem defect_strict (positive : 1 ≤ r) (rise : 2^q*((m:ℝ)+1) = 3^q*X)
    (odds : w.count true = q+r) (len : w.length = q+t)
    (proper : ProperBound q w Q)
    (endpoint : 0 ≤ X - (3:ℝ)^r/2^t*y ∧ X - (3:ℝ)^r/2^t*y ≤ 1+(r:ℝ)*Q/2) :
    |(defect m y w:ℝ)| < 2^t * 3^q * (1+(r:ℝ)*Q/2) := by
  obtain ⟨lo,hi⟩ := error_strict positive odds proper
  rw [defect_eq rise odds len,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^t*3^q)]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [abs_lt]
  exact ⟨by linarith only [endpoint.1,hi],by linarith only [endpoint.2,lo]⟩

/-- A strict size bound and a weak precision bound suffice. -/
theorem join_of_strict_size
    (checked : ∃ u v z, w = u++v ∧ u.count true = q+R ∧ Run m u z)
    (matched : ∃ u v, w = u++v ∧ v.length = k ∧ itinerary k y = v)
    (size : |(defect m y w:ℝ)| < 2^t * 3^q * B)
    (precision : (2:ℝ)^t * B ≤ 2^k * 3^R) : Run m w y := by
  have hp : (0:ℝ) < 2^t * 3^q := by positivity
  obtain ⟨b,hb,lt⟩ := exists_between ((div_lt_iff₀ hp).mpr
    (by rw [mul_comm B]; exact size : |(defect m y w:ℝ)| < B * (2^t * 3^q)))
  apply join_of_size checked matched _ ((mul_lt_mul_of_pos_left lt
    (by positivity : (0:ℝ) < 2^t)).trans_le precision)
  rw [mul_comm (2^t * 3^q)]
  exact ((div_lt_iff₀ hp).mp hb).le

/-- Positive excess permits a non-strict precision test with the original
closed endpoint interval. -/
theorem weak_join (positive : 1 ≤ r) (rise : 2^q*((m:ℝ)+1) = 3^q*X)
    (odds : w.count true = q+r) (len : w.length = q+t)
    (proper : ProperBound q w Q)
    (endpoint : 0 ≤ X - (3:ℝ)^r/2^t*y ∧ X - (3:ℝ)^r/2^t*y ≤ 1+(r:ℝ)*Q/2)
    (checked : ∃ u v z, w = u++v ∧ u.count true = q+R ∧ Run m u z)
    (matched : ∃ u v, w = u++v ∧ v.length = k ∧ itinerary k y = v)
    (precision : (2:ℝ)^t * (1+(r:ℝ)*Q/2) ≤ 2^k * 3^R) :
    itinerary w.length y = w ∧ step^[w.length] y = m :=
  join_of_strict_size checked matched
    (defect_strict positive rise odds len proper endpoint) precision

end CollatzConjecture.JoinWeak

/-!
# Precision forces the two checked portions to overlap

Only the count and length of the proposed inverse word, its proper gain
bound and the weak precision test for positive excess are needed. In particular there is
no assumption that the word, prefix or suffix has a legal orbit.
-/

namespace CollatzConjecture.JoinPrecision
open ExactJoin

variable {q R r k t : ℕ} {u v w : List Bool} {Q B : ℝ}

private theorem offset_lower (w : List Bool) :
    (3:ℝ)^(w.count true) ≤ (offset w:ℝ) + 2^w.length := by
  induction w with
  | nil => simp [offset]
  | cons b u ih =>
    have hp : 0 < (2:ℝ)^u.length := by positivity
    cases b <;> simp [offset,pow_succ] <;> linarith only [ih,hp]

theorem gain_le_error (q : ℕ) (w : List Bool) : gain q w ≤ error q w := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (offset_lower w) (by positivity)) (by positivity)

theorem error_mono (q : ℕ) (split : w = u++v) : error q u ≤ error q w := by
  subst w
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton s b ih =>
    rw [← List.append_assoc,error_snoc]
    apply ih.trans
    apply le_add_of_nonneg_right
    cases b <;> simp [gain]
    positivity


theorem depth (positive : 1 ≤ r) (odds : w.count true = q+r) (len : w.length = q+t)
    (proper : ProperBound q w Q) (split : w = u++v) (count : u.count true = q+R)
    (precision : (2:ℝ)^t * (1+(r:ℝ)*Q/2) ≤ 2^k * 3^R) :
    v.length < k ∧ 1+(r:ℝ)*Q/2 ≤ 2^(k-v.length) * gain q u := by
  have eq : (2:ℝ)^(u.length+k) * gain q u = 2^q * (2^k * 3^R) := by
    rw [gain,count,pow_add,pow_add]
    field_simp
  have lower : (2:ℝ)^w.length * (1+(r:ℝ)*Q/2) ≤ 2^(u.length+k) * gain q u := by
    rw [eq,len,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left precision (by positivity)
  have hi := (gain_le_error q u).trans_lt ((error_mono q split).trans_lt
    (JoinWeak.error_strict positive odds proper).2)
  have length : w.length = u.length + v.length := by rw [split,List.length_append]
  have short : v.length < k := by
    by_contra! fail
    have ex := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : u.length+k ≤ w.length)
    exact lower.not_gt ((mul_le_mul_of_nonneg_right ex
      (by unfold gain; positivity : 0 ≤ gain q u)).trans_lt
        (mul_lt_mul_of_pos_left hi (by positivity)))
  refine ⟨short,?_⟩
  rw [show u.length+k=w.length+(k-v.length) by omega,pow_add,mul_assoc] at lower
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^w.length)).mp lower

/-- Every proper checked prefix needs this many digits, including at equality. -/
theorem depth_proper (positive : 1 ≤ r) (odds : w.count true = q+r) (len : w.length = q+t)
    (proper : ProperBound q w Q) (split : w = u++v) (count : u.count true = q+R)
    (precision : (2:ℝ)^t * (1+(r:ℝ)*Q/2) ≤ 2^k * 3^R) (nonempty : v ≠ []) :
    (r:ℝ)/2 + 1/Q < 2^(k-v.length) := by
  have upper : gain q u < Q := by
    cases v with
    | nil => contradiction
    | cons a s => exact proper u s a split
  have qp : 0 < Q := lt_trans (by unfold gain; positivity) upper
  have h := (depth positive odds len proper split count precision).2.trans_lt
    (mul_lt_mul_of_pos_left upper (by positivity))
  rw [← mul_lt_mul_iff_left₀ qp,add_mul,div_mul_cancel₀ _ qp.ne']
  linarith only [h]

end CollatzConjecture.JoinPrecision

/-! A defect with exact valuations realizes two checks and a wrong itinerary. -/

namespace CollatzConjecture.JoinFault
open ExactJoin

variable {u w : List Bool} {m y k h : ℕ}

private theorem strip (u : List Bool) (a : Bool)
    (dvd : (2:ℤ)^(k+1) ∣ defect m y (u++[a])) :
    decide (y%2 = 1) = a ∧ (2:ℤ)^k ∣ defect m (step y) u := by
  have eq := defect_append m (step y) y u [a]
  simp only [List.length_singleton,pow_one] at eq
  have co : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have d : (2:ℤ) ∣ defect m y (u++[a]) :=
    (dvd_pow_self _ (Nat.succ_ne_zero k)).trans dvd
  rw [eq,dvd_add_right (dvd_mul_right _ _)] at d
  have ds := co.pow_right.dvd_of_dvd_mul_left d
  have ok : decide (y%2 = 1) = a := by
    obtain ⟨z,hz⟩ := ds
    cases a <;> simp [defect,offset] at hz ⊢ <;> omega
  have hit : Run (step y) [a] y := by
    rw [← ok]
    exact ⟨rfl,rfl⟩
  rw [eq,zero_iff_run.mpr hit,mul_zero,add_zero,pow_succ',
    mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)] at dvd
  exact ⟨ok,dvd⟩

theorem suffix (len : k ≤ w.length) (dvd : (2:ℤ)^k ∣ defect m y w) :
    ∃ u v, w = u++v ∧ v.length = k ∧ itinerary k y = v := by
  induction k generalizing y w with
  | zero => exact ⟨w,[],by simp,rfl,rfl⟩
  | succ k ih =>
    cases w using List.reverseRecOn with
    | nil => simp at len
    | append_singleton u a =>
      obtain ⟨ok,d⟩ := strip u a dvd
      obtain ⟨s,v,rfl,hl,hi⟩ := ih (by simpa using len) d
      exact ⟨s,v++[a],by simp,by simp [hl],by rw [itinerary,hi,ok]⟩

theorem false_word (last : w = u++[true]) (short : h+1 < w.length)
    (eq : defect m y w = 3^(u.count true)*2^(h+1)) :
    (∃ z, Run m u z) ∧
    (∃ s v, w = s++v ∧ v.length = h+1 ∧ itinerary (h+1) y = v) ∧
    itinerary w.length y ≠ w := by
  have dvd : (2:ℤ)^(h+1) ∣ defect m y w := by rw [eq]; exact dvd_mul_left _ _
  refine ⟨?_,suffix short.le dvd,?_⟩
  · subst w
    have ok := (strip u true dvd).1
    have f : Run (step y) [true] y := by rw [← ok]; exact ⟨rfl,rfl⟩
    rw [defect_append m (step y) y,zero_iff_run.mpr f,mul_zero,add_zero,
      List.length_singleton,pow_one,pow_succ] at eq
    refine ⟨step y + 2^h,zero_iff_run.mp ?_⟩
    unfold defect at eq ⊢
    push_cast
    linarith only [eq]
  · intro hw
    have d := terminal_dvd (m:=m) (w:=w) (u:=[]) (v:=w) (by simp) hw
    have d' := (pow_dvd_pow (2:ℤ) (show h+1+1 ≤ w.length by omega)).trans d
    rw [eq,pow_succ (2:ℤ) (h+1),mul_comm ((3:ℤ)^(u.count true)) _,mul_dvd_mul_iff_left
      (by positivity : (2:ℤ)^(h+1) ≠ 0)] at d'
    have odd : Odd ((3:ℤ)^(u.count true)) := Odd.pow (by norm_num)
    obtain ⟨a,ha⟩ := odd
    omega

end CollatzConjecture.JoinFault

/-!
# Irrational rotations inside growing dyadic windows

A finite open cover of the unit interval gives a bounded signed
integer shift for every initial phase. Centering the starting integer
inside the prescribed window then yields a positive clock.
-/

namespace CollatzConjecture.JoinRotation
open Set

variable {β θ a b δ : ℝ}

/-- Integer combinations of β and 1 are dense. -/
theorem translate (irr : Irrational β) (hab : a < b) :
    ∃ z n : ℤ, a < β*z + n ∧ β*z + n < b := by
  have dense : Dense (AddSubgroup.closure {β,(1:ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irr)
  obtain ⟨x,hx,hlo,hhi⟩ := dense.exists_between hab
  change x ∈ AddSubgroup.closure {β,(1:ℝ)} at hx
  rw [show ({β,(1:ℝ)} : Set ℝ) = {β} ∪ {1} by
        ext y
        simp only [mem_insert_iff,mem_union,mem_singleton_iff],
    AddSubgroup.closure_union,
    ← AddSubgroup.zmultiples_eq_closure,← AddSubgroup.zmultiples_eq_closure,
    AddSubgroup.mem_sup] at hx
  obtain ⟨s,hs,t,ht,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
  exact ⟨z,n,by simpa [zsmul_eq_mul,mul_comm] using hlo,
    by simpa [zsmul_eq_mul,mul_comm] using hhi⟩

/-- A bounded signed shift works uniformly for every starting phase. -/
theorem bounded (irr : Irrational β) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ C : ℝ, ∀ x : ℝ, ∃ z : ℤ, |(z:ℝ)| ≤ C ∧
      a < Int.fract (x+β*z) ∧ Int.fract (x+β*z) < b := by
  let U (p : ℤ × ℤ) := Ioo (a-(β*p.1+p.2)) (b-(β*p.1+p.2))
  have cover : Icc (0:ℝ) 1 ⊆ ⋃ p, U p := by
    intro y _
    obtain ⟨z,n,lo,hi⟩ := translate irr (show a-y < b-y by linarith only [hab])
    exact mem_iUnion.mpr ⟨(z,n),show y ∈ Ioo (a-(β*z+n)) (b-(β*z+n)) from
      ⟨by linarith only [lo],by linarith only [hi]⟩⟩
  obtain ⟨T,sub⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
  obtain ⟨C,hC⟩ := (T.image (fun p => |(p.1:ℝ)|)).bddAbove
  refine ⟨C,?_⟩
  intro x
  have mem : Int.fract x ∈ Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨⟨z,n⟩,hit⟩ := mem_iUnion.mp (sub mem)
  obtain ⟨inT,h⟩ := mem_iUnion.mp hit
  refine ⟨z,hC (Finset.mem_image.mpr ⟨(z,n),inT,rfl⟩),?_⟩
  change Int.fract x ∈ Ioo (a-(β*z+n)) (b-(β*z+n)) at h
  obtain ⟨lo,hi⟩ := h
  have shifted : a < x+β*z + ((n-⌊x⌋:ℤ):ℝ) ∧ x+β*z + ((n-⌊x⌋:ℤ):ℝ) < b := by
    unfold Int.fract at lo hi
    push_cast
    constructor <;> linarith only [lo,hi]
  rw [← Int.fract_add_intCast (x+β*z) (n-⌊x⌋),
    Int.fract_eq_self.mpr ⟨(ha.trans shifted.1).le,shifted.2.trans hb⟩]
  exact shifted

/-- All sufficiently long intervals to the right of zero work,
independently of the translation θ. -/
theorem windows (irr : Irrational β) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ D : ℝ, ∀ x y θ : ℝ, 0 ≤ x → D < y-x →
      ∃ r : ℕ, x < r ∧ (r:ℝ) < y ∧
        a < Int.fract (β*r-θ) ∧ Int.fract (β*r-θ) < b := by
  obtain ⟨C,hC⟩ := bounded irr ha hab hb
  refine ⟨2*C+1,?_⟩
  intro x y θ hx width
  let m : ℤ := ⌊x+C⌋ + 1
  have low : x+C < (m:ℝ) := by
    unfold m
    push_cast
    exact Int.lt_floor_add_one _
  have high : (m:ℝ) ≤ x+C+1 := by
    unfold m
    push_cast
    exact add_le_add_left (Int.floor_le _) _
  obtain ⟨z,hz,hit⟩ := hC (β*m-θ)
  obtain ⟨below,above⟩ := abs_le.mp hz
  have lo : x < ((m+z:ℤ):ℝ) := by push_cast; linarith only [low,below]
  have hi : ((m+z:ℤ):ℝ) < y := by push_cast; linarith only [width,high,above]
  have pos : (0:ℤ) ≤ m+z := by exact_mod_cast hx.trans lo.le
  have cast : ((m+z).toNat:ℝ) = ((m+z:ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg pos
  refine ⟨(m+z).toNat,cast ▸ lo,cast ▸ hi,?_⟩
  rw [cast,show β*((m+z:ℤ):ℝ)-θ = β*m-θ + β*z by push_cast; ring]
  exact hit

theorem select (irr : Irrational β) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hd : 0 < δ) (H : ℕ) :
    ∃ h r : ℕ, H ≤ h ∧ (5/3:ℝ)*2^h < r ∧ (r:ℝ) < (5/3:ℝ)*(1+δ)*2^h ∧
      a < Int.fract (β*r-θ) ∧ Int.fract (β*r-θ) < b := by
  obtain ⟨D,good⟩ := windows irr ha hab hb
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D/((5/3:ℝ)*δ)) (by norm_num : (1:ℝ) < 2)
  let h := max H n
  have large := (div_lt_iff₀ (by positivity : (0:ℝ) < 5/3*δ)).mp
    (hn.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right H n)))
  have width : D < (5/3:ℝ)*(1+δ)*2^h - (5/3:ℝ)*2^h := by
    unfold h
    linarith only [large]
  obtain ⟨r,hr⟩ := good _ _ θ (by positivity) width
  exact ⟨h,r,le_max_left _ _,hr⟩

/-- A rational value would force a power of 3 to be even. -/
theorem irrational_beta : Irrational (Real.logb 2 (3/2)) := by
  by_contra h
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational h
  have qp : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.cast_nonneg (K:=ℝ) |>.mp
    (hq ▸ Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 3/2)))
  have den : 0 < q.den := q.den_pos
  rw [Real.logb,Real.log_div (by norm_num) (by norm_num),Rat.cast_def] at hq
  have cross := (div_eq_div_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    (by positivity : (q.den:ℝ) ≠ 0)).mp hq
  have exp_eq : (3:ℝ)^q.den = 2^(q.num.toNat+q.den) := by
    apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
      (by exact Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow,Real.log_pow,Nat.cast_add,
      show (q.num.toNat:ℝ) = (q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg qp]
    linarith only [cross]
  have eq : (3:ℕ)^q.den = 2^(q.num.toNat+q.den) := by exact_mod_cast exp_eq
  have even : 2 ∣ (3:ℕ)^q.den := by rw [eq]; exact dvd_pow_self _ (by omega)
  have odd : Odd ((3:ℕ)^q.den) := Odd.pow (by norm_num)
  obtain ⟨m,hm⟩ := odd
  omega

/-- Both strict windows in the proposed-word construction. -/
theorem select_power {ε : ℝ} (he : 0 < ε) (hl : ε < 1/12) (H : ℕ) :
    ∃ h r : ℕ, H ≤ h ∧ (5/3:ℝ)*2^h < r ∧ (r:ℝ) < (5/3:ℝ)*(1+ε)*2^h ∧
      (5/4:ℝ)*(1-2*ε) < (2:ℝ)^Int.fract (Real.logb 2 (3/2)*r-θ) ∧
      (2:ℝ)^Int.fract (Real.logb 2 (3/2)*r-θ) < (5/4:ℝ)*(1-ε) := by
  have two : (1:ℝ) < 2 := by norm_num
  have lo : (1:ℝ) < 5/4*(1-2*ε) := by linarith only [hl]
  have mid : (5/4:ℝ)*(1-2*ε) < 5/4*(1-ε) := by linarith only [he]
  have hi : (5/4:ℝ)*(1-ε) < 2 := by linarith only [he]
  have pos := zero_lt_one.trans lo
  have pos' := pos.trans mid
  have top : Real.logb 2 (5/4*(1-ε)) < 1 := by
    rw [Real.logb_lt_iff_lt_rpow two pos',Real.rpow_one]
    exact hi
  obtain ⟨h,r,large,lower,upper,left,right⟩ := select (θ:=θ) irrational_beta
    (Real.logb_pos two lo) (Real.logb_lt_logb two pos mid) top he H
  exact ⟨h,r,large,lower,upper,(Real.logb_lt_iff_lt_rpow two pos).mp left,
    (Real.lt_logb_iff_rpow_lt two pos').mp right⟩

private theorem integer_gain {r : ℕ} (big : (100:ℝ) < r) :
    ∃ b : ℕ, 16 < b ∧ (3:ℝ)^r / 2^(r+b) =
      (5308443/4) * (2:ℝ)^Int.fract
        (Real.logb 2 (3/2)*r-Real.logb 2 (5308443/4)) := by
  let x : ℝ := Real.logb 2 (3/2)*r-Real.logb 2 (5308443/4)
  have beta : (1:ℝ)/2 < Real.logb 2 (3/2) := by
    rw [Real.logb,Real.log_div (by norm_num) (by norm_num),
      lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9]
  have theta : Real.logb 2 (5308443/4) < ((21:ℕ):ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num),Real.rpow_natCast]
    norm_num
  have floor : (16:ℤ) < ⌊x⌋ := by
    have xr : (17:ℝ) < x := by
      unfold x
      linarith only [big,theta,mul_lt_mul_of_pos_right beta (by linarith only [big] : 0 < (r:ℝ))]
    have fr : (16:ℝ) < (⌊x⌋:ℝ) := by linarith only [xr,Int.lt_floor_add_one x]
    exact_mod_cast fr
  let b := ⌊x⌋.toNat
  have cast : (⌊x⌋:ℝ) = (b:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ ⌊x⌋)).symm
  refine ⟨b,by unfold b; omega,?_⟩
  change (3:ℝ)^r / 2^(r+b) = (5308443/4)*(2:ℝ)^Int.fract x
  rw [Int.fract,cast,Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast]
  unfold x
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),div_pow,pow_add]
  field_simp

private theorem budget {ε c T r G : ℝ} (he : 0 < ε) (le : ε ≤ 1/24)
    (gap : c ≤ 1-8*ε) (size : 8 < T*ε) (tp : 0 < T)
    (rl : 5/3*T < r) (ru : r < 5/3*(1+ε)*T)
    (gl : 5/4*(1-2*ε)*(5308443/4) < G) (gu : G < 5/4*(1-ε)*(5308443/4)) :
    let Q : ℝ := 5308443/4
    let B : ℝ := 1+r*Q/2
    Q < G ∧ G < 5/4*Q ∧ c*B < T*(2*G/3) ∧ 1040+G+T*(2*G/3) ≤ B := by
  have bp : 0 < 1+r*(5308443/4)/2 := by linarith only [rl,tp]
  dsimp only
  refine ⟨by linarith only [le,gl],by linarith only [he,gu],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right gap bp.le,ru,size,he,
      mul_lt_mul_of_pos_left rl he,mul_lt_mul_of_pos_left gl tp]
  · linarith only [rl,size,he,gu,mul_lt_mul_of_pos_left gu tp]

/-- Integer clock and overlap scales for every fixed comparison c < 1. -/
theorem scales (c : ℝ) (hc : c < 1) (N : ℕ) :
    ∃ h r b : ℕ, N ≤ h ∧ h+17 < r ∧ 16 < b ∧
      let Q : ℝ := 5308443/4
      let G : ℝ := 3^r/2^(r+b)
      let B : ℝ := 1+(r:ℝ)*Q/2
      Q < G ∧ G < 5/4*Q ∧ c*B < 2^h*(2*G/3) ∧ 1040+G+2^h*(2*G/3) ≤ B := by
  let ε := min (1/24:ℝ) ((1-c)/8)
  have he : 0 < ε := lt_min (by norm_num) (by linarith only [hc])
  have le : ε ≤ 1/24 := min_le_left _ _
  have gap : c ≤ 1-8*ε := by
    have aux : ε ≤ (1-c)/8 := min_le_right _ _
    linarith only [aux]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (8/ε) (by norm_num : (1:ℝ) < 2)
  obtain ⟨h,r,high,rl,ru,gl,gu⟩ := select_power (θ:=Real.logb 2 (5308443/4))
    he (by linarith only [le]) (max N n)
  have tp : (0:ℝ) < 2^h := by positivity
  have size : (8:ℝ) < 2^h*ε := (div_lt_iff₀ he).mp (hn.trans_le
    (pow_le_pow_right₀ (by norm_num) ((le_max_right N n).trans high)))
  have big : (100:ℝ) < 2^h := by
    linarith only [size,mul_le_mul_of_nonneg_left le tp.le]
  have rbig : (100:ℝ) < r := by linarith only [rl,big]
  have hsmall : (h:ℝ) < (2:ℝ)^h := by exact_mod_cast Nat.lt_two_pow_self
  have rlong : h+17 < r := by
    have : (h:ℝ)+17 < r := by linarith only [rl,hsmall,big]
    exact_mod_cast this
  obtain ⟨b,hb,eq⟩ := integer_gain rbig
  refine ⟨h,r,b,(le_max_left N n).trans high,rlong,hb,?_⟩
  apply budget he le gap size tp rl ru
  · rw [eq,mul_comm (5308443/4:ℝ)]
    exact mul_lt_mul_of_pos_right gl (by norm_num)
  · rw [eq,mul_comm (5308443/4:ℝ)]
    exact mul_lt_mul_of_pos_right gu (by norm_num)

end CollatzConjecture.JoinRotation

/-!
# Deterministic inverse word with a bounded proper gain

The first sixteen odd steps use doubling gaps
1,0,2,1,2,1,1,1,1,1,1,1,0,2,1,0. All remaining doubles precede
all remaining inverse odd letters.
-/

namespace CollatzConjecture.JoinShape
open ExactJoin

def fixed : List Bool :=
  [false,true,true,false,false,true,false,true,
   false,false,true,false,true,false,true,false,
   true,false,true,false,true,false,true,false,
   true,true,false,false,true,false,true,true]

theorem fixed_run : Run 1039 fixed 103563 := by
  exact ⟨by decide,by decide⟩

theorem fixed_error : error 0 fixed ≤ 1040 := by
  have eq := defect_eq (m:=1039) (X:=1040) (q:=0) (y:=103563) (w:=fixed)
    (r:=16) (t:=32) (by norm_num) (by decide) (by decide)
  rw [zero_iff_run.mpr fixed_run] at eq
  norm_num at eq
  linarith only [eq]

private theorem snoc (a : Bool) (n : ℕ) :
    List.replicate (n+1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.replicate_succ,ih]
    conv_rhs => rw [List.replicate_succ]
    rfl

theorem error_doubles (P : List Bool) (m : ℕ) :
    error 0 (P ++ List.replicate m false) = error 0 P := by
  induction m with
  | zero => simp
  | succ m ih => rw [snoc,← List.append_assoc,error_snoc,ih]; simp

theorem gain_odd (P : List Bool) : gain 0 (P++[true]) = 3/2*gain 0 P := by
  simp [gain,pow_succ]
  ring

theorem error_odds (P : List Bool) (m : ℕ) :
    error 0 (P ++ List.replicate m true) - gain 0 (P ++ List.replicate m true) =
      error 0 P - gain 0 P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [snoc,← List.append_assoc,error_snoc,gain_odd]
    simp only [ite_true]
    linarith only [ih]

private theorem left_eq {u v : List Bool} {a b : Bool} (eq : u++[a] = v++[b]) : u = v := by
  have len := congrArg List.length eq
  simp only [List.length_append,List.length_singleton] at len
  exact (List.append_inj eq (by omega)).1

private theorem extend {u : List Bool} {Q : ℝ} (prior : ProperBound 0 u Q)
    (endGain : gain 0 u < Q) : ProperBound 0 (u++[true]) Q := by
  intro v s b eq
  cases s using List.reverseRecOn with
  | nil =>
    have h : u = v := left_eq eq
    rwa [← h]
  | append_singleton s c =>
    apply prior v s b
    apply left_eq (a:=true) (b:=c)
    simpa using eq

private theorem early {P : List Bool} (count : P.count true ≤ 16) :
    ProperBound 0 P (5308443/4) := by
  intro v s b eq
  rw [eq,List.count_append] at count
  have odds : v.count true ≤ 16 := by omega
  calc
    gain 0 v = (3:ℝ)^v.count true/2^v.length := by simp [gain]
    _ ≤ (3:ℝ)^v.count true/2^v.count true := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) List.count_le_length)
    _ = (3/2:ℝ)^v.count true := (div_pow _ _ _).symm
    _ ≤ (3/2:ℝ)^16 := pow_le_pow_right₀ (by norm_num) odds
    _ < _ := by norm_num

theorem proper_odds {P : List Bool} (count : P.count true ≤ 16) (m : ℕ)
    (small : gain 0 (P++List.replicate m true) < 5/4*(5308443/4)) :
    ProperBound 0 (P++List.replicate m true) (5308443/4) := by
  induction m with
  | zero => simpa using early count
  | succ m ih =>
    rw [snoc,← List.append_assoc] at small ⊢
    rw [gain_odd] at small
    exact extend (ih (by linarith only [small])) (by linarith only [small])

theorem shape (r b : ℕ) (hr : 17 ≤ r) (hb : 16 ≤ b)
    (small : (3:ℝ)^r/2^(r+b) < (5/4:ℝ)*(5308443/4)) :
    ∃ A V U W : List Bool, W = A++V ∧ W = U++[true] ∧
      A.length = 32 ∧ A.count true = 16 ∧ Run 1039 A 103563 ∧
      W.length = r+b ∧ W.count true = r ∧ ProperBound 0 W (5308443/4) ∧
      error 0 W ≤ 1040+(3:ℝ)^r/2^(r+b) := by
  let P := fixed ++ List.replicate (b-16) false
  let W := P ++ List.replicate (r-16) true
  have alen : fixed.length = 32 := by decide
  have acnt : fixed.count true = 16 := by decide
  have pcnt : P.count true = 16 := by simp [P,List.count_replicate,acnt]
  have len : W.length = r+b := by
    simp only [W,P,List.length_append,List.length_replicate,alen]
    omega
  have cnt : W.count true = r := by
    simp only [W,List.count_append,List.count_replicate,beq_self_eq_true,ite_true,pcnt]
    omega
  have g : gain 0 W = (3:ℝ)^r/2^(r+b) := by simp [gain,cnt,len]
  refine ⟨fixed,List.replicate (b-16) false ++ List.replicate (r-16) true,
    P ++ List.replicate (r-17) true,W,?_,?_,alen,acnt,fixed_run,len,cnt,?_,?_⟩
  · exact List.append_assoc _ _ _
  · unfold W
    rw [show r-16 = r-17+1 by omega,snoc,← List.append_assoc]
  · apply proper_odds pcnt.le
    exact g.trans_lt small
  · have e : error 0 W - gain 0 W = error 0 P - gain 0 P := error_odds P (r-16)
    have ep : error 0 P = error 0 fixed := error_doubles fixed (b-16)
    have gp : 0 < gain 0 P := by unfold gain; positivity
    linarith only [g,e,ep,gp,fixed_error]

end CollatzConjecture.JoinShape

namespace CollatzConjecture.JoinCylinder

/-- Solve the scaled congruence using the least nonnegative ternary representative.
The height parameter M is independent of the number of specified trits r. -/
theorem lift_at (M r t : ℕ) (hr : 17 ≤ r) (Z : ℤ)
    (hz : Z ≡ (2 : ℤ)^t * 1040 [ZMOD 3^16]) :
    ∃ X K w : ℕ, 0 < w ∧ w < 3^r ∧ X = 2^(4*M+82)*w ∧
      X = 972*K + 68 ∧ K % 3^11 = 1 ∧ (2 : ℤ)^t * X ≡ Z [ZMOD 3^r] := by
  let H := 4*M+82
  have cop : Nat.Coprime (2^(t+H)) (3^r) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨u, hu⟩ := Int.mod_coprime cop
  push_cast at hu
  obtain ⟨w, hw, hwz⟩ := Int.existsUnique_equiv_nat (u*Z) (b := (3:ℤ)^r) (by positivity)
  let X := 2^H*w
  have sol : (2 : ℤ)^t * X ≡ Z [ZMOD 3^r] := by
    calc
      (2 : ℤ)^t * X = (2 : ℤ)^(t+H) * w := by
        dsimp [X]
        rw [pow_add (2 : ℤ) t H, mul_assoc]
      _ ≡ (2 : ℤ)^(t+H) * (u*Z) [ZMOD 3^r] := hwz.mul_left _
      _ = ((2 : ℤ)^(t+H)*u)*Z := (mul_assoc _ _ _).symm
      _ ≡ 1*Z [ZMOD 3^r] := hu.mul_right _
      _ = Z := one_mul _
  have low : 2^t * X ≡ 2^t * 1040 [MOD 3^16] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact (sol.of_dvd (pow_dvd_pow 3 (show 16 ≤ r by omega))).trans hz
  have low3 : X ≡ 1040 [MOD 3^16] :=
    Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left 16).pow_right t).gcd_eq_one low
  have h4 : 4 ∣ X :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ H by dsimp [H]; omega)) _
  have low4 : X ≡ 1040 [MOD 4] :=
    (Nat.modEq_zero_iff_dvd.mpr h4).trans (by decide)
  have both : X ≡ 1040 [MOD 4 * 3^16] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨low4, low3⟩
  have big : 1040 ≤ X := by
    calc
      1040 = 1040 % (4 * 3^16) := by decide
      _ = X % (4 * 3^16) := both.symm
      _ ≤ X := Nat.mod_le _ _
  have pos : 0 < w := by
    by_contra! h
    have : X = 0 := by simp [X, Nat.eq_zero_of_le_zero h]
    omega
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add big).mp both.symm
  refine ⟨X, 1+3^11*j, w, pos, ?_, rfl, ?_, ?_, sol⟩
  · exact_mod_cast hw
  · rw [hj]
    ring
  · rw [Nat.add_mul_mod_self_left]
    decide

theorem lift (r t : ℕ) (hr : 17 ≤ r) (Z : ℤ)
    (hz : Z ≡ (2 : ℤ)^t * 1040 [ZMOD 3^16]) :
    ∃ X K w : ℕ, 0 < w ∧ w < 3^r ∧ X = 2^(4*r+82)*w ∧
      X = 972*K + 68 ∧ K % 3^11 = 1 ∧ (2 : ℤ)^t * X ≡ Z [ZMOD 3^r] :=
  lift_at r r t hr Z hz

end CollatzConjecture.JoinCylinder

/-! Solve the defect equation once, without iterating the long proposed word. -/

namespace CollatzConjecture.JoinLift
open ExactJoin

variable {A V U W : List Bool} {X w h r b : ℕ}

/-- The defect to be imposed on X. -/
def residue (W : List Bool) (r b h : ℕ) : ℤ :=
  2^(r+b) + offset W + 3^(r-1)*2^(h+1)

theorem cylinder (start : W = A++V) (cnt : A.count true = 16)
    (run : Run 1039 A 103563) (len : W.length = r+b) (hr : 17 ≤ r) (h : ℕ) :
    residue W r b h ≡ (2:ℤ)^(r+b)*1040 [ZMOD 3^16] := by
  have d := initial_dvd (y:=0) start run
  rw [cnt,defect,len] at d
  have hpow := pow_dvd_pow (3:ℤ) (show 16 ≤ r-1 by omega)
  rw [Int.modEq_iff_dvd,residue]
  convert dvd_sub d (dvd_mul_of_dvd_left hpow ((2:ℤ)^(h+1))) using 1
  norm_num
  ring

private theorem height (ex : 2^(4*r+82) ≤ X) :
    1+(r:ℝ)*(5308443/4)/2 < X := by
  have le : (2:ℝ)^(r+21) ≤ X := by
    exact_mod_cast (show (2:ℕ)^(r+21) ≤ X by
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : r+21 ≤ 4*r+82)) ex)
  rw [pow_add] at le
  have low : (r:ℝ)+1 ≤ 2^r := by
    exact_mod_cast (show r+1 ≤ 2^r from Nat.lt_two_pow_self)
  linarith only [le,low,Nat.cast_nonneg (α:=ℝ) r]

private theorem eval (len : W.length = r+b) (hr : 17 ≤ r) (y : ℤ)
    (eq : (2:ℤ)^(r+b)*X-residue W r b h=3^r*y) :
    (X:ℝ)-3^r/2^(r+b)*y = error 0 W + 2^h*(2*(3^r/2^(r+b))/3) := by
  have e : (2:ℝ)^(r+b)*X - (2^(r+b)+(offset W:ℝ)+3^(r-1)*2^(h+1)) = 3^r*y := by
    unfold residue at eq
    exact_mod_cast eq
  have p : (3:ℝ)^r = 3^(r-1)*3 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  unfold error
  rw [len,pow_zero,pow_zero]
  field_simp
  rw [pow_succ (2:ℝ) h] at e
  linarith only [e,congrArg (fun z : ℝ => 2^h * z) p]

theorem payer (len : W.length = r+b) (odds : W.count true = r) (hr : 17 ≤ r)
    (ex : 2^(4*r+82) ≤ X)
    (err : error 0 W ≤ 1040+(3:ℝ)^r/2^(r+b))
    (gain_hi : (5308443:ℝ)/4 < 3^r/2^(r+b))
    (budget : (1040:ℝ)+3^r/2^(r+b)+2^h*(2*(3^r/2^(r+b))/3) ≤ 1+(r:ℝ)*(5308443/4)/2)
    (hz : (2:ℤ)^(r+b)*X ≡ residue W r b h [ZMOD 3^r]) :
    ∃ y : ℕ, 0 < y ∧ 5308443*y+27 ≤ 4*X-2 ∧
      (0 ≤ (X:ℝ)-3^r/2^(r+b)*y ∧ (X:ℝ)-3^r/2^(r+b)*y ≤ 1+(r:ℝ)*(5308443/4)/2) ∧
      defect (X-1) y W = 3^(r-1)*2^(h+1) := by
  obtain ⟨z,eq⟩ := Int.modEq_iff_dvd.mp hz.symm
  have e := eval len hr z eq
  have small : (X:ℝ)-3^r/2^(r+b)*z ≤ 1+(r:ℝ)*(5308443/4)/2 := by
    linarith only [budget,e,err]
  have H := height ex
  have pos : (0:ℝ) < z := pos_of_mul_pos_right
    (by linarith only [small,H] : 0 < (3:ℝ)^r/2^(r+b)*z) (by positivity)
  have zp : 0 < z := by exact_mod_cast pos
  lift z to ℕ using zp.le
  have hpos : 0 < X := lt_of_lt_of_le (by positivity) ex
  push_cast at e pos small
  have h1 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=h)
  have lower := mul_le_mul_of_nonneg_right h1
    (by positivity : (0:ℝ) ≤ 2*(3^r/2^(r+b))/3)
  have lo : 8 < (X:ℝ)-3^r/2^(r+b)*z := by
    linarith only [JoinWeak.error_pos 0 W,lower,gain_hi,e]
  have cost : 5308443*(z:ℝ)+29 ≤ 4*X := by
    linarith only [lo,mul_lt_mul_of_pos_right gain_hi pos]
  refine ⟨z,by exact_mod_cast pos,?_,⟨by linarith only [lo],small⟩,?_⟩
  · have q : 5308443*z+29 ≤ 4*X := by exact_mod_cast cost
    omega
  · rw [defect,Int.ofNat_sub hpos,len,odds]
    unfold residue at eq
    push_cast
    linarith only [eq]

end CollatzConjecture.JoinLift

/-!
# Sharpness at the specified height, buyer cylinder and price

The two checked ends can pass at a precision multiplier arbitrarily
close to one, while the complete proposed itinerary is wrong. This
conclusion concerns the word. Other itineraries remain possible.
-/

namespace CollatzConjecture.JoinOptimal
open ExactJoin JoinLift

/-- Fits at N=M-5 in expanded arithmetic form. -/
def buyer (M K : ℕ) : Prop :=
  2^(4*(M-5)+100) ∣ 17+243*K ∧ 2^(4*(M-5)+100) ≤ 17+243*K ∧
    17+243*K < 2^(4*(M-5)+100)*3^(M-5+5)

theorem buyer_of_height {M K X w : ℕ} (lo : 5 ≤ M) (pos : 0 < w) (top : w < 3^M)
    (height : X = 2^(4*M+82)*w) (cylinder : X = 972*K+68) : buyer M K := by
  rw [show 4*M+82=4*(M-5)+100+2 by omega,pow_add] at height
  have eq : 17+243*K=2^(4*(M-5)+100)*w := by
    rw [mul_right_comm] at height
    norm_num at height
    omega
  rw [buyer,eq,Nat.sub_add_cancel lo]
  exact ⟨dvd_mul_right _ _,Nat.le_mul_of_pos_right _ pos,
    Nat.mul_lt_mul_of_pos_left top (by positivity)⟩

/-- With q=0 the two checks use R=r-1 and k=h+1. -/
theorem optimal (c : ℝ) (hc : c < 1) (N : ℕ) :
    ∃ h r b : ℕ, N ≤ h ∧ h+17 < r ∧ 16 < b ∧
      ∀ M : ℕ, r ≤ M → ∃ (K X y : ℕ) (W : List Bool),
        buyer M K ∧ K % 3^11 = 1 ∧ X = 972*K+68 ∧
        0 < y ∧ 5308443*y+27 ≤ 4*X-2 ∧ W.length = r+b ∧ W.count true = r ∧
        ProperBound 0 W (5308443/4) ∧
        (0 ≤ (X:ℝ)-3^r/2^(r+b)*y ∧ (X:ℝ)-3^r/2^(r+b)*y ≤ 1+(r:ℝ)*(5308443/4)/2) ∧
        (∃ u z, W = u++[true] ∧ u.count true = r-1 ∧ Run (X-1) u z) ∧
        (∃ s v, W = s++v ∧ v.length = h+1 ∧ itinerary (h+1) y = v) ∧
        2^(r+b)*(c*(1+(r:ℝ)*(5308443/4)/2)) < 2^(h+1)*3^(r-1) ∧
        itinerary W.length y ≠ W := by
  obtain ⟨h,r,b,nh,hr,hb,high,small,near,budget⟩ := JoinRotation.scales c hc N
  have rr : 17 ≤ r := by omega
  obtain ⟨A,V,U,W,start,last,_,ac,run,len,cnt,proper,err⟩ :=
    JoinShape.shape r b rr hb.le small
  refine ⟨h,r,b,nh,hr,hb,?_⟩
  intro M hm
  obtain ⟨X,K,w,pos,top,ex,clk,modK,sol⟩ := JoinCylinder.lift_at M r (r+b) rr
    (residue W r b h) (cylinder start ac run len rr h)
  have lg : 2^(4*r+82) ≤ X := by
    rw [ex]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : 4*r+82 ≤ 4*M+82))
      (Nat.le_mul_of_pos_right _ pos)
  have fit := buyer_of_height (by omega : 5 ≤ M) pos
    (top.trans_le (Nat.pow_le_pow_right (by decide) hm)) ex clk
  obtain ⟨y,yp,price,endpoint,df⟩ := payer len cnt rr lg err high budget sol
  have cu : U.count true = r-1 := by
    rw [last,List.count_append] at cnt
    simp at cnt
    omega
  rw [← cu] at df
  obtain ⟨⟨z,legal⟩,matched,fail⟩ := JoinFault.false_word last (by omega) df
  refine ⟨K,X,y,W,fit,modK,clk,yp,price,len,cnt,proper,endpoint,⟨U,z,last,cu,legal⟩,
    matched,?_,fail⟩
  have lhs : (2:ℝ)^h * (2*(3^r/2^(r+b))/3) = 2^(h+1)*3^(r-1)/2^(r+b) := by
    have p : (3:ℝ)^r = 3^(r-1)*3 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [p,pow_succ]
    field_simp
  rw [lhs,lt_div_iff₀ (by positivity : (0:ℝ) < 2^(r+b)),mul_comm] at near
  exact near


set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
/-- A separate finite obstruction even to the proposed endpoint. Here
the clock is 81, the two checks have lengths 80 and 6, and the stated
inequalities for the size and precision are cleared of denominators. -/
theorem endpoint64 :
    let X : ℕ := 2^169*2^169*28017995452536998792403293462
    let K := (X-68)/972
    let y : ℕ := 11047014946693859284891659581823590093639081228073909174198381220513894834042859534257567835701958302320030705105477064545599
    let U := (JoinShape.fixed++[false]) ++ List.replicate 47 true
    let W := U++[true]
    buyer 64 K ∧ K % 3^11 = 1 ∧ X = 972*K+68 ∧ 0 < y ∧ 5308443*y+27 ≤ 4*X-2 ∧
    W.length = 81 ∧ W.count true = 64 ∧ ProperBound 0 W (5308443/4) ∧
    3^64*y ≤ 2^81*X ∧ 2^81*X ≤ 3^64*y+2^81*42467545 ∧
    713398541*(2^81*42467545:ℕ) < 10^9*2^6*3^63 ∧
    Run (X-1) U (step y+2^5) ∧ itinerary 6 y = List.replicate 6 true ∧
    W = (JoinShape.fixed++[false]) ++ List.replicate 42 true ++ List.replicate 6 true ∧
    step^[81] y ≠ X-1 := by
  intro X K y U W
  have gain : ProperBound 0 W (5308443/4) := by
    have eq : W = (JoinShape.fixed++[false]) ++ List.replicate 48 true := by decide
    rw [eq]
    apply JoinShape.proper_odds (by decide)
    rw [← eq,ExactJoin.gain,show W.count true = 64 by decide,show W.length=81 by decide]
    norm_num
  refine ⟨?_,?_,?_,?_,?_,?_,?_,gain,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  all_goals clear gain
  · unfold buyer
    decide +revert
  all_goals decide +revert

end CollatzConjecture.JoinOptimal
