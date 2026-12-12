import Mathlib

/-! The rational Corvaja–Zannier input for the wide-family rotations, with exponent 1/100.
Raising the lower bound for distance to the nearest integer to the 100th power
and clearing the reduced denominator gives the integer inequality below. -/
namespace CollatzConjecture.WidePaidDiophantine

def isUnit23 (n : ℕ) : Prop := ∃ i j : ℕ, n = 2^i * 3^j

def gap (A D h : ℕ) : ℕ := min ((h*A)%D) (D-(h*A)%D)

/-- The positive rational two-prime case, stated as a hypothesis for the counting proof. -/
def CZRational23 : Prop :=
  ∃ bad : Finset (ℕ × ℕ × ℕ), ∀ A D h : ℕ,
    (A,D,h) ∉ bad → A.Coprime D → 0 < D → 0 < h → isUnit23 A → isUnit23 D →
    D < h*A → ¬ D ∣ h*A → D^100 ≤ max A D * h^101 * (gap A D h)^100

private theorem grid_separation {D h g Q height K : ℕ} (positive : 0 < D)
    (lower : D^100 ≤ height * h^101 * g^100) (close : g*Q ≤ D)
    (budget : height * K^101 < Q^100) : K < h := by
  by_contra! small
  have gpow := Nat.pow_le_pow_left close 100
  rw [mul_pow] at gpow
  have rescale := Nat.mul_le_mul_right (Q^100) lower
  rw [Nat.mul_assoc (height * h^101)] at rescale
  have bound := rescale.trans (Nat.mul_le_mul_left _ gpow)
  rw [Nat.mul_comm (D^100)] at bound
  have reduced := Nat.le_of_mul_le_mul_right bound (by positivity : 0 < D^100)
  exact (Nat.not_lt_of_ge (reduced.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 101)))) budget

/-- Uniform room for the polynomial multipliers at every sufficiently large height. -/
private theorem shell_bound {H : ℕ} (hh : 1048576 ≤ H) :
    22220*(H.log2+1) ≤ 5*H := by
  have linear (n : ℕ) (hn : 20 ≤ n) : 22220*(n+1) ≤ 5*2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have shell : 20 ≤ H.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  exact (linear _ shell).trans (Nat.mul_le_mul_left 5 (Nat.log2_self_le (by omega)))

private theorem power_window {m : ℕ} (hm : 2048 ≤ m) :
    (1000*m)^220 < 2^(50*m) ∧
    2^(4000*m) * ((1000*m)^220)^101 < (2^(100*m))^100 := by
  have bound := shell_bound (by omega : 1048576 ≤ 1000*m)
  have estimate (n : ℕ) : (1000*m)^n ≤ 2^(((1000*m).log2+1)*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) n
  have hsmall := (estimate 220).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (show ((1000*m).log2+1)*220 < 50*m by omega))
  have hbig := (estimate 22220).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show ((1000*m).log2+1)*22220 ≤ 5000*m by omega))
  refine ⟨hsmall, ?_⟩
  rw [← pow_mul, ← pow_mul, show 220*101=22220 by decide]
  exact (Nat.mul_le_mul_left (2^(4000*m)) hbig).trans_lt (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega))

/-- Every Dirichlet denominator on a large reduced family slope exceeds the grid budget. -/
theorem large_denominators (cz : CZRational23) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ e v h : ℕ,
    2^(50*m) ≤ 3^v → 3^v < 2^e → 2^e ≤ 2^(4000*m) → 0 < h →
    gap (2^e) (3^v) h * 2^(100*m) ≤ 3^v → (1000*m)^220 < h := by
  obtain ⟨bad, avoidance⟩ := cz
  let bound := bad.sup (fun t => t.2.1)
  refine ⟨max 2048 (bound+1), ?_⟩
  intro m hm e v h den order height positive close
  have hm' : 2048 ≤ m := (Nat.le_max_left ..).trans hm
  have windows := power_window hm'
  by_contra! small
  have hden : h < 3^v := (small.trans_lt windows.1).trans_le den
  have cp : Nat.Coprime (2^e) (3^v) := ((by decide : Nat.Coprime 2 3).pow_left e).pow_right v
  have nonint : ¬ 3^v ∣ h*2^e := fun hd => (Nat.not_le_of_lt hden) (Nat.le_of_dvd positive (cp.symm.dvd_of_dvd_mul_right hd))
  have far : bound < 3^v := calc
    bound < m := by have := (Nat.le_max_right 2048 (bound+1)).trans hm; omega
    _ < 2^(50*m) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 3^v := den
  have outside : (2^e,3^v,h) ∉ bad := fun hb => (Nat.not_le_of_lt far) (Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.1) hb)
  have large : 3^v < h*2^e := order.trans_le (Nat.le_mul_of_pos_left _ positive)
  have lower := avoidance _ _ _ outside cp (by positivity) positive ⟨e,0,by simp⟩ ⟨0,v,by simp⟩ large nonint
  rw [max_eq_left order.le] at lower
  exact (Nat.not_lt_of_ge small) (grid_separation (by positivity) lower close ((Nat.mul_le_mul_right _ height).trans_lt windows.2))

/-- The late path's slope strip supplies the required height and denominator bounds. -/
theorem slope_window {m j a k : ℕ} (hm : 1 ≤ m) (late : 100*m < j)
    (clock : j ≤ 2000*m) (prefix_cap : 10*k ≤ 1000*m)
    (strip_lo : 2^j ≤ 3^a) (strip_hi : 3^a ≤ (20*196609)*2^j) :
    let e := 1000*m+109+j-k
    let v := a-(10*m+1)
    10*m+1 ≤ a ∧ 2^(50*m) ≤ 3^v ∧ 3^v < 2^e ∧ 2^e ≤ 2^(4000*m) := by
  intro e v
  have small3 : 3^(10*m+1) ≤ 2^(20*m+2) := by
    rw [show 20*m+2 = 2*(10*m+1) by ring, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have apos : 10*m+1 ≤ a := by
    by_contra! h
    have up := strip_lo.trans ((Nat.pow_le_pow_right (by decide : 0 < 3) h.le).trans small3)
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 20*m+2 < j by omega))) up
  have split : 3^a = 3^v * 3^(10*m+1) := by
    rw [←pow_add]; congr 1; dsimp [v]; omega
  have den : 2^(50*m) ≤ 3^v := by
    by_contra! h
    have up := Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 3^(10*m+1))
    have both := up.trans_le (Nat.mul_le_mul_left (2^(50*m)) small3)
    rw [←split, ←pow_add] at both
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (show 50*m+(20*m+2) ≤ j by omega))) (strip_lo.trans_lt both)
  have order : 3^v < 2^e := calc
    3^v ≤ 3^a := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    _ ≤ (20*196609)*2^j := strip_hi
    _ < 2^22 * 2^j := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ 2^e := by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [e]; omega
  exact ⟨apos,den,order,Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)⟩

private theorem gap_le_error (A D h : ℕ) (pos : 0 < D) (p : ℤ) :
    (gap A D h : ℝ) ≤ |(h:ℝ)*A - (p:ℝ)*D| := by
  let n := h*A
  have rem_lt := Nat.mod_lt n pos
  have idnat := Nat.mod_add_div n D
  have id : (n%D:ℕ) + (D:ℝ)*(n/D:ℕ) = (h:ℝ)*A := by exact_mod_cast idnat
  have realD : (0:ℝ) ≤ D := by positivity
  by_cases below : p ≤ (n/D:ℕ)
  · have hp : (p:ℝ) ≤ (n/D:ℕ) := by simpa only [Int.cast_natCast] using (Int.cast_le.mpr below : (p:ℝ) ≤ ((↑(n/D):ℤ):ℝ))
    have g : (gap A D h : ℝ) ≤ (n%D:ℕ) := by exact_mod_cast (min_le_left (n%D) (D-n%D))
    exact g.trans ((by nlinarith only [id,mul_le_mul_of_nonneg_left hp realD] : ((n%D:ℕ):ℝ) ≤ (h:ℝ)*A - (p:ℝ)*D).trans (le_abs_self _))
  have above : ((n/D:ℕ):ℤ)+1 ≤ p := by omega
  have hp : (n/D:ℕ) + (1:ℝ) ≤ p := by simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using (Int.cast_le.mpr above : ((((n/D:ℕ):ℤ)+1:ℤ):ℝ) ≤ p)
  have g : (gap A D h : ℝ) ≤ (D:ℝ) - (n%D:ℕ) := by
    rw [←Nat.cast_sub rem_lt.le]; exact_mod_cast (min_le_right (n%D) (D-n%D))
  exact g.trans ((by nlinarith only [id,mul_le_mul_of_nonneg_left hp realD] : (D:ℝ)-(n%D:ℕ) ≤ -((h:ℝ)*A - (p:ℝ)*D)).trans (neg_le_abs _))

private theorem gap_of_approx {A D q Q : ℕ} {p : ℤ} (dpos : 0 < D) (qpos : 0 < q)
    (Qpos : 0 < Q) (approximation : |(A:ℝ)/D - (p:ℝ)/q| ≤ 1/((q:ℝ)*Q)) :
    gap A D q * Q ≤ D := by
  have dr : (0:ℝ) < D := by exact_mod_cast dpos
  have qr : (0:ℝ) < q := by exact_mod_cast qpos
  have Qr : (0:ℝ) < Q := by exact_mod_cast Qpos
  have scaled := (le_div_iff₀ (mul_pos qr Qr)).mp approximation
  have eqn : (q:ℝ)*A - (p:ℝ)*D = ((A:ℝ)/D - (p:ℝ)/q)*((q:ℝ)*D) := by field_simp
  have g := gap_le_error A D q dpos p
  rw [eqn,abs_mul,abs_of_pos (mul_pos qr dr)] at g
  exact_mod_cast (calc
    (gap A D q:ℝ)*Q ≤ (|(A:ℝ)/D-(p:ℝ)/q| * ((q:ℝ)*D))*Q := mul_le_mul_of_nonneg_right g Qr.le
    _ = (|(A:ℝ)/D-(p:ℝ)/q| * ((q:ℝ)*Q))*D := by ring
    _ ≤ 1*D := mul_le_mul_of_nonneg_right scaled dr.le
    _ = (D:ℝ) := one_mul _)

/-- A reduced Dirichlet grid for each late slope in the strip, uniformly in the clock. -/
theorem slope_approximant (cz : CZRational23) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j a k : ℕ,
    100*m < j → j ≤ 2000*m → 10*k ≤ 1000*m → 2^j ≤ 3^a → 3^a ≤ (20*196609)*2^j →
    let A : ℕ := 2^(1000*m+109+j-k)
    let D : ℕ := 3^(a-(10*m+1))
    let Q : ℕ := 2^(100*m)
    ∃ (p : ℤ) (q : ℕ), (1000*m)^220 < q ∧ q ≤ Q ∧ IsCoprime p (q:ℤ) ∧
      |(A:ℝ)/D - (p:ℝ)/q| ≤ 1 / ((q:ℝ)*Q) := by
  obtain ⟨m₀,sep⟩ := large_denominators cz
  refine ⟨max 1 m₀, ?_⟩
  intro m hm j a k late clock cap lo hi A D Q
  obtain ⟨_,den,order,height⟩ := slope_window ((Nat.le_max_left ..).trans hm) late clock cap lo hi
  have Qpos : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨r,hr,top⟩ := Real.exists_rat_abs_sub_le_and_den_le ((A:ℝ)/D) Qpos
  have qr : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have bound : |(A:ℝ)/D - (r.num:ℝ)/r.den| ≤ 1/((r.den:ℝ)*Q) := by
    rw [←Rat.cast_def]
    apply hr.trans
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [qr]
  have close := gap_of_approx (by dsimp [D]; positivity : 0 < D) r.den_pos Qpos bound
  exact ⟨r.num, r.den, sep m ((Nat.le_max_right ..).trans hm) _ _ _ den order height r.den_pos close, top, r.isCoprime_num_den, bound⟩

#print axioms large_denominators
#print axioms slope_window
#print axioms slope_approximant

end CollatzConjecture.WidePaidDiophantine
