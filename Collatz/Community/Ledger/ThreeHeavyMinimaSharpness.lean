import Collatz.Community.Ledger.ThreeHeavyMinima
import Collatz.Ledger.CycleRealization
import Mathlib
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace CollatzConjecture.HeavySharp

/-- Every finite exponent sequence occurs on arbitrarily large starts with an
odd terminal state. When all exponents are positive, all intermediate states
are then odd and the specified divisors are exact. -/
theorem realize (w : List ℕ) (H : ℕ) :
    ∃ x y : ℕ, H ≤ x ∧ Odd y ∧ AffineWord w x y := by
  let D := 2^w.sum
  let S := 3^w.length
  let C := wordNumerator w
  have co : Nat.Coprime S (2*D) := by
    change Nat.Coprime (3^w.length) (2*2^w.sum)
    rw [←pow_succ']
    exact ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨r,hr3,hr2⟩ := Nat.chineseRemainder co C D
  let K := H+C+D+1
  let z := r+S*(2*D*K)
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hK : 0 < K := by dsimp [K]; omega
  have h3 : z ≡ C [MOD S] := Nat.add_modulus_mul_modEq_iff.mpr hr3
  have h2 : z ≡ D [MOD 2*D] := by
    dsimp [z]; rw [show S*(2*D*K) = (2*D)*(S*K) by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr hr2
  have hlow : S*(H+C+D+1) ≤ z := by
    dsimp [z,K]
    have hh := Nat.le_mul_of_pos_left (H+C+D+1) (show 0< 2*D by positivity)
    exact (Nat.mul_le_mul_left S hh).trans (Nat.le_add_left _ _)
  have hd : S*(H+C+D+1) ≥ H+C+D+1 := Nat.le_mul_of_pos_left _ hS
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_exists_eq_add (show C≤ z by omega)).mp h3.symm
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add (show D≤ z by omega)).mp h2.symm
  refine ⟨x,2*k+1,?_,⟨k,rfl⟩,affineWord_of_formula ?_⟩
  · have hc : C ≤ S*C := Nat.le_mul_of_pos_left _ hS
    have hh : S*H ≤ S*x := by nlinarith only [hlow,hx,hc,Nat.zero_le (S*D),hS]
    exact Nat.le_of_mul_le_mul_left hh hS
  · change D*(2*k+1)=S*x+C
    nlinarith only [hx,hk]

theorem input_odd {a x y : ℕ} (ha : 0< a) (he : 2^a*y=3*x+1) : Odd x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [show (2:ℕ)^(b+1)*y = 2*(2^b*y) by ring] at he
  rw [Nat.odd_iff]
  omega

/-- At every split of a positive-exponent word with odd output, the center
is odd, hence each prescribed power of two is the exact valuation. -/
theorem all_centers_odd {w : List ℕ} {x y : ℕ} (p : AffineWord w x y)
    (hw : ∀ a ∈ w, 0< a) (hy : Odd y) : Odd x := by
  cases p with
  | nil => exact hy
  | @cons a w x z y hs _ => exact input_odd (hw a (by simp)) hs

theorem split {V W : List ℕ} {x y : ℕ} (p : AffineWord (V++W) x y) :
    ∃ z, AffineWord V x z ∧ AffineWord W z y := by
  induction V generalizing x with
  | nil => exact ⟨x,.nil x,p⟩
  | cons a V ih =>
    cases p with
    | cons hs p =>
      obtain ⟨z,h₁,h₂⟩ := ih p
      exact ⟨z,.cons hs h₁,h₂⟩

end CollatzConjecture.HeavySharp

namespace CollatzConjecture.HeavySharp

/-- Long positive heavy runs admit a multiplier arbitrarily close to one.
Dirichlet approximation is applied to a large multiple of the logarithmic
slope, forcing both exponents to grow without an irrationality argument. -/
theorem near_unit (H : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r s : ℕ, H ≤ r ∧ H ≤ s ∧ |(3:ℝ)^r/2^(r+s)-1| < η := by
  let L := Real.log 2
  let θ := Real.log 3/L-1
  have hL : 0< L := Real.log_pos (by norm_num)
  have hθ : 0< θ := sub_pos.mpr ((one_lt_div hL).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  obtain ⟨δ,hδ,hs⟩ := Metric.continuousAt_iff.mp (show ContinuousAt Real.exp 0 from Real.continuous_exp.continuousAt) η hη
  obtain ⟨K,hK⟩ := exists_nat_gt ((H+2 : ℝ)/θ)
  let R := K+H+1
  have hR : (H:ℝ)+2 < R*θ := by
    have ha := (div_lt_iff₀ hθ).mp hK
    have hb : (K:ℝ) ≤ R := by exact_mod_cast (by dsimp [R];omega : K≤ R)
    exact ha.trans_le (mul_le_mul_of_nonneg_right hb hθ.le)
  obtain ⟨N,hN⟩ := exists_nat_gt (L/δ)
  obtain ⟨j,k,hk,_,he⟩ := Real.exists_int_int_abs_mul_sub_le ((R:ℝ)*θ)
    (n:=N+1) (by omega)
  let n := k.toNat
  have hnk : (n:ℝ) = (k:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk.le)
  have hn : 1 ≤ n := by dsimp [n];omega
  let r := n*R
  have hr : R ≤ r := by exact Nat.le_mul_of_pos_left _ hn
  have ej : |(r:ℝ)*θ-j| ≤ 1/((N:ℝ)+2) := by
    simpa [r,hnk,mul_assoc,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using he
  have he1 : |(r:ℝ)*θ-j| ≤ 1 := ej.trans (by apply (div_le_iff₀ (by positivity)).mpr;linarith)
  have hr' : (R:ℝ) ≤ r := by exact_mod_cast hr
  have haθ := hR.trans_le (mul_le_mul_of_nonneg_right hr' hθ.le)
  have hj : (H:ℝ) < j := by linarith [(abs_le.mp he1).2]
  have hj₀ : 0 ≤ j := by exact_mod_cast (show (0:ℝ) ≤ j by linarith [Nat.cast_nonneg (α:=ℝ) H])
  let s := j.toNat
  have hsj : (s:ℝ)=(j:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hj₀)
  have h0 : |((r:ℝ)*θ-s)*L| < δ := by
    rw [abs_mul,abs_of_pos hL,hsj]
    have h₁ := mul_le_mul_of_nonneg_right ej hL.le
    apply h₁.trans_lt
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity : (0:ℝ)< N+2)]
    have := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hh : Real.exp (((r:ℝ)*θ-s)*L) = (3:ℝ)^r/2^(r+s) := by
    have heq : ((r:ℝ)*θ-s)*L = (r:ℝ)*Real.log 3 - ((r:ℝ)+(s:ℝ))*Real.log 2 := by
      dsimp [θ,L]; field_simp; ring
    rw [heq,Real.exp_sub]
    have hr3 := Real.log_pow (3:ℝ) r
    have hrs := Real.log_pow (2:ℝ) (r+s)
    rw [←hr3,←Nat.cast_add,←hrs,Real.exp_log (by positivity),Real.exp_log (by positivity)]
  refine ⟨r,s,(show H ≤ R by dsimp [R];omega).trans hr,
    by exact_mod_cast (by linarith : (H:ℝ)≤ s),?_⟩
  have ho := @hs (((r:ℝ)*θ-s)*L) (by simpa [Real.dist_eq] using h0)
  simpa [Real.dist_eq,hh] using ho

end CollatzConjecture.HeavySharp

namespace CollatzConjecture.HeavySharp

open TripleCost

def block (r s : ℕ) := List.replicate (r-1) 1 ++ [s+1]

private theorem edge_scale {r s x y : ℕ} (hr : 1≤ r) (hs : 1≤ s)
    (p : AffineWord (block r s) x y) :
    (y:ℝ) = (3^r / (2:ℝ)^(r+s))*((x:ℝ)+1) - 1/(2:ℝ)^s := by
  have he := HeavyEpisode.shifted_identity hr (show 2≤ s+1 by omega) p
  simp only [Nat.add_one_sub_one] at he
  have h : (2:ℝ)^r*(2^s*y+1)=3^r*((x:ℝ)+1) := by exact_mod_cast he
  rw [pow_add]; field_simp
  linear_combination h

private theorem edge_error {q d x y X δ B : ℝ} (hq : |q-1|< δ)
    (hδ : δ≤ 1) (hd : 0≤ d) (hd' : d≤ 1)
    (hX : 0≤ X) (hlarge : 1≤ δ*X)
    (he : y=q*(x+1)-d) (hb : |x-X|≤ B) :
    |y-X| ≤ 2*B+3*(δ*X) := by
  have hq0 := abs_le.mp hq.le
  have hq2 : |q| ≤ 2 := abs_le.mpr ⟨by linarith [hq0.1],by linarith [hq0.2]⟩
  have hqd : |q-d| ≤ 2 := abs_le.mpr ⟨by linarith [hq0.1],by linarith [hq0.2]⟩
  calc
    |y-X| = |q*(x-X) + (q-1)*X + (q-d)| := by rw [he];congr 1;ring
    _ ≤ |q*(x-X) + (q-1)*X| + |q-d| := abs_add_le _ _
    _ ≤ (|q*(x-X)| + |(q-1)*X|) + |q-d| := by gcongr; exact abs_add_le _ _
    _ ≤ 2*B+(δ*X)+2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg hX]
      gcongr
    _ ≤ _ := by linarith

private theorem scalar_cost {M X y δ : ℝ} {s : ℕ} (hδ : 0< δ) (hsδ : δ≤ 1/100)
    (hX : 0< X) (hM : 0< M) (hy : 0< y)
    (hfloor : (1-21*δ)*X ≤ M) (hbound : y+1 ≤ (1+22*δ)*X)
    (hd : 1/(2:ℝ)^s ≤ δ) : (1-44*δ)*g M ≤ cost (s+1) y := by
  have hα : 0≤ 1-44*δ := by linarith
  have hβ : 0≤ 1-δ := by linarith
  have hg : g M ≤ 1/M := by
    rw [g_eq_log hM]
    simpa using Real.log_le_sub_one_of_pos (show 0< 1+1/M by positivity)
  have hh : (1-44*δ)*(1+22*δ) ≤ (1-δ)*(1-21*δ) := by nlinarith [sq_nonneg δ]
  have hh' : (1-44*δ)*(y+1) ≤ (1-1/(2:ℝ)^s)*M := by
    calc
      _ ≤ (1-44*δ)*((1+22*δ)*X) := mul_le_mul_of_nonneg_left hbound hα
      _ ≤ (1-δ)*((1-21*δ)*X) := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hh hX.le
      _ ≤ (1-δ)*M := mul_le_mul_of_nonneg_left hfloor hβ
      _ ≤ _ := by gcongr
  have hlo : (1-1/(2:ℝ)^s)/(y+1) ≤ cost (s+1) y := by
    unfold cost; simp only [Nat.add_one_sub_one]
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (y+1)/(y+1/(2:ℝ)^s) by positivity)
    apply le_trans (le_of_eq ?_) h
    rw [inv_div]; field_simp; ring
  apply (mul_le_mul_of_nonneg_left hg hα).trans
  apply le_trans _ hlo
  rw [mul_one_div,div_le_div_iff₀ hM (by positivity : 0< y+1)]
  exact hh'

/-- Sharp first-order obstruction on actual finite odd Collatz orbits. Three
successive heavy destinations can have total cost arbitrarily close to three
times the universal one-point envelope at their joint minimum. -/
theorem actual_triple_sharp (H : ℕ) {ε : ℝ} (hε : 0< ε) :
    ∃ r s x₀ x₁ x₂ x₃ M : ℕ,
      1≤ r ∧ 1≤ s ∧ H≤ s ∧ H< M ∧ M=min x₀ (min x₁ (min x₂ x₃)) ∧ Odd x₃ ∧
      AffineWord (block r s) x₀ x₁ ∧ AffineWord (block r s) x₁ x₂ ∧
      AffineWord (block r s) x₂ x₃ ∧
      (3-ε)*g M < cost (s+1) x₁ + cost (s+1) x₂ + cost (s+1) x₃ := by
  let δ : ℝ := min (1/100) (ε/200)
  have hδ : 0< δ := lt_min (by norm_num) (by positivity)
  have hδs : δ ≤ 1/100 := min_le_left _ _
  have hδε : δ ≤ ε/200 := min_le_right _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  obtain ⟨r,s,hr,hs,hq⟩ := near_unit (N+H+1) hδ
  have hr' : 1≤ r := by omega
  have hs' : 1≤ s := by omega
  let W := block r s
  obtain ⟨x₀,x₃,hx₀,hodd,pp⟩ := realize (W++(W++W)) (N+2*H+4)
  obtain ⟨x₁,p₁,p₂₃⟩ := split pp
  obtain ⟨x₂,p₂,p₃⟩ := split p₂₃
  let X := (x₀:ℝ)
  let q := (3:ℝ)^r/2^(r+s)
  let d := 1/(2:ℝ)^s
  have hX : 0< X := by dsimp [X]; exact_mod_cast (by omega : 0< x₀)
  have hXN : (N:ℝ)≤ X := by dsimp [X];exact_mod_cast (by omega : N≤ x₀)
  have hXH : 2*(H:ℝ)+4≤ X := by dsimp [X];exact_mod_cast (by omega : 2*H+4≤ x₀)
  have hlarge : 1≤ δ*X := by linarith [(div_lt_iff₀ hδ).mp (hN.trans_le hXN)]
  have hq' : |q-1|< δ := hq
  have hsN : (N:ℝ) ≤ (2:ℝ)^s := by
    exact_mod_cast (show N≤ 2^s by have := Nat.lt_two_pow_self (n:=s);omega)
  have hd : d ≤ δ := by
    apply (div_le_iff₀ (by positivity : 0< (2:ℝ)^s)).mpr
    linarith [(div_lt_iff₀ hδ).mp (hN.trans_le hsN)]
  have hd0 : 0≤ d := by dsimp [d]; positivity
  have hδ1 : δ≤ 1 := by linarith
  have er {u v : ℕ} (p : AffineWord W u v) {B : ℝ} (h : |(u:ℝ)-X|≤ B) :=
    edge_error hq' hδ1 hd0 (hd.trans hδ1) hX.le hlarge (edge_scale hr' hs' p) h
  have e₁ := er p₁ (by simp [X] : |(x₀:ℝ)-X|≤ 0)
  have e₂ := er p₂ e₁
  have e₃ := er p₃ e₂
  have eb (y : ℕ) (ey : |(y:ℝ)-X| ≤ 21*(δ*X)) :
      (1-21*δ)*X ≤ y ∧ (y:ℝ)+1 ≤ (1+22*δ)*X := by
    obtain ⟨hl,hu⟩ := abs_le.mp ey
    constructor <;> linarith
  have b₀ := eb x₀ (by dsimp [X]; simp only [sub_self,abs_zero]; positivity)
  have b₁ := eb x₁ (by linarith)
  have b₂ := eb x₂ (by linarith)
  have b₃ := eb x₃ (by linarith)
  let M := min x₀ (min x₁ (min x₂ x₃))
  have hM : (1-21*δ)*X ≤ (M:ℝ) := by
    dsimp [M]; push_cast
    exact le_min b₀.1 (le_min b₁.1 (le_min b₂.1 b₃.1))
  have hh : (H:ℝ)< M := by
    have hc : (1/2:ℝ)≤ 1-21*δ := by linarith
    linarith [mul_le_mul_of_nonneg_right hc hX.le]
  have hMp : (0:ℝ)< M := by linarith [Nat.cast_nonneg (α:=ℝ) H]
  have cost_low (y : ℕ) (h : (1-21*δ)*X≤ (y:ℝ) ∧ (y:ℝ)+1 ≤ (1+22*δ)*X) :
      (1-44*δ)*g M ≤ cost (s+1) y :=
    scalar_cost hδ hδs hX hMp (by nlinarith only [h.1,hX,mul_nonneg (show 0≤ 1/2-21*δ by linarith) hX.le]) hM h.2 hd
  have hg : 0< g M := by
    rw [g_eq_log hMp]
    exact Real.log_pos (by linarith [(one_div_pos.mpr hMp)])
  have hcoef : 3-ε < 3*(1-44*δ) := by linarith
  refine ⟨r,s,x₀,x₁,x₂,x₃,M,hr',hs',by omega,by exact_mod_cast hh,rfl,hodd,p₁,p₂,p₃,?_⟩
  linarith only [mul_lt_mul_of_pos_right hcoef hg,cost_low x₁ b₁,cost_low x₂ b₂,cost_low x₃ b₃]

end CollatzConjecture.HeavySharp

namespace CollatzConjecture.HeavySharp

/-- All visited states are odd and at least M. Consequently each exponent
is the exact 2-adic valuation of three times the source plus one. -/
inductive OddOrbitAbove (M : ℕ) : List ℕ → ℕ → ℕ → Prop
  | nil {x : ℕ} : M≤ x → Odd x → OddOrbitAbove M [] x x
  | cons {w : List ℕ} {a x y z : ℕ} : M≤ x → Odd x → 0< a →
      2^a*y=3*x+1 → OddOrbitAbove M w y z → OddOrbitAbove M (a::w) x z

theorem oddOrbitBlock {M a y : ℕ} (ha : 0< a) (hy : Odd y) (hMy : M≤ y) (k : ℕ)
    {x : ℕ} (hMx : M≤ x) (p : AffineWord (List.replicate k 1 ++ [a]) x y) :
    OddOrbitAbove M (List.replicate k 1 ++ [a]) x y := by
  induction k generalizing x with
  | zero =>
    change AffineWord [a] x y at p
    cases p with
    | cons he p => cases p; exact .cons hMx (input_odd ha he) ha he (.nil hMy hy)
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at p ⊢
    cases p with
    | @cons _ _ _ z _ he p =>
      have hxz : x ≤ z := by norm_num at he; omega
      exact .cons hMx (input_odd (by decide) he) (by decide) he (ih (hMx.trans hxz) p)

/-- A sharp cofinal witness recording the actual odd states and the floor
on all three intervening runs. The floor is attained at one of their four
boundary states, so it is the minimum of the entire finite trajectory. -/
theorem sharp_odd_triple (H : ℕ) {ε : ℝ} (hε : 0< ε) :
    ∃ r s x₀ x₁ x₂ x₃ M : ℕ,
      1≤ r ∧ 1≤ s ∧ H≤ s ∧ H< M ∧ M=min x₀ (min x₁ (min x₂ x₃)) ∧
      OddOrbitAbove M (block r s) x₀ x₁ ∧ OddOrbitAbove M (block r s) x₁ x₂ ∧
      OddOrbitAbove M (block r s) x₂ x₃ ∧
      (3-ε)*TripleCost.g M < TripleCost.cost (s+1) x₁ +
        TripleCost.cost (s+1) x₂ + TripleCost.cost (s+1) x₃ := by
  obtain ⟨r,s,x₀,x₁,x₂,x₃,M,hr,hs,hHs,hM,hmin,hodd,p1,p2,p3,hh⟩ := actual_triple_sharp H hε
  have hpos : ∀ j∈block r s, 0< j := by
    simp [block]; omega
  have ho2 := all_centers_odd p3 hpos hodd
  have ho1 := all_centers_odd p2 hpos ho2
  have hm : M≤ x₀ ∧ M≤ x₁ ∧ M≤ x₂ ∧ M≤ x₃ := by
    have h : M ≤ min x₀ (min x₁ (min x₂ x₃)) := hmin.le
    simpa only [le_min_iff] using h
  exact ⟨r,s,x₀,x₁,x₂,x₃,M,hr,hs,hHs,hM,hmin,
    oddOrbitBlock (by omega) ho1 hm.2.1 _ hm.1 p1,
    oddOrbitBlock (by omega) ho2 hm.2.2.1 _ hm.2.1 p2,
    oddOrbitBlock (by omega) hodd hm.2.2.2 _ hm.2.2.1 p3,hh⟩

end CollatzConjecture.HeavySharp
