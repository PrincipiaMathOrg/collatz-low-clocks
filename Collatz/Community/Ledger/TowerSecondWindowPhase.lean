import Collatz.Community.Ledger.TowerSecondWindowEndpoint
import Mathlib.Data.Nat.ModEq

/-!
# Survival transitions on the paper source `2^r*w-1`

Compare the minimum of the prescribed post-tower window with the source before
testing the remaining clocks in its actual bit-length horizon. All comparisons
use integer products. The CRT construction produces a parent in the designated
cofactor band for every eligible pair of clocks.
-/

namespace CollatzConjecture.TowerSecondWindowPhase

open Function TriplingProfile214ThickOriginalS TowerSecondWindowEndpoint

/-- The numerator and denominator of the endpoint coefficient relative to the source. -/
def multiplier (r K : ℕ) := 3^(r+4+(K-11)/2)*2^((K-11)%2)
def denominator (r K : ℕ) := 2^(r+K)

private abbrev gain (K : ℕ) := 3^((K-11)/2)*2^((K-11)%2)
private abbrev minimum (K q : ℕ) := gain K*q+1

private theorem gain_le {K : ℕ} (hK : 11 ≤ K) : gain K ≤ 2^K := by
  let m:=(K-11)/2
  let e:=(K-11)%2
  have p : 2*m+e ≤ K := by dsimp [m,e];omega
  calc
    gain K ≤ 4^m*2^e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) m)
    _ = 2^(2*m+e) := by rw [pow_add,pow_mul];rfl
    _ ≤ 2^K := Nat.pow_le_pow_right (by decide) p

private theorem account {r K w q : ℕ} (E : 3^(r+4)*w=1+2^K*q) :
    2^K*minimum K q+gain K = multiplier r K*w+2^K := by
  have t:=congrArg (gain K*·) E
  dsimp [minimum,multiplier,gain] at t ⊢
  rw [pow_add (3:ℕ) (r+4) ((K-11)/2)]
  linear_combination -t

private theorem three_mod_eight (n : ℕ) : (3^n)%8=1 ∨ (3^n)%8=3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem integer_gap {r K : ℕ} (hK : 15 ≤ K) (lt : multiplier r K < denominator r K) :
    multiplier r K+2 ≤ denominator r K := by
  have d : 8 ∣ denominator r K := by
    exact pow_dvd_pow 2 (show 3 ≤ r+K by omega)
  have dv:=Nat.dvd_iff_mod_eq_zero.mp d
  have pm:=three_mod_eight (r+4+(K-11)/2)
  have hm : (multiplier r K)%8≠7 := by
    unfold multiplier
    rw [Nat.mul_mod]
    have e : (K-11)%2=0 ∨ (K-11)%2=1 := by omega
    rcases pm with h|h <;> rw [h] <;> rcases e with h|h <;> rw [h] <;> decide
  omega

private theorem minimum_room {r K w q F : ℕ} (hK : 15 ≤ K)
    (E : 3^(r+4)*w=1+2^K*q) (paid : F*denominator r K ≤ multiplier r K) :
    F*(2^r*w) ≤ minimum K q := by
  have id := account E
  have ga := gain_le (show 11 ≤ K by omega)
  have fee : multiplier r K*w ≤ 2^K*minimum K q := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^K by positivity)
  calc
    _ = (F*denominator r K)*w := by unfold denominator;rw [pow_add];ring
    _ ≤ multiplier r K*w := Nat.mul_le_mul_right _ paid
    _ ≤ _ := fee

/-- In the indicated cofactor band, the discrete multiplier comparison exactly
decides whether the source survives through its prescribed post-tower minimum. -/
theorem minimum_vs_source {r K w q : ℕ} (hK : 15 ≤ K) (lower : 2^K ≤ w)
    (E : 3^(r+4)*w=1+2^K*q) :
    (2^r*w-1 ≤ 3^((K-11)/2)*2^((K-11)%2)*q+1) ↔ denominator r K ≤ multiplier r K := by
  change (2^r*w-1 ≤ minimum K q) ↔ _
  constructor
  · intro survive
    by_contra! small
    have gap := integer_gap hK small
    have gapw:=Nat.mul_le_mul_right w gap
    rw [Nat.add_mul] at gapw
    have id:=account E
    have pp : 0<gain K := by positivity
    have ww : 0<w := (by positivity : 0<2^K).trans_le lower
    have positive : 0<2^r*w := by positivity
    have sx : 2^r*w-1+1=2^r*w := by omega
    have budget : 2^K*(2^r*w-1)+2^K = denominator r K*w := by
      calc _ = 2^K*(2^r*w-1+1) := by ring
           _ = _ := by rw [sx];unfold denominator;rw [pow_add];ring
    have used:=Nat.mul_le_mul_left (2^K) survive
    omega
  · intro paid
    have h := minimum_room (F:=1) hK E (by simpa using paid)
    simpa only [one_mul] using (Nat.sub_le _ 1).trans (show 2^r*w ≤ minimum K q by simpa using h)

private theorem prefix_minimum {r K w q : ℕ} (hK : 15 ≤ K) (hw : 0<w)
    (E : 3^(r+4)*w=1+2^K*q) :
    shortcutStep^[11+2*((K-11)/2)] (3^r*w-1) = minimum K q ∧
      ∀ i ≤ K, minimum K q ≤ shortcutStep^[i] (3^r*w-1) := by
  have pw : 0<3^r*w := by positivity
  have eq : 81*(3^r*w-1+1)=1+2^K*q := by
    rw [show 3^r*w-1+1=3^r*w by omega,←E,pow_add];ring
  exact post_window_minimum hK eq

/-- Below the multiplier threshold, the named iterate is already strictly
smaller, and its clock lies inside the original inclusive bit-length horizon. -/
theorem drop_at_minimum {r K w q : ℕ} (hK : 15 ≤ K) (lower : 2^K ≤ w)
    (E : 3^(r+4)*w=1+2^K*q) (low : multiplier r K < denominator r K) :
    r+11+2*((K-11)/2) ≤ Nat.size (2^r*w-1) ∧
      shortcutStep^[r+11+2*((K-11)/2)] (2^r*w-1) < 2^r*w-1 := by
  have hw : 0<w := (by positivity : 0<2^K).trans_le lower
  have wsize : w-1 < 2^(Nat.size (w-1)) := Nat.lt_size_self _
  have exp : 2^K ≤ 2^(Nat.size (w-1)) := by omega
  have small := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exp
  have nt : ¬(2^r*w-1 ≤ minimum K q) := fun h =>
    (Nat.not_le_of_lt low) ((minimum_vs_source hK lower E).mp h)
  constructor
  · rw [source_size r w hw];omega
  · rw [show r+11+2*((K-11)/2)=(11+2*((K-11)/2))+r by omega,iterate_add_apply,
      show shortcutStep^[r] (2^r*w-1)=3^r*w-1 from odd_run_endpoint r w hw,(prefix_minimum hK hw E).1]
    omega

/-- The exact number of unprescribed clocks suffices in the price. -/
theorem survives_with_tail {r K w q : ℕ} (hK : 15 ≤ K) (hw : 0<w)
    (E : 3^(r+4)*w=1+2^K*q)
    (high : 2^(Nat.size (w-1)-K)*denominator r K ≤ multiplier r K) :
    PaperE (2^r*w-1) := by
  let x:=2^r*w-1
  let z:=3^r*w-1
  let h:=Nat.size (w-1)
  let b:=h-K
  have room : 2^b*x ≤ minimum K q :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (minimum_room hK E high)
  have current : x ≤ minimum K q := (Nat.le_mul_of_pos_left x (by positivity : 0<2^b)).trans room
  have bound:= (prefix_minimum hK hw E).2
  intro i hi
  rw [source_size r w hw] at hi
  change i ≤ r+h at hi
  by_cases hi0 : i ≤ r
  · exact odd_run_survives r w hw i hi0
  let j:=i-r
  have je : j+r=i := by dsimp [j];omega
  have range : j ≤ h := by omega
  change x ≤ shortcutStep^[i] x
  rw [←je,iterate_add_apply,show shortcutStep^[r] x=z from odd_run_endpoint r w hw]
  by_cases seen : j ≤ K
  · exact current.trans (bound j seen)
  have rem : j-K ≤ b := by dsimp [b];omega
  have funds : 2^(j-K)*x ≤ shortcutStep^[K] z :=
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) rem)).trans room).trans
      (bound K (le_refl _))
  have slack := worst_halvings (shortcutStep^[K] z) (j-K)
  rw [show j=(j-K)+K by omega,iterate_add_apply]
  exact Nat.le_of_mul_le_mul_left (funds.trans slack) (by positivity)

/-- Every member of the full 256-period cofactor band survives at the upper
threshold, and every member drops strictly at the lower threshold. -/
theorem band_phase {r K w q : ℕ} (hK : 15 ≤ K) (lower : 2^K ≤ w)
    (upper : w ≤ 256*2^K) (E : 3^(r+4)*w=1+2^K*q) :
    (256*denominator r K ≤ multiplier r K → PaperE (2^r*w-1)) ∧
      (multiplier r K < denominator r K → ¬PaperE (2^r*w-1)) := by
  constructor
  · intro high
    have hw : 0<w := (by positivity : 0<2^K).trans_le lower
    have size : Nat.size (w-1) ≤ K+8 := by
      apply Nat.size_le.mpr
      rw [pow_add,show (2:ℕ)^8=256 by decide,Nat.mul_comm];omega
    have tail : Nat.size (w-1)-K ≤ 8 := by omega
    have z : 2^(Nat.size (w-1)-K) ≤ 256 := (Nat.pow_le_pow_right (by decide) tail)
    exact survives_with_tail hK hw E ((Nat.mul_le_mul_right _ z).trans high)
  · intro low live
    obtain ⟨hi,lt⟩ := drop_at_minimum hK lower E low
    exact (Nat.not_le_of_lt lt) (live _ hi)

/-- Advancing the range by two clocks multiplies its relative coefficient by 3/4. -/
theorem two_clocks (r K : ℕ) (hK : 11 ≤ K) :
    multiplier r (K+2)=3*multiplier r K ∧ denominator r (K+2)=4*denominator r K := by
  constructor
  · unfold multiplier
    rw [show (K+2-11)/2=(K-11)/2+1 by omega,show (K+2-11)%2=(K-11)%2 by omega,
      show r+4+((K-11)/2+1)=(r+4+(K-11)/2)+1 by omega,pow_succ]
    ring
  · unfold denominator
    rw [show r+(K+2)=(r+K)+2 by omega,pow_add];ring

private theorem clock_shape (r K : ℕ) (hK : 11 ≤ K) :
    multiplier r K=(3^(r+4)*3^((K-11)/2))*2^((K-11)%2) ∧
    denominator r K=(2^(r+11)*4^((K-11)/2))*2^((K-11)%2) := by
  constructor
  · unfold multiplier;rw [pow_add]
  · unfold denominator
    rw [show r+K=((r+11)+2*((K-11)/2))+(K-11)%2 by omega,pow_add,pow_add,pow_mul]
    rfl

/-- The two clocks within a parity pair have the same relative coefficient. -/
theorem paired_clocks (r m : ℕ) :
    multiplier r (11+2*m+1)=2*multiplier r (11+2*m) ∧
    denominator r (11+2*m+1)=2*denominator r (11+2*m) := by
  have a:=clock_shape r (11+2*m) (by omega)
  have b:=clock_shape r (11+2*m+1) (by omega)
  rw [show (11+2*m-11)/2=m by omega,show (11+2*m-11)%2=0 by omega] at a
  rw [show (11+2*m+1-11)/2=m by omega,show (11+2*m+1-11)%2=1 by omega] at b
  rw [a.1,a.2,b.1,b.2];constructor <;> ring

/-- The relative coefficient is nonincreasing over all window exponents. -/
theorem relative_antitone {K L : ℕ} (r : ℕ) (hK : 11 ≤ K) (hKL : K ≤ L) :
    multiplier r L*denominator r K ≤ multiplier r K*denominator r L := by
  let m:=(K-11)/2
  let t:=(L-11)/2
  have mt : m ≤ t := by dsimp [m,t];omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le mt
  have kshape:=clock_shape r K hK
  have lshape:=clock_shape r L (hK.trans hKL)
  rw [kshape.1,kshape.2,lshape.1,lshape.2]
  change (3^(r+4)*3^t*2^((L-11)%2))*(2^(r+11)*4^m*2^((K-11)%2)) ≤
    (3^(r+4)*3^m*2^((K-11)%2))*(2^(r+11)*4^t*2^((L-11)%2))
  rw [hu,pow_add (3:ℕ) m u,pow_add (4:ℕ) m u]
  let common:= 3^(r+4)*3^m*2^((L-11)%2)*2^(r+11)*4^m*2^((K-11)%2)
  calc
    _ = common*3^u := by dsimp [common];ring
    _ ≤ common*4^u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) u)
    _ = _ := by dsimp [common];ring

/-- Both forced phases occur at every height from 24 onward. -/
theorem phase_bracket {r : ℕ} (hr : 24 ≤ r) :
    256*denominator r 15 ≤ multiplier r 15 ∧
      multiplier r (11+4*r) < denominator r (11+4*r) := by
  constructor
  · obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hr
    change 256*2^(r+15) ≤ 3^(r+4+2)*1
    rw [mul_one,show r+15=39+v by omega,show r+4+2=30+v by omega,
      pow_add (2:ℕ) 39 v,pow_add (3:ℕ) 30 v,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) v)
  · have sh:=clock_shape r (11+4*r) (by omega)
    rw [sh.1,sh.2,show (11+4*r-11)/2=2*r by omega,show (11+4*r-11)%2=0 by omega]
    simp only [pow_zero,mul_one]
    have a : 3^(r+4)*3^(2*r)=81*27^r := by
      rw [pow_add,pow_mul,show (3:ℕ)^2=9 by decide,show (3:ℕ)^4=81 by decide,
        show (27:ℕ)=3*9 by decide,mul_pow];ring
    have b : 2^(r+11)*4^(2*r)=2048*32^r := by
      rw [pow_add,pow_mul,show (4:ℕ)^2=16 by decide,show (2:ℕ)^11=2048 by decide,
        show (32:ℕ)=2*16 by decide,mul_pow];ring
    rw [a,b]
    calc
      _ < 2048*27^r := Nat.mul_lt_mul_of_pos_right (by decide : 81<2048) (by positivity)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r)

/-- For a fixed tower height, all undecided integer clocks lie in an interval
of at most 40 successive exponents. -/
theorem transition_width {r K L : ℕ} (hK : 11 ≤ K) (hL : 11 ≤ L)
    (left : multiplier r K < 256*denominator r K) (right : denominator r L ≤ multiplier r L) :
    L < K+40 := by
  by_contra! far
  let m:=(K-11)/2
  let t:=(L-11)/2
  let u:=t-m
  have hu : 20 ≤ u := by dsimp [u,t,m];omega
  have ht : t=m+u := by dsimp [u,t,m];omega
  have kshape:=clock_shape r K hK
  have lshape:=clock_shape r L hL
  rw [kshape.1,kshape.2,←Nat.mul_assoc 256] at left
  rw [lshape.1,lshape.2] at right
  have pk : 3^(r+4)*3^m < 256*(2^(r+11)*4^m) := Nat.lt_of_mul_lt_mul_right left
  have pl : 2^(r+11)*4^t ≤ 3^(r+4)*3^t :=
    Nat.le_of_mul_le_mul_right right (by positivity)
  rw [ht,pow_add (4:ℕ) m u,pow_add (3:ℕ) m u] at pl
  have pl' : (2^(r+11)*4^m)*4^u ≤ (3^(r+4)*3^m)*3^u := by
    simpa only [Nat.mul_assoc] using pl
  have shrink : 256*3^u ≤ 4^u := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
    rw [hv,pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide : 256*3^20≤4^20) (Nat.pow_le_pow_left (by decide) v)
  apply (Nat.not_lt_of_ge pl')
  calc
    (3^(r+4)*3^m)*3^u < (256*(2^(r+11)*4^m))*3^u :=
      Nat.mul_lt_mul_of_pos_right pk (by positivity)
    _ = (2^(r+11)*4^m)*(256*3^u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ shrink

private theorem solve_mul {a m : ℕ} (co : a.Coprime m) (b : ℕ) :
    ∃ x : ℕ, a*x ≡ b [MOD m] := by
  let z := Nat.chineseRemainder co 0 b
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp z.prop.1
  exact ⟨x,hx ▸ z.prop.2⟩

/-- Every tower height and window exponent have a compatible parent in the
half-open interval from one to 244 window moduli. -/
theorem band_crt (r K : ℕ) (hK : 15 ≤ K) :
    ∃ k w q : ℕ, 2^K ≤ w ∧ w < 244*2^K ∧ 0 < q ∧
      243*k+17=2^(r+2)*w ∧ 3^(r+4)*w=1+2^K*q := by
  let A : ℕ := 2^K
  have hA : 17 ≤ A := (by decide : 17 ≤ (2:ℕ)^15).trans (Nat.pow_le_pow_right (by decide) hK)
  have co : A.Coprime 243 := (by decide : Nat.Coprime 2 243).pow_left _
  obtain ⟨a,ha⟩ := solve_mul ((by decide : Nat.Coprime 3 2).pow (r+4) K) 1
  obtain ⟨b,hb⟩ := solve_mul ((by decide : Nat.Coprime 2 243).pow_left (r+2)) 17
  let u := Nat.chineseRemainder co a (b+242*A)
  let w := A+u.val
  have wu : w ≡ u.val [MOD A] := by dsimp [w,Nat.ModEq];simp
  have wb : w ≡ b [MOD 243] := by
    calc
      w ≡ A+(b+242*A) [MOD 243] := u.prop.2.add_left A
      _ = 243*A+b := by ring
      _ ≡ b [MOD 243] := Nat.ModEq.modulus_mul_add
  have win : 3^(r+4)*w ≡ 1 [MOD A] := ((wu.trans u.prop.1).mul_left _).trans ha
  have res : 2^(r+2)*w ≡ 17 [MOD 243] := (wb.mul_left _).trans hb
  have lower : A ≤ w := by dsimp [w];omega
  have small : u.val < A*243 := Nat.chineseRemainder_lt_mul co a (b+242*A) (by omega) (by decide)
  have upper : w < 244*A := by dsimp [w];omega
  have positive : 17 ≤ 3^(r+4)*w := (hA.trans lower).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have big : 17 ≤ 2^(r+2)*w := (hA.trans lower).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add big).mp res.symm
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_exists_eq_add (show 1 ≤ 3^(r+4)*w by omega)).mp win.symm
  have qpos : 0 < q := by
    by_contra! zero
    rw [show q=0 by omega,Nat.mul_zero] at hq;omega
  exact ⟨k,w,q,lower,upper,qpos,by omega,hq⟩

end CollatzConjecture.TowerSecondWindowPhase
