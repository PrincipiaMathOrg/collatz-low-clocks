import Collatz.Community.Ledger.ExitThreshold

/- Height estimates for a surviving shortcut prefix with an arbitrary
   number of halvings. At a later pair of consecutive even steps the
   estimates give two direct algebraic tests for a smaller start. -/
namespace CollatzConjecture.UniformPairDescent
open Function FirstForkClock CommonContinuation
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Each halving can be charged to a single unit of the linear factor.
    The estimate is informative up to 2n+3 halvings and needs no bound
    on the number or arrangement of odd steps. -/
theorem cap {n f : ℕ} (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    (2*n+4-(f-shortcutOddCount f n))*(2^f*(shortcutStep^[f] n+1)) ≤
      (2*n+4)*(3^shortcutOddCount f n*(n+1)) := by
  induction f with
  | zero => simp [shortcutOddCount]
  | succ f ih =>
    let k := shortcutOddCount f n
    let U := shortcutStep^[f] n
    let D := 2*n+4-(f-k)
    have hk : k≤f := shortcutOddCount_le f n
    have h := ih (fun i hi a => hsafe i hi (by omega))
    change D*(2^f*(U+1)) ≤ (2*n+4)*(3^k*(n+1)) at h
    rw [shortcutOddCount_succ_last]
    change (2*n+4-(f+1-(k+U%2)))*(2^(f+1)*(shortcutStep^[f+1] n+1)) ≤
      (2*n+4)*(3^(k+U%2)*(n+1))
    by_cases he : U%2=0
    · have hs := hsafe _ (by omega) le_rfl
      rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero he] at hs
      change n<U/2 at hs
      have hh : (D-1)*(U+2) ≤ D*(U+1) := by
        by_cases hd : D=0
        · simp [hd]
        have hdu : D≤U+2 := by unfold D;omega
        have ha := congrArg (fun a => a*(U+2)) (show D-1+1=D by omega)
        linarith only [ha,hdu]
      rw [he,add_zero,show f+1-k=f-k+1 by omega,←Nat.sub_sub]
      apply le_trans _ h
      rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero he,pow_succ,mul_assoc (2^f)]
      change (D-1)*(2^f*(2*(U/2+1))) ≤ _
      rw [show 2*(U/2+1)=U+2 by omega,mul_left_comm (D-1),mul_left_comm D]
      exact Nat.mul_le_mul_left _ hh
    · have ho : U%2=1 := by omega
      rw [ho,show f+1-(k+1)=f-k by omega,iterate_succ_apply',
        shortcutStep_of_mod_two_eq_one ho,pow_succ,pow_succ 3,mul_assoc (2^f)]
      change D*(2^f*(2*((3*U+1)/2+1))) ≤ _
      rw [show 2*((3*U+1)/2+1)=3*(U+1) by omega]
      linarith only [h]

/-- Multiplicative margin sufficient to decide the strict threshold
    by the step counts alone, including the rounding to an integer. -/
def Margin (n e t q : ℕ) : Prop :=
  2^t*(e+1)+3^q*(n+1) < 2^(t+1)*(n+1)

theorem enough {n e t q : ℕ} (hs : 2^t*(e+1)≤n) (hq : 3^q<2^(t+1)) :
    Margin n e t q := by
  unfold Margin
  have h := Nat.mul_le_mul_right (n+1) (show 3^q+1≤2^(t+1) by omega)
  linarith only [h,hs]

theorem low {n e t q y : ℕ} (h : Margin n e t q)
    (hc : (2*n+4-e)*(2^t*y) ≤ (2*n+4)*(3^q*(n+1))) : y≤2*n := by
  by_contra! hy
  have hm := Nat.mul_lt_mul_of_pos_left h (by omega : 0<2*n+4)
  have hu := Nat.mul_le_mul_left (2*n+4-e) (Nat.mul_le_mul_left (2^t)
    (show 2*n+1≤y by omega))
  have hd := Nat.mul_le_mul_right (2^t*(2*n+1)) (show 2*n+4 ≤ 2*n+4-e+e by omega)
  rw [pow_succ] at hm
  linarith only [hm,hu,hd,hc,Nat.zero_le (2^t*e)]

/-- A run of b+1 odd steps from U followed by two halvings. -/
structure Pair (U b v z X : ℕ) : Prop where
  start : U+1=2^(b+1)*v
  parent : 2*z+1=3^b*v
  target : 3*z+1=2*X

theorem extract {U b X : ℕ} (ho : shortcutOddCount (b+1) U=b+1)
    (he : shortcutStep^[b+1] U=4*X) : ∃ v z, Pair U b v z X := by
  have h := full ho
  rw [he] at h
  have hd : 2^(b+1) ∣ U+1 :=
    (((show Nat.Coprime 2 3 by decide).pow_left (b+1)).pow_right (b+1)).dvd_of_dvd_mul_left
      ⟨4*X+1,h.symm⟩
  obtain ⟨v,hv⟩ := hd
  have ht : 4*X+1=3^(b+1)*v := by
    rw [hv,mul_left_comm (3^(b+1))] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(b+1)) h
  rw [pow_succ',mul_assoc] at ht
  exact ⟨v,(3^b*v)/2,hv,by omega,by omega⟩

theorem witness {U b v z X n : ℕ} (w : Pair U b v z X) (hn : 3≤U)
    (hs : z<n ∨ U<2*n) :
    ∃ m j : ℕ, 0 < m ∧ m<n ∧ shortcutStep^[j] m=X ∧ j≤b+2 := by
  have hx := w.target
  have hz : shortcutStep z=X := by rw [shortcutStep_of_mod_two_eq_one (by omega : z%2=1),hx];omega
  rcases hs with h|h
  · exact ⟨z,1,by omega,h,by rwa [iterate_one],by omega⟩
  have hu : U+1=2*(2^b*v) := by rw [w.start,pow_succ',mul_assoc]
  refine ⟨2^b*v-1,b+2,by omega,by omega,?_,le_rfl⟩
  rw [iterate_succ_apply',iterate_succ_apply',shortcutIterate_two_pow_mul_sub_one,←w.parent,
    Nat.add_sub_cancel,shortcutStep_two_mul,hz]

variable {n f k U b v z X : ℕ}

/-- Either of two integer inequalities supplies the smaller visitor.
    There is no separation condition and no ternary condition. -/
theorem alternative (hk : shortcutOddCount f n=k) (hu : shortcutStep^[f] n=U)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (w : Pair U b v z X)
    (h : Margin n (f-k) f k ∨ Margin n (f-k) (f+b+1) (k+b)) :
    z<n ∨ U<2*n := by
  have hc := cap hsafe
  rw [hk,hu] at hc
  rcases h with h|h
  · right
    have := low h hc
    omega
  · left
    have he : 2^(f+b+1)*(2*z+1)=3^b*(2^f*(U+1)) := by
      rw [w.parent,w.start,add_assoc f b 1,pow_add (2:ℕ) f];ring
    have ht : (2*n+4-(f-k))*(2^(f+b+1)*(2*z+1)) ≤ (2*n+4)*(3^(k+b)*(n+1)) := by
      rw [he,pow_add (3:ℕ)]
      linarith only [Nat.mul_le_mul_left (3^b) hc]
    have := low h ht
    omega

/-- The converse for the two direct witnesses has no size assumption. -/
theorem necessary (hk : shortcutOddCount f n=k) (hu : shortcutStep^[f] n=U)
    (w : Pair U b v z X) (h : z<n ∨ U<2*n) :
    3^k<2^(f+1) ∨ 3^(k+b)<2^(f+b+2) := by
  have hl := (shortcutIterate_add_one_bounds f n).1
  rw [shortcutSlope_eq_three_pow,hk,hu] at hl
  rcases h with h|h
  · right
    have he : 2^(f+b+1)*(2*z+1)=3^b*(2^f*(U+1)) := by
      rw [w.parent,w.start,add_assoc f b 1,pow_add (2:ℕ) f];ring
    apply Nat.lt_of_mul_lt_mul_right (a:=n+1)
    rw [pow_add (3:ℕ),pow_succ (2:ℕ) (f+b+1)]
    have hh := Nat.mul_lt_mul_of_pos_left (show 2*z+1<2*(n+1) by omega)
      (by positivity : 0<2^(f+b+1))
    linarith only [he,hh,Nat.mul_le_mul_left (3^b) hl]
  · left
    apply Nat.lt_of_mul_lt_mul_right (a:=n+1)
    rw [pow_succ,mul_assoc]
    exact hl.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

/-- If the final odd run has at least three steps, the second slope
    test already implies the first. Thus a sufficient size threshold
    only depends on the prefix before the run. -/
theorem direct_iff (hk : shortcutOddCount f n=k) (hu : shortcutStep^[f] n=U)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (w : Pair U b v z X) (hsize : 2^(f+2)*(f-k+1)≤n) :
    (z<n ∨ U<2*n) ↔ 3^k<2^(f+1) ∨ 3^(k+b)<2^(f+b+2) := by
  refine ⟨necessary hk hu w,?_⟩
  intro h
  apply alternative hk hu hsafe w
  have hfirst : 3^k<2^(f+1) → Margin n (f-k) f k := fun h1 =>
    enough ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show f≤f+2 by omega))).trans hsize) h1
  rcases h with h|h
  · exact Or.inl (hfirst h)
  by_cases hb : b≤1
  · right
    exact enough ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show f+b+1≤f+2 by omega))).trans hsize) h
  left
  apply hfirst
  have hg : 2*2^b≤3^b := by
    have hb' : 2≤b := by omega
    clear w hb h
    induction b,hb' using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ,pow_succ 3];linarith only [ih,Nat.zero_le (3^i)]
  apply Nat.lt_of_mul_lt_mul_right (a:=3^b)
  rw [pow_add (3:ℕ),show f+b+2=f+1+(b+1) by omega,pow_add (2:ℕ) (f+1),pow_succ' (2:ℕ) b] at h
  exact h.trans_le (Nat.mul_le_mul_left _ hg)

theorem merge (hk : shortcutOddCount f n=k) (hu : shortcutStep^[f] n=U)
    (hn : 3≤n) (ho : shortcutOddCount (b+1) U=b+1) (he : shortcutStep^[b+1] U=4*X)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (h : Margin n (f-k) f k ∨ Margin n (f-k) (f+b+1) (k+b)) :
    MeetsSmaller n := by
  obtain ⟨v,z,w⟩ := extract ho he
  have hU : 3≤U := by
    cases f with
    | zero => rw [iterate_zero_apply] at hu;omega
    | succ f => have := hsafe _ (by omega) le_rfl;omega
  obtain ⟨m,j,hm,hmn,hx,_⟩ := witness w hU (alternative hk hu hsafe w h)
  have hi : shortcutStep^[b+3+f] n=X := by
    rw [iterate_add_apply,hu,iterate_succ_apply',iterate_succ_apply',he,
      show 4*X=2*(2*X) by ring,shortcutStep_two_mul,shortcutStep_two_mul]
  by_contra hno
  exact not_le_of_gt hmn (Linked.floor ⟨hm,b+3+f,j,hi.trans hx.symm⟩ hno)

#print axioms merge
#print axioms direct_iff
#print axioms cap
#print axioms low
#print axioms extract
#print axioms witness
end CollatzConjecture.UniformPairDescent
