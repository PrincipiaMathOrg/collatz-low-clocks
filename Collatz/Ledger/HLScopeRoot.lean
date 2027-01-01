import Collatz.Ledger.HLScopeRange
import Collatz.Ledger.HLScopeCommonHighLow

/-!
# The positive root for the common finite-range score

At R = 2 + 2√3 the schedule 8+4S-S² sends every H,L stream to a
light visitor. On the input side, a finite solution would uniquely
determine the future digit at each H,L event or each H,K boundary.
-/

namespace CollatzConjecture.HLScopeRoot

open HLScopeFilter HLScopeLift HLScopeLagScore HLScopeRange
open HLScopeCommon (visitorDate vp vq visitor)

noncomputable def R : ℝ := 2 + 2 * Real.sqrt 3

theorem square : R^2 = 4*R+8 := by
  unfold R
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem large : 4 < R := by
  unfold R
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]

theorem pos : 0 < R := lt_trans (by norm_num) large

variable {x e : ℕ → ℕ} {U : ℕ → ℝ}

private theorem extrema (f : (Set.range U).Finite) :
    (∃ i, ∀ n, U i ≤ U n) ∧ (∃ j, ∀ n, U n ≤ U j) := by
  have ne : (Set.range U).Nonempty := ⟨U 0,0,rfl⟩
  obtain ⟨_,⟨i,rfl⟩,m⟩ := Set.exists_min_image _ id f ne
  obtain ⟨_,⟨j,rfl⟩,M⟩ := Set.exists_max_image _ id f ne
  exact ⟨⟨i,fun n => m (U n) ⟨n,rfl⟩⟩,⟨j,fun n => M (U n) ⟨n,rfl⟩⟩⟩

private theorem repeated (f : (Set.range U).Finite) :
    ∃ i j : ℕ, i ≠ j ∧ U i = U j := by
  have := f.to_subtype
  obtain ⟨i,j,ne,a⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => (⟨U i,i,rfl⟩ : Set.range U))
  exact ⟨i,j,ne,congrArg Subtype.val a⟩

variable (a : ∀ i, R * U i = R + 2^e i * U (i+1))
  (f : (Set.range U).Finite)

include a in
private theorem pair (i : ℕ) (b : e i + e (i+1) = 3) :
    R * (4 * U i - R - 2^e i) = 8 * (U (i+2) - U i) := by
  have p : (2:ℝ)^e i * 2^e (i+1) = 8 := by rw [← pow_add,b]; norm_num
  have k := a (i+1)
  change R * U (i+1) = R + 2^e (i+1) * U (i+2) at k
  linear_combination R * a i + (2:ℝ)^e i * k + U (i+2) * p - U i * square

private theorem lower_two {z : ℝ} (k : R + 4*z ≤ R*z) : R+2 ≤ 2*z := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr large)
  nlinarith only [k,square]

private theorem upper_two {z : ℝ} (k : R*z ≤ R + 4*z) : 2*z ≤ R+2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr large)
  nlinarith only [k,square]

include a f in
private theorem lower (h : Marks x e) (g : HighLow e) (i : ℕ) : R+2 ≤ 4*U i := by
  obtain ⟨⟨j,b⟩,_⟩ := extrema f
  have p := b i
  have t : R+2 ≤ 4*U j := by
    have h1 := h.pos j
    have h2 := (g j).1
    rcases (show e j=1 ∨ e j=2 by omega) with v|v
    · have w := (g j).2
      have l := (g (j+1)).1
      have u := pair a j (by omega)
      rw [v,pow_one] at u
      have k : 0 ≤ R * (4*U j-R-2) := by linarith [b (j+2)]
      linarith [nonneg_of_mul_nonneg_right k pos]
    · have u := a j
      rw [v] at u
      have k : R+2 ≤ 2*U j := lower_two (by linarith [b (j+1)])
      linarith [pos]
  linarith

include a f in
private theorem upper (h : Marks x e) (g : HighLow e) (i : ℕ) : 2*U i ≤ R+2 := by
  obtain ⟨_,j,b⟩ := extrema f
  have u := a j
  have h1 := h.pos j
  have h2 := (g j).1
  have z := lower a f h g (j+1)
  have t : R*U j ≤ R + 4*U j := by
    rcases (show e j=1 ∨ e j=2 by omega) with v|v <;>
      rw [v] at u <;> linarith [b (j+1),pos]
  linarith [upper_two t,b i]

include a f in
private theorem upper_strict (h : Marks x e) (u : HasUnboundedOrbit (x 0))
    (g : HighLow e) (i : ℕ) : 2*U i < R+2 := by
  by_contra! big
  have next (j : ℕ) (k : R+2 ≤ 2*U j) : e j=2 ∧ R+2 ≤ 2*U (j+1) := by
    have z := a j
    have p := mul_le_mul_of_nonneg_left k pos.le
    have w := upper a f h g (j+1)
    have h1 := h.pos j
    have h2 := (g j).1
    rcases (show e j=1 ∨ e j=2 by omega) with b|b
    · rw [b] at z
      exfalso
      nlinarith only [p,w,z,square,pos]
    · rw [b] at z
      exact ⟨b,by nlinarith only [p,z,square]⟩
  have all (n : ℕ) : R+2 ≤ 2*U (i+n) := by
    induction n with
    | zero => exact big
    | succ n ih => exact (next _ ih).2
  have no : i = i+1 := distinct h u fun n => by
    rw [(next _ (all n)).1,show i+1+n=i+(n+1) by omega,(next _ (all (n+1))).1]
  omega

theorem highLow_heavy (h : Marks x e) (u : HasUnboundedOrbit (x 0))
    (g : HighLow e) : ¬ Light R e := by
  rintro ⟨_,U,f,a⟩
  have sep (i j : ℕ) (v : U i = U j) : ¬ e i < e j := by
    intro t
    have h1 := h.pos i
    have h2 := (g j).1
    have s := a i
    have s' := a j
    rw [show e i=1 by omega,v] at s
    rw [show e j=2 by omega] at s'
    linarith [lower a f h g (j+1),upper_strict a f h u g (i+1)]
  have same (i j : ℕ) (v : U i = U j) : e i = e j :=
    le_antisymm (le_of_not_gt (sep _ _ v.symm)) (le_of_not_gt (sep _ _ v))
  obtain ⟨i,j,n,v⟩ := repeated f
  have follow (k : ℕ) : U (i+k) = U (j+k) := by
    induction k with
    | zero => exact v
    | succ k ih =>
      have z := a (i+k)
      rw [ih,same _ _ ih,a] at z
      exact mul_left_cancel₀ (by positivity : (2:ℝ)^e (j+k) ≠ 0) (add_left_cancel z.symm)
  exact n (distinct h u fun k => same _ _ (follow k))

private theorem pair_bounds (g : Packet e) (h : Marks x e) (i : ℕ) :
    e (2*i) = 1 ∨ e (2*i) = 2 := by
  have := g i
  have := h.pos (2*i)
  have := h.pos (2*i+1)
  omega

include a f in
private theorem bounds (g : Packet e) (h : Marks x e) (i : ℕ) :
    R+2 ≤ 4*U (2*i) ∧ 4*U (2*i) ≤ R+4 := by
  have ev : (Set.range (fun n => U (2*n))).Finite := by
    apply f.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨2*n,rfl⟩
  obtain ⟨⟨j,l⟩,k,r⟩ := extrema ev
  change ∀ n, U (2*j) ≤ U (2*n) at l
  change ∀ n, U (2*n) ≤ U (2*k) at r
  have t := pair a _ (g j)
  have p := l (j+1)
  rw [Nat.mul_succ] at p
  have t' := pair a _ (g k)
  have p' := r (k+1)
  rw [Nat.mul_succ] at p'
  constructor
  · have u : 0 ≤ R * (4*U (2*j)-R-2^e (2*j)) := by rw [t]; linarith
    have v := nonneg_of_mul_nonneg_right u pos
    rcases pair_bounds g h j with b|b <;> rw [b] at v <;> linarith [l i]
  · have u : 0 ≤ R * (R+2^e (2*k)-4*U (2*k)) := by linarith only [t',p']
    have v := nonneg_of_mul_nonneg_right u pos
    rcases pair_bounds g h k with b|b <;> rw [b] at v <;> linarith [r i]

theorem packet_heavy (h : Marks x e) (u : HasUnboundedOrbit (x 0))
    (g : Packet e) : ¬ Light R e := by
  rintro ⟨_,U,f,a⟩
  have ev : (Set.range (fun n => U (2*n))).Finite := by
    apply f.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨2*n,rfl⟩
  have sep (i j : ℕ) (v : U (2*i) = U (2*j)) : ¬ e (2*i) < e (2*j) := by
    intro lt
    have p := pair_bounds g h i
    have q := pair_bounds g h j
    have r := pair a _ (g i)
    have s := pair a _ (g j)
    rw [show e (2*i)=1 by omega,v,← Nat.mul_succ] at r
    rw [show e (2*j)=2 by omega,← Nat.mul_succ] at s
    linarith [large,(bounds a f g h (i+1)).2,(bounds a f g h (j+1)).1]
  have same (i j : ℕ) (v : U (2*i) = U (2*j)) : e (2*i) = e (2*j) :=
    le_antisymm (le_of_not_gt (sep _ _ v.symm)) (le_of_not_gt (sep _ _ v))
  obtain ⟨i,j,n,v⟩ := repeated ev
  have follow (k : ℕ) : U (2*(i+k)) = U (2*(j+k)) := by
    induction k with
    | zero => exact v
    | succ k ih =>
      have t := pair a _ (g (i+k))
      have t' := pair a _ (g (j+k))
      rw [ih,same _ _ ih] at t
      change U (2*((i+k)+1)) = U (2*((j+k)+1))
      rw [Nat.mul_succ,Nat.mul_succ 2 (j+k)]
      linarith only [t,t']
  have near (k : ℕ) := same _ _ (follow k)
  have id : 2*i=2*j := distinct h u fun k => by
    rcases Nat.even_or_odd k with ⟨t,r⟩|⟨t,r⟩
    · rw [show 2*i+k=2*(i+t) by omega,show 2*j+k=2*(j+t) by omega]
      exact near t
    · rw [show 2*i+k=2*(i+t)+1 by omega,show 2*j+k=2*(j+t)+1 by omega]
      have := g (i+t)
      have := g (j+t)
      have := near t
      omega
  omega

#print axioms highLow_heavy
#print axioms packet_heavy

private theorem denominator (e : ℕ → ℕ) (i : ℕ) :
    den e vp vq i = 8+4*(2:ℝ)^e i-2^e i*2^e (i+1) := by
  simp only [den,vp,vq,mix,span,date,pow_add,Nat.add_zero,Nat.cast_ofNat]
  field_simp
  ring

theorem visitor_light (h : Marks x e) (g : HighLow e) :
    Light R (fun i => visitorDate e (i+1) - visitorDate e i) := by
  have b : Bounded e := ⟨2,fun i => (g i).1⟩
  have s := visitor h g
  let N (i : ℕ) := 8 + R * 2^e i
  have n : (Set.range N).Finite := by
    apply (b.pow.image (fun t => 8+R*t)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨(2:ℝ)^e i,⟨i,rfl⟩,rfl⟩
  refine ⟨output_bounded s b,fun i => N i / den e vp vq i,
    combine n (finite_den b vp vq) (· / ·),fun i => ?_⟩
  have z : R * N i = R * den e vp vq i + 2^e i * N (i+1) := by
    unfold N
    rw [denominator]
    linear_combination ((2:ℝ)^e i) * square
  have eq := den_step s i
  have h0 := den_pos s i
  have h1 := den_pos s (i+1)
  dsimp only
  field_simp
  linear_combination den e vp vq (i+1) * z - N (i+1) * eq

#print axioms visitor_light

end CollatzConjecture.HLScopeRoot
