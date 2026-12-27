import Collatz.Ledger.HLScopePeriodic
import Collatz.Ledger.HLScopeRenewal

/-!
# Simultaneous renewal transfers with arbitrary forcing periods

After fixing the period, the first root bounds the remaining window
parameters. Before fixing the period, the first growth bound makes
the remaining periods finite. Both choices use local termination.
-/

namespace CollatzConjecture.HLScopeWindows

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice
open HLScopeRange HLScopeDecay HLScopeTerminal
open HLScopePeriodic (Holds Aligned)
open HLScopeRenewal (Param plus minus out)

variable {x y e f : Seq} {m U H D : ℕ} {L : List Test} {z : ℝ}

structure Window (e : Seq) (m U H D : ℕ) : Prop where
  per : 0 < m
  width : (D+1)*m ≤ U+H
  left : m ∣ U
  gap : m ∣ H
  count : 0 < D
  fits : D ≤ U
  bounded : Bounded e
  lo : Strong U D e
  hi : Weak (U+H) (D+1) e
  windows : ∀ i, date e (i+U)=date e i+U+D ∨ date e (i+(U+H))=date e i+(U+H)+(D+1)
  strict : ∀ i, e i < e (i+U)+e (i+(U+H))
  decode : ∀ {x z}, Marks x e → HasUnboundedOrbit (x 0) → 1 < z →
    z^U/2^D + z^(U+H)/2^(D+1) ≤ 1 → ¬ Holds m (2*z) e

theorem Window.mono (c : Window e m U H D) : StrictMono (out e U H D) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.strict i
  have := c.windows i
  unfold out
  rw [show i+1+(U+H)=i+(U+H)+1 by omega,show i+1+U=i+U+1 by omega,date,date,date]
  omega

theorem Window.powers (c : Window e m U H D) (i : ℕ) :
    dot (plus U H) (power e) i = dot (minus U H D) (power e) i + 1*2^(out e U H D i) := by
  simp only [plus,minus,power,dot,one_mul,add_zero]
  rw [← pow_add,← pow_add]
  unfold out
  rcases c.windows i with h|h
  · rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+D)=date e (i+(U+H)) by omega,
      show H+1+date e (i+U)=U+H+D+1+date e i by omega,add_comm]
  rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+D)=H+1+date e (i+U) by omega,
    show date e (i+(U+H))=U+H+D+1+date e i by omega]

theorem Window.schedule (c : Window e m U H D) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) :
    Schedule x e (plus U H) (minus U H D) (U+H) 1 (out e U H D) := by
  refine ⟨hx,?_,?_,?_,by decide,c.mono,c.powers,?_⟩
  · simp [Fits,plus]
  · simp [Fits,minus]
  · simp only [plus,minus,leading,pow_zero,one_mul,mul_one,add_zero]
    have b := Nat.mul_le_mul_left (2^(H+1)) (c.lo.positive hx u)
    rw [← pow_add,show H+1+(U+D)=U+H+D+1 by omega] at b
    exact b.trans_lt (Nat.lt_add_of_pos_left (by positivity))
  · simp [Nat.ModEq,Nat.mod_one]

theorem Window.param (c : Window e m U H D) : ∃ z, Param U H D z := by
  let g (z : ℝ) := z^U/2^D + z^(U+H)/2^(D+1)
  have a : g 1 < 1 := by
    have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) c.count
    unfold g
    rw [one_pow,one_pow,pow_succ]
    field_simp
    nlinarith only [q]
  have b : 1 < g 2 := by
    have w : (1:ℝ) ≤ 2^U/2^D := (one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) c.fits)
    exact w.trans_lt (lt_add_of_pos_right _ (by positivity))
  obtain ⟨z,h,eq⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
    (show ContinuousOn g (Set.Icc 1 2) by unfold g; fun_prop)
    (show (1:ℝ) ∈ Set.Ioo (g 1) (g 2) from ⟨a,b⟩)
  exact ⟨z,h.1,eq⟩


theorem Window.visit (c : Window e m U H D) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) :
    ∃ z f, Param U H D z ∧ Above e f ∧ Holds m (2*z) f := by
  obtain ⟨z,a⟩ := c.param
  have s := c.schedule hx u
  have q := s.admissible (HLScopeCommon.pos_shift hx 0) u
  have p : Aligned m (plus U H) := by
    simp [Aligned,plus,dvd_add c.left c.gap,c.left]
  have v : Aligned m (minus U H D) := by simp [Aligned,minus]
  exact ⟨z,_,a,⟨HLAllPrimes.schedule s,_,q.output,q.unbounded u⟩,
    HLScopePeriodic.entry s c.bounded c.per p v a.root⟩

def key (m U H D : ℕ) : Test where
  holds := fun e => 0 < m ∧ ∃ z, Param U H D z ∧ Holds m (2*z) e
  tail := by
    rintro e ⟨pm,z,p,t⟩ i
    exact ⟨pm,z,p,t.tail pm i⟩
  signed := by
    rintro x e p q d D w u ⟨pm,z,a,t⟩
    exact ⟨pm,z,a,HLScopePeriodic.transfer u pm t⟩

def table (m N : ℕ) : List Test :=
  (List.range N).flatMap (fun u => (List.range N).flatMap
    (fun h => (List.range N).map (fun d => key m u h d)))

theorem stable (m N : ℕ) : Stable (table m N) := by
  intro t ht
  obtain ⟨u,_,a⟩ := List.mem_flatMap.mp ht
  obtain ⟨h,_,b⟩ := List.mem_flatMap.mp a
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp b
  rintro e ⟨pm,z,a,u⟩ j
  have p : 0 < z := lt_trans zero_lt_one a.1
  exact ⟨pm,z,a,u.back (by positivity : 2*z≠0) j⟩

theorem Window.gain (c : Window e m U H D) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) {N : ℕ}
    (a : U < N) (b : H < N) : Gain (table m N) e := by
  have mem : key m U H D ∈ table m N := List.mem_flatMap.mpr
    ⟨U,List.mem_range.mpr a,List.mem_flatMap.mpr ⟨H,List.mem_range.mpr b,
    List.mem_map.mpr ⟨D,List.mem_range.mpr (c.fits.trans_lt a),rfl⟩⟩⟩
  obtain ⟨z,f,p,q,l⟩ := c.visit hx u
  refine ⟨_,mem,?_,f,q,c.per,z,p,l⟩
  rintro ⟨_,y,r,w⟩
  exact c.decode hx u r.1 r.2.le w

def Fixed (m : ℕ) (e : Seq) : Prop := ∃ U H D, Window e m U H D
def Any (e : Seq) : Prop := ∃ m, Fixed m e

theorem escape_fixed (hx : Marks x e) (ux : HasUnboundedOrbit (x 0)) (s : Fixed m e) :
    ∃ f, Above e f ∧ Safe (Fixed m) f := by
  obtain ⟨U,H,D,c⟩ := s
  obtain ⟨z,g,p,t,l⟩ := c.visit hx ux
  have pu := c.count.trans_le c.fits
  have dens := (c.lo.lower hx pu c.bounded).retain t.1
  have pos : 0 < z := zero_lt_one.trans p.1
  obtain ⟨N,cap⟩ := cutoff pos p.below
  have st := stable m (N+U*N+1)
  obtain ⟨f,r,b⟩ := maximize t st
  refine ⟨f,t.trans r,?_⟩
  intro w q a
  obtain ⟨u,j,d,z0⟩ := a
  obtain ⟨y,hy,uy⟩ := q.2
  have k := r.trans q
  have w0 := z0.hi.ratio (dens.retain k.1)
  have sm : u < N := by
    by_contra! bad
    have old : Holds m (2*z) w := k.1 (HLScopePeriodic.test c.per (2*z))
      (HLScopePeriodic.stable c.per (by positivity : 2*z≠0)) l
    exact z0.decode hy uy p.1 (cap u j d bad w0).le old
  have dr : d < N := z0.fits.trans_lt sm
  have le : u+j ≤ D*(u+j) := Nat.le_mul_of_pos_left _ c.count
  have bound := (le.trans w0).trans (Nat.mul_le_mul_left U dr)
  obtain ⟨a,mem,neg,v,t',yes⟩ :=
    z0.gain hy uy (N:=N+U*N+1) (by omega) (by omega)
  exact neg (q.1.keep st _ mem (b (q.trans t') _ mem yes))

def suite (N : ℕ) := (List.range (N+1)).map (fun m => barrier (Fixed m))

theorem suite_stable (N : ℕ) : Stable (suite N) := by
  intro t ht
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp ht
  exact barrier_stable _

theorem no_above (h : Compared L x e) (st : Stable L) (mem : barrier Any ∈ L)
    (v : Above e f) : ¬ Any f := by
  rintro ⟨m,U,H,D,c⟩
  obtain ⟨y,hy,uy⟩ := v.2
  have dens := c.lo.lower hy (c.count.trans_le c.fits) c.bounded
  apply close h st mem v (Above.refl hy uy) (suite_stable U) _ ⟨m,U,H,D,c⟩
  intro w q a
  obtain ⟨j,u,h',d,k⟩ := a
  obtain ⟨t,ht,ut⟩ := q.2
  have r := k.hi.ratio (dens.retain q.1)
  have le : (d+1)*j ≤ D*(u+h') := k.width.trans (Nat.le_mul_of_pos_left _ c.count)
  have b : j ≤ U := by
    have := le.trans r
    rw [Nat.mul_comm U] at this
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have p : Fixed j w := ⟨u,h',d,k⟩
  have g : barrier (Fixed j) ∈ suite U :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le b),rfl⟩
  obtain ⟨w',a',b'⟩ := escape_fixed ht ut p
  exact ⟨_,g,fun no => no (Above.refl ht ut) p,w',a',b'⟩

theorem no_tail (h : Compared L x e) (st : Stable L) (mem : barrier Any ∈ L)
    (i : ℕ) : ¬ Any (fun n => e (i+n)) :=
  no_above h st mem ⟨HLAllPrimes.shift _ i,_,HLScopeCommon.shift h.marks i,
    HLScopeCommon.unb_shift h.marks h.escapes i⟩

#print axioms Window.visit
#print axioms Window.gain
#print axioms escape_fixed
#print axioms no_above
#print axioms no_tail

end CollatzConjecture.HLScopeWindows
