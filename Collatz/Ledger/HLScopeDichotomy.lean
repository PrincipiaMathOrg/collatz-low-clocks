import Collatz.Ledger.HLScopeInside

/-!
# A two-window dichotomy for arbitrary pulse-count differences

The signed visitor on lengths U and U+H uses counts D and D+J.
It delivers simultaneous entry at its real and complex roots.
-/

namespace CollatzConjecture.HLScopeDichotomy

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice
open HLScopeRange HLScopeDecay HLScopeTerminal

variable {x e : Seq} {U H D J s c d j : ℕ}

structure Window (e : Seq) (U H D J : ℕ) : Prop where
  bounded : Bounded e
  strong : Strong U D e
  weak : Weak (U+H) (D+J) e
  exact : ∀ i, date e (i+U)=date e i+U+D ∨ date e (i+(U+H))=date e i+(U+H)+(D+J)
  strict : ∀ i, e i < e (i+U)+e (i+(U+H))

def plus (U H J : ℕ) : Terms := [(U+H,1),(U,2^(H+J))]
def minus (U H D J : ℕ) : Terms := [(0,2^(U+H+D+J))]
def out (e : Seq) (U H D i : ℕ) :=
  date e (i+(U+H))+date e (i+U)-(date e i+U+D)

theorem Window.mono (a : Window e U H D J) : StrictMono (out e U H D) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := a.strict i
  have := a.exact i
  unfold out
  rw [show i+1+(U+H)=i+(U+H)+1 by omega,show i+1+U=i+U+1 by omega,date,date,date]
  omega

theorem Window.powers (a : Window e U H D J) (i : ℕ) :
    dot (plus U H J) (power e) i = dot (minus U H D J) (power e) i + 1*2^(out e U H D i) := by
  simp only [plus,minus,power,dot,one_mul,add_zero]
  rw [← pow_add,← pow_add]
  unfold out
  rcases a.exact i with h|h
  · rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+D)=date e (i+(U+H)) by omega,
      show H+J+date e (i+U)=U+H+D+J+date e i by omega,add_comm]
  rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+D)=H+J+date e (i+U) by omega,
    show date e (i+(U+H))=U+H+D+J+date e i by omega]

theorem Window.schedule (a : Window e U H D J) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) :
    Schedule x e (plus U H J) (minus U H D J) (U+H) 1 (out e U H D) := by
  refine ⟨hx,?_,?_,?_,by decide,a.mono,a.powers,?_⟩
  · simp [Fits,plus]
  · simp [Fits,minus]
  · simp only [plus,minus,leading,pow_zero,one_mul,mul_one,add_zero]
    have b := Nat.mul_le_mul_left (2^(H+J)) (a.strong.positive hx u)
    rw [← pow_add,show H+J+(U+D)=U+H+D+J by omega] at b
    exact b.trans_lt (Nat.lt_add_of_pos_left (by positivity))
  · simp [Nat.ModEq,Nat.mod_one]

theorem Window.visit (a : Window e U H D J) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) {F : Type} [Field F] [CharZero F] {z : F}
    (q : z^(U+H)+2^J*z^U=2^(D+J)) :
    ∃ f, Above e f ∧ HLScopeField.Light (2*z) f := by
  have v := a.schedule hx u
  have p := v.admissible (HLScopeCommon.pos_shift hx 0) u
  refine ⟨_,⟨HLAllPrimes.schedule v,_,p.output,p.unbounded u⟩,
    HLScopeField.entry v a.bounded ?_⟩
  simp only [plus,minus,HLScopeField.eval,pow_zero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    one_mul,mul_one,add_zero,mul_pow]
  rw [show U+H+D+J=U+H+(D+J) by omega,pow_add (2:F) (U+H) (D+J),
    pow_add (2:F) H J,pow_add (2:F) U H]
  linear_combination (2:F)^U*2^H*q

def Param (U H D J : ℕ) (z : ℝ) : Prop := 1 < z ∧ z^(U+H)+2^J*z^U=2^(D+J)

theorem param (H : ℕ) (pd : 0 < D) (pj : 0 < J) (le : D ≤ U) :
    ∃ z, Param U H D J z := by
  let g (z : ℝ) := z^(U+H)+2^J*z^U
  have a : g 1 < 2^(D+J) := by
    have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1≤D from pd)
    have r := one_lt_pow₀ (by norm_num : (1:ℝ)<2) pj.ne'
    unfold g
    rw [one_pow,one_pow,mul_one,pow_add (2:ℝ)]
    rw [pow_one] at q
    nlinarith only [q,r]
  have b : 2^(D+J)<g 2 := by
    rw [Nat.add_comm D J,pow_add]
    exact lt_add_of_pos_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (by positivity))
  obtain ⟨z,h,eq⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
    (show ContinuousOn g (Set.Icc 1 2) by unfold g; fun_prop)
    (show (2:ℝ)^(D+J) ∈ Set.Ioo (g 1) (g 2) from ⟨a,b⟩)
  exact ⟨z,h.1,eq⟩

theorem Param.sum {z : ℝ} (q : Param U H D J z) :
    z^U/2^D+z^(U+H)/2^(D+J)=1 := by
  have t := q.2
  rw [pow_add (2:ℝ) D J] at *
  field_simp
  linear_combination t

def Repeats (B : ℕ → Prop) := ∃ i j : ℕ, i<j ∧ ∀ n, B (i+n) ↔ B (j+n)

structure Candidate (e : Seq) (s c d j : ℕ) : Prop where
  ps : 0 < s
  pc : 0 < c
  pj : 0 < j
  small : j ≤ d
  win : Window e (s*d+c) (s*j) d j
  real : ∀ {x z}, Marks x e → HasUnboundedOrbit (x 0) → Param (s*d+c) (s*j) d j z →
    ¬ Light (2*z) e
  outer : ∀ {x} {z : ℂ}, Marks x e → HasUnboundedOrbit (x 0) → 1 < ‖z‖ →
    HLScopeField.Light (2*z) e →
    ∃ B W t, t ≠ 0 ∧ (Set.range W).Finite ∧
      HLScopeOuter.Choices B W t (2^d/z^(s*d+c)) (2^(d+j)/z^(s*d+c+s*j)) ∧ ¬ Repeats B

theorem Candidate.fits (a : Candidate e s c d j) : d ≤ s*d+c :=
  (Nat.le_mul_of_pos_left _ a.ps).trans (Nat.le_add_right _ _)

noncomputable def key (s c d j : ℕ) : Test where
  holds := fun e => ∃ z, Param (s*d+c) (s*j) d j z ∧ Light (2*z) e
  tail := by
    rintro e ⟨z,a,t⟩ i
    exact ⟨z,a,(spectral (2*z)).tail t i⟩
  signed := by
    rintro x e p q d D w u ⟨z,a,t⟩
    exact ⟨z,a,HLScopeRange.transfer u t⟩

noncomputable def table (s N : ℕ) : List Test :=
  (List.range N).flatMap (fun c => (List.range N).flatMap
    (fun d => (List.range N).map (fun j => key s c d j)))

theorem stable (s N : ℕ) : Stable (table s N) := by
  intro t ht
  obtain ⟨c,_,a⟩ := List.mem_flatMap.mp ht
  obtain ⟨d,_,b⟩ := List.mem_flatMap.mp a
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
  rintro e ⟨z,a,u⟩ j
  have p : 0 < z := zero_lt_one.trans a.1
  exact ⟨z,a,spectral_prefix (by positivity : 2*z≠0) u j⟩

theorem Candidate.gain (a : Candidate e s c d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) {N : ℕ} (lt : s*d+c<N) : Gain (table s N) e := by
  have dm := a.fits.trans_lt lt
  have m : key s c d j ∈ table s N := List.mem_flatMap.mpr
    ⟨c,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨d,List.mem_range.mpr dm,
    List.mem_map.mpr ⟨j,List.mem_range.mpr (a.small.trans_lt dm),rfl⟩⟩⟩
  obtain ⟨z,q⟩ := param (s*j) (a.pj.trans_le a.small) a.pj a.fits
  obtain ⟨f,t,l⟩ := a.win.visit hx u q.2
  refine ⟨_,m,?_,f,t,z,q,l⟩
  rintro ⟨y,r,w⟩
  exact a.real hx u r w

#print axioms Window.schedule
#print axioms Window.visit
#print axioms param
#print axioms Candidate.gain

end CollatzConjecture.HLScopeDichotomy
