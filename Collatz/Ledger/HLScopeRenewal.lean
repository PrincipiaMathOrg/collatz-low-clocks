import Collatz.Ledger.HLScopeDecay

/-!
# One renewal priority for unbounded parameters

A word is a candidate if a lower and an upper excess window give a
signed visitor and every finite real solution in its decoding interval
contradicts escape. After one entry, the lower density and the acquired
solution bound all parameters at every later candidate. A finite table
then suffices. No such table must be fixed before the first entry.
-/

namespace CollatzConjecture.HLScopeRenewal

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice
open HLScopeRange HLScopeDecay HLScopeTerminal

variable {x y e f : Seq} {U H D : ℕ} {L : List Test} {z : ℝ}

def Param (U H D : ℕ) (z : ℝ) : Prop :=
  1 < z ∧ z^U/2^D + z^(U+H)/2^(D+1)=1

structure Candidate (e : Seq) (U H D : ℕ) : Prop where
  count : 0 < D
  fits : D ≤ U
  bounded : Bounded e
  lo : Strong U D e
  hi : Weak (U+H) (D+1) e
  windows : ∀ i, date e (i+U)=date e i+U+D ∨ date e (i+(U+H))=date e i+(U+H)+(D+1)
  strict : ∀ i, e i < e (i+U)+e (i+(U+H))
  decode : ∀ {x z}, Marks x e → HasUnboundedOrbit (x 0) → 1 < z →
    z^U/2^D + z^(U+H)/2^(D+1) ≤ 1 → ¬ Light (2*z) e

def Target (e : Seq) : Prop := ∃ U H D, Candidate e U H D

def plus (U H : ℕ) : Terms := [(U+H,1),(U,2^(H+1))]
def minus (U H D : ℕ) : Terms := [(0,2^(U+H+D+1))]
def out (e : Seq) (U H D i : ℕ) :=
  date e (i+(U+H))+date e (i+U)-(date e i+U+D)

theorem Candidate.mono (c : Candidate e U H D) : StrictMono (out e U H D) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.strict i
  have := c.windows i
  unfold out
  rw [show i+1+(U+H)=i+(U+H)+1 by omega,show i+1+U=i+U+1 by omega,date,date,date]
  omega

theorem Candidate.powers (c : Candidate e U H D) (i : ℕ) :
    dot (plus U H) (power e) i = dot (minus U H D) (power e) i + 1*2^(out e U H D i) := by
  simp only [plus,minus,power,dot,one_mul,add_zero]
  rw [← pow_add,← pow_add]
  unfold out
  rcases c.windows i with h|h
  · rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+D)=date e (i+(U+H)) by omega,
      show H+1+date e (i+U)=U+H+D+1+date e i by omega,add_comm]
  rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+D)=H+1+date e (i+U) by omega,
    show date e (i+(U+H))=U+H+D+1+date e i by omega]

theorem Candidate.schedule (c : Candidate e U H D) (hx : Marks x e)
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

theorem Candidate.param (c : Candidate e U H D) : ∃ z, Param U H D z := by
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

theorem Param.root (a : Param U H D z) :
    HLScopeField.eval (2*z) (plus U H)=HLScopeField.eval (2*z) (minus U H D) := by
  simp only [plus,minus,HLScopeField.eval,pow_zero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    one_mul,mul_one,add_zero,mul_pow]
  have v := a.2
  rw [pow_succ] at v
  field_simp at v
  rw [pow_succ (2:ℝ) H,pow_succ (2:ℝ) (U+H+D),pow_add (2:ℝ) (U+H) D,
    pow_add (2:ℝ) U H]
  linear_combination (2:ℝ)^U*2^H*v

theorem Param.below (a : Param U H D z) : z^U < 2^D := by
  have p : 0 < z := zero_lt_one.trans a.1
  apply (div_lt_one (by positivity : 0 < (2:ℝ)^D)).mp
  exact (lt_add_of_pos_right _ (by positivity : 0 < z^(U+H)/2^(D+1))).trans_eq a.2

theorem Candidate.visit (c : Candidate e U H D) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) :
    ∃ z f, Param U H D z ∧ Above e f ∧ Light (2*z) f := by
  obtain ⟨z,a⟩ := c.param
  have s := c.schedule hx u
  have q := s.admissible (HLScopeCommon.pos_shift hx 0) u
  exact ⟨z,_,a,⟨HLAllPrimes.schedule s,_,q.output,q.unbounded u⟩,
    HLScopeField.entry s c.bounded a.root⟩

noncomputable def key (U H D : ℕ) : Test where
  holds := fun e => ∃ z, Param U H D z ∧ Light (2*z) e
  tail := by
    rintro e ⟨z,a,t⟩ i
    exact ⟨z,a,(spectral (2*z)).tail t i⟩
  signed := by
    rintro x e p q d D w u ⟨z,a,t⟩
    exact ⟨z,a,HLScopeRange.transfer u t⟩

noncomputable def table (N : ℕ) : List Test :=
  (List.range N).flatMap (fun u => (List.range N).flatMap
    (fun h => (List.range N).map (fun d => key u h d)))

theorem stable (N : ℕ) : Stable (table N) := by
  intro t ht
  obtain ⟨u,_,a⟩ := List.mem_flatMap.mp ht
  obtain ⟨h,_,b⟩ := List.mem_flatMap.mp a
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp b
  rintro e ⟨z,a,u⟩ j
  have p : 0 < z := lt_trans zero_lt_one a.1
  exact ⟨z,a,spectral_prefix (by positivity : 2*z≠0) u j⟩

theorem Candidate.gain (c : Candidate e U H D) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) {N : ℕ}
    (a : U < N) (b : H < N) : Gain (table N) e := by
  have m : key U H D ∈ table N := List.mem_flatMap.mpr
    ⟨U,List.mem_range.mpr a,List.mem_flatMap.mpr ⟨H,List.mem_range.mpr b,
    List.mem_map.mpr ⟨D,List.mem_range.mpr (c.fits.trans_lt a),rfl⟩⟩⟩
  obtain ⟨z,f,p,q,l⟩ := c.visit hx u
  refine ⟨_,m,?_,f,q,z,p,l⟩
  rintro ⟨y,r,w⟩
  exact c.decode hx u r.1 r.2.le w

theorem no_above (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (v : Above e f) : ¬ Target f := by
  rintro ⟨U,H,D,c⟩
  obtain ⟨y,hy,uy⟩ := v.2
  obtain ⟨z,g,p,t,l⟩ := c.visit hy uy
  have pu := c.count.trans_le c.fits
  have dens := (c.lo.lower hy pu c.bounded).retain t.1
  have pos : 0 < z := zero_lt_one.trans p.1
  obtain ⟨N,cap⟩ := cutoff pos p.below
  apply close h st mem v t (stable (N+U*N+1)) _ ⟨U,H,D,c⟩
  intro w q a
  obtain ⟨u,j,d,b⟩ := a
  obtain ⟨x,hx,ux⟩ := q.2
  have r := b.hi.ratio (dens.retain q.1)
  have sm : u < N := by
    by_contra! bad
    have old : Light (2*z) w := q.1 (spectral (2*z))
      (spectral_prefix (by positivity : 2*z≠0)) l
    exact b.decode hx ux p.1 (cap u j d bad r).le old
  have dr : d < N := b.fits.trans_lt sm
  have le : u+j ≤ D*(u+j) := Nat.le_mul_of_pos_left _ c.count
  have w := (le.trans r).trans (Nat.mul_le_mul_left U dr)
  exact b.gain hx ux (by omega) (by omega)

theorem no_tail (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (i : ℕ) : ¬ Target (fun n => e (i+n)) :=
  no_above h st mem ⟨HLAllPrimes.shift _ i,_,HLScopeCommon.shift h.marks i,
    HLScopeCommon.unb_shift h.marks h.escapes i⟩

#print axioms Candidate.schedule
#print axioms Candidate.visit
#print axioms Candidate.gain
#print axioms no_above
#print axioms no_tail

end CollatzConjecture.HLScopeRenewal
