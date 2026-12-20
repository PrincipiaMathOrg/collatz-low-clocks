import Collatz.Ledger.HLScopeEdge

/-! # A single barrier for wide jumps and arbitrary phase counts -/

namespace CollatzConjecture.HLScopeWide

open HLScopeFilter HLPriority HLRestartPrice HLScopeTerminal
open HLScopeDichotomy (Window)
open HLScopeField (Light)
open HLScopeOuter (Root)

variable {L : List Test} {x e f : Seq} {s C d j : ℕ} {z : ℂ}

noncomputable def rate (s : ℕ) (z : ℂ) := 2/z^s

def Good (s j : ℕ) (z : ℂ) :=
  2 < ‖z‖^s ∧ 2/3 * (1+‖rate s z‖^j) < ‖1-rate s z^j‖

theorem rate_lt (h : 2 < ‖z‖^s) : ‖rate s z‖ < 1 := by
  rw [rate,norm_div,norm_pow,Complex.norm_ofNat]
  exact (div_lt_one (by linarith)).mpr h

theorem large (h : 2 < ‖z‖^s) : 1 < ‖z‖ := by
  by_contra! bad
  have q := pow_le_one₀ (norm_nonneg _) bad (n:=s)
  linarith

theorem Good.cutoff (h : Good s j z) : ∃ N, ∀ j : ℕ, N ≤ j → Good s j z := by
  obtain ⟨N,k⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/5) (rate_lt h.1)
  refine ⟨N,fun j p => ⟨h.1,?_⟩⟩
  have q := (pow_le_pow_of_le_one (norm_nonneg _) (rate_lt h.1).le p).trans_lt k
  have t := norm_sub_norm_le (1:ℂ) (rate s z^j)
  rw [norm_one,norm_pow] at t
  linarith

theorem quarter (h : 2 < ‖z‖^s) (w : 2*s ≤ C) : ‖1/z^C‖ ≤ 1/4 := by
  rw [norm_div,norm_one,norm_pow]
  have k := pow_le_pow_right₀ (large h).le w
  rw [Nat.mul_comm,pow_mul] at k
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem accept (q : Root s C d j z) (h : 2 < ‖z‖^s) (w : 2*s ≤ C) :
    Good s j z := by
  have nz := norm_pos_iff.mp (zero_lt_one.trans (large h))
  have a : 1+rate s z^j = (rate s z)^(d+j)*(1/z^C) := by
    unfold Root at q
    rw [show s*d+C+s*j=s*d+s*j+C by omega,pow_add z (s*d+s*j) C,
      pow_add z (s*d) (s*j),pow_add z (s*d) C,pow_mul,pow_mul] at q
    unfold rate
    rw [div_pow,div_pow,pow_add (z^s)]
    field_simp
    linear_combination q
  have b : ‖1+rate s z^j‖ ≤ 1/4 := by
    rw [a,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
      (norm_nonneg _) (rate_lt h).le)).trans (quarter h w)
  have t := norm_add_le (1+rate s z^j) (1-rate s z^j)
  rw [show 1+rate s z^j+(1-rate s z^j)=(2:ℂ) by ring,Complex.norm_ofNat] at t
  refine ⟨h,?_⟩
  linarith only [b,t,pow_le_one₀ (norm_nonneg _) (rate_lt h).le (n:=j)]

structure Candidate (e : Seq) (s C d j : ℕ) : Prop where
  ps : 0 < s
  pc : 0 < C
  pd : 0 < d
  pj : 0 < j
  width : 2*s ≤ C
  odd : ¬ 2*(s*j) ∣ s*d+C
  win : Window e (s*d+C) (s*j) d j
  decode : ∀ {x z}, Marks x e → HasUnboundedOrbit (x 0) → Good s j z → ¬ Light (2*z) e

theorem Candidate.gain (a : Candidate e s C d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) :
    ∃ z g, Good s j z ∧ Above e g ∧ Light (2*z) g := by
  obtain ⟨z,t,h⟩ := HLScopeEdge.outside a.ps a.pc a.pj a.odd
  obtain ⟨g,v,l⟩ := a.win.visit hx u (z:=z) t
  exact ⟨z,g,accept t h a.width,v,l⟩

def key (s j : ℕ) : Test where
  holds f := ∃ z, Good s j z ∧ Light (2*z) f
  tail := by
    rintro e ⟨z,h,l⟩ i
    exact ⟨z,h,(fieldTest (2*z)).tail l i⟩
  signed := by
    rintro x e p q d D w a ⟨z,h,l⟩
    exact ⟨z,h,HLScopeField.transfer a l⟩

def table (s N : ℕ) := (List.range N).map (key s)

theorem key_stable (s j : ℕ) : Prefix (key s j) := by
  rintro e ⟨z,h,l⟩ i
  have nz := norm_pos_iff.mp (zero_lt_one.trans (large h.1))
  exact ⟨z,h,field_prefix (mul_ne_zero two_ne_zero nz) l i⟩

theorem stable (s N : ℕ) : Stable (table s N) := by
  intro t m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact key_stable _ _

def Fixed (s : ℕ) (e : Seq) : Prop := ∃ C d j, Candidate e s C d j
def Target (e : Seq) : Prop := ∃ s, Fixed s e

theorem escape_fixed (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (a : Fixed s e) :
    ∃ f, Above e f ∧ Safe (Fixed s) f := by
  obtain ⟨C,d,j,b⟩ := a
  obtain ⟨z,g,t,q,l⟩ := b.gain hx u
  obtain ⟨N,k⟩ := t.cutoff
  obtain ⟨f,v,m⟩ := maximize q (stable s N)
  refine ⟨f,q.trans v,?_⟩
  intro w p c
  obtain ⟨C',d',j',h⟩ := c
  obtain ⟨y,hy,uy⟩ := p.2
  rcases lt_or_ge j' N with sm|lg
  · obtain ⟨z',g',t',q',l'⟩ := h.gain hy uy
    have r : key s j' ∈ table s N := List.mem_map.mpr ⟨j',List.mem_range.mpr sm,rfl⟩
    obtain ⟨z'',a'',l''⟩ := p.1.keep (stable s N) _ r (m (p.trans q') _ r ⟨z',t',l'⟩)
    exact h.decode hy uy a'' l''
  have nz := norm_pos_iff.mp (zero_lt_one.trans (large t.1))
  exact h.decode hy uy (k j' lg)
    ((v.trans p).1 (fieldTest (2*z)) (field_prefix (mul_ne_zero two_ne_zero nz)) l)

def suite (N : ℕ) := (List.range (N+1)).map (fun s => barrier (Fixed s))

theorem suite_stable (N : ℕ) : Stable (suite N) := by
  intro t ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  exact barrier_stable _

theorem no_above (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (v : Above e f) : ¬ Target f := by
  rintro ⟨s,C,D,J,a⟩
  obtain ⟨y,hy,uy⟩ := v.2
  let N := s*D+C
  have dens := a.win.strong.lower hy (by have := a.pc; omega) a.win.bounded
  apply close h st mem v (Above.refl hy uy) (suite_stable N) _ ⟨s,C,D,J,a⟩
  intro w q b
  obtain ⟨r,c,d,j,k⟩ := b
  obtain ⟨t,ht,ut⟩ := q.2
  have l := k.win.weak.ratio (dens.retain q.1)
  have pos := a.pd
  have le : r*(d+j) ≤ D*(r*d+c+r*j) :=
    (show r*(d+j) ≤ r*d+c+r*j by rw [Nat.mul_add]; omega).trans (Nat.le_mul_of_pos_left _ pos)
  have br : r ≤ N := Nat.le_of_mul_le_mul_right (le.trans l) (by have := k.pj; omega)
  have p : Fixed r w := ⟨c,d,j,k⟩
  have g : barrier (Fixed r) ∈ suite N :=
    List.mem_map.mpr ⟨r,List.mem_range.mpr (Nat.lt_succ_of_le br),rfl⟩
  obtain ⟨w',a',b'⟩ := escape_fixed ht ut p
  exact ⟨_,g,fun no => no (Above.refl ht ut) p,w',a',b'⟩

theorem no_tail (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (i : ℕ) : ¬ Target (fun n => e (i+n)) :=
  no_above h st mem ⟨HLAllPrimes.shift _ i,_,HLScopeCommon.shift h.marks i,
    HLScopeCommon.unb_shift h.marks h.escapes i⟩

#print axioms accept
#print axioms Candidate.gain
#print axioms escape_fixed
#print axioms no_above
#print axioms no_tail

end CollatzConjecture.HLScopeWide
