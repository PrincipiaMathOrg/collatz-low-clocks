import Collatz.Ledger.HLScopeDichotomy

/-! # One barrier for all two-window choices with arbitrary count gaps -/

namespace CollatzConjecture.HLScopeDichotomy

open HLScopeFilter HLPriority HLRestartPrice HLScopeRange
open HLScopeTerminal HLScopeAdaptive

variable {L : List Test} {x e f g : Seq} {s C D J c d j U : ℕ}

def fails (U D : ℕ) : Test where
  holds e := Bounded e ∧ ¬ Lower U D e
  tail := by
    rintro e ⟨b,h⟩ i
    have v := drift_shift b i
    refine ⟨?_,fun t => h (t.transfer b v.symm)⟩
    obtain ⟨M,k⟩ := b
    exact ⟨M,fun n => k (i+n)⟩
  signed := by
    rintro x e p q d D w a ⟨b,h⟩
    exact ⟨output_bounded a b,fun t => h (t.transfer b (drift_signed a b).symm)⟩

theorem fails_stable (U D : ℕ) : Prefix (fails U D) := by
  rintro e ⟨b,h⟩ i
  have c := bounded_cons b i
  have v : Drift (cons i e) e := by
    have t := drift_shift c 1
    rwa [show (fun n => cons i e (1+n))=e by
      funext n
      rw [Nat.add_comm]
      rfl] at t
  exact ⟨c,fun a => h (a.transfer b v)⟩

theorem recover (b : Bounded e) (h : Above e f) (l : Lower U D f) :
    Lower U D e := by
  by_contra no
  exact (h.1 (fails U D) (fails_stable U D) ⟨b,no⟩).2 l

def scale (D J : ℕ) := 2*(D+J)

theorem Candidate.bounds (a : Candidate e s C D J) (h : Above e f) (b : Candidate f s c d j) :
    (s*scale D J+1)*d ≤ scale D J*(s*d+c) ∧
    (s*scale D J+1)*(d+j) ≤ scale D J*(s*d+c+s*j) := by
  obtain ⟨y,hy,_⟩ := h.2
  have p := b.pj.trans_le (b.small.trans b.fits)
  have l := recover a.win.bounded h (b.win.strong.lower hy p b.win.bounded)
  have r := a.win.weak.ratio l
  have w : d ≤ c*(D+J) :=
    (Nat.le_mul_of_pos_right _ a.pc).trans (by nlinarith only [r])
  unfold scale
  constructor <;> nlinarith only [w,b.small,Nat.zero_le d]

def Fixed (s : ℕ) (e : Seq) : Prop := ∃ c d j, Candidate e s c d j
def Target (e : Seq) : Prop := ∃ s, Fixed s e

/-- First gain an outer root if any sufficiently wide candidate is reachable.
Every reachable candidate after this comparison has bounded shorter width. -/
theorem Candidate.cap (a : Candidate e s C D J)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    ∃ g N, Above e g ∧ ∀ {f c d j}, Above g f → Candidate f s c d j → s*d+c < N := by
  let M := scale D J
  obtain ⟨N,large⟩ := HLScopeOuter.far a.ps M
  by_cases p : ∃ f c d j, Above e f ∧ Candidate f s c d j ∧ N ≤ s*d+c
  · obtain ⟨f,c,d,j,h,b,n⟩ := p
    obtain ⟨z,q,r⟩ := large _ _ _ b.pc b.pj n
    obtain ⟨y,hy,uy⟩ := h.2
    obtain ⟨g,k,l⟩ := b.win.visit hy uy (z:=z) q
    obtain ⟨T,cap⟩ := HLScopeOuter.cutoff r (q.off b.pc)
    have nz : 1 < ‖z‖ := by
      by_contra! bad
      exact (not_lt_of_ge ((pow_le_one₀ (norm_nonneg _) bad).trans
        (one_le_pow₀ (by norm_num)))) r
    have nz' : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans nz)
    refine ⟨g,T,h.trans k,?_⟩
    intro w c' d' j' v t
    by_contra! uu
    obtain ⟨y',hy',uy'⟩ := v.2
    have light : HLScopeField.Light (2*z) w :=
      v.1 (fieldTest (2*z)) (field_prefix (mul_ne_zero two_ne_zero nz')) l
    obtain ⟨B,W,t0,pt,fin,recW,no⟩ := t.outer hy' uy' nz light
    have dens := a.bounds ((h.trans k).trans v) t
    exact no (cap uu t.pj dens.1 dens.2 pt fin recW)
  exact ⟨e,N,Above.refl hx u,fun h b => lt_of_not_ge
    (fun n => p ⟨_,_,_,_,h,b,n⟩)⟩

theorem escape_fixed (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (a : Fixed s e) :
    ∃ f, Above e f ∧ Safe (Fixed s) f := by
  obtain ⟨C,D,J,b⟩ := a
  obtain ⟨g,N,t,cap⟩ := b.cap hx u
  obtain ⟨f,q,k⟩ := maximize t (stable s N)
  refine ⟨f,t.trans q,?_⟩
  intro w v a
  obtain ⟨c,d,j,z⟩ := a
  obtain ⟨y,hy,uy⟩ := v.2
  obtain ⟨test,m,neg,h,r,yes⟩ := z.gain hy uy (cap (q.trans v) z)
  exact neg (v.1.keep (stable s N) _ m (k (v.trans r) _ m yes))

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
  have dens := a.win.strong.lower hy (a.pj.trans_le (a.small.trans a.fits)) a.win.bounded
  apply close h st mem v (Above.refl hy uy) (suite_stable N) _ ⟨s,C,D,J,a⟩
  intro w q b
  obtain ⟨r,c,d,j,k⟩ := b
  obtain ⟨t,ht,ut⟩ := q.2
  have l := k.win.weak.ratio (dens.retain q.1)
  have pos := a.pj.trans_le a.small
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

#print axioms Candidate.bounds
#print axioms Candidate.cap
#print axioms escape_fixed
#print axioms no_above
#print axioms no_tail

end CollatzConjecture.HLScopeDichotomy
