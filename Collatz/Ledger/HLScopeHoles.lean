import Collatz.Ledger.HLScopeResponse

/-!
# Two spacing values with arbitrary holes in the run lengths

The two positive spacings s and s+c and both allowed short runs d−1
and d+j−1 vary at a single comparison, with 1 ≤ j ≤ d.
-/

namespace CollatzConjecture.HLScopeHoles

open HLScopeFilter HLPriority HLRestartPrice HLScopeDichotomy HLTwoDistances
open HLScopeBands (flag)
open HLScopeTerminal (barrier barrier_stable)

variable {x e P Q : Seq} {s c d j r : ℕ}

theorem repeatWord (c : Code e P s r) {i j : ℕ}
    (h : ∀ n, P (i+n)+P j=P (j+n)+P i) (n : ℕ) :
    e (P i+n)=e (P j+n) := by
  obtain ⟨k,p,q⟩ := c.cover (P i+n)
  have ge : i ≤ k := by
    by_contra! z
    have := c.inc.monotone (show k+1 ≤ i by omega)
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := h m
  have h1 := h (m+1)
  rw [← Nat.add_assoc i m 1,← Nat.add_assoc j m 1] at h1
  by_cases z : P i+n=P (i+m)
  · rw [z,show P j+n=P (j+m) by omega,c.two,c.two]
  rw [c.one (i+m) (P i+n) (by omega) q,c.one (j+m) (P j+n) (by omega) (by omega)]

theorem Hole.no_repeat (a : Hole e P Q s c d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) : ¬ Repeats (Branch Q d) := by
  rintro ⟨i,j,lt,h⟩
  have same (n : ℕ) : Q (i+n)+Q j=Q (j+n)+Q i := by
    induction n with
    | zero => exact Nat.add_comm _ _
    | succ n ih =>
      rw [← Nat.add_assoc i n 1,← Nat.add_assoc j n 1]
      have t := h n
      unfold Branch at t
      have := a.sub.step (i+n)
      have := a.sub.step (j+n)
      omega
  have rep (n : ℕ) : P (Q i+n)+P (Q j)=P (Q j+n)+P (Q i) := by
    induction n with
    | zero => exact Nat.add_comm _ _
    | succ n ih =>
      rw [← Nat.add_assoc (Q i) n 1,← Nat.add_assoc (Q j) n 1]
      have t := repeatWord a.sub same n
      unfold flag at t
      have := a.src.step (Q i+n)
      have := a.src.step (Q j+n)
      split at t <;> split at t <;> omega
  exact (a.src.inc (a.sub.inc lt)).ne
    (HLScopeLift.distinct hx u (repeatWord a.src rep))


theorem Hole.solve {F : Type} [NormedField F] [CharZero F] {z : F}
    (a : Hole e P Q s c d j) (p : 1 < ‖z‖) (l : HLScopeField.Light (2*z) e) :
    Response (2^d/z^(s*d+c)) (2^(d+j)/z^(s*d+c+s*j)) (flag Q (d+j)) := by
  have nz : z≠0 := norm_pos_iff.mp (zero_lt_one.trans p)
  apply a.twice l nz
  intro h
  have r := (div_eq_div_iff (pow_ne_zero s nz) (pow_ne_zero (s+c) nz)).mp h
  have t := congrArg norm (mul_left_cancel₀ two_ne_zero r)
  rw [norm_pow,norm_pow] at t
  exact (pow_lt_pow_right₀ p a.src.lt).ne t.symm

private theorem pair {A B : ℝ} (pa : 0 < A) (pb : 0 < B) (lt : B < A)
    (sum : A+B=1) {W : ℕ → ℝ} {S : ℕ → Prop} (f : (Set.range W).Finite)
    (w : ∀ i, S i ∧ W i=1+(1/A)*W (i+1) ∨ ¬ S i ∧ W i=1+(1/B)*W (i+1)) :
    Repeats S := by
  apply HLScopeSeparate.decode (F:=fun x => A*(x-1)) (G:=fun x => B*(x-1))
    pa pb sum.le (fun _ _ => by ring) (fun _ _ => by ring) _ f
  · intro i
    rcases w i with ⟨p,q⟩|⟨p,q⟩
    · left
      refine ⟨p,?_⟩
      rw [q]
      field_simp
      ring
    right
    refine ⟨p,?_⟩
    rw [q]
    field_simp
    ring
  intro x h k
  have t : x-1≠0 := by
    intro r
    rw [r,mul_zero] at h
    linarith
  exact lt.ne (mul_right_cancel₀ t (k.trans h.symm))

theorem Hole.real (a : Hole e P Q s c d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) {z : ℝ} (p : Param (s*d+c) (s*j) d j z) :
    ¬ HLScopeRange.Light (2*z) e := by
  intro l
  have pz := p.1
  have z0 : 0 < z := zero_lt_one.trans pz
  have h := a.solve (z:=z) (by rwa [Real.norm_eq_abs,abs_of_pos z0]) l
  obtain ⟨W,f,w⟩ := branch a.sub h
  have q := p.sum
  let A := z^(s*d+c)/2^d
  let B := z^(s*d+c+s*j)/2^(d+j)
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have r : z^s < 2 := by
    by_contra! ge
    have v : 2^d ≤ z^(s*d+c) := by
      apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ge d)
      rw [← pow_mul]
      exact pow_le_pow_right₀ pz.le (by omega)
    have g : 1 ≤ A := (one_le_div (by positivity)).mpr v
    change A+B=1 at q
    linarith
  have lt : B < A := by
    have t : B=A*(z^s/2)^j := by
      unfold B A
      rw [pow_add z (s*d+c),pow_mul,pow_add (2:ℝ),div_pow]
      ring
    rw [t]
    exact mul_lt_of_lt_one_right pa
      (pow_lt_one₀ (by positivity) ((div_lt_one (by norm_num)).mpr r) a.pj.ne')
  apply a.no_repeat hx u
  apply pair (S:=Branch Q d) pa pb lt q f
  unfold A B
  simpa only [one_div,inv_div] using w

theorem Hole.candidate (a : Hole e P Q s c d j) : Candidate e s c d j where
  ps := a.src.pos
  pc := a.pc
  pj := a.pj
  small := a.small
  win := a.window
  real := fun hx u h => a.real hx u h
  outer := by
    intro x z hx u h l
    obtain ⟨W,f,w⟩ := branch a.sub (a.solve h l)
    exact ⟨_,W,1,one_ne_zero,f,w,a.no_repeat hx u⟩

theorem no_tail {L : List Test} (h : Compared L x e) (st : Stable L)
    (m : barrier Target ∈ L) (i : ℕ)
    (a : Hole (fun n => e (i+n)) P Q s c d j) : False :=
  HLScopeDichotomy.no_tail h st m i ⟨_,_,_,_,a.candidate⟩

def extra (L : List Test) := barrier Target :: L

noncomputable def suite (L : List Test) := HLScopePhases.suite (extra L)

theorem extra_stable {L : List Test} (st : Stable L) : Stable (extra L) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|n
  · exact barrier_stable _
  exact st _ n

theorem stable {L : List Test} (st : Stable L) : Stable (suite L) :=
  HLScopePhases.suite_stable (extra_stable st)

theorem mem (L : List Test) : barrier Target ∈ suite L := by
  simp [suite,HLScopePhases.suite,HLScopePhases.extra,HLScopeBands.suite,HLScopeBands.extra,
    HLScopeMali.suite,HLScopeMali.extra,extra]

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLScopePhases.Remaining (extra L) x e
  dichotomy : ∀ i, ¬ Target (fun n => e (i+n))
  holes : ∀ i P Q s c d j, ¬ Hole (fun n => e (i+n)) P Q s c d j

theorem reduce {L : List Test} (st : Stable L) {n : ℕ}
    (hp : 0 < n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLScopePhases.reduce (extra_stable st) hp hu
  have t : Compared (suite L) x e := h.prior.prior.prior.prior.first.compared
  exact ⟨x,e,h,HLScopeDichotomy.no_tail t (stable st) (mem L),
    fun i _ _ _ _ _ _ c => no_tail t (stable st) (mem L) i c⟩

theorem noDivergentOrbit_iff {L : List Test} (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopePhases.noDivergentOrbit_iff (extra_stable st)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms stable
#print axioms reduce
#print axioms noDivergentOrbit_iff
#print axioms Hole.no_repeat
#print axioms Hole.real
#print axioms Hole.candidate
#print axioms no_tail

end CollatzConjecture.HLScopeHoles
