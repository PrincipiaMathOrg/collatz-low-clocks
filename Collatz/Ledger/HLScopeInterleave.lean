import Collatz.Ledger.HLScopeSample
import Collatz.Ledger.HLScopeBands

/-!
# Combining the separate periodic phase decodings

A finite tuple records the branch tails of each phase and the offsets
within the first m events. A repetition gives equal event tails after
translation. This lifts through X and P to equal odd gap tails.
-/

namespace CollatzConjecture.HLScopePhases

open HLScopeFilter HLPriority HLRestartPrice HLScopePeriodic
open HLScopeTerminal (barrier barrier_stable)

variable {x e P X Q : Seq} {m D H C : ℕ} {z : ℝ}

private theorem tails {a : ℕ → Prop}
    (h : ∃ i j : ℕ, i < j ∧ ∀ n, a (i+n) ↔ a (j+n)) :
    (Set.range (fun i n => a (i+n))).Finite := by
  obtain ⟨i,j,lt,t⟩ := h
  have rep (k : ℕ) : ∃ u : Fin j, ∀ n, a (u.val+n) ↔ a (k+n) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k j with b|b
      · exact ⟨⟨k,b⟩,fun _ => Iff.rfl⟩
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le b
      obtain ⟨u,p⟩ := ih (i+v) (by omega)
      refine ⟨u,fun n => (p n).trans ?_⟩
      rw [Nat.add_assoc,Nat.add_assoc]
      exact t (v+n)
  apply (Set.finite_range (fun u : Fin j => fun n => a (u.val+n))).subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨u,p⟩ := rep k
  exact ⟨u,funext (fun n => propext (p n))⟩

theorem Model.repeat_events (c : Model e P X Q m D H C) (p : 1 < z)
    (cap : z^(width D H C)/2^D + z^(width D H C+H)/2^(D+1) ≤ 1)
    (l : Holds m (2*z) e) :
    ∃ i j : ℕ, i < j ∧ ∀ n, Q (m*i+n)+Q (m*j)=Q (m*j+n)+Q (m*i) := by
  let row (r : Fin m) (i n : ℕ) := FirstStep Q m D (r.val+m*(i+n))
  have finiteRow (r : Fin m) : Finite (Set.range (row r)) :=
    (tails (a:=fun k => FirstStep Q m D (r.val+m*k)) (c.choices r.val p cap l)).to_subtype
  let off (i : ℕ) (r : Fin m) : Fin (D+2) :=
    ⟨Q (m*i+r.val)-Q (m*i),by
      have := c.inc.monotone (show m*i+r.val ≤ m*i+m by omega)
      have := c.spans (m*i)
      omega⟩
  let profile (i : ℕ) : (∀ r : Fin m, Set.range (row r)) × (Fin m → Fin (D+2)) :=
    (fun r => ⟨_,i,rfl⟩,off i)
  obtain ⟨i,j,n,u⟩ := Finite.exists_ne_map_eq_of_infinite profile
  have same (r : Fin m) (k : ℕ) :
      Q (r.val+m*(i+k))+Q (m*j)=Q (r.val+m*(j+k))+Q (m*i) := by
    induction k with
    | zero =>
      have eq : Q (m*i+r.val)-Q (m*i)=Q (m*j+r.val)-Q (m*j) :=
        congrArg (fun t => (t.2 r).val) u
      have := c.inc.monotone (Nat.le_add_right (m*i) r.val)
      have := c.inc.monotone (Nat.le_add_right (m*j) r.val)
      rw [Nat.add_zero,Nat.add_zero,Nat.add_comm r.val,Nat.add_comm r.val]
      omega
    | succ k ih =>
      have v : row r i k = row r j k := congrArg (fun t => (t.1 r).val k) u
      unfold row FirstStep at v
      replace v := iff_of_eq v
      have := c.spans (r.val+m*(i+k))
      have := c.spans (r.val+m*(j+k))
      rw [← Nat.add_assoc i k 1,← Nat.add_assoc j k 1,Nat.mul_succ,Nat.mul_succ,
        ← Nat.add_assoc r.val,← Nat.add_assoc r.val]
      omega
  have eq (k : ℕ) : Q (m*i+k)+Q (m*j)=Q (m*j+k)+Q (m*i) := by
    let r : Fin m := ⟨k%m,Nat.mod_lt _ c.pm⟩
    have t (a : ℕ) : m*a+k=r.val+m*(a+k/m) := by
      rw [Nat.mul_add]
      have h : r.val+m*(k/m)=k := Nat.mod_add_div _ _
      omega
    rw [t i,t j]
    exact same r _
  rcases lt_or_gt_of_ne n with b|b
  · exact ⟨i,j,b,eq⟩
  exact ⟨j,i,b,fun k => (eq k).symm⟩

theorem Model.repeat_positions (c : Model e P X Q m D H C)
    {i j : ℕ} (h : ∀ n, Q (m*i+n)+Q (m*j)=Q (m*j+n)+Q (m*i)) (n : ℕ) :
    P (Q (m*i)+n)+P (Q (m*j))=P (Q (m*j)+n)+P (Q (m*i)) := by
  have rep (k : ℕ) :
      X (Q (m*i)+k)+C*j=X (Q (m*j)+k)+C*i := by
    cases k with
    | zero =>
      have a := c.lap 0 i
      have b := c.lap 0 j
      simp only [Nat.zero_add] at a b
      simp only [Nat.add_zero,a,b]
      omega
    | succ k =>
      obtain ⟨v,a,b⟩ := c.event (show 0 < Q (m*i)+(k+1) by omega)
      have ge : m*i ≤ v := by
        by_contra! bad
        have := c.inc.monotone (show v+1 ≤ m*i by omega)
        omega
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
      have h0 := h r
      have h1 := h (r+1)
      rw [← Nat.add_assoc (m*i) r 1,← Nat.add_assoc (m*j) r 1] at h1
      rw [c.flat (m*i+r) _ a b,c.flat (m*j+r) (Q (m*j)+(k+1)) (by omega) (by omega),
        show m*i+r+1=r+1+m*i by omega,show m*j+r+1=r+1+m*j by omega,
        c.lap,c.lap]
      omega
  have t := rep 0
  simp only [Nat.add_zero] at t
  rw [c.grid,c.grid,c.grid,c.grid]
  nlinarith only [rep n,t]

theorem Model.decode (c : Model e P X Q m D H C) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (p : 1 < z)
    (cap : z^(width D H C)/2^D + z^(width D H C+H)/2^(D+1) ≤ 1) :
    ¬ Holds m (2*z) e := by
  intro l
  obtain ⟨i,j,a,b⟩ := c.repeat_events p cap l
  let I := Q (m*i)
  let J := Q (m*j)
  have h (n : ℕ) : P (I+n)+P J=P (J+n)+P I := c.repeat_positions b n
  have lt : I < J := c.inc (Nat.mul_lt_mul_of_pos_left a c.pm)
  apply (c.strict lt).ne
  apply HLScopeLift.distinct hx u
  intro n
  obtain ⟨k,v,w⟩ := c.pulse (P I+n)
  have ge : I ≤ k := by
    by_contra! z
    have := c.strict.monotone (show k+1 ≤ I by omega)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := h r
  have h1 := h (r+1)
  rw [← Nat.add_assoc I r 1,← Nat.add_assoc J r 1] at h1
  by_cases z : P I+n=P (I+r)
  · rw [z,show P J+n=P (J+r) by omega,c.two,c.two]
  rw [c.one (I+r) (P I+n) (by omega) w,c.one (J+r) (P J+n) (by omega) (by omega)]

theorem Model.candidate (c : Model e P X Q m D H C) :
    HLScopeWindows.Window e m (width D H C) H D where
  per := c.pm
  width := by
    have a := Nat.le_of_dvd c.ph c.mh
    have b := Nat.mul_le_mul_left D a
    unfold width
    rw [Nat.succ_mul]
    omega
  left := dvd_add (dvd_mul_of_dvd_right c.mh _) c.mc
  gap := c.mh
  count := c.pd
  fits := (Nat.le_mul_of_pos_right _ c.ph).trans (Nat.le_add_right _ _)
  bounded := c.bounded
  lo := fun i => (c.windows i).1
  hi := fun i => (c.windows i).2.1
  windows := fun i => (c.windows i).2.2
  strict := c.out
  decode := fun h u p a => c.decode h u p a

theorem no_tail {L : List Test} (h : Compared L x e) (st : Stable L)
    (mem : barrier HLScopeWindows.Any ∈ L) (i : ℕ)
    (c : Model (fun n => e (i+n)) P X Q m D H C) : False :=
  HLScopeWindows.no_tail h st mem i ⟨_,_,_,_,c.candidate⟩

def extra (L : List Test) : List Test := barrier HLScopeWindows.Any :: L

noncomputable def suite (L : List Test) := HLScopeBands.suite (extra L)

theorem extra_stable {L : List Test} (st : Stable L) : Stable (extra L) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|n
  · exact barrier_stable _
  exact st _ n

theorem suite_stable {L : List Test} (st : Stable L) : Stable (suite L) :=
  HLScopeBands.stable (extra_stable st)

theorem mem (L : List Test) : barrier HLScopeWindows.Any ∈ suite L := by
  simp [suite,HLScopeBands.suite,HLScopeBands.extra,
    HLScopeMali.suite,HLScopeMali.extra,extra]

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLScopeBands.Remaining (extra L) x e
  windows : ∀ i, ¬ HLScopeWindows.Any (fun n => e (i+n))
  phases : ∀ i P X Q m D H C, ¬ Model (fun n => e (i+n)) P X Q m D H C

theorem reduce {L : List Test} (st : Stable L) {n : ℕ}
    (hp : 0 < n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLScopeBands.reduce (extra_stable st) hp hu
  have t : Compared (suite L) x e := h.prior.prior.prior.first.compared
  exact ⟨x,e,h,HLScopeWindows.no_tail t (suite_stable st) (mem L),
    fun i _ _ _ _ _ _ _ c => no_tail t (suite_stable st) (mem L) i c⟩

theorem noDivergentOrbit_iff {L : List Test} (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeBands.noDivergentOrbit_iff (extra_stable st)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms suite_stable
#print axioms reduce
#print axioms noDivergentOrbit_iff
#print axioms Model.repeat_events
#print axioms Model.repeat_positions
#print axioms Model.decode
#print axioms Model.candidate
#print axioms no_tail

end CollatzConjecture.HLScopePhases
