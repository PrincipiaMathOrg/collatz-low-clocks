import Mathlib

/-! Exact local dyadic return paths show that the return for a fixed normalized
clock need not be monotone. All valuations are witnessed by odd cores, and
their uniqueness is proved. The clock [1,2,2] has slope 5/3 and starts at rank
2. No closed cycle or canonical-rank-zero return is asserted. -/

namespace CollatzConjecture.UniversalCycleSearch

/-- The odd witness makes h the exact power of two in x. -/
def ExactDyadicEdge (b x y : ℕ) : Prop :=
  ∃ h u : ℕ, Odd u ∧ x=2^h*u ∧ 2^b*y=3*x+2^h

theorem dyadic_odd_core_unique {h j u v : ℕ} (hu : Odd u) (hv : Odd v)
    (he : 2^h*u=2^j*v) : h=j ∧ u=v := by
  induction h generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, by simpa using he⟩
    | succ j =>
      have ho := Nat.odd_iff.mp hu
      have he' : u=2*(2^j*v) := by
        calc
          u=2^(j+1)*v := by simpa using he
          _=2*(2^j*v) := by rw [pow_succ]; ring
      omega
  | succ h ih =>
    cases j with
    | zero =>
      have ho := Nat.odd_iff.mp hv
      have he' : v=2*(2^h*u) := by
        calc
          v=2^(h+1)*u := by simpa using he.symm
          _=2*(2^h*u) := by rw [pow_succ]; ring
      omega
    | succ j =>
      have he' : 2^h*u=2^j*v := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
        calc
          2*(2^h*u)=2^(h+1)*u := by rw [pow_succ]; ring
          _=2^(j+1)*v := he
          _=2*(2^j*v) := by rw [pow_succ]; ring
      obtain ⟨hh,huv⟩ := ih he'
      exact ⟨by omega,huv⟩

theorem exact_edge_deterministic {b x y z : ℕ}
    (hy : ExactDyadicEdge b x y) (hz : ExactDyadicEdge b x z) : y=z := by
  obtain ⟨h,u,hu,hxu,hey⟩ := hy
  obtain ⟨j,v,hv,hxv,hez⟩ := hz
  obtain ⟨hh,_⟩ := dyadic_odd_core_unique hu hv (hxu.symm.trans hxv)
  subst j
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^b)
  rw [hey,hez]

def returnClock : Fin 3 → ℕ := ![1,2,2]
def returnRanks : Fin 4 → ℕ := ![2,0,1,2]

/-- The normalized clock is a full 5/3 return at rank two, not rank zero. -/
theorem return_clock_rank_certificate :
    (∀ i : Fin 3, 3*returnClock i+returnRanks i.castSucc=5+returnRanks i.succ) ∧
    (∀ i : Fin 4, returnRanks i<3) ∧ returnRanks 0=2 ∧ returnRanks 3=2 := by
  decide

def returnPathA (m : ℕ) : Fin 4 → ℕ :=
  ![12288*m+53,18432*m+80,13824*m+64,10368*m+64]
def returnHeightA : Fin 4 → ℕ := ![0,4,6,6]
def returnCoreA (m : ℕ) : Fin 4 → ℕ :=
  ![12288*m+53,1152*m+5,216*m+1,162*m+1]

def returnPathB (m : ℕ) : Fin 4 → ℕ :=
  ![12288*m+61,18432*m+92,13824*m+70,10368*m+53]
def returnHeightB : Fin 4 → ℕ := ![0,2,1,0]
def returnCoreB (m : ℕ) : Fin 4 → ℕ :=
  ![12288*m+61,4608*m+23,6912*m+35,10368*m+53]

theorem returnPathA_core (m : ℕ) (i : Fin 4) :
    Odd (returnCoreA m i) ∧
      returnPathA m i=2^(returnHeightA i)*returnCoreA m i := by
  fin_cases i <;>
    norm_num [returnPathA,returnCoreA,returnHeightA,Nat.odd_iff,
      Nat.add_mod,Nat.mul_mod] <;> ring

theorem returnPathB_core (m : ℕ) (i : Fin 4) :
    Odd (returnCoreB m i) ∧
      returnPathB m i=2^(returnHeightB i)*returnCoreB m i := by
  fin_cases i <;>
    norm_num [returnPathB,returnCoreB,returnHeightB,Nat.odd_iff,
      Nat.add_mod,Nat.mul_mod] <;> ring

theorem returnPathA_edges (m : ℕ) (i : Fin 3) :
    ExactDyadicEdge (returnClock i)
      (returnPathA m i.castSucc) (returnPathA m i.succ) := by
  refine ⟨returnHeightA i.castSucc,returnCoreA m i.castSucc,
    (returnPathA_core m i.castSucc).1,(returnPathA_core m i.castSucc).2,?_⟩
  fin_cases i <;> norm_num [returnClock,returnPathA,returnHeightA] <;> ring

theorem returnPathB_edges (m : ℕ) (i : Fin 3) :
    ExactDyadicEdge (returnClock i)
      (returnPathB m i.castSucc) (returnPathB m i.succ) := by
  refine ⟨returnHeightB i.castSucc,returnCoreB m i.castSucc,
    (returnPathB_core m i.castSucc).1,(returnPathB_core m i.castSucc).2,?_⟩
  fin_cases i <;> norm_num [returnClock,returnPathB,returnHeightB] <;> ring

/-- The underlying odd cores are genuine positive-gap local Collatz paths. -/
theorem returnCoreA_edges (m : ℕ) (i : Fin 3) :
    2^(![5,4,2] i)*returnCoreA m i.succ=3*returnCoreA m i.castSucc+1 := by
  fin_cases i <;> norm_num [returnCoreA] <;> ring

theorem returnCoreB_edges (m : ℕ) (i : Fin 3) :
    2^(![3,1,1] i)*returnCoreB m i.succ=3*returnCoreB m i.castSucc+1 := by
  fin_cases i <;> norm_num [returnCoreB] <;> ring

private theorem mod_three_unit {x : ℕ} (hx : x%3≠0) : Nat.Coprime x 3 := by
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro h
  exact hx (Nat.mod_eq_zero_of_dvd h)

theorem returnPathA_units (m : ℕ) (i : Fin 4) :
    Nat.Coprime (returnPathA m i) 3 ∧ Nat.Coprime (returnCoreA m i) 3 := by
  constructor <;> apply mod_three_unit
  all_goals fin_cases i <;>
    norm_num [returnPathA,returnCoreA,Nat.add_mod,Nat.mul_mod]

theorem returnPathB_units (m : ℕ) (i : Fin 4) :
    Nat.Coprime (returnPathB m i) 3 ∧ Nat.Coprime (returnCoreB m i) 3 := by
  constructor <;> apply mod_three_unit
  all_goals fin_cases i <;>
    norm_num [returnPathB,returnCoreB,Nat.add_mod,Nat.mul_mod]

theorem returnPathA_lower (m : ℕ) (i : Fin 4) :
    162*m+1≤returnPathA m i ∧ 162*m+1≤returnCoreA m i := by
  fin_cases i <;> norm_num [returnPathA,returnCoreA] <;> omega

theorem returnPathB_lower (m : ℕ) (i : Fin 4) :
    162*m+1≤returnPathB m i ∧ 162*m+1≤returnCoreB m i := by
  fin_cases i <;> norm_num [returnPathB,returnCoreB] <;> omega

def ExactReturn3 (x y : ℕ) : Prop :=
  ∃ z₁ z₂ : ℕ, ExactDyadicEdge 1 x z₁ ∧ ExactDyadicEdge 2 z₁ z₂ ∧
    ExactDyadicEdge 2 z₂ y

theorem exact_return_deterministic {x y z : ℕ}
    (hy : ExactReturn3 x y) (hz : ExactReturn3 x z) : y=z := by
  obtain ⟨a,b,hxa,hab,hby⟩ := hy
  obtain ⟨c,d,hxc,hcd,hdz⟩ := hz
  have hac := exact_edge_deterministic hxa hxc
  subst c
  have hbd := exact_edge_deterministic hab hcd
  subst d
  exact exact_edge_deterministic hby hdz

theorem concrete_returns (m : ℕ) :
    ExactReturn3 (returnPathA m 0) (returnPathA m 3) ∧
      ExactReturn3 (returnPathB m 0) (returnPathB m 3) := by
  constructor
  · exact ⟨returnPathA m 1,returnPathA m 2,returnPathA_edges m 0,
      returnPathA_edges m 1,returnPathA_edges m 2⟩
  · exact ⟨returnPathB m 1,returnPathB m 2,returnPathB_edges m 0,
      returnPathB_edges m 1,returnPathB_edges m 2⟩

/-- This packages all intermediate states and exact odd-core witnesses above
the floor. It makes no orbit-closing or canonical-rank assumption. -/
def GoodExactReturnPath (B : ℕ) (v : Fin 4 → ℕ) : Prop :=
  (∀ i, B<v i ∧ Nat.Coprime (v i) 3) ∧
  (∀ i, ∃ h u : ℕ, Odd u ∧ B<u ∧ Nat.Coprime u 3 ∧ v i=2^h*u) ∧
  (∀ i : Fin 3, ExactDyadicEdge (returnClock i) (v i.castSucc) (v i.succ))

theorem arbitrarily_large_nonmonotone_returns (B : ℕ) :
    ∃ P Q : Fin 4 → ℕ,
      GoodExactReturnPath B P ∧ GoodExactReturnPath B Q ∧
      Odd (P 0) ∧ Odd (Q 0) ∧ P 0<Q 0 ∧ Q 3<P 3 ∧ P 3=Q 3+11 := by
  let m := B+1
  have hbase : B<162*m+1 := by dsimp [m]; omega
  have hA : GoodExactReturnPath B (returnPathA m) := by
    refine ⟨?_,?_,returnPathA_edges m⟩
    · intro i
      exact ⟨hbase.trans_le (returnPathA_lower m i).1,(returnPathA_units m i).1⟩
    · intro i
      exact ⟨returnHeightA i,returnCoreA m i,(returnPathA_core m i).1,
        hbase.trans_le (returnPathA_lower m i).2,(returnPathA_units m i).2,
        (returnPathA_core m i).2⟩
  have hB : GoodExactReturnPath B (returnPathB m) := by
    refine ⟨?_,?_,returnPathB_edges m⟩
    · intro i
      exact ⟨hbase.trans_le (returnPathB_lower m i).1,(returnPathB_units m i).1⟩
    · intro i
      exact ⟨returnHeightB i,returnCoreB m i,(returnPathB_core m i).1,
        hbase.trans_le (returnPathB_lower m i).2,(returnPathB_units m i).2,
        (returnPathB_core m i).2⟩
  refine ⟨returnPathA m,returnPathB m,hA,hB,?_,?_,?_,?_,?_⟩
  · simpa [returnCoreA,returnPathA] using (returnPathA_core m 0).1
  · simpa [returnCoreB,returnPathB] using (returnPathB_core m 0).1
  all_goals norm_num [returnPathA,returnPathB]

#print axioms dyadic_odd_core_unique
#print axioms exact_return_deterministic
#print axioms arbitrarily_large_nonmonotone_returns

end CollatzConjecture.UniversalCycleSearch
