import Mathlib

/-!
# Population of the short ordinary tower charts

In every full block of canonical cofactor indices the chart for clock
n+8 occupies one class modulo 2^(n+6). The odd terminal cofactor makes
different clocks disjoint. Summing their exact class sizes counts the
first N clocks in any block of length 2^(N+5).
-/

namespace CollatzConjecture.ShortTowerClockPopulation

open Finset

/-- Actual cofactor indices in a fixed half-open interval at one clock. -/
noncomputable def members (on : ℕ → ℕ → Prop) (J len n : ℕ) : Finset ℕ := by
  classical
  exact (Ico J (J+len)).filter (fun j => on j n)

theorem mem_members {on : ℕ → ℕ → Prop} {J len n j : ℕ} :
    j ∈ members on J len n ↔ J ≤ j ∧ j < J+len ∧ on j n := by
  classical
  simp only [members,mem_filter,mem_Ico,and_assoc]

/-- Actual indices in the first N clocks of a block of 2^(N+L) indices. -/
noncomputable def covered (on : ℕ → ℕ → Prop) (J N L : ℕ) : Finset ℕ := by
  classical
  exact (range N).biUnion (members on J (2^(N+L)))

theorem mem_covered {on : ℕ → ℕ → Prop} {J N L j : ℕ} :
    j ∈ covered on J N L ↔ J ≤ j ∧ j < J+2^(N+L) ∧ ∃ n<N, on j n := by
  classical
  simp only [covered,mem_biUnion,mem_range,mem_members]
  aesop

/-- A residue class at any starting index has exactly K members in K periods. -/
theorem count_residue {on : ℕ → ℕ → Prop} {J n p K r : ℕ} (rp : r<p)
    (criterion : ∀ i, on (J+i) n ↔ i ≡ r [MOD p]) :
    (members on J (p*K) n).card=K := by
  classical
  have pp : 0<p := by omega
  let f (q : ℕ):=J+r+p*q
  have inj : Function.Injective f := by
    intro a b h
    change J+r+p*a=J+r+p*b at h
    exact Nat.eq_of_mul_eq_mul_left pp (by omega)
  have eqn : members on J (p*K) n=(range K).image f := by
    ext j
    rw [mem_members,mem_image]
    constructor
    · rintro ⟨lo,hi,hit⟩
      let i:=j-J
      have jf : j=J+i := by dsimp only [i];omega
      have il : i<p*K := by omega
      have res := (criterion i).mp (jf ▸ hit)
      change i%p=r%p at res
      rw [Nat.mod_eq_of_lt rp] at res
      have div : i/p<K := (Nat.div_lt_iff_lt_mul pp).mpr (by simpa only [Nat.mul_comm p K] using il)
      refine ⟨i/p,mem_range.mpr div,?_⟩
      have de:=Nat.mod_add_div i p
      dsimp only [f]; omega
    · rintro ⟨q,hq,rfl⟩
      have ql:=mem_range.mp hq
      have lim : r+p*q<p*K := calc
        r+p*q < p+p*q := Nat.add_lt_add_right rp _
        _ = p*(q+1) := by ring
        _ ≤ p*K := Nat.mul_le_mul_left _ (by omega)
      have res : r+p*q ≡ r [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
      change J ≤ J+r+p*q ∧ J+r+p*q < J+p*K ∧ on (J+r+p*q) n
      exact ⟨by omega,by omega,by simpa only [Nat.add_assoc] using (criterion (r+p*q)).mpr res⟩
  rw [eqn,card_image_of_injective _ inj,card_range]

/-- Inverting an affine map of a full residue system, including its offset. -/
theorem affine_residue {a b t p : ℕ} (pp : 0<p) (cp : p.Coprime a) :
    ∃ r<p, ∀ i, b+a*i ≡ t [MOD p] ↔ i ≡ r [MOD p] := by
  let f (i : Fin p) : Fin p:=⟨(b+a*i.val)%p,Nat.mod_lt _ pp⟩
  have cancel {u v : ℕ} (h : b+a*u ≡ b+a*v [MOD p]) : u ≡ v [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_left_cancel' b h)
  have inj : Function.Injective f := by
    intro u v e
    exact Fin.ext ((cancel (congrArg Fin.val e)).eq_of_lt_of_lt u.isLt v.isLt)
  obtain ⟨r,e⟩:=Finite.surjective_of_injective inj ⟨t%p,Nat.mod_lt _ pp⟩
  have res : b+a*r.val ≡ t [MOD p] := congrArg Fin.val e
  exact ⟨r.val,r.isLt,fun i => ⟨fun h => cancel (h.trans res.symm),
    fun h => ((h.mul_left a).add_left b).trans res⟩⟩

/-- Count a disjoint family whose nth clock occupies one full class of
period 2^(n+L+1). The interval may start at any index J. -/
theorem count_cover {on : ℕ → ℕ → Prop} (J N L : ℕ)
    (one : ∀ n K, (members on J (2^(n+L+1)*K) n).card=K)
    (uniq : ∀ {j n m}, on j n → on j m → n=m) :
    (covered on J N L).card=2^N-1 := by
  classical
  have dis : (range N : Set ℕ).PairwiseDisjoint (members on J (2^(N+L))) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (uniq (mem_members.mp hx).2.2 (mem_members.mp hy).2.2)
  rw [covered,card_biUnion dis]
  calc ∑ n ∈ range N, (members on J (2^(N+L)) n).card =
         ∑ n ∈ range N, 2^(N-1-n) := by
           apply sum_congr rfl
           intro n hn
           have lt:=mem_range.mp hn
           rw [show N+L=(n+L+1)+(N-1-n) by omega,pow_add]
           exact one n _
       _ = ∑ n ∈ range N, 2^n := sum_range_reflect (fun n => 2^n) N
       _ = 2^N-1 := by simpa using Nat.geomSum_eq (show 2 ≤ 2 by decide) N

/-- The specific positive arithmetic input for the six-step head. -/
def Chart (c n : ℕ) : Prop :=
  ∃ v : ℕ, 0<v ∧ c+7=2^(n+6)*v ∧ 9*3^n*v%4=3

private theorem phase_base (n : ℕ) : 9*3^n*3^(n+1) ≡ 3 [MOD 4] := by
  have factor : 9*3^n*3^(n+1)=27*(3^2)^n := by rw [pow_succ,pow_right_comm];ring
  rw [factor]
  have h:=((show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow n).mul_left 27
  exact h.trans (by simp only [one_pow,Nat.mul_one];decide)

/-- A positive exact quotient with a prescribed mod-four phase is one
residue class modulo four times its divisor. The odd phase multiplier
and its chosen inverse image are parameters. -/
theorem dyadic_phase_iff {y d q t : ℕ} (dp : 0<d) (cp : Nat.Coprime 4 q)
    (fixed : q*t ≡ 3 [MOD 4]) :
    (∃ v : ℕ, 0<v ∧ y=d*v ∧ q*v%4=3) ↔ y ≡ d*t [MOD d*4] := by
  constructor
  · rintro ⟨v,_,form,phase⟩
    have pv : q*v ≡ 3 [MOD 4] := phase
    have res : v ≡ t [MOD 4] := Nat.ModEq.cancel_left_of_coprime cp (pv.trans fixed.symm)
    exact form ▸ res.mul_left' d
  · intro h
    obtain ⟨v,form⟩:=Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (dvd_mul_right d 4)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d t)))
    have res : v ≡ t [MOD 4] := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt dp) (form ▸ h)
    have phase : q*v%4=3 := (res.mul_left q).trans fixed
    refine ⟨v,?_,form,phase⟩
    by_contra! hz
    have : v=0 := by omega
    simp [this] at phase

/-- Removing the two fixed low bits of c+7 leaves a congruence for the
index modulo 2^(n+6). -/
theorem chart_iff {c y n : ℕ} (link : c+7=4*y) :
    Chart c n ↔ y ≡ 2^(n+4)*3^(n+1) [MOD 2^(n+6)] := by
  let d:=2^(n+4)
  have dp : 0<d := by dsimp [d];positivity
  have per : 2^(n+6)=d*4 := by
    change 2^(n+6)=2^(n+4)*4
    rw [show n+6=(n+4)+2 by omega,pow_add];rfl
  have lift (v : ℕ) : c+7=2^(n+6)*v ↔ y=d*v := by
    have scale : 2^(n+6)*v=4*(d*v) := by rw [per];ring
    rw [link,scale]
    exact ⟨Nat.eq_of_mul_eq_mul_left (by decide),congrArg (4*·)⟩
  have cp : Nat.Coprime 4 (9*3^n) :=
    (by decide : Nat.Coprime 4 9).mul_right ((by decide : Nat.Coprime 4 3).pow_right _)
  rw [per,←dyadic_phase_iff dp cp (phase_base n)]
  constructor
  · rintro ⟨v,vp,eqn,phase⟩
    exact ⟨v,vp,(lift v).mp eqn,phase⟩
  · rintro ⟨v,vp,eqn,phase⟩
    exact ⟨v,vp,(lift v).mpr eqn,phase⟩

private theorem forbid_power {n m v u q : ℕ} (lt : n < m)
    (eqn : 2^n*v=2^m*u) (phase : q*v%4=3) : False := by
  let k:=m-n-1
  have ex : m=n+(1+k) := by dsimp only [k];omega
  have form : 2^n*v=2^n*(2*(2^k*u)) := by
    calc 2^n*v=2^m*u := eqn
         _=2^n*(2*(2^k*u)) := by rw [ex,pow_add,pow_add];ring
  have val:=Nat.eq_of_mul_eq_mul_left (by positivity) form
  rw [val,show q*(2*(2^k*u))=2*(q*(2^k*u)) by ring] at phase
  omega

/-- Two dyadic exponents with accepted odd terminal cofactors must be
equal, allowing different phase multipliers on the two cofactors. -/
theorem phase_exponent_unique {n m v u q r : ℕ} (left : q*v%4=3)
    (right : r*u%4=3) (eqn : 2^n*v=2^m*u) : n=m :=
  le_antisymm (Nat.le_of_not_gt (fun h => forbid_power h eqn.symm right))
    (Nat.le_of_not_gt (fun h => forbid_power h eqn left))

/-- The same crest belongs to at most one of the proposed clocks. -/
theorem clock_unique {c n m : ℕ} (hn : Chart c n) (hm : Chart c m) : n=m := by
  obtain ⟨v,_,ev,pv⟩:=hn
  obtain ⟨u,_,eu,pu⟩:=hm
  have e:=phase_exponent_unique pv pu (ev.symm.trans eu)
  omega

/-- Chart indices on the canonical cofactor ray W+12j, at the first N clocks. -/
noncomputable def indices (g W J N : ℕ) : Finset ℕ :=
  covered (fun j n => Chart (3^g*(W+12*j)) n) J N 5

theorem mem_indices {g W J N j : ℕ} :
    j ∈ indices g W J N ↔ J ≤ j ∧ j < J+2^(N+5) ∧ ∃ n<N, Chart (3^g*(W+12*j)) n :=
  mem_covered

/-- Exact individual clock count in K complete periods, including
intervals with arbitrary starting index J. -/
theorem count_clock (g W J n K : ℕ) (phase : (3^g*W)%4=1) :
    (members (fun j s => Chart (3^g*(W+12*j)) s) J (2^(n+6)*K) n).card=K := by
  let b:=(3^g*W+7)/4 + 3^(g+1)*J
  have base : 3^g*W+7=4*((3^g*W+7)/4) := by omega
  have link (i : ℕ) : 3^g*(W+12*(J+i))+7=4*(b+3^(g+1)*i) := by
    dsimp only [b]
    rw [pow_succ]
    calc 3^g*(W+12*(J+i))+7=(3^g*W+7)+12*3^g*(J+i) := by ring
         _ = 4*((3^g*W+7)/4)+12*3^g*(J+i) := congrArg (·+12*3^g*(J+i)) base
         _ = _ := by ring
  have cp : Nat.Coprime (2^(n+6)) (3^(g+1)) := (by decide : Nat.Coprime 2 3).pow _ _
  obtain ⟨r,rp,criterion⟩:=affine_residue (b:=b) (t:=2^(n+4)*3^(n+1)) (by positivity) cp
  exact count_residue rp (fun i => (chart_iff (link i)).trans (criterion i))

/-- Exactly 2^N−1 physical cofactor indices among 2^(N+5) consecutive
indices satisfy one of the first N chart inputs. -/
theorem count (g W J N : ℕ) (phase : (3^g*W)%4=1) :
    (indices g W J N).card=2^N-1 :=
  count_cover J N 5 (fun n K => count_clock g W J n K phase) (fun h₁ h₂ => clock_unique h₁ h₂)

end CollatzConjecture.ShortTowerClockPopulation
