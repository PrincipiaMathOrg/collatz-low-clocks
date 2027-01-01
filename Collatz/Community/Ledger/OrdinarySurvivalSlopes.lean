import Collatz.Community.Ledger.OrdinarySurvivalLimit

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Seven versus eight on the ordinary survival diagonal

For the unweighted count in Ryan Sandford n-070bb2b0c9.
Uses the record argument in UniformPassagePower following Eric Hou,
the community trit and density modules by jtsonis based on work by
Lech Mazur, and the shortcut affine and parity calculations.

* port_bound. From 1 through 2^(100m), requiring all dates through
  448m to stay above 15 excludes at most O_a(m^(-a)) as a fraction
  of all inputs, for every natural a. A drop of 75q bits by date
  i <= 350q forces twice the odd count + 2q < i. Charge that test
  at the first descent of 75q bits from the current shell, with
  q the integer part of the shell exponent divided by 350.
* port_blocks. For a fixed integer b >= 0 and ALL ordinary starts
  in [16,2^(100m)], survival through shortcut date 64 b m tends
  to 1 if b <= 7, and to 1 minus the density visiting 1 if b >= 8.

This identifies the change for integer slopes only. The value in
the second case and its rate of approach remain open.
-/

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/- For any earlier date in the same 350m-bit block, price a
shortfall of m odds. Use r^2 so the comparison uses integer exponents. -/
set_option exponentiation.threshold 800 in
lemma port_tilt (u : i ≤ 350*m) :
    let r : ℝ := 174/175
    (1+r^2)^i * r^(2*m) * ((176:ℝ)/175)^m ≤ 2^i*r^i := by
  intro r
  let z : ℝ := 60901/60900
  have v : z^350*r^2*((176:ℝ)/175) ≤ 1 := by norm_num [r,z]
  have h : z^i*r^(2*m)*((176:ℝ)/175)^m ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num [z]) u) (by unfold r;positivity)) (by positivity)) ?_
    rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
    exact pow_le_one₀ (by unfold r z;positivity) v
  have a : 1+r^2 = (2*r)*z := by norm_num [r,z]
  rw [a,mul_pow,mul_pow]
  exact (le_of_eq_of_le (by ring) (mul_le_of_le_one_right (by unfold r;positivity) h))

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open NeighbourSlopeWalk

lemma port_rare (u : i ≤ 350*m) (a : S ⊆ range (2^i*n))
    (p : ∀ x ∈ S, 2 * shortcutOddCount i x + 2*m < i) :
    (S.card:ℝ) * ((176:ℝ)/175)^m ≤ (2:ℝ)^i*n := by
  let r : ℝ := 174/175
  have g : 0 < r := by norm_num [r]
  apply le_of_mul_le_mul_right _ (pow_pos g i)
  have f : (S.card:ℝ)*r^i ≤ n*(1+r^2)^i*r^(2*m) := by
    calc
      _ = ∑ _x ∈ S, r^i := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (r^2)^shortcutOddCount i x*r^(2*m) := by
        apply sum_le_sum
        intro x h
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_of_le_one g.le (by norm_num [r]) (p x h).le
      _ ≤ ∑ x ∈ range (2^i*n), (r^2)^shortcutOddCount i x*r^(2*m) :=
        sum_le_sum_of_subset_of_nonneg a fun _ _ _ => by positivity
      _ = _ := by rw [← sum_mul,sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul]
  have z : (1+r^2)^i*r^(2*m)*((176:ℝ)/175)^m ≤ 2^i*r^i := port_tilt u
  linarith only [mul_le_mul_of_nonneg_right f
    (show (0:ℝ) ≤ ((176:ℝ)/175)^m by positivity),
    mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) n)]

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

set_option exponentiation.threshold 800 in
lemma port_power (m : ℕ) : 2^(350*m) ≤ (2:ℕ)^(75*m)*3^(174*m) := by
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

lemma port_bias (v : i ≤ 350*m) (g : i ≤ 2*r+2*m) :
    2^i ≤ (2:ℕ)^(75*m)*3^r := by
  rcases le_total (174*m) r with h|h
  · exact (Nat.pow_le_pow_right (by decide) v).trans
      ((port_power m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)))
  let d := 174*m-r
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(2*d) by positivity)
  have f := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) d
  rw [← pow_mul] at f
  refine le_trans ?_ (Nat.mul_le_mul_left _ f)
  rw [← pow_add,mul_assoc,← pow_add,show r+d=174*m by unfold d;omega]
  exact (Nat.pow_le_pow_right (by decide) (by unfold d;omega)).trans (port_power m)

lemma port_drop (v : i ≤ 350*m) (e : 75*m ≤ j) (u : 2^j ≤ x)
    (w : T^[i] x < 2^(j-75*m)) : 2*shortcutOddCount i x+2*m < i := by
  by_contra! h
  have b := (shortcut_affine_bounds x i).1
  rw [odds_count] at b
  have g := port_bias v h
  have a := (Nat.mul_le_mul_left _ u).trans_lt
    (b.trans_lt (Nat.mul_lt_mul_of_pos_left w (by positivity)))
  have z := a.trans_le (Nat.mul_le_mul_right _ g)
  rw [mul_comm (2^(75*m)),mul_assoc,← pow_add,Nat.add_sub_of_le e] at z
  exact (lt_irrefl _ z)

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

def portSites (j i : ℕ) :=
  (Ico (2^j) (2^(j+1))).filter fun x =>
    i ≤ 350*(j/350) ∧ 2*shortcutOddCount i x+2*(j/350) < i

lemma port_card (j i : ℕ) :
    ((portSites j i).card:ℝ) * ((176:ℝ)/175)^(j/350) ≤ 2^(j+1) := by
  by_cases u : i ≤ 350*(j/350)
  · let n := 2^(j+1-i)
    have e : (2:ℕ)^i*n = 2^(j+1) := by
      unfold n
      rw [← pow_add,show i+(j+1-i)=j+1 by omega]
    have a : portSites j i ⊆ range (2^i*n) := by
      rw [e]
      exact fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
    exact (port_rare u a (fun _ h => (mem_filter.mp h).2.2)).trans_eq (by exact_mod_cast e)
  simp [portSites,u]

def PortAt (j i : ℕ) := HalfAbove (2^(j+1)) (SelectedBelow (2^(j+1)) (portSites j i))

lemma PortAt.start (u : x ∈ portSites j i) : PortAt j i x := by
  obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp u).1
  exact ⟨by rw [pow_succ];omega,(selected_immediate r).mpr u⟩

lemma PortAt.pull (p : DropsBelow (2^R) t x y) (l : j < R) (u : PortAt j i y) :
    PortAt j i x := by
  have v := p.record.start
  exact ⟨u.1.trans (Nat.mul_le_mul_left _ v),
    (UniformPassagePower.DropsBelow.carries p (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt l))
      (selected_rule _ _)).mp u.2⟩


theorem port_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 13720000 ≤ j → ∀ i N,
      ((population (PortAt j i) N).card:ℝ) * 2^(5*(j/857500)) ≤ B*N := by
  obtain ⟨A,t,g⟩ := half_power
  refine ⟨A,t,fun j l i N => ?_⟩
  have v : FewMarks (j+1) (j/857500) (SelectedBelow (2^(j+1)) (portSites j i)) := by
    apply selected_few
    exact gulf_price (by positivity) (port_card j i) (by omega)
  exact g (j+1) _ (by omega) (by omega) (gulf_depth (by omega)) _ (selected_rule _ _) v N

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Jump down 75 floor(j/350) bits and restart at the first crossing.
The new shell is one bit lower. Charge a violation of the time
allowance at the actual crossing date. -/
theorem port_cross (v : 350 ≤ k) (p : 2^j ≤ x) (q : x < 2^(j+1))
    (e : T^[t] x ≤ 15) (g : 76*t < 350*(j+1-k)) :
    ∃ r ∈ Ico k (j+1), ∃ i < j+1, PortAt r i x := by
  induction j using Nat.strong_induction_on generalizing t x with
  | ind j ih =>
    let m := j/350
    let R := j-75*m
    have d : 1 ≤ m := by unfold m;omega
    have a : 350*m ≤ j := Nat.mul_div_le _ _
    have c : 4 ≤ R := by unfold R;omega
    have z := (Nat.pow_le_pow_right (by decide : 0 < 2) (show R ≤ j by unfold R;omega)).trans p
    have y : T^[t] x < 2^R :=
      (show T^[t] x < 2^4 by omega).trans_le (Nat.pow_le_pow_right (by decide) c)
    obtain ⟨i,w,b,h,u⟩ := drops_first z (D:=t) ⟨_,le_rfl,y⟩
    by_cases f : i ≤ 350*m
    · have r : T^[i] x < 2^(j-75*m) := by rw [h.1];exact h.2.1
      exact ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,i,by omega,PortAt.start
        (mem_filter.mpr ⟨mem_Ico.mpr ⟨p,q⟩,f,port_drop f (by omega) p r⟩)⟩
    have l : R-1+1=R := by omega
    have s : 2^(R-1) ≤ b := by
      rw [← l,pow_succ'] at u
      omega
    have h' : b < 2^(R-1+1) := by rw [l];exact h.2.1
    have a' : T^[t-i] b ≤ 15 := by
      rw [← h.1,← Function.iterate_add_apply,Nat.sub_add_cancel w]
      exact e
    have g' : 76*(t-i) < 350*(R-1+1-k) := by unfold R at *;omega
    obtain ⟨r,o,i',t',b'⟩ := ih (R-1) (by unfold R;omega) s h' a' g'
    obtain ⟨m₁,m₂⟩ := mem_Ico.mp o
    have b₁ : R ≤ j := Nat.sub_le ..
    exact ⟨r,mem_Ico.mpr ⟨m₁,by omega⟩,i',by omega,PortAt.pull h (by omega) b'⟩

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

def PortRange (k L i x : ℕ) := ∃ j ∈ Ico k L, PortAt j i x

def PortJump (k L x : ℕ) := ∃ i < L, PortRange k L i x

theorem port_union :
    ∃ B : ℝ, 0 < B ∧ ∀ k L N : ℕ, 13720000 ≤ k →
      ((population (PortJump k L) N).card : ℝ)*2^(5*(k/857500)) ≤ L*(L*(B*N)) := by
  obtain ⟨A,t,g⟩ := port_uniform
  refine ⟨A,t,?_⟩
  intro k L N f
  have v (i : ℕ) : ((population (PortRange k L i) N).card:ℝ)*2^(5*(k/857500)) ≤ L*(A*N) := by
    refine gulf_union (F:=fun j => PortAt j i) t.le ?_ ?_
    · intro j a
      exact g j (f.trans (mem_Ico.mp a).1) i N
    exact fun _ h => mem_filter.mp h
  have h : population (PortJump k L) N ⊆
      (range L).biUnion fun i => population (PortRange k L i) N := by
    intro x r
    obtain ⟨e,i,b,w⟩ := mem_filter.mp r
    exact mem_biUnion.mpr ⟨i,mem_range.mpr b,mem_filter.mpr ⟨e,w⟩⟩
  have l := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans card_biUnion_le)
  rw [Nat.cast_sum] at l
  refine (mul_le_mul_of_nonneg_right l (by positivity)).trans ?_
  rw [sum_mul]
  exact (sum_le_sum (g:=fun _ => (L:ℝ)*(A*N)) (fun i _ => v i)).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_range])

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma port_jump (c : 350 ≤ m) (q : n ≤ 448*m)
    (u : 2^(99*m) ≤ x) (v : x ≤ 2^(100*m)) (p : ¬ BankSafe n x) :
    PortJump m (100*m+1) x := by
  let j := Nat.log 2 x
  have a : 0 < x := lt_of_lt_of_le (by positivity) u
  have l : 99*m ≤ j := Nat.le_log_of_pow_le (by decide) u
  have h : j ≤ 100*m := by
    have := Nat.log_mono_right (b:=2) v
    rwa [Nat.log_pow (by decide)] at this
  have b : 2^j ≤ x := Nat.pow_log_le_self _ a.ne'
  have d : x < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) x
  unfold BankSafe at p
  push Not at p
  obtain ⟨t,t₀,e⟩ := p
  obtain ⟨r,o,i,w,z⟩ := port_cross c b d e (by omega)
  obtain ⟨a₁,a₂⟩ := mem_Ico.mp o
  exact ⟨i,by omega,r,mem_Ico.mpr ⟨a₁,by omega⟩,z⟩

lemma port_count (c : 350 ≤ m) (q : n ≤ 448*m) :
    (2:ℕ)^(100*m) ≤
    (population (BankSafe n) (2^(100*m))).card + (2:ℕ)^(99*m) +
    (population (PortJump m (100*m+1)) (2^(100*m))).card := by
  let X := (2:ℕ)^(100*m)
  have f : Icc 1 X ⊆ population (BankSafe n) X ∪ range (2^(99*m)) ∪
      population (PortJump m (100*m+1)) X := by
    intro x h
    by_cases w : BankSafe n x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,w⟩))
    rcases lt_or_ge x (2^(99*m)) with l|l
    · exact mem_union_left _ (mem_union_right _ (mem_range.mpr l))
    exact mem_union_right _ (mem_filter.mpr ⟨h,port_jump c q l (mem_Icc.mp h).2 w⟩)
  have t := ((card_le_card f).trans (card_union_le ..)).trans
    (Nat.add_le_add_right (card_union_le ..) _)
  rw [Nat.card_Icc,card_range,Nat.add_sub_cancel] at t
  exact t

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

theorem port_rate (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 13720000 ≤ m →
      positiveStartsFraction (PortJump m (100*m+1)) (2^(100*m)) ≤ B/(m:ℝ)^a := by
  obtain ⟨A,t,g⟩ := port_union
  obtain ⟨B,h,b⟩ := gulf_exp (a+1) 1715000 (by decide)
  refine ⟨101^2*A*B,by positivity,?_⟩
  intro m u
  let X := (2:ℕ)^(100*m)
  let d := 5*(m/857500)
  have f : 0 < m := by omega
  have v := g m (100*m+1) X u
  have p := b m d f (by unfold d;omega)
  have c : (↑(100*m+1:ℕ):ℝ) ≤ 101*m := by exact_mod_cast (show 100*m+1 ≤ 101*m by omega)
  have w := (le_div_iff₀ (by positivity)).mpr
    (v.trans (mul_le_mul c (mul_le_mul_of_nonneg_right c (by positivity))
      (by positivity) (by positivity)))
  rw [← population_rate,div_le_iff₀ (by positivity)]
  refine w.trans ?_
  rw [show 101*(m:ℝ)*(101*m*(A*X))/2^d =
    101^2*A*X*m*((m:ℝ)/2^d) by ring]
  refine (mul_le_mul_of_nonneg_left p (by positivity)).trans_eq ?_
  rw [pow_succ]
  change _ = _ * (X:ℝ)
  field_simp
  ring

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma port_cut (c : 350 ≤ m) (q : n ≤ 448*m) :
    1 ≤ gulfRaw m n + 1/(2:ℝ)^m + positiveStartsFraction
      (PortJump m (100*m+1)) (2^(100*m)) := by
  let X := (2:ℕ)^(100*m)
  have p : 0 < (X:ℝ) := by unfold X;positivity
  have t : (1:ℝ)/2^m = (↑((2:ℕ)^(99*m)):ℝ)/X := by
    rw [div_eq_div_iff (by positivity) p.ne',one_mul]
    unfold X
    push_cast
    rw [← pow_add,show 99*m+m=100*m by omega]
  rw [gulfRaw,← population_rate,← population_rate,t,← add_div,← add_div,le_div_iff₀ p,one_mul]
  exact_mod_cast port_count c q

lemma port_max (m n : ℕ) : gulfRaw m n ≤ 1 := by
  rw [gulfRaw,← population_rate,div_le_iff₀ (by positivity),one_mul]
  have z : population (BankSafe n) (2^(100*m)) ⊆ Icc 1 (2^(100*m)) := filter_subset ..
  have h := card_le_card z
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact_mod_cast h

/-- At seven blocks per 100 bits the failure of ordinary survival is
smaller than every inverse polynomial in m. -/
theorem port_bound (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m n : ℕ, 13720000 ≤ m → n ≤ 448*m →
      1 - B/(m:ℝ)^a ≤ gulfRaw m n := by
  obtain ⟨A,t,g⟩ := port_rate a
  obtain ⟨B,h,b⟩ := gulf_exp a 1 (by decide)
  refine ⟨A+B,by positivity,?_⟩
  intro m n v q
  have p : 0 < m := by omega
  have z := (gulf_one p m).trans (b m m p (by omega))
  rw [add_div]
  linarith only [port_cut (by omega) q,z,g m v]

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes

namespace CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower UnweightedSurvivalTransfer FirstExitPredecessors OrdinarySurvivalLimit
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

theorem port_seven {τ : ℕ → ℕ} (u : ∀ᶠ m in atTop, τ m ≤ 448*m) :
    Tendsto (fun m => bankRaw ((2^m)^100) (τ m)) atTop (𝓝 1) := by
  obtain ⟨B,_,g⟩ := port_bound 1
  have v : Tendsto (fun m : ℕ => B/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := v.const_sub 1
  rw [sub_zero] at h
  have l : Tendsto (fun m => gulfRaw m (τ m)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
      (Eventually.of_forall fun m => port_max m _)
    filter_upwards [u,eventually_ge_atTop 13720000] with m t p
    simpa only [pow_one] using g m (τ m) p t
  have e : Tendsto (fun m : ℕ => 15/(↑((2:ℕ)^(100*m)):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp gulf_high)
  have f := e.const_sub 1
  rw [sub_zero] at f
  have w := l.div f one_ne_zero
  rw [div_one] at w
  exact w.congr fun m => (gulf_raw m _).symm

/-- All fixed integral slopes. The value in the second branch is
strictly below 1 because the project proves positive density at 1. -/
theorem port_blocks (p : DensityList f) (b : ℕ) :
    Tendsto (fun m => bankRaw ((2^m)^100) (64*(b*m))) atTop
      (𝓝 (if b ≤ 7 then 1 else 1-f 1)) := by
  split
  · rename_i h
    exact port_seven (τ:=fun m => 64*(b*m)) (Eventually.of_forall fun m =>
      by have := Nat.mul_le_mul_right m h;omega)
  rename_i h
  exact gulf_diagonal p (τ:=fun m => 64*(b*m)) (Eventually.of_forall fun m =>
    by have := Nat.mul_le_mul_right m (show 8 ≤ b by omega);omega)

end CollatzConjecture.Ceiling.OrdinarySurvivalSlopes
