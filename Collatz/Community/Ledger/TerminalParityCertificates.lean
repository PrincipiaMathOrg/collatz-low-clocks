import Collatz.Community.Ledger.ClassTwoSignCriterion
import Collatz.Community.Ledger.CommonRayCoefficient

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
# Two finite certificates from the terminal odd count

Compare the affine correction against the product over consecutive
odd values when no input repeats. A different estimate permits repeats.
A count through 500m steps then certifies home for a specified range.
This gives no bound on the number of unclassified starts.
-/

namespace CollatzConjecture.Ceiling.TerminalParityCertificates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient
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

/-- Affine correction for one odd input. -/
noncomputable def paduasoyF (z : ℕ) : ℝ := ((3*z+1)/(3*z))^6

lemma paduasoy_poly (p : 0 ≤ X) : X*(X+6)^5 ≤ (X+5)^6 := by
  have v : 0 ≤ 15625+10974*X+2895*X^2+340*X^3+15*X^4 := by positivity
  linarith only [v]

lemma paduasoy_six (p : 2 ≤ z) :
    paduasoyF z ≤ (3*(z:ℝ)+1)/(3*z-5) := by
  have h : (2:ℝ) ≤ z := by exact_mod_cast p
  have a : (0:ℝ) < 3*z := by linarith
  have b : (0:ℝ) < 3*z-5 := by linarith
  have v := paduasoy_poly b.le
  rw [show (3:ℝ)*z-5+6 = 3*z+1 by ring,sub_add_cancel] at v
  unfold paduasoyF
  rw [div_pow,div_le_div_iff₀ (by positivity) b,pow_succ (3*(z:ℝ)+1)]
  calc
    _ = (3*(z:ℝ)+1)*((3*z-5)*(3*z+1)^5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)

lemma paduasoy_factor (p : 2 ≤ m) (l : m ≤ z) :
    paduasoyF z ≤ (3*(m:ℝ)+1)/(3*m-5) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast p
  have h' : (m:ℝ) ≤ z := by exact_mod_cast l
  refine (paduasoy_six (p.trans l)).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

end CollatzConjecture.Ceiling.TerminalParityCertificates

namespace CollatzConjecture.Ceiling.TerminalParityCertificates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient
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

lemma paduasoy_prod (p : 2 ≤ m)
    (w : ∀ z ∈ S, m ≤ z ∧ Odd z) :
    (∏ z ∈ S, paduasoyF z) ≤
      (3*(m:ℝ)+6*(S.card:ℝ)-5)/(3*m-5) := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    have l : (2:ℝ) ≤ m := by exact_mod_cast p
    have d : 0 < 3*(m:ℝ)-5 := by linarith
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,d.ne']
    let u := S.min' h
    have hu : u ∈ S := S.min'_mem h
    have g : ∀ y ∈ S.erase u, m+2 ≤ y ∧ Odd y := by
      intro y hy
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
      have a : u ≤ y := S.min'_le y mem
      refine ⟨?_,(w y mem).2⟩
      have c := (w u hu).1
      have b := Nat.odd_iff.mp (w u hu).2
      have f := Nat.odd_iff.mp (w y mem).2
      omega
    have q := ih (S.erase u) (erase_ssubset hu) (by omega : 2 ≤ m+2) g
    have hc : S.card = (S.erase u).card + 1 := (card_erase_add_one hu).symm
    rw [← mul_prod_erase S paduasoyF hu]
    refine le_trans (mul_le_mul (paduasoy_factor p (w u hu).1) q
      (Finset.prod_nonneg (fun _ _ => by unfold paduasoyF; positivity))
      (div_nonneg (by positivity) d.le)) ?_
    rw [hc]
    push_cast
    rw [show (3:ℝ)*(m+2)-5 = 3*m+1 by ring]
    have a : (0:ℝ) < 3*m+1 := by positivity
    apply le_of_eq
    field_simp
    ring

end CollatzConjecture.Ceiling.TerminalParityCertificates

namespace CollatzConjecture.Ceiling.TerminalParityCertificates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient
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

lemma paduasoy_even (h : Even x) : 2*T x=x := by
  rw [T,ite_eq_left h]
  rw [Nat.even_iff] at h
  omega

lemma paduasoy_odd (h : ¬ Even x) : 2*T x=3*x+1 := by
  rw [T,ite_eq_right h]
  rw [Nat.even_iff] at h
  omega

/-- Only the odd inputs cost a correction. -/
lemma paduasoy_path (floor : ∀ i < t, 0 < T^[i] x)
    (inj : ∀ i < t, ∀ j < i, T^[j] x ≠ T^[i] x) :
    ∃ S : Finset ℕ, S.card = shortcutOddCount t x ∧
      (∀ y ∈ S, Odd y ∧ ∃ i < t, T^[i] x=y) ∧
      ((2:ℝ)^t * T^[t] x)^6 = (3^shortcutOddCount t x * (x:ℝ))^6 *
        ∏ z ∈ S, paduasoyF z := by
  induction t with
  | zero => exact ⟨∅,by simp [shortcutOddCount]⟩
  | succ t ih =>
    obtain ⟨S,hS,mem,g⟩ := ih (fun i l => floor i (by omega)) (fun i l => inj i (by omega))
    let y := T^[t] x
    have hy : 0 < y := floor t (by omega)
    have e : shortcutOddCount (t+1) x = shortcutOddCount t x + (if Even y then 0 else 1) := by
      rw [shortcutOddCount_add]
      simp [shortcutOddCount,y]
      rfl
    have m : ∀ z ∈ S, Odd z ∧ ∃ i < t+1, T^[i] x=z := by
      intro z hz
      obtain ⟨oz,i,l,v⟩ := mem z hz
      exact ⟨oz,i,by omega,v⟩
    rw [e,Function.iterate_succ_apply',pow_succ (2:ℝ) t,mul_assoc]
    by_cases h : Even y
    · have a : (2:ℝ)*T y=y := by exact_mod_cast paduasoy_even h
      rw [ite_eq_left h,add_zero]
      exact ⟨S,hS,m,by change ((2:ℝ)^t*(2*T y))^6 = _; rw [a]; exact g⟩
    have n : y ∉ S := by
      intro h'
      obtain ⟨_,i,l,v⟩ := mem y h'
      exact inj t (by omega) i l v
    rw [ite_eq_right h]
    refine ⟨insert y S, by rw [card_insert_of_notMem n,hS],?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|a
      · exact ⟨Nat.not_even_iff_odd.mp h,t,by omega,rfl⟩
      exact m z a
    have a : (2:ℝ)*T y=3*y+1 := by exact_mod_cast paduasoy_odd h
    change ((2:ℝ)^t*(2*T y))^6 = _
    rw [a,prod_insert n,pow_succ (3:ℝ)]
    have b : (0:ℝ) < y := by exact_mod_cast hy
    calc
      _ = ((2:ℝ)^t * y)^6 * 3^6 * paduasoyF y := by
        unfold paduasoyF
        field_simp
      _ = _ := by
        change ((2:ℝ)^t * T^[t] x)^6 * 3^6 * paduasoyF y = _
        rw [g]
        ring

end CollatzConjecture.Ceiling.TerminalParityCertificates

namespace CollatzConjecture.Ceiling.TerminalParityCertificates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient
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

/-- The factor on the right grows linearly in the odd count after
taking the sixth power, without a lower bound growing with t. -/
theorem paduasoy_distinct (l : 2 ≤ m)
    (floor : ∀ i < t, m ≤ T^[i] x)
    (inj : ∀ i < t, ∀ j < i, T^[j] x ≠ T^[i] x) :
    (2^t*T^[t] x)^6 * (3*m-5) ≤
    (3^shortcutOddCount t x*x)^6 * (3*m-5 + 6*shortcutOddCount t x) := by
  obtain ⟨S,hs,mem,eq⟩ := paduasoy_path
    (fun i a => lt_of_lt_of_le (by omega : 0 < m) (floor i a)) inj
  have b := paduasoy_prod (S:=S) l (by
    intro z hz
    obtain ⟨oz,i,a,rfl⟩ := mem z hz
    exact ⟨floor i a,oz⟩)
  have l' : (2:ℝ) ≤ m := by exact_mod_cast l
  have p := mul_le_mul_of_nonneg_left b
    (show (0:ℝ) ≤ (3^shortcutOddCount t x * (x:ℝ))^6 by positivity)
  rw [← eq,hs,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 3*(m:ℝ)-5),
      show (3:ℝ)*m+6*shortcutOddCount t x-5 =
        (3*m-5)+6*shortcutOddCount t x by ring,
      show 3*(m:ℝ)-5=↑(3*m-5:ℕ) by rw [Nat.cast_sub (by omega : 5 ≤ 3*m)]; norm_num] at p
  exact_mod_cast p

/-- Without injectivity a fixed floor still gives a home certificate. -/
theorem paduasoy_floor (floor : ∀ i < t, m ≤ T^[i] x) :
    2^t*T^[t] x*m^shortcutOddCount t x ≤ (3*m+1)^shortcutOddCount t x*x := by
  induction t generalizing x with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    have h : m ≤ x := floor 0 (by omega)
    have a := ih (x:=T x) (by
      intro i l
      simpa only [Function.iterate_succ_apply] using floor (i+1) (by omega))
    rw [Function.iterate_succ_apply,shortcutOddCount,pow_succ (2:ℕ)]
    change 2^t*2*T^[t] (T x)*m^(shortcutOddCount t (T x) + if Even x then 0 else 1) ≤
      (3*m+1)^(shortcutOddCount t (T x) + if Even x then 0 else 1)*x
    by_cases b : Even x
    · rw [ite_eq_left b,add_zero]
      calc
        _ = 2*(2^t*T^[t] (T x)*m^shortcutOddCount t (T x)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 a
        _ = (3*m+1)^shortcutOddCount t (T x)*(2*T x) := by ring
        _ = _ := by rw [paduasoy_even b]
    rw [ite_eq_right b,pow_succ m,pow_succ (3*m+1)]
    calc
      _ = 2*m*(2^t*T^[t] (T x)*m^shortcutOddCount t (T x)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left (2*m) a
      _ = (3*m+1)^shortcutOddCount t (T x)*(m*(2*T x)) := by ring
      _ ≤ (3*m+1)^shortcutOddCount t (T x)*((3*m+1)*x) := by
        apply Nat.mul_le_mul_left
        rw [paduasoy_odd b]
        linarith
      _ = _ := by ring

end CollatzConjecture.Ceiling.TerminalParityCertificates

namespace CollatzConjecture.Ceiling.TerminalParityCertificates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient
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

lemma paduasoy_large (p : 0 < x) (q : ¬ One x) (t : ℕ) :
    64 ≤ T^[t] x := by
  by_contra! h
  obtain ⟨i,u⟩ := exists_collatzIterate_eq_shortcutIterate t x
  have v : collatzStep^[i] x = T^[t] x := u
  obtain ⟨j,a,_⟩ := spandex_clear (H:=9232) le_rfl (shortcutIterate_pos p t) h
  exact q ⟨j+i, by rw [Function.iterate_add_apply,v]; exact a⟩

/-- Home test on one start at an arbitrary shortcut date. -/
theorem paduasoy_home (p : 0 < x)
    (h : 193^shortcutOddCount t x * x < 2^t*64*64^shortcutOddCount t x) :
    One x := by
  by_contra n
  have g := paduasoy_floor (t:=t) (x:=x) (m:=64) (fun i _ => paduasoy_large p n i)
  apply h.not_ge
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (paduasoy_large p n t))).trans g

/-- Boundedness test. The correction grows at most as the sixth
root of the odd count when all inputs are distinct. -/
theorem paduasoy_bounded (p : 0 < x)
    (h : (3^shortcutOddCount t x*x)^6 * (187 + 6*shortcutOddCount t x) <
           (2^t*64)^6 * 187) :
    Bounded x := by
  by_contra n
  have u : ¬ One x := by
    intro w
    have e : Bounded 1 := ⟨4,(spandex_full (H:=4) (x:=1) le_rfl |>.mpr
      (Inside.refl (by decide))).1⟩
    exact n ((fjord_bound (show reachesTarget 1 x from w)).mpr e)
  have g := paduasoy_distinct (x:=x) (t:=t) (m:=64) (by decide)
    (fun i _ => paduasoy_large p u i) (fun i _ j l e => l.ne (fjord_injective n e))
  apply h.not_ge
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (paduasoy_large p u t)) 6)).trans g

end CollatzConjecture.Ceiling.TerminalParityCertificates

namespace CollatzConjecture.Ceiling.TerminalParityCertificates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient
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

lemma paduasoy_ratio (h : j ≤ 251*m) :
    193^j ≤ 2^(400*m)*64^j := by
  have v : (193:ℕ)^251 ≤ 2^400 * 64^251 := by decide +kernel
  have w := Nat.pow_le_pow_left v m
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul] at w
  apply le_of_mul_le_mul_right _ (show (0:ℕ) < 64^(251*m-j) by positivity)
  calc
    _ ≤ 193^j*193^(251*m-j) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 64 ≤ 193) _)
    _ = 193^(251*m) := by rw [← pow_add,Nat.add_sub_of_le h]
    _ ≤ _ := w
    _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le h]

/-- On an octave starting at bit index 100m, this integer cutoff
already certifies a visit to 1 without keeping the order of the bits. -/
theorem paduasoy_five (p : 0 < x) (q : x ≤ 2^(100*m+1))
    (h : shortcutOddCount (500*m) x ≤ 251*m) : One x := by
  let j := shortcutOddCount (500*m) x
  apply paduasoy_home (t:=500*m) p
  calc
    193^j*x ≤ 2^(400*m)*64^j*2^(100*m+1) := Nat.mul_le_mul (paduasoy_ratio h) q
    _ = 2^(500*m)*2*64^j := by
      rw [show 500*m=400*m+100*m by omega,pow_add,pow_succ]
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
      (by decide : 2 < 64) (by positivity)) (by positivity)

end CollatzConjecture.Ceiling.TerminalParityCertificates
