import Collatz.Ledger.HLTwoDistances
import Mathlib.NumberTheory.Padics.Hensel

/-!
# A common 2-adic test for many spacing languages

Hensel at 1 produces a parameter in the punctured open unit ball about 1.
The test allows **any** such parameter. For any passing binary word, equal
finite states after occurrences of 2 force equal parity of the next two
spacings. Transport and entry use HLScopeField.
-/

namespace CollatzConjecture.HLScopePadic

open HLPriority HLScopeFilter
open Polynomial

noncomputable section

def Close (q : ℚ_[2]) : Prop := q ≠ 1 ∧ ‖q-1‖ < 1

def packetTest : Test where
  holds := fun e => ∃ q : ℚ_[2], Close q ∧ HLScopeField.Light (2/q) e
  tail := by
    rintro e ⟨q,c,l⟩ i
    exact ⟨q,c,(fieldTest (2/q)).tail l i⟩
  signed := by
    rintro x e p n d D w s ⟨q,c,l⟩
    exact ⟨q,c,HLScopeField.transfer s l⟩

theorem root {h r d : ℕ} (hd : 2 ≤ d) (odd : Odd h) :
    ∃ q : ℚ_[2], Close q ∧ 1+q^h=2^d*q^r := by
  let F : Polynomial ℤ_[2] := 1+X^h-C (2^d)*X^r
  have ev (z : ℤ_[2]) : F.aeval z = 1+z^h-2^d*z^r := by
    simp [F]
  have dv : F.derivative.aeval (1:ℤ_[2]) = (h:ℤ_[2])-2^d*r := by
    unfold F
    rw [derivative_sub,derivative_mul,derivative_C]
    simp [derivative_X_pow]
  have ht : ‖(2:ℤ_[2])‖ = 1/2 := by
    simpa using (PadicInt.norm_p (p:=2))
  have hx : ‖(2:ℤ_[2])^d‖ < 1 := by
    rw [norm_pow,ht]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have he : ‖F.aeval (1:ℤ_[2])‖ < 1 := by
    rw [ev,one_pow,one_pow,mul_one,one_add_one_eq_two,sub_eq_add_neg]
    apply lt_of_le_of_lt (PadicInt.nonarchimedean _ _)
    rw [norm_neg]
    exact max_lt (by rw [ht]; norm_num) hx
  have dn : ‖F.derivative.aeval (1:ℤ_[2])‖ = 1 := by
    have a : ‖(h:ℤ_[2])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        obtain ⟨k,b⟩ := odd
        omega))
    have b : ‖-((2:ℤ_[2])^d*r)‖ < 1 := by
      rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hx
    have ne : ‖(h:ℤ_[2])‖ ≠ ‖-((2:ℤ_[2])^d*r)‖ := by rw [a]; exact b.ne'
    rw [dv,sub_eq_add_neg,PadicInt.norm_add_eq_max_of_ne ne]
    exact max_eq_left (by rw [a]; exact b.le) |>.trans a
  have nh : ‖F.aeval (1:ℤ_[2])‖ < ‖F.derivative.aeval (1:ℤ_[2])‖ ^ 2 := by
    simpa only [dn,one_pow] using he
  obtain ⟨z,ez,cz,_⟩ := hensels_lemma nh
  rw [dn] at cz
  rw [ev,sub_eq_zero] at ez
  have e : 1+(z:ℚ_[2])^h=2^d*(z:ℚ_[2])^r :=
    congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) ez
  refine ⟨z,⟨?_,cz⟩,e⟩
  intro bad
  rw [bad,one_pow,one_pow,mul_one,one_add_one_eq_two] at e
  have v : (2:ℕ) = 2^d := by exact_mod_cast e
  have : (2:ℕ)^2 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  omega

variable {q : ℚ_[2]}

private theorem nt : ‖(2:ℚ_[2])‖ = 1/2 := by
  simpa using (Padic.norm_p (p:=2))

theorem Close.unit (c : Close q) : ‖q‖=1 := by
  have := Padic.norm_eq_of_norm_sub_lt_right (z1:=q) (z2:=1)
    (by simpa using c.2)
  simpa using this

theorem Close.ne (c : Close q) : q≠0 := norm_pos_iff.mp (by rw [c.unit]; norm_num)

private theorem Close.positive (c : Close q) : 0 < ‖q-1‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr c.1)

private theorem unit_powers (h : ‖q‖=1) (n : ℕ) : ‖q^n-1‖ ≤ ‖q-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',show q*q^n-1=q*(q^n-1)+(q-1) by ring]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_mul,h,one_mul]
    exact max_le ih le_rfl

theorem Close.odd_norm (c : Close q) {h : ℕ} (odd : Odd h) : ‖q^h-1‖=‖q-1‖ := by
  obtain ⟨k,rfl⟩ := odd
  have a : ‖q+1‖ < 1 := by
    rw [show q+1=q-1+2 by ring]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt c.2 (by rw [nt]; norm_num))
  have b : ‖(q^2)^k-1‖ < ‖q-1‖ := by
    apply lt_of_le_of_lt (unit_powers (q:=q^2) (by rw [norm_pow,c.unit,one_pow]) k)
    rw [show q^2-1=(q-1)*(q+1) by ring,norm_mul]
    exact mul_lt_of_lt_one_right c.positive a
  apply Padic.norm_eq_of_norm_sub_lt_right
  rw [pow_succ',pow_mul,show q*(q^2)^k-1-(q-1)=q*((q^2)^k-1) by ring,
    norm_mul,c.unit,one_mul]
  exact b

variable {Z : ℕ → ℚ_[2]} {g : Seq}

private theorem Close.near (c : Close q) (f : (Set.range Z).Finite)
    (recZ : ∀ i, Z i=1+2*q^(g i)*Z (i+1)) (i : ℕ) : ‖Z i+1‖ < ‖q-1‖ := by
  obtain ⟨_,⟨j,rfl⟩,M⟩ := Set.exists_max_image _ (fun z => ‖z+1‖) f
    (show (Set.range Z).Nonempty from ⟨Z 0,0,rfl⟩)
  apply lt_of_le_of_lt (M (Z i) ⟨i,rfl⟩)
  have le : ‖Z (j+1)+1‖ ≤ ‖Z j+1‖ := M _ ⟨j+1,rfl⟩
  change ‖Z j+1‖ < ‖q-1‖
  by_contra! b
  have pos := c.positive
  have r : Z j+1 = 2*q^(g j)*(Z (j+1)+1) + -(2*(q^(g j)-1)) := by
    rw [recZ j]
    ring
  have a := Padic.nonarchimedean (2*q^(g j)*(Z (j+1)+1)) (-(2*(q^(g j)-1)))
  rw [← r,norm_neg,norm_mul,norm_mul,norm_mul,nt,norm_pow,c.unit,one_pow] at a
  have w := unit_powers c.unit (g j)
  rcases le_max_iff.mp a with v|v <;> linarith

theorem Close.distinguish (c : Close q) (f : (Set.range Z).Finite)
    (recZ : ∀ i, Z i=1+2*q^(g i)*Z (i+1)) {i j h : ℕ}
    (eq : Z i=Z j) (odd : Odd h) (diff : g j=g i+h) : False := by
  have p : Z (i+1)=q^h*Z (j+1) := by
    rw [recZ i,recZ j,diff,pow_add] at eq
    replace eq := add_left_cancel eq
    apply mul_left_cancel₀ (show 2*q^g i ≠ 0 from mul_ne_zero two_ne_zero (pow_ne_zero _ c.ne))
    rw [eq]
    ring
  have a : q^h-1=q^h*(Z (j+1)+1) + -(Z (i+1)+1) := by rw [p]; ring
  have b : ‖q^h-1‖ < ‖q-1‖ := by
    rw [a]
    apply lt_of_le_of_lt (Padic.nonarchimedean _ _)
    rw [norm_mul,norm_neg,norm_pow,c.unit,one_pow,one_mul]
    exact max_lt (c.near f recZ (j+1)) (c.near f recZ (i+1))
  exact b.ne (c.odd_norm odd)

#print axioms Close.distinguish
#print axioms root
#print axioms Close.odd_norm

end

end CollatzConjecture.HLScopePadic
