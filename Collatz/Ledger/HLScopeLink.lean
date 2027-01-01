import Collatz.Ledger.HLScopeConjugate

/-! # Fixed points of two ordered reflected tiles -/

namespace CollatzConjecture.HLScopeTile

open Polynomial HLPriority
open HLScopeTwoRoot (F)

variable {z u v : F} {y a b : ℝ}

def Carries (z : F) (y : ℝ) := ∀ P : ℤ[X], aeval z P=0 → aeval y P=0

def Rel (z : F) (y : ℝ) (u : F) (a : ℝ) :=
  ∃ P Q : ℤ[X], aeval z Q≠0 ∧ aeval y Q≠0 ∧
    aeval z P=u*aeval z Q ∧ aeval y P=a*aeval y Q

theorem Rel.zero (z : F) (y : ℝ) : Rel z y 0 0 := ⟨0,1,by simp⟩

theorem Rel.one (z : F) (y : ℝ) : Rel z y 1 1 := ⟨1,1,by simp⟩

theorem Rel.self (z : F) (y : ℝ) : Rel z y z y := ⟨X,1,by simp⟩

theorem Rel.ratio (nz : z≠0) (ny : y≠0) (r : ℕ) :
    Rel z y (2/z^r) (2/y^r) := by
  refine ⟨2,X^r,?_,?_,?_,?_⟩ <;> simp [map_ofNat,nz,ny]

theorem Rel.add (h : Rel z y u a) (g : Rel z y v b) : Rel z y (u+v) (a+b) := by
  obtain ⟨P,Q,e,f,l,m⟩ := h
  obtain ⟨R,S,t,w,o,p⟩ := g
  refine ⟨P*S+R*Q,Q*S,?_,?_,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero e t
  · rw [map_mul]; exact mul_ne_zero f w
  · rw [map_add,map_mul,map_mul,map_mul,l,o]; ring
  rw [map_add,map_mul,map_mul,map_mul,m,p]; ring

theorem Rel.sub (h : Rel z y u a) (g : Rel z y v b) : Rel z y (u-v) (a-b) := by
  obtain ⟨P,Q,e,f,l,m⟩ := h
  obtain ⟨R,S,t,w,o,p⟩ := g
  refine ⟨P*S-R*Q,Q*S,?_,?_,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero e t
  · rw [map_mul]; exact mul_ne_zero f w
  · rw [map_sub,map_mul,map_mul,map_mul,l,o]; ring
  rw [map_sub,map_mul,map_mul,map_mul,m,p]; ring

theorem Rel.mul (h : Rel z y u a) (g : Rel z y v b) : Rel z y (u*v) (a*b) := by
  obtain ⟨P,Q,e,f,l,m⟩ := h
  obtain ⟨R,S,t,w,o,p⟩ := g
  refine ⟨P*R,Q*S,?_,?_,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero e t
  · rw [map_mul]; exact mul_ne_zero f w
  · rw [map_mul,map_mul,l,o]; ring
  rw [map_mul,map_mul,m,p]; ring

theorem Rel.pow (h : Rel z y u a) (t : ℕ) : Rel z y (u^t) (a^t) := by
  induction t with
  | zero => rw [pow_zero,pow_zero]; exact Rel.one _ _
  | succ t ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Rel.nonzero (h : Rel z y u a) (q : Carries z y) (p : a ≠ 0) : u ≠ 0 := by
  obtain ⟨P,Q,_,f,l,m⟩ := h
  rintro rfl
  rw [zero_mul] at l
  exact mul_ne_zero p f (m.symm.trans (q P l))

variable {L A B : Seq} {m r C d j : ℕ}

noncomputable def part {K : Type} [Field K] (z T : K) (L A : Seq) (m : ℕ) :=
  ∑ k ∈ Finset.range m, (z^L (k+1) - z^L k)*T^A k

theorem Rel.part (q : Rel z y u a) (L A : Seq) (m : ℕ) :
    Rel z y (HLScopeTile.part z u L A m) (HLScopeTile.part y a L A m) := by
  induction m with
  | zero => simpa [HLScopeTile.part] using Rel.zero z y
  | succ m ih =>
    rw [HLScopeTile.part,HLScopeTile.part,Finset.sum_range_succ,Finset.sum_range_succ]
    exact ih.add ((((Rel.self z y).pow _).sub ((Rel.self z y).pow _)).mul (q.pow _))

theorem interval (h : 1<y) (pa : 0<a) (sa : a<1) (pm : 0 < m)
    (p : ∀ k, L k<L (k+1)) (t : ∀ k, k < m → B k=A k ∨ B k=A k+j) :
    0 < part y a L A m ∧ part y a L B m ≤ part y a L A m ∧
      a^j*part y a L A m ≤ part y a L B m := by
  have w (k : ℕ) : 0 < y^L (k+1)-y^L k := sub_pos.mpr (pow_lt_pow_right₀ h (p k))
  have u : a^j ≤ 1 := pow_le_one₀ pa.le sa.le
  refine ⟨Finset.sum_pos (fun k _ => mul_pos (w k) (pow_pos pa _))
    ⟨0,Finset.mem_range.mpr pm⟩,?_,?_⟩
  · apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (w k).le
    rcases t k (Finset.mem_range.mp hk) with e|e
    · rw [e]
    rw [e,pow_add]
    exact mul_le_of_le_one_right (pow_pos pa _).le u
  unfold part
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (w k).le
  rcases t k (Finset.mem_range.mp hk) with e|e
  · rw [e]
    exact mul_le_of_le_one_left (pow_pos pa _).le u
  rw [e,pow_add,mul_comm]

theorem determinant (h : 1<y) (pa : 0<a) (sa : a<1) (pm : 0 < m) (pj : 0<j)
    (p : ∀ k, L k<L (k+1)) (t : ∀ k, k < m → B k=A k ∨ B k=A k+j)
    (C d : ℕ) :
    part y a L A m*(1-y^C*a^(d+j))-part y a L B m*(1-y^C*a^d) ≠ 0 := by
  obtain ⟨pos,le,lo⟩ := interval h pa sa pm p t
  have sh := pow_lt_one₀ pa.le sa pj.ne'
  have v := mul_lt_of_lt_one_left pos sh
  have py := zero_lt_one.trans h
  have ad : 0 < y^C*a^d := by positivity
  rw [pow_add]
  apply ne_of_gt
  rcases le.eq_or_lt with e|e
  · have g := mul_pos ad (sub_pos.mpr (show a^j*part y a L A m < part y a L B m by rw [e]; exact v))
    rw [e] at g ⊢
    nlinarith only [g]
  have g := mul_nonneg ad.le (sub_nonneg.mpr lo)
  nlinarith only [g,e]

theorem different (c : Carries z y) (nz : z≠0) (h : 1<y)
    (lt : 2<y^r) (pm : 0 < m) (pj : 0<j)
    (p : ∀ k, L k<L (k+1)) (t : ∀ k, k < m → B k=A k ∨ B k=A k+j)
    (C d : ℕ) :
    part z (2/z^r) L A m*(1-z^C*(2/z^r)^(d+j)) ≠
      part z (2/z^r) L B m*(1-z^C*(2/z^r)^d) := by
  have py := zero_lt_one.trans h
  have l := Rel.ratio nz py.ne' r
  have a (A : Seq) (d : ℕ) :=
    (l.part L A m).mul ((Rel.one z y).sub (((Rel.self z y).pow C).mul (l.pow d)))
  exact sub_ne_zero.mp (((a A (d+j)).sub (a B d)).nonzero c
    (determinant h (by positivity) ((div_lt_one (pow_pos py _)).mpr lt) pm pj p t C d))

#print axioms determinant
#print axioms different

end CollatzConjecture.HLScopeTile
