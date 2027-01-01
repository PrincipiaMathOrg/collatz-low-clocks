import Collatz.Ledger.HLPrimePacket

/-!
# Every signed comparison on an unbounded gap sequence is a shift

Use the least and greatest nonzero coefficients on opposite sides
of the same large gap. The low coefficient bounds an output date
from above. The high coefficient already forces a much larger date.
-/

namespace CollatzConjecture.HLUnboundedGaps

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice
open Finset

variable {x e w : Seq} {p q : Terms} {d D : ℕ}

private def coeff : Terms → ℕ → ℤ
  | [],_ => 0
  | (k,a)::p,j => (if j=k then (a:ℤ) else 0) + coeff p j

private theorem eval (h : Fits p d) (u : Seq) (i : ℕ) :
    (dot p u i:ℤ) = ∑ j ∈ range (d+1), coeff p j*(u (i+j):ℤ) := by
  induction p with
  | nil => simp [dot,coeff]
  | cons a p ih =>
    obtain ⟨k,a⟩ := a
    have hd : k ≤ d := h (k,a) (by simp)
    have ht : Fits p d := fun t m => h t (List.mem_cons_of_mem _ m)
    simp only [dot,coeff,Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,ih ht]
    simp [ite_mul,hd]

private theorem representation (s : Schedule x e p q d D w) :
    ∃ (c : ℕ → ℤ) (S : Finset ℕ), S.Nonempty ∧ (∀ j ∈ S, c j≠0) ∧
      ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i := by
  let c (j : ℕ) := coeff p j - coeff q j
  let S := (range (d+1)).filter (fun j => c j ≠ 0)
  have eq (i : ℕ) : (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i := by
    have a := eval s.fitsP (power e) i
    have b := eval s.fitsQ (power e) i
    rw [s.dates] at a
    simp only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at a b
    have sub : (∑ j ∈ S, c j*(2:ℤ)^date e (i+j)) =
        ∑ j ∈ range (d+1), c j*(2:ℤ)^date e (i+j) := by
      apply sum_subset (filter_subset _ _)
      intro j m n
      have t : c j=0 := not_ne_iff.mp (fun r => n (mem_filter.mpr ⟨m,r⟩))
      rw [t,zero_mul]
    rw [sub]
    simp only [c,sub_mul,sum_sub_distrib,← a,← b]
    ring
  refine ⟨c,S,?_,fun _ a => (mem_filter.mp a).2,eq⟩
  by_contra z
  have a := eq 0
  have dp : D ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 0 2) s.oddD
  simp [not_nonempty_iff_eq_empty.mp z,dp] at a

variable {c : ℕ → ℤ} {S : Finset ℕ} {u v : ℕ}

private theorem small_date (hx : Marks x e) (hu : u ∈ S) (mn : ∀ j ∈ S, u ≤ j)
    (nz : c u≠0) (eq : ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i)
    {n B : ℕ} (lo : u ≤ n) (big : e n ≥ B) (m : (c u).natAbs < 2^B) :
    w (n-u)<date e n+B := by
  by_contra! t
  have dv : (2:ℤ)^(date e n+B) ∣ (D:ℤ)*2^w (n-u) :=
    dvd_mul_of_dvd_right (pow_dvd_pow _ t) _
  rw [←eq,← sum_erase_add _ _ hu] at dv
  have rem : (2:ℤ)^(date e n+B) ∣
      ∑ j ∈ S.erase u, c j*2^date e (n-u+j) := by
    apply dvd_sum
    intro j hj
    obtain ⟨ne,p⟩ := mem_erase.mp hj
    have le : date e n+B ≤ date e (n+1) := by rw [date]; omega
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow
    exact le.trans (hx.inc.monotone (by have := mn j p; omega))
  have a := (dvd_add_right rem).mp dv
  rw [Nat.sub_add_cancel lo,pow_add,mul_comm (c u)] at a
  have b : (2:ℤ)^B ∣ c u := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^date e n≠0)).mp a
  have h : (2:ℕ)^B ∣ (c u).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr b
  exact (not_le.mpr m) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) h)

private theorem big_date (hx : Marks x e) (hv : v ∈ S) (mx : ∀ j ∈ S, j ≤ v)
    (nz : c v≠0) (eq : ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i)
    {n B : ℕ} (lo : v ≤ n+1) (short : w (n+1-v)≤date e n+B) :
    2^e n ≤ D*2^B + ∑ j ∈ S.erase v, (c j).natAbs := by
  let i := n+1-v
  have a := eq i
  rw [← sum_erase_add _ _ hv,show i+v=n+1 from Nat.sub_add_cancel lo] at a
  have large : (2:ℤ)^date e (n+1) ≤ |c v*2^date e (n+1)| := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^date e (n+1))]
    have t : (0:ℤ) < |c v| := abs_pos.mpr nz
    exact le_mul_of_one_le_left (by positivity) (by omega)
  have rem : |∑ j ∈ S.erase v, c j*(2:ℤ)^date e (i+j)| ≤
      (∑ j ∈ S.erase v, |c j|)*2^date e n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    obtain ⟨ne,p⟩ := mem_erase.mp hj
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^date e (i+j))]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply pow_le_pow_right₀ (by norm_num)
    apply hx.inc.monotone
    have := mx j p
    unfold i
    omega
  have top : |(D:ℤ)*2^w i| ≤ (D:ℤ)*2^B*2^date e n := by
    rw [abs_of_nonneg (by positivity),mul_assoc,← pow_add,Nat.add_comm B]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) short) (by positivity)
  have h : (2:ℤ)^date e (n+1) ≤ ((D:ℤ)*2^B+∑ j ∈ S.erase v, |c j|)*2^date e n := by
    have b := eq_sub_of_add_eq' a
    rw [b] at large
    rw [add_mul]
    exact large.trans ((abs_sub _ _).trans (add_le_add top rem))
  rw [date,pow_add,mul_comm] at h
  have z := le_of_mul_le_mul_right h (by positivity : (0:ℤ)<2^date e n)
  rw [← Int.ofNat_le]
  push_cast
  exact z

private theorem support (hx : Marks x e) (un : ¬ Bounded e) (inc : StrictMono w)
    (ne : S.Nonempty) (nz : ∀ j ∈ S, c j≠0)
    (eq : ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i) :
    S.min' ne = S.max' ne := by
  let u := S.min' ne
  let v := S.max' ne
  have hu : u ∈ S := min'_mem _ _
  have hv : v ∈ S := max'_mem _ _
  have mn : ∀ j ∈ S, u ≤ j := fun _ hj => min'_le _ _ hj
  have mx : ∀ j ∈ S, j ≤ v := fun _ hj => le_max' _ _ hj
  by_contra a
  have lt : u<v := lt_of_le_of_ne (mn v hv) a
  let B := (c u).natAbs
  let C := D*2^B + ∑ j ∈ S.erase v, (c j).natAbs
  obtain ⟨n,ln,t⟩ : ∃ n, v≤n ∧ max B C<e n := by
    by_contra! h
    exact un (HLScopeAdaptive.shift_back (i:=v) ⟨max B C,fun i => h _ (by omega)⟩)
  have s := small_date hx hu mn (nz u hu) eq (n:=n) (B:=B)
    (by omega) (by omega) Nat.lt_two_pow_self
  have le := inc.monotone (show n+1-v≤n-u by omega)
  have r : 2^e n ≤ C := big_date hx hv mx (nz v hv) eq (by omega) (le.trans s.le)
  have := Nat.lt_two_pow_self (n:=e n)
  omega

theorem monomial (s : Schedule x e p q d D w) (un : ¬ Bounded e) :
    ∃ j, (fun i => w (i+1)-w i) = (fun i => e (j+i)) := by
  obtain ⟨c,S,ne,nz,eq⟩ := representation s
  let j := S.min' ne
  have h := support s.marks un s.inc ne nz eq
  have one : S={j} := by
    ext i
    rw [mem_singleton]
    constructor
    · intro p
      have a := min'_le _ i p
      have b := le_max' _ i p
      unfold j
      omega
    rintro rfl
    exact min'_mem _ _
  rw [one] at eq
  simp only [sum_singleton] at eq
  have dp : D≠0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 0 2) s.oddD
  refine ⟨j,?_⟩
  funext i
  have v := eq (i+1)
  rw [show i+1+j=i+j+1 by omega,date,pow_add,← mul_assoc,eq i,mul_assoc] at v
  have t := mul_left_cancel₀ (by exact_mod_cast dp : (D:ℤ)≠0) v
  rw [← pow_add] at t
  have a := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective t
  rw [Nat.add_comm j i]
  omega

/-- Every shift-closed property is an admissible extra test when
automatically granted on bounded inputs. -/
def test (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n))) : Test where
  holds := fun e => Bounded e ∨ P e
  tail := by
    rintro e (⟨B,b⟩|p) i
    · exact Or.inl ⟨B,fun n => b (i+n)⟩
    exact Or.inr (tail p i)
  signed := by
    intro x e p q d D w s h
    by_cases b : Bounded e
    · exact Or.inl (output_bounded s b)
    obtain ⟨j,r⟩ := monomial s b
    rw [r]
    exact Or.inr (tail (h.resolve_left b) j)

theorem stable (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n)))
    (pre : ∀ {e}, P e → ∀ j, P (cons j e)) : Prefix (test P tail) := by
  rintro e (b|p) j
  · exact Or.inl (HLScopeAdaptive.bounded_cons b j)
  exact Or.inr (pre p j)

theorem accepts (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n))) :
    HLPrimePacket.Accepts (test P tail) := by
  apply HLPrimePacket.of_shape
  intro y f b _ _ s
  left
  refine ⟨3,?_⟩
  intro i
  rcases Nat.even_or_odd i with ⟨n,h⟩|⟨n,h⟩
  · rw [show i=2*n by omega,s.first]
    decide
  rw [show i=2*n+1 by omega,s.second]
  have := s.bit (n+1)
  omega

#print axioms monomial
#print axioms stable
#print axioms accepts

end CollatzConjecture.HLUnboundedGaps
