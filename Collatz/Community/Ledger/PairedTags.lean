import Collatz.Community.Ledger.PairedSparse

/-!
# Uniform dyadic residue covers for the simultaneous H and J failures

All positive lifts outside the exceptional residues work at the exact
prices. An application is to every shifted exponential sequence u*3^j+b,
even over arbitrarily translated intervals of exponents.
-/
namespace CollatzConjecture.PairedTags
open Finset PairedSparse PairedGapTransfer PairedOrbitCover

set_option maxHeartbeats 3500000
set_option maxRecDepth 65000

private theorem envelope (k x : ℕ) :
    2^k*shortcutStep^[k] x ≤ 3^shortcutOddCount k x*(x+2^k) := by
  induction k generalizing x with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutOddCount,pow_add]
    apply (Nat.mul_le_mul_left _ (ih _)).trans
    rw [Nat.mul_left_comm,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.two_pow_pos k
    unfold shortcutStep
    split <;> simp only [pow_zero,pow_one] <;> omega

private theorem bad_iff {n X : ℕ} :
    n ∈ bad X ↔ n<X ∧ 0<n ∧ ¬Good n := by
  classical
  simp [bad]

def Paid (n : ℕ) := Hit (C n) (threshold n) ∧
  ∀ k : ℕ, Hit (2^k*n) ((2^k*n)/2^40+1)

private theorem halves (k n : ℕ) : shortcutStep^[k] (2^k*n) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutStep,
      ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide),ih]

private theorem raise {n k : ℕ} (h : Hit n (n/2^40+1)) :
    Hit (2^k*n) (2^k*n/2^40+1) := by
  have lift {y} : Same n y → Same (2^k*n) y := by
    rintro ⟨a,b,g⟩
    exact ⟨a+k,b,by rw [Function.iterate_add_apply,halves,g]⟩
  rcases h with t|⟨p,u,v,w⟩
  · exact .inl (lift t)
  have h₁ : n ≤ 2^k*n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
  exact .inr ⟨p,u,by omega,lift w⟩

/-- A class-wide B price, used at a large dyadic lift. -/
theorem high {n k : ℕ} (p : 0<n) (big : 4711008351328720 ≤ k) :
    Hit (2^k*n) (2^k*n/2^40+1) := by
  apply PairedShortLift.buy (x:=n) ⟨k,0,halves _ _⟩ p big
  rw [Nat.mul_left_comm]
  omega

private theorem long {x n q s F : ℕ} (big : 4711008351328720 ≤ F)
    (depth : F+69 ≤ s) (lo : 2^(11660*s) ≤ n)
    (pos : 0<x) (hi : x ≤ 2^67*n) (price : n < 2^40*q)
    (low : shortcutOddCount (11660*s) x ≤ 7356*s) : Hit x q := by
  let z := shortcutStep^[11660*s] x
  have h : 3^shortcutOddCount (11660*s) x ≤ 2^(11659*s) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 3) low).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have e : 2^(11660*s)*z ≤ 2^(11659*s) * (2^68*n) :=
    (envelope _ _).trans (Nat.mul_le_mul h (by omega))
  have y : 2^(F+1)*z ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (11659*s+68))
    rw [←Nat.mul_assoc,←pow_add,pow_add 2 (11659*s), Nat.mul_assoc]
    exact (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2)
      (show 11659*s+68+(F+1) ≤ 11660*s by omega))).trans e
  rw [pow_succ,Nat.mul_assoc] at y
  exact PairedShortLift.buy (x:=z) ⟨11660*s,0,rfl⟩
    (shortcutIterate_pos pos _) big (by omega)

def tag (s n : ℕ) := (n-1)%2^(11660*s)+1
noncomputable def blocked (s : ℕ) :=
  bad (2^(11660*s)) ∪ (rare s ∪ (rare s).image (fun x => (x+17)/2^67))

/-- One set of exceptional residues serves all positive lifts, without
    bounding their magnitudes. -/
theorem outside {n s F : ℕ} (big : 4711008351328720 ≤ F) (depth : F+69 ≤ s)
    (p : 0<n) (good : tag s n ∉ blocked s) : Paid n := by
  let k := 11660*s
  let y := tag s n
  let d := (n-1)/2^k
  have h : 0<y := Nat.succ_pos _
  have u : y ≤ 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have r : n=y+2^k*d := by
    have := Nat.mod_add_div (n-1) (2^k)
    unfold y tag d
    unfold k at *
    omega
  have paid : Good n := by
    by_cases l : n<2^k
    · by_contra miss
      have eq : tag s n=n := by unfold tag; rw [Nat.mod_eq_of_lt (by unfold k at l; omega)]; omega
      exact good (mem_union.mpr (.inl (by rw [eq]; exact bad_iff.mpr ⟨l,p,miss⟩)))
    have a : shortcutOddCount k n ≤ 7356*s := by
      rw [r,shortcutOddCount_add_pow]
      apply le_of_not_gt
      intro g
      apply good
      exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_filter.mpr
        ⟨mem_range.mpr (by change y<2^k*2^67; omega),g⟩))))
    have b : shortcutOddCount k (C n) ≤ 7356*s := by
      have eq : C n = C y + 2^k*(2^67*d) := by
        rw [r]
        unfold C
        rw [Nat.mul_add,Nat.mul_left_comm (2^67) (2^k)]
        omega
      rw [eq,shortcutOddCount_add_pow]
      apply le_of_not_gt
      intro g
      have v : C y ∈ rare s :=
        mem_filter.mpr ⟨mem_range.mpr (by change C y<2^k*2^67; unfold C; omega),g⟩
      apply good
      exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image.mpr
        ⟨C y,v,by change (C y+17)/2^67=y; unfold C; omega⟩))))
    have m := Nat.mul_le_mul_right n (band n).1
    exact ⟨long big depth (le_of_not_gt l) p (by omega) (by omega) a,
      long big depth (le_of_not_gt l) (by unfold C; omega) (by unfold C; omega)
        (by unfold threshold; rw [Nat.mul_assoc]; omega) b⟩
  exact ⟨paid.2,fun _ => raise paid.1⟩

theorem size {s F : ℕ} (big : 4711008351328720 ≤ F) (depth : 2*(F+11770) ≤ s) :
    (blocked s).card ≤ 2^(11077*s+71) := by
  have le : 11660*(F+11770) ≤ 11077*s+67 := by omega
  have a := simultaneous big s
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have t := rare_size s
  apply (card_union_le _ _).trans
  have i : ((rare s).image (fun x => (x+17)/2^67)).card ≤ (rare s).card := card_image_le
  have c := card_union_le (rare s) ((rare s).image (fun x => (x+17)/2^67))
  rw [show 11077*s+69=11077*s+67+2 by omega,pow_add] at a
  rw [show 11077*s+71=11077*s+67+4 by omega,pow_add]
  omega

#print axioms high
#print axioms outside
#print axioms size
/-- The full power of two in each nontrivial dyadic return of 3. -/
private theorem tag_period (k : ℕ) :
    ∃ z : ℕ, 3^(2^(k+1))=1+2^(k+3)*z ∧ z%2=1 := by
  induction k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨z,h,o⟩ := ih
    refine ⟨z+2^(k+2)*z*z,?_,?_⟩
    · rw [pow_succ 2 (k+1),pow_mul,h,show k+1+3=k+3+1 by omega,
        pow_succ 2 (k+3),pow_succ 2 (k+2)]
      ring
    rw [pow_succ' 2 (k+1),Nat.mul_assoc,Nat.mul_assoc]
    omega

private theorem tag_full (k : ℕ) : 1 ≡ 3^(2^(k+1)) [MOD 2^(k+3)] := by
  obtain ⟨z,h,_⟩ := tag_period k
  rw [h,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_right _ _

private theorem tag_half (k : ℕ) : ¬1 ≡ 3^(2^k) [MOD 2^(k+3)] := by
  cases k with
  | zero => decide
  | succ k =>
    obtain ⟨z,h,o⟩ := tag_period k
    rw [h,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left,
      show k+1+3=k+3+1 by omega,pow_succ]
    intro t
    have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) t
    omega

private theorem tag_order {k d : ℕ} (h : 1 ≡ 3^d [MOD 2^(k+2)]) : 2^k∣d := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨m,rfl⟩ := ih (h.of_dvd (Nat.pow_dvd_pow 2 (by omega)))
    rw [pow_succ]
    apply Nat.mul_dvd_mul (dvd_refl _)
    by_contra no
    have a : 2^k*m = 2^(k+1)*(m/2)+2^k := by
      rw [pow_succ,Nat.mul_assoc,←Nat.mul_succ]
      congr 1
      omega
    rw [a,pow_add 3,pow_mul 3 (2^(k+1))] at h
    have g := ((tag_full k).pow (m/2)).mul (Nat.ModEq.refl (3^(2^k)))
    rw [one_pow,one_mul] at g
    exact tag_half k (h.trans g.symm)

private theorem tag_le {i j k : ℕ} (p : j<2^k) (l : i≤j)
    (e : 3^i ≡ 3^j [MOD 2^(k+2)]) : i=j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add 3] at e
  have c := Nat.Coprime.pow (k+2) i (by decide : Nat.Coprime 2 3)
  have g : 1 ≡ 3^d [MOD 2^(k+2)] :=
    Nat.ModEq.cancel_left_of_coprime c (by rw [Nat.mul_one]; exact e)
  by_contra n
  have := Nat.le_of_dvd (by omega : 0<d) (tag_order g)
  omega

theorem expo {u a b k i j : ℕ} (odd : u%2=1) (pi : i<2^k) (pj : j<2^k)
    (e : (u*3^(a+i)+b)%2^(k+2)=(u*3^(a+j)+b)%2^(k+2)) : i=j := by
  have h := Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
    (show u*3^(a+i)+b ≡ u*3^(a+j)+b [MOD 2^(k+2)] from e)
  rw [pow_add 3,pow_add 3,←Nat.mul_assoc,←Nat.mul_assoc] at h
  have c : Nat.Coprime 2 u := Nat.coprime_two_left.mpr ⟨u/2,by omega⟩
  have g := Nat.ModEq.cancel_left_of_coprime
    ((c.mul_right ((by decide : Nat.Coprime 2 3).pow_right a)).pow_left (k+2)) h
  rcases Nat.le_total i j with l|l
  · exact tag_le pj l g
  exact (tag_le pi l g.symm).symm

#print axioms expo

private theorem eq_mod {x y s k : ℕ} (h : k+2≤11660*s)
    (p : 0<x) (q : 0<y) (e : tag s x=tag s y) : x%2^(k+2)=y%2^(k+2) := by
  have a : x-1 ≡ y-1 [MOD 2^(11660*s)] := Nat.succ.inj e
  have b := (a.of_dvd (Nat.pow_dvd_pow 2 h)).add_right 1
  rwa [Nat.sub_add_cancel p,Nat.sub_add_cancel q] at b

/-- Uniform over every positive odd seed, additive shift, and translated
    interval of exponents. A success covers *every* dyadic lift for H. -/
theorem powers {u k s F : ℕ} (odd : u%2=1) (big : 4711008351328720 ≤ F)
    (depth : 2*(F+11770) ≤ s) (room : k+2 ≤ 11660*s) (a b : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ 2^(11077*s+71) ∧
      ∀ i, i<2^k → i ∉ E → Paid (u*3^(a+i)+b) := by
  let g := fun i : ℕ => u*3^(a+i)+b
  let f := fun i => tag s (g i)
  let E := (range (2^k)).filter (fun i => f i ∈ blocked s)
  have pos (i) : 0 < g i :=
    (Nat.mul_pos (by omega : 0<u) (pow_pos (by decide : 0<3) (a+i))).trans_le
      (Nat.le_add_right _ b)
  have cut : F+69 ≤ s := by omega
  refine ⟨E,?_,?_⟩
  · have incl : E.image f ⊆ blocked s := by
      intro x r
      obtain ⟨i,w,rfl⟩ := mem_image.mp r
      exact (mem_filter.mp w).2
    have inj : Set.InjOn f E := by
      intro i hi j hj eq
      have p := mem_range.mp (mem_filter.mp hi).1
      have q := mem_range.mp (mem_filter.mp hj).1
      exact expo odd p q (eq_mod room (pos i) (pos j) eq)
    rw [←card_image_iff.mpr inj]
    exact (card_le_card incl).trans (size big depth)
  intro i hi none
  exact outside big cut (pos i) fun d => none (mem_filter.mpr ⟨mem_range.mpr hi,d⟩)

#print axioms powers

/-- In every sufficiently long translated window of exponents there
    is a success for J and for H after every binary lift. -/
theorem planted_test {u s F : ℕ} (odd : u%2=1) (big : 4711008351328720 ≤ F)
    (depth : 2*(F+11770) ≤ s) (a b : ℕ) :
    ∃ i, i<2^(11077*s+72) ∧ Paid (u*3^(a+i)+b) := by
  obtain ⟨E,h,t⟩ := powers odd big depth (k:=11077*s+72) (by omega) a b
  by_contra none
  have sub : range (2^(11077*s+72)) ⊆ E := by
    intro i hi
    by_contra bad
    have g := mem_range.mp hi
    exact none ⟨i,g,t i g bad⟩
  have n := (card_le_card sub).trans h
  rw [card_range] at n
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 11077*s+71<11077*s+72 by omega)).not_ge n

#print axioms planted_test
end CollatzConjecture.PairedTags
