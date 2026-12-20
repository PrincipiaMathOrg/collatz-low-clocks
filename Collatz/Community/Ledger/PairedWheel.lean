import Collatz.Community.Ledger.PairedDirectTag

/-!
# Contracting B visits with prescribed residues of the index
For a run of n links it suffices to prescribe one class modulo 2^(63+69n).
All terms of the run are successive B tags on the same forward trajectory.
-/

namespace CollatzConjecture.PairedWheel
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

def Chain (n p : ℕ) : Prop :=
  ∃ s : ℕ → ℕ, s 0 = p ∧ ∀ i, i < n → 2^69*s (i+1) = 3^43*s i + 306

private theorem solve (k a b c : ℕ) (h : Odd a) :
    ∃ r : ℕ, a*r+b ≡ c [MOD 2^k] := by
  let f (i : Fin (2^k)) : Fin (2^k) :=
    ⟨(a*i.val+b) % 2^k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have inj : Function.Injective f := by
    intro i j ij
    have e : Nat.ModEq (2^k) (a*i.val+b) (a*j.val+b) := congrArg Fin.val ij
    exact Fin.ext (((Nat.ModEq.add_right_cancel' b e).cancel_left_of_coprime
      ((Nat.coprime_two_left.mpr h).pow_left k)).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i,e⟩ := (Finite.injective_iff_surjective.mp inj) ⟨c%2^k,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  exact ⟨i.val,congrArg Fin.val e⟩

private theorem seed (n : ℕ) :
    ∃ r : ℕ, ∀ p, p ≡ r [MOD 2^(69*n)] → Chain n p := by
  induction n with
  | zero => exact ⟨0,fun p _ => ⟨fun _ => p,rfl,by simp⟩⟩
  | succ n ih =>
    obtain ⟨d,f⟩ := ih
    obtain ⟨r,h⟩ := solve (69*(n+1)) (3^43) 306 (2^69*d) (by decide)
    refine ⟨r,fun p k => ?_⟩
    have g := ((k.mul_left (3^43)).add_right 306).trans h
    rw [Nat.mul_succ, Nat.add_comm, pow_add] at g
    have t := g.of_dvd (Nat.dvd_mul_right (2^69) (2^(69*n)))
    obtain ⟨q,u⟩ := Nat.modEq_zero_iff_dvd.mp
      (t.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)))
    rw [u] at g
    obtain ⟨s,z,e⟩ := f q (Nat.ModEq.mul_left_cancel' (by decide) g)
    refine ⟨fun i => Nat.casesOn i p s,rfl,?_⟩
    rintro (_|i) hi
    · exact (congrArg (2^69*·) z).trans u.symm
    · exact e i (Nat.lt_of_succ_lt_succ hi)

def width (n : ℕ) := 63+69*n

theorem cylinder (n : ℕ) :
    ∃ h, h < 2^(width n) ∧ ∀ x, x % 2^(width n) = h →
      ∃ p : ℕ, 0 < p ∧ x = 2^63*p-5 ∧ Chain n p := by
  obtain ⟨r,f⟩ := seed n
  obtain ⟨d,g⟩ := solve (width n) 1 5 (2^63*r) (by decide)
  rw [one_mul] at g
  refine ⟨d % 2^(width n),Nat.mod_lt _ (Nat.two_pow_pos _),fun x eq => ?_⟩
  have k : Nat.ModEq (2^(width n)) x d := eq
  have t := (k.add_right 5).trans g
  rw [width,pow_add] at t
  have l := t.of_dvd (Nat.dvd_mul_right (2^63) (2^(69*n)))
  obtain ⟨p,e⟩ := Nat.modEq_zero_iff_dvd.mp
    (l.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)))
  rw [e] at t
  exact ⟨p,by clear t l;omega,by clear t l;omega,f p (Nat.ModEq.mul_left_cancel' (by decide) t)⟩

#print axioms cylinder
end CollatzConjecture.PairedWheel

namespace CollatzConjecture.PairedWheel

private theorem after_63 {p : ℕ} (hp : 0 < p) :
    shortcutStep^[63] (2^63*p-5) = 3^42*p-5 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.mul_succ,show 2^63*u+2^63-5=2^63-5+2^63*u by omega,
    shortcutIterate_add_pow,
    show shortcutStep^[63] (2^63-5) = 3^42-5 by decide +kernel,
    show shortcutSlope 63 (2^63-5) = 3^42 by decide +kernel,Nat.mul_succ]
  omega

private theorem odd_step (x y : ℕ) (h : 3*x+1 = 2*y) : shortcutStep x = y := by
  unfold shortcutStep
  simp only [Nat.even_iff]
  split <;> omega

theorem link {p r : ℕ} (hp : 0 < p) (e : 2^69*r = 3^43*p + 306) :
    0 < r ∧ r < p ∧ shortcutStep^[69] (2^63*p-5) = 2^63*r-5 := by
  have pos : 0 < r := by
    apply Nat.pos_of_mul_pos_left (a:=2^69)
    rw [e]
    exact Nat.add_pos_right _ (by decide)
  have lt : r < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^69)
    rw [e]
    clear e
    omega
  refine ⟨pos,lt,?_⟩
  have step : shortcutStep (3^42*p-5) = 2^5*(2^63*r-5) := by
    apply odd_step
    have a : 3*(3^42*p-5)+1+320 = 3^43*p+306 := by clear e; omega
    have b : 2*(2^5*(2^63*r-5))+320 = 2^69*r := by clear e; omega
    exact Nat.add_right_cancel (a.trans (e.symm.trans b.symm))
  rw [show 69 = 5 + (1 + 63) by decide, Function.iterate_add_apply,
    Function.iterate_add_apply,after_63 hp,Function.iterate_one,step,
    shortcutIterate_two_pow_mul]

#print axioms link
end CollatzConjecture.PairedWheel

/-!
# A full cycle on the quinary return residues

Multiplication by 2^69 - 3^43 and translation by -306 convert the
affine recurrence to a multiplicative one modulo 5^(a+1). The multiplier
difference has exactly one factor of 5, and each fifth power adds one.
-/
namespace CollatzConjecture.PairedWheel
open Finset
local notation "A" => ((2:ℕ)^69)
local notation "B" => ((3:ℕ)^43)

private theorem fifth (t y : ℕ) :
    ∃ z : ℕ, (5*t+y)^5 = 25*t*(y^4+5*z)+y^5 := by
  exact ⟨2*y^3*t+10*y^2*t^2+25*y*t^3+25*t^4,by ring⟩

private theorem lifted (a : ℕ) :
    ∃ w : ℕ, A^(5^a) = 5^(a+1)*w+B^(5^a) ∧ Nat.Coprime 5 w := by
  induction a with
  | zero => exact ⟨(A-B)/5,by decide +kernel,by decide +kernel⟩
  | succ a ih =>
    obtain ⟨w,e,c⟩ := ih
    obtain ⟨z,r⟩ := fifth (5^a*w) (B^(5^a))
    refine ⟨w*((B^(5^a))^4+5*z),?_,c.mul_right ?_⟩
    · rw [pow_succ 5 a,pow_mul,pow_mul,e,pow_succ' 5 a,Nat.mul_assoc 5,r,
        pow_succ' 5 (a+1),pow_succ' 5 a]
      ring
    exact ((Nat.coprime_add_mul_left_left _ _ _).mpr
      (((show Nat.Coprime 5 B by decide +kernel).pow_right _).pow_right _).symm).symm

private theorem sum_mod {m z : ℕ} {f : ℕ → ℕ} (s : Finset ℕ)
    (e : ∀ i ∈ s, f i ≡ z [MOD m]) : (∑ i ∈ s, f i) ≡ s.card*z [MOD m] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s h ih =>
    rw [sum_insert h,card_insert_of_notMem h,Nat.succ_mul,Nat.add_comm (s.card*z)]
    exact (e a (mem_insert_self _ _)).add (ih fun i hi => e i (mem_insert_of_mem hi))

private theorem order {a d : ℕ} (e : A^d ≡ B^d [MOD 5^(a+1)]) : 5^a ∣ d := by
  induction a generalizing d with
  | zero => simp
  | succ a ih =>
    obtain ⟨m,rfl⟩ := ih (e.of_dvd (pow_dvd_pow 5 (by omega)))
    rw [pow_succ 5 a]
    apply Nat.mul_dvd_mul (dvd_refl _)
    obtain ⟨w,eq,c⟩ := lifted a
    let t := 5^(a+1)*w
    let y := B^(5^a)
    let f := fun i : ℕ => (t+y)^i*y^(m-1-i)
    have h : (∑ i ∈ range m, f i)*t + y^m ≡ 0 + y^m [MOD 5^(a+1+1)] := by
      unfold f
      rw [geom_sum₂_mul_add,zero_add]
      rw [pow_mul,pow_mul,eq] at e
      exact e
    have v := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (y^m) h)
    unfold t at v
    rw [pow_succ 5 (a+1),Nat.mul_left_comm] at v
    have r := c.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left (by positivity) v)
    have g : t+y ≡ y [MOD 5] := by
      unfold t
      rw [pow_succ' 5 a,Nat.mul_assoc]
      exact Nat.mul_add_mod _ _ _
    have q : (∑ i ∈ range m, f i) ≡ m*y^(m-1) [MOD 5] := by
      suffices (∑ i ∈ range m, f i) ≡ (range m).card*y^(m-1) [MOD 5] by
        simpa only [card_range] using this
      apply sum_mod
      intro i hi
      have p := mem_range.mp hi
      unfold f
      exact ((g.pow i).mul_right (y^(m-1-i))).trans
        (by rw [←pow_add,show i+(m-1-i)=m-1 by omega])
    have b : Nat.Coprime 5 y := (show Nat.Coprime 5 B by decide +kernel).pow_right _
    exact (b.pow_right _).dvd_of_dvd_mul_right ((q.dvd_iff (dvd_refl _)).mp r)

private def shift (a x : ℕ) := (A-B)*x+(5^(a+1)-1)*306

private theorem shift_step (a : ℕ) {x y : ℕ} (e : A*y=B*x+306) :
    A*shift a y ≡ B*shift a x [MOD 5^(a+1)] := by
  have u : 5^(a+1)-1+1=5^(a+1) := Nat.sub_add_cancel (show 0 < 5^(a+1) by positivity)
  have d : A = (A-B)+B := by decide +kernel
  have q : A*shift a y = B*shift a x + 5^(a+1)*((A-B)*306) := by
    unfold shift
    calc
      _ = (A-B)*(A*y)+A*((5^(a+1)-1)*306) := by ring
      _ = (A-B)*(B*x+306)+((A-B)+B)*((5^(a+1)-1)*306) := by rw [e,←d]
      _ = B*((A-B)*x+(5^(a+1)-1)*306)+(5^(a+1)-1+1)*((A-B)*306) := by ring
      _ = _ := by rw [u]
  rw [q]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem shift_unit (a x : ℕ) : Nat.Coprime 5 (shift a x) := by
  unfold shift
  rw [Nat.add_comm,show A-B=5*((A-B)/5) by decide +kernel,Nat.mul_assoc 5,
      Nat.coprime_add_mul_left_right]
  have g : 5 ∣ 5^(a+1) := dvd_pow_self _ (by omega)
  have n : 1 ≤ 5^(a+1) := Nat.pow_pos (by decide)
  have c : Nat.Coprime (5^(a+1)) (5^(a+1)-1) := (Nat.coprime_self_sub_right n).mpr
    (Nat.coprime_one_right _)
  exact (c.of_dvd_left g).mul_right (by decide)

private theorem shift_eq {a x y : ℕ} (e : x ≡ y [MOD 5^a]) :
    shift a x ≡ shift a y [MOD 5^(a+1)] := by
  unfold shift
  rw [pow_succ' 5 a,show A-B=5*((A-B)/5) by decide +kernel,
    Nat.mul_assoc 5,Nat.mul_assoc 5]
  exact ((e.mul_left _).mul_left' 5).add_right _

private theorem no_repeat {a : ℕ} (p : ℕ → ℕ)
    (e : ∀ i, i+1 < 5^a → A * p (i+1) = B * p i + 306)
    {i j : ℕ} (l : i ≤ j) (h : j < 5^a) (v : p i ≡ p j [MOD 5^a]) : i=j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  have orbit : ∀ n, i+n < 5^a →
      A^n*shift a (p (i+n)) ≡ B^n*shift a (p i) [MOD 5^(a+1)] := by
    intro n
    induction n with
    | zero => intro; exact Nat.ModEq.refl _
    | succ n ih =>
      intro w
      have g := (shift_step a (e (i+n) w)).mul_left (A^n)
      rw [←Nat.mul_assoc,←pow_succ,Nat.mul_left_comm (A^n)] at g
      rw [pow_succ' B n,Nat.mul_assoc]
      exact g.trans ((ih (by omega)).mul_left B)
  have t := ((shift_eq v).mul_left (A^d)).trans (orbit d h)
  rw [Nat.mul_comm (A^d),Nat.mul_comm (B^d)] at t
  have r := order (Nat.ModEq.cancel_left_of_coprime ((shift_unit a (p i)).pow_left _) t)
  by_contra ne
  have := Nat.le_of_dvd (by omega : 0<d) r
  omega

/-- A legal run of length 5^a visits every residue modulo 5^a exactly once. -/
theorem cycle (a : ℕ) (p : ℕ → ℕ)
    (e : ∀ i, i+1 < 5^a → 2^69 * p (i+1) = 3^43 * p i + 306)
    (b : ℕ) : ∃ i, i < 5^a ∧ p i % 5^a = b % 5^a := by
  have h : 0 < 5^a := by positivity
  let f : Fin (5^a) → Fin (5^a) := fun i => ⟨p i % 5^a,Nat.mod_lt _ h⟩
  have inj : Function.Injective f := by
    intro i j z
    have v : p i ≡ p j [MOD 5^a] := congrArg Fin.val z
    apply Fin.ext
    rcases Nat.le_total i.val j.val with l|l
    · exact no_repeat p e l j.isLt v
    exact (no_repeat p e l i.isLt v.symm).symm
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp inj) ⟨b % 5^a,Nat.mod_lt _ h⟩
  exact ⟨i,i.isLt,congrArg Fin.val hi⟩

end CollatzConjecture.PairedWheel
namespace CollatzConjecture.PairedWheel
open Finset Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 45000

theorem visits {x n p : ℕ} (hp : 0 < p) (init : x = 2^63*p-5)
    (run : Chain n p) : ∃ s : ℕ → ℕ,
      (∀ i, i < n → 2^69*s (i+1) = 3^43*s i + 306) ∧
      (∀ i, i ≤ n → 0 < s i ∧ s i ≤ p ∧ shortcutStep^[69*i] x = 2^63*s i-5) := by
  obtain ⟨s,z,e⟩ := run
  refine ⟨s,e,?_⟩
  intro i u
  induction i with
  | zero => simpa only [Nat.mul_zero,Function.iterate_zero_apply,z] using
      (show 0 < p ∧ p ≤ p ∧ x = 2^63*p-5 from ⟨hp,le_rfl,init⟩)
  | succ i ih =>
    obtain ⟨q,d,h⟩ := ih (Nat.le_of_succ_le u)
    obtain ⟨pos,l,w⟩ := link q (e i u)
    refine ⟨pos,l.le.trans d,?_⟩
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply,h,w]

def widthAt (a : ℕ) := width (5^a-1)

def Tour (a m x : ℕ) : Prop :=
  ∃ j, 63*m ≤ j ∧ ∀ b, ∃ i p, i < 5^a ∧ j+69*i < 126*m ∧
    0 < p ∧ p % 5^a = b % 5^a ∧ shortcutStep^[j+69*i] x = 2^63*p-5 ∧
    2^(3*m)*(2^63*p-5) ≤ x+2^(126*m)

theorem paid {a m x q : ℕ} (t : Tour a m x)
    (margin : x + 2^(126*m) < 2^(3*m)*(2^63*q-5)) (b : ℕ) :
    ∃ k p, 63*m ≤ k ∧ k < 126*m ∧ 0 < p ∧ p < q ∧
      p % 5^a = b % 5^a ∧ shortcutStep^[k] x = 2^63*p-5 := by
  obtain ⟨j,start,f⟩ := t
  obtain ⟨i,p,_,h,z,d,l,e⟩ := f b
  have k := Nat.lt_of_mul_lt_mul_left (e.trans_lt margin)
  exact ⟨_,_,by omega,h,z,by omega,d,l⟩

private theorem rate {s j m : ℕ} (h : 5*s ≤ 3*j) (start : 63*m ≤ j) :
    2^(3*m)*3^s ≤ 2^j := by
  apply (Nat.pow_le_pow_iff_left (show 105 ≠ 0 by decide)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  calc
    _ ≤ 2^(5*j)*3^(63*j) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 2^(5*j)*2^(100*j) := Nat.mul_le_mul_left _ (by
        rw [pow_mul,pow_mul]
        exact Nat.pow_le_pow_left (by decide +kernel) _)
    _ = _ := by rw [← pow_add];congr 1;omega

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

private theorem force {x j a m : ℕ} (low : 5*shortcutOddCount j x ≤ 3*j)
    (start : 63*m ≤ j) (stop : j+widthAt a ≤ 126*m)
    (tag : ∃ p, 0 < p ∧ shortcutStep^[j] x = 2^63*p-5 ∧ Chain (5^a-1) p) :
    Tour a m x := by
  obtain ⟨p,hp,g,t⟩ := tag
  obtain ⟨s,e,f⟩ := visits hp g t
  refine ⟨j,start,fun b => ?_⟩
  obtain ⟨i,h,d⟩ := cycle a s (fun i hi => e i (by omega)) b
  obtain ⟨o,v,w⟩ := f i (by omega)
  unfold widthAt width at stop
  refine ⟨i,s i,h,by omega,o,d,?_,?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply,w]
  have le : 2^63*s i-5 ≤ shortcutStep^[j] x := by rw [g];omega
  apply (Nat.mul_le_mul_left _ le).trans
  apply Nat.le_of_mul_le_mul_left (c:=2^j) _ (Nat.two_pow_pos j)
  rw [Nat.mul_left_comm]
  apply (Nat.mul_le_mul_left _ (envelope j x)).trans
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul (rate low start)
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (show j ≤ 126*m by omega)) _)

/-- Use a final string of N whole trials, leaving the remainder in J. -/
theorem many {c : ℕ} (odd : c%2=1) (b a m N J : ℕ)
    (start : 63*m ≤ J) (fin : J+widthAt a*N = 126*m) :
    ((range (2^(126*m))).filter fun u => ¬Tour a m (c*u+b)).card ≤
      2^J*(2^(widthAt a)-1)^N + 2^(126*m)/2^(J/40) := by
  obtain ⟨r,h,g⟩ := cylinder (5^a-1)
  let L := 126*m
  let U := range (2^L)
  let W := U.filter (fun u => ∀ i, i < N →
      shortcutStep^[J+widthAt a*i] (c*u+b) % 2^(widthAt a) ≠ r)
  let E := U.filter (fun u => ∃ j ∈ range (L+1),
      J ≤ j ∧ 3*j < 5*shortcutOddCount j (c*u+b))
  have w : W.card = 2^J*(2^(widthAt a)-1)^N := by
    unfold W U L
    rw [←fin]
    exact OrbitTagCount.misses _ _ _ _ _ _ (Nat.odd_iff.mpr odd) h
  have e : E.card ≤ 2^L / 2^(J/40) := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm]
    exact PairedEntropy.affine_rare_max odd b J L
  have sub : (U.filter fun u => ¬Tour a m (c*u+b)) ⊆ W ∪ E := by
    intro u hu
    obtain ⟨o,t⟩ := mem_filter.mp hu
    apply mem_union.mpr
    by_cases f : u ∈ E
    · exact .inr f
    left
    refine mem_filter.mpr ⟨o,fun i v z => ?_⟩
    have iv := Nat.mul_le_mul_left (widthAt a) (show i+1 ≤ N from v)
    rw [Nat.mul_succ] at iv
    apply t
    apply force _ (by omega) (by omega) (g _ z)
    by_contra! hi
    apply f
    unfold E
    simp only [mem_filter]
    exact ⟨o,J+widthAt a*i,mem_range.mpr (by unfold L;omega),by omega,hi⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add w.le e))

#print axioms cycle
#print axioms visits
#print axioms many
#print axioms paid
end CollatzConjecture.PairedWheel
namespace CollatzConjecture.PairedWheel
set_option maxHeartbeats 2200000

private theorem geometric {n p : ℕ} (s : ℕ → ℕ) (z : s 0 = p)
    (e : ∀ i, i < n → 2^69*s (i+1) = 3^43*s i + 306)
    (h : ∀ i, i ≤ n → 0 < s i) (i : ℕ) (hi : i ≤ n) :
    (2^69)^i*s i ≤ (3^43+306)^i*p := by
  induction i with
  | zero => simp [z]
  | succ i ih =>
    have step : 2^69*s (i+1) ≤ (3^43+306)*s i := by
      rw [e i hi, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (h i (Nat.le_of_succ_le hi))) _
    rw [pow_succ (2^69) i,Nat.mul_assoc,pow_succ' (3^43+306) i,Nat.mul_assoc (3^43+306)]
    apply (Nat.mul_le_mul_left _ step).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (ih (Nat.le_of_succ_le hi))

/-- A sequence of 28 links certifies D at the initial price. A component
    minimum cannot be paying this much for a run this long. -/
theorem descent {p : ℕ} (hp : 0 < p) (t : Chain 28 p) :
    shortcutStep^[69*28] (2^63*p-5) < 2^40*p := by
  obtain ⟨s,e,f⟩ := visits hp rfl t
  have z : s 0 = p := by
    obtain ⟨pos,_,g⟩ := f 0 (by decide)
    rw [Nat.mul_zero,Function.iterate_zero_apply] at g
    omega
  have h := geometric s z e (fun i k => (f i k).1) 28 le_rfl
  have a : 2^23*s 28 < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=(2^69)^28)
    rw [Nat.mul_left_comm]
    apply (Nat.mul_le_mul_left _ h).trans_lt
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) hp
  rw [(f 28 le_rfl).2.2]
  clear h
  omega

#print axioms descent
end CollatzConjecture.PairedWheel

/-!
# Exact ordinary meetings inside the 69-step wheel

The prescribed return with its sole additional odd step at position
zero forces p=10 mod 128. At the two endpoints with that very index
the subsequent shortcut clocks meet unconditionally. Positions one
and five have analogous meetings three steps later.
-/
namespace CollatzConjecture.PairedWheel
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
set_option maxHeartbeats 2000000

private theorem residue {p r c a k : ℕ}
    (e : 2^69*r=3^43*p+c) (lk : k≤69) (la : a<2^k)
    (seed : (3^43*a+c)%2^k=0) : p%2^k=a := by
  have d : 2^k ∣ 3^43*p+c := by
    rw [←e]
    exact (Nat.pow_dvd_pow 2 lk).trans (Nat.dvd_mul_right _ _)
  have h : 3^43*p+c ≡ 3^43*a+c [MOD 2^k] := (Nat.mod_eq_zero_of_dvd d).trans seed.symm
  have eq : p ≡ a [MOD 2^k] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow k 43 (by decide : Nat.Coprime 2 3))
      (Nat.ModEq.add_right_cancel' c h)
  exact Eq.trans eq (Nat.mod_eq_of_lt la)

private theorem extend_pair {p a k : ℕ} (pa : 0<a) (res : p%2^k=a)
    (meet : T^[40+k] (2^40*a-1)=T^[63+k] (2^63*a-5))
    (slope : S (40+k) (2^40*a-1)=S (63+k) (2^63*a-5)) :
    T^[40+k] (2^40*p-1)=T^[63+k] (2^63*p-5) := by
  let u := p/2^k
  have h : p=a+2^k*u := by rw [←res]; exact (Nat.mod_add_div p (2^k)).symm
  have g : 2^40*p-1=2^40*a-1+2^(40+k)*u := by
    rw [h,Nat.mul_add,pow_add,Nat.mul_assoc]; omega
  have f : 2^63*p-5=2^63*a-5+2^(63+k)*u := by
    rw [h,Nat.mul_add,pow_add,Nat.mul_assoc]; omega
  rw [g,f,shortcutIterate_add_pow,shortcutIterate_add_pow,meet,slope]

theorem pair_10 {p : ℕ} (h : p%128=10) :
    T^[47] (2^40*p-1)=T^[70] (2^63*p-5) :=
  extend_pair (k:=7) (a:=10) (by decide) h (by decide +kernel) (by decide +kernel)

theorem short {p r : ℕ} (e : 2^69*r = 3^43*p+306) :
    shortcutStep^[47] (2^40*p-1)=shortcutStep^[70] (2^63*p-5) :=
  pair_10 (residue (a:=10) (k:=7) e (by decide) (by decide) (by decide))

theorem short_307 {p r : ℕ} (e : 2^69*r = 3^43*p+307) :
    T^[50] (2^40*p-1)=T^[73] (2^63*p-5) :=
  extend_pair (k:=10) (a:=87) (by decide)
    (residue e (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

theorem short_337 {p r : ℕ} (e : 2^69*r = 3^43*p+337) :
    T^[50] (2^40*p-1)=T^[73] (2^63*p-5) :=
  extend_pair (k:=10) (a:=349) (by decide)
    (residue e (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

#print axioms pair_10
#print axioms short
#print axioms short_307
#print axioms short_337
end CollatzConjecture.PairedWheel

namespace CollatzConjecture.PairedWheel
/-- Even one such link supplies a smaller positive member at the H price. -/
theorem cheaper {p n : ℕ} (hp : 0 < p) (pos : 0 < n) (t : Chain n p) :
    ∃ y, 0 < y ∧ y < 2^40*p ∧ shortcutStep^[47] y = shortcutStep^[70] (2^63*p-5) := by
  obtain ⟨s,z,e⟩ := t
  have h := short (e 0 pos)
  rw [z] at h
  exact ⟨_,by omega,by omega,h⟩

theorem floor_exclusion {p m : ℕ} (hp : 0 < p)
    (minimum : ∀ y, 0 < y → shortcutStep^[47] y = shortcutStep^[70] (2^63*p-5) → m ≤ y)
    (price : 2^40*p ≤ m) : ¬Chain 1 p := by
  intro t
  obtain ⟨y,v,l,e⟩ := cheaper hp (by decide) t
  exact (l.trans_le price).not_ge (minimum y v e)

#print axioms cheaper
#print axioms floor_exclusion
end CollatzConjecture.PairedWheel

/-!
# Mixed six-bit returns

The additional odd letter after the initial 63 letters may occupy
any of six positions. Even allowing this freedom, eight consecutive
such returns imply a cheaper positive representative.
-/
namespace CollatzConjecture.PairedWheel
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def Offset (c : ℕ) := c=306 ∨ c=307 ∨ c=309 ∨ c=313 ∨ c=321 ∨ c=337

private theorem raise_pair {p a k h : ℕ} (pa : 0<a) (res : p%2^k=a)
    (meet : T^[h+k] (2^h*a-1)=T^[63+k] (2^63*a-5))
    (slope : S (h+k) (2^h*a-1)=S (63+k) (2^63*a-5)) :
    T^[h+k] (2^h*p-1)=T^[63+k] (2^63*p-5) := by
  let u := p/2^k
  have z : p=a+2^k*u := by rw [←res]; exact (Nat.mod_add_div p (2^k)).symm
  have low := Nat.mul_pos (Nat.two_pow_pos h) pa
  have g : 2^h*p-1=2^h*a-1+2^(h+k)*u := by
    rw [z,Nat.mul_add,pow_add,Nat.mul_assoc]; omega
  have f : 2^63*p-5=2^63*a-5+2^(63+k)*u := by
    rw [z,Nat.mul_add,pow_add,Nat.mul_assoc]; omega
  rw [g,f,shortcutIterate_add_pow,shortcutIterate_add_pow,meet,slope]

theorem short_309 {p r : ℕ} (e : 2^69*r=3^43*p+309) :
    T^[48] (2^41*p-1)=T^[70] (2^63*p-5) :=
  raise_pair (h:=41) (a:=113) (k:=7) (by decide)
    (residue e (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

theorem short_321 {p r : ℕ} (e : 2^69*r=3^43*p+321) :
    T^[46] (2^41*p-1)=T^[68] (2^63*p-5) :=
  raise_pair (h:=41) (a:=13) (k:=5) (by decide)
    (residue e (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

theorem double_313 {p r t : ℕ} (e : 2^69*r=3^43*p+313) (f : 2^69*t=3^43*r+313) :
    T^[120] (2^45*p-1)=T^[138] (2^63*p-5) := by
  let a := 21245810396315708002853
  have g : 2^138*t=3^86*p+(3^43+2^69)*313 := by
    rw [show (138:ℕ)=69+69 by decide,pow_add,Nat.mul_assoc,f,Nat.mul_add,
      Nat.mul_left_comm (2^69),e,show (86:ℕ)=43+43 by decide,pow_add]
    ring
  let c := (3^43+2^69)*313
  have d : 2^75 ∣ 3^86*p+c := by
    unfold c
    rw [←g]
    exact (Nat.pow_dvd_pow 2 (by decide : 75≤138)).trans (Nat.dvd_mul_right _ _)
  have h : 3^86*p+c ≡ 3^86*a+c [MOD 2^75] :=
    (Nat.mod_eq_zero_of_dvd d).trans (by unfold a c; decide +kernel)
  have eq : p ≡ a [MOD 2^75] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow 75 86 (by decide : Nat.Coprime 2 3))
      (Nat.ModEq.add_right_cancel' c h)
  have z : p%2^75=a := Eq.trans eq (Nat.mod_eq_of_lt (by unfold a; decide))
  exact raise_pair (h:=45) (k:=75) (a:=21245810396315708002853)
    (by decide) z (by decide +kernel) (by decide +kernel)

private theorem seed_link {p r c a : ℕ} (pa : 0<a)
    (e : 2^69*r=3^43*p+c) (res : p%2^6=a)
    (t : 64*(T^[69] (2^63*a-5)+5)=3^43*a+c)
    (s : S 69 (2^63*a-5)=3^43) :
    T^[69] (2^63*p-5)=2^63*r-5 := by
  let u := p/2^6
  have h : p=a+2^6*u := by rw [←res]; exact (Nat.mod_add_div p (2^6)).symm
  have eg : 2^63*p-5=2^63*a-5+2^69*u := by
    rw [h,Nat.mul_add,show (69:ℕ)=63+6 by decide,pow_add,Nat.mul_assoc]
    omega
  rw [eg,shortcutIterate_add_pow,s]
  have hh : 64*(T^[69] (2^63*a-5)+3^43*u+5)=64*(2^63*r) := by
    calc
      _ = 64*(T^[69] (2^63*a-5)+5)+64*(3^43*u) := by ring
      _ = _ := by rw [t,←Nat.mul_assoc 64 (2^63),show 64*2^63=2^69 by decide,e,h]; ring
  exact (Nat.eq_sub_of_add_eq (Nat.eq_of_mul_eq_mul_left (by decide : 0<64) hh))

theorem mixed_link {p r c : ℕ} (hc : Offset c) (e : 2^69*r=3^43*p+c) :
    T^[69] (2^63*p-5)=2^63*r-5 := by
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed_link (a:=10) (by decide) e (residue e (by decide) (by decide) (by decide))
      (by decide +kernel) (by decide +kernel)
  · exact seed_link (a:=23) (by decide) e (residue e (by decide) (by decide) (by decide))
      (by decide +kernel) (by decide +kernel)
  · exact seed_link (a:=49) (by decide) e (residue e (by decide) (by decide) (by decide))
      (by decide +kernel) (by decide +kernel)
  · exact seed_link (a:=37) (by decide) e (residue e (by decide) (by decide) (by decide))
      (by decide +kernel) (by decide +kernel)
  · exact seed_link (a:=13) (by decide) e (residue e (by decide) (by decide) (by decide))
      (by decide +kernel) (by decide +kernel)
  · exact seed_link (a:=29) (by decide) e (residue e (by decide) (by decide) (by decide))
      (by decide +kernel) (by decide +kernel)

private theorem unless_313 {p r c : ℕ} (hp : 0<p)
    (hc : Offset c) (e : 2^69*r=3^43*p+c) (nc : c≠313) :
    ∃ x i j, 0<x ∧ x<2^41*p ∧ T^[i] x=T^[j] (2^63*p-5) := by
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,by clear e; omega,by clear e; omega,short e⟩
  · exact ⟨_,_,_,by clear e; omega,by clear e; omega,short_307 e⟩
  · exact ⟨_,_,_,by clear e; omega,by clear e; omega,short_309 e⟩
  · exact (nc rfl).elim
  · exact ⟨_,_,_,by clear e; omega,by clear e; omega,short_321 e⟩
  exact ⟨_,_,_,by clear e; omega,by clear e; omega,short_337 e⟩

/-- In a mixed run of length eight the first B index already buys
    a cheaper positive member of the ordinary shortcut component. -/
theorem mixed_eight (s c : ℕ → ℕ)
    (step : ∀ i, i < 8 → 0 < s i ∧ Offset (c i) ∧ 2^69*s (i+1)=3^43*s i+c i) :
    ∃ x i j, 0<x ∧ x<2^40*s 0 ∧ T^[i] x=T^[j] (2^63*s 0-5) := by
  have low (i : ℕ) (h : i < 8) : 25*s (i+1) ≤ 14*s i := by
    obtain ⟨a,b,e⟩ := step i h
    have l : c i ≤ 337 := by rcases b with k|k|k|k|k|k <;> rw [k] <;> decide
    have l' : 2^69*s (i+1) ≤ (3^43+337)*s i := by
      rw [e,Nat.add_mul]
      exact Nat.add_le_add_left (l.trans (Nat.le_mul_of_pos_right _ a)) _
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ)^69)
    rw [Nat.mul_left_comm,← Nat.mul_assoc (2^69)]
    apply (Nat.mul_le_mul_left _ l').trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have price (i : ℕ) (b : i ≤ 8) : 25^i*s i ≤ 14^i*s 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ 25 i,Nat.mul_assoc,pow_succ' 14 i,Nat.mul_assoc 14]
      apply (Nat.mul_le_mul_left _ (low i b)).trans
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (ih (Nat.le_of_succ_le b))
  have cheap : 32*s 6 ≤ s 0 := by
    have g := price 6 (by decide)
    omega
  have trace (i : ℕ) (b : i ≤ 8) : T^[69*i] (2^63*s 0-5)=2^63*s i-5 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨_,h,e⟩ := step i b
      rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,ih (by omega),mixed_link h e]
  by_cases nc : c 6 ≠ 313 ∨ c 7 ≠ 313
  · obtain ⟨k,l,n,r⟩ : ∃ k : ℕ, k<8 ∧ c k≠313 ∧ 32*s k ≤ s 0 := by
      rcases nc with a | a
      · exact ⟨6,by decide,a,cheap⟩
      have : 25*s 7 ≤ 14*s 6 := low 6 (by decide)
      exact ⟨7,by decide,a,by omega⟩
    obtain ⟨p,h,e⟩ := step k l
    obtain ⟨x,i,j,u,v,w⟩ := unless_313 p h e n
    exact ⟨x,i,j+69*k,u,by clear e; omega,by rw [Function.iterate_add_apply,trace k l.le,w]⟩
  push Not at nc
  obtain ⟨p,_,e⟩ := step 6 (by decide)
  have f := (step 7 (by decide)).2.2
  rw [nc.1] at e
  rw [nc.2] at f
  exact ⟨2^45*s 6-1,120,138+69*6,by clear e f; omega,by clear e f; omega,by
    rw [Function.iterate_add_apply,trace 6 (by decide),double_313 e f]⟩

#print axioms short_309
#print axioms short_321
#print axioms double_313
#print axioms mixed_link
#print axioms mixed_eight
end CollatzConjecture.PairedWheel
