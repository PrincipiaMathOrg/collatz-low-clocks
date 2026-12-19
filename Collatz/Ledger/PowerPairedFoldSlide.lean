import Collatz.Ledger.PowerPairedFiveBand
import Collatz.Ledger.PowerPairedPropagation

/-!
# Descending past the original index after a positive fold

At X = 3^l v the rejected upper endpoint is also rejected at 4^l v.
The first negative-five slide below X may still cost more than m.
The remaining trits of the *new* index pay both inputs separately.
This gives an exclusion at w and simultaneous restrictions at u and c.
-/
namespace CollatzConjecture.PowerPairedPropagation.FoldSlide
open PowerPairedGaps (Data U)
open PowerPairedLists (Earlier Chosen dodge)
open PowerPairedSlide (move climb low triple)
open PowerShortWitness (Missing)
open PowerSixBand (First)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open Row314TowerZero (minus_line)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

variable {P : ℕ → Prop} {s : Data} {m X l i j a v u z b n K L : ℕ}

/-- The two successive slopes bracket the original index. -/
structure Bracket (l i : ℕ) : Prop where
  before : 9^i*3^l ≤ 8^i*4^l
  after : 8^(i+1)*4^l ≤ 9^(i+1)*3^l

theorem bracket_exists (l : ℕ) : ∃ i, i ≤ 3*l ∧ Bracket l i := by
  have q := Nat.pow_le_pow_left (by decide : 8^3*4 ≤ (9:ℕ)^3*3) l
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at q
  have f : 8^(3*l+1)*4^l ≤ 9^(3*l+1)*3^l := by
    rw [pow_succ',pow_succ' 9,mul_assoc,mul_assoc 9]
    omega
  have ex : ∃ n : ℕ, 8^(n+1)*4^l ≤ 9^(n+1)*3^l := ⟨_,f⟩
  refine ⟨Nat.find ex,Nat.find_min' ex f,?_,Nat.find_spec ex⟩
  by_cases h : Nat.find ex = 0
  · simpa [h] using Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 4) l
  have d := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)] at d
  exact le_of_not_ge d

theorem Bracket.interval (g : Bracket l i) (e : 4^l*v+1=9^(i+1)*b) :
    8*(8^i*b) ≤ 3^l*v ∧ 3^l*v < 9*(8^i*b) := by
  have L := Nat.mul_le_mul_right v g.after
  have R := Nat.mul_le_mul_right v g.before
  rw [mul_assoc, mul_assoc (9^(i+1))] at L
  rw [mul_assoc, mul_assoc (8^i)] at R
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=9^(i+1))
    have k : 9^(i+1)*(8*(8^i*b)) = 8^(i+1)*(4^l*v+1) := by
      rw [e,pow_succ' 8]
      ring
    have p : 8^(i+1)< (9:ℕ)^(i+1) :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    rw [k,mul_add,mul_one,Nat.mul_succ]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=9^i)
  have k : 9^i*(9*(8^i*b)) = 8^i*(4^l*v+1) := by
    rw [e,pow_succ' 9]
    ring
  have p : 0 < (8:ℕ)^i := by positivity
  rw [k,mul_add,mul_one]
  omega

/-- Move a rejection to the first index below its original price. -/
theorem Bracket.below (g : Bracket l i) (p : Inv P)
    (x : X=3^l*v) (e : 9^(i+1)*3^j ∣ 4^l*v+1) (no : ¬P (6*X+1)) :
    ∃ n, 0<n ∧ 8*(3^j*n) ≤ X ∧ X < 9*(3^j*n) ∧
      ¬P (6*(8*(3^j*n)-1)+1) := by
  obtain ⟨z,ez⟩ := e
  rw [mul_assoc] at ez
  have oz : 0<z := by
    by_contra! bad
    rw [show z=0 by omega,mul_zero,mul_zero] at ez
    omega
  obtain ⟨left,right⟩ := g.interval ez
  rw [mul_left_comm (8^i) (3^j),← x] at left right
  refine ⟨8^i*z,by positivity,left,right,?_⟩
  have t : ¬P (6*(4^l*v)+1) := by
    rwa [iterate p (2*l),fold,← x]
  intro h
  have r := climb p (d:=3^j*z) (by positivity) (i+1)
  rw [pow_succ' 8,mul_assoc 8,mul_left_comm (8^i) (3^j),← ez,Nat.add_sub_cancel] at r
  exact t (r.mp h)

/-- The discounted price also pays the halved neighbour, hence the upper input. -/
theorem paid (p : Inv P) (f : First P m) (o : 0<n) (price : 2^j*X≤3^j*m)
    (bnd : 8*(3^j*n)≤X) (bad : ¬P (6*(8*(3^j*n)-1)+1)) :
    Missing P (8*(3^j*n)-1) := by
  have pr : 2^j*(8*n) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (3:ℕ)^j by positivity)
    rw [show 3^j*(2^j*(8*n))=2^j*(8*(3^j*n)) by ring]
    exact (Nat.mul_le_mul_left _ bnd).trans price
  have h : 0<2^j*n := by positivity
  rw [mul_left_comm (2^j) 8] at pr
  have z : 0<3^j*n := by positivity
  refine ⟨by omega,?_,bad,?_⟩
  · rw [mul_left_comm 8 (3^j),← minus_line p j (8*n) (by omega),
        mul_left_comm (2^j) 8]
    exact f.earlier _ (by omega) (by omega)
  rw [triple p z,← low p z, show (8*(3^j*n)-1)/2=4*(3^j*n)-1 by omega,
      mul_left_comm 4 (3^j),← minus_line p j (4*n) (by omega),mul_left_comm (2^j) 4]
  exact f.earlier _ (by omega) (by omega)

theorem blocked (d : U s) (o : 0<n) (price : 2^j*X≤3^j*s.m)
    (bnd : 8*(3^j*n)≤X) (bad : ¬s.P (6*(8*(3^j*n)-1)+1)) :
    ¬Earlier s.m s.w s.u s.c (8*(3^j*n)-1) := by
  have a := paid d.frame.inv d.frame.first o price bnd bad
  exact fun r => bad (.join a.odd r a.start a.last)

theorem Bracket.chosen (g : Bracket l i) (d : U s)
    (ch : Chosen s.w s.u s.c s.e s.f X)
    (x : X=3^l*v) (price : 2^j*X≤3^j*s.m) (e : 9^(i+1)*3^j ∣ 4^l*v+1) :
    ∃ a, 0<a ∧ 8*a ≤ X ∧ X < 9*a ∧ ¬Earlier s.m s.w s.u s.c (8*a-1) := by
  have no : ¬s.P (6*X+1) := d.bad (.inr (.inr ⟨X,ch,rfl⟩))
  obtain ⟨n,o,L,H,f⟩ := g.below d.frame.inv x e no
  exact ⟨3^j*n,by positivity,L,H,blocked d o price L f⟩

theorem at_w (d : U s) (g : Bracket l i)
    (x : s.w=3^l*v) (price : 2^j*s.w≤3^j*s.m) :
    ¬9^(i+1)*3^j ∣ 4^l*v+1 := by
  intro e
  obtain ⟨a,o,L,_,h⟩ := g.chosen d (.inl rfl) x price e
  exact h (.inl (by omega))

theorem at_u (d : U s) (g : Bracket l i)
    (x : s.u=3^l*v) (price : 2^j*s.u≤3^j*s.m) (e : 9^(i+1)*3^j ∣ 4^l*v+1) :
    s.w<s.m ∧ 8*(s.u+1) ≤ 9*s.m := by
  obtain ⟨a,o,L,H,h⟩ := g.chosen d (.inr (.inl rfl)) x price e
  have w : s.w ≤ 8*a-1 := le_of_not_gt fun r => h (.inl r)
  have m : 8*a-1 < s.m := lt_of_not_ge fun r => h (.inr ⟨r,.inl (by omega)⟩)
  omega

theorem at_c (d : U s) (g : Bracket l i)
    (x : s.c=3^l*v) (price : 2^j*s.c≤3^j*s.m) (e : 9^(i+1)*3^(j+2) ∣ 4^l*v+1) :
    s.w<s.m ∧ NarrowBand s := by
  have no : ¬s.P (6*s.c+1) :=
    d.bad (.inr (.inr ⟨s.c,.inr (.inr (.inl rfl)),rfl⟩))
  obtain ⟨n,o,L,H,f⟩ := g.below d.frame.inv x e no
  have eq : 3^(j+2)*n=9*(3^j*n) := by ring
  rw [eq] at L H f
  have k : 0<3^j*n := by positivity
  have ob : 0<8*(3^j*n) := by omega
  have f₁ : ¬s.P (6*(8*(8*(3^j*n))-1)+1) := by
    have u := move d.frame.inv ob
    rw [show 9*(8*(3^j*n))=8*(9*(3^j*n)) by omega] at u
    exact fun p => f (u.mp p)
  have h := blocked d (n:=9*n) (by omega) price
    (by rw [mul_left_comm (3^j) 9]; omega) (by rwa [mul_left_comm (3^j) 9])
  have h₁ := blocked d (n:=8*n) (by omega) price
    (by rw [mul_left_comm (3^j) 8]; omega) (by rwa [mul_left_comm (3^j) 8])
  rw [mul_left_comm (3^j) 9] at h
  rw [mul_left_comm (3^j) 8] at h₁
  have low : 8*(8*(3^j*n))-1 < s.m := by
    by_contra! hi
    rcases dodge (chain_apart ob) s.u with a|a
    · exact h₁ (.inr ⟨hi,.inr ⟨a,by omega⟩⟩)
    rw [show 9*(8*(3^j*n))=8*(9*(3^j*n)) by omega] at a
    exact h (.inr ⟨by omega,.inr ⟨a,by omega⟩⟩)
  have lw : s.w ≤ 8*(8*(3^j*n))-1 := le_of_not_gt fun r => h₁ (.inl r)
  have lt : s.u<s.c := d.prices.rays.higher
  have m₁ : 8*(9*(3^j*n))-1 < s.m ∨ s.u≤8*(9*(3^j*n))-1 := by
    by_cases r : s.m ≤ 8*(9*(3^j*n))-1
    · exact .inr (le_of_not_gt fun l => h (.inr ⟨r,.inl l⟩))
    exact .inl (by omega)
  unfold NarrowBand
  omega

/-- The sufficient number of trits can be chosen without solving
    the pair of inequalities defining Bracket. -/
theorem enough (l j : ℕ) (e : 3^(6*l+2+j) ∣ 4^l*v+1) :
    ∃ i, Bracket l i ∧ 9^(i+1)*3^j ∣ 4^l*v+1 := by
  obtain ⟨i,h,r⟩ := bracket_exists l
  refine ⟨i,r,dvd_trans ?_ e⟩
  rw [show (9:ℕ)=3^2 by decide,← pow_mul,← pow_add]
  exact pow_dvd_pow 3 (by omega)

/-- A simultaneous restriction at all three actual prices, with no
    additional upper estimates on the chosen indices. -/
theorem all_prices (d : U s) (l v : ℕ) :
    (s.w=3^l*v → ¬3^(6*l+15) ∣ 4^l*v+1) ∧
    (s.u=3^l*v → 3^(6*l+15) ∣ 4^l*v+1 → s.w<s.m ∧ 8*(s.u+1) ≤ 9*s.m) ∧
    (s.c=3^l*v → 3^(6*l+17) ∣ 4^l*v+1 → s.w<s.m ∧ NarrowBand s) := by
  have b := d.prices.upper
  have e := d.prices.rays.upper
  have y := d.prices.rays.higher
  refine ⟨?_,?_,?_⟩
  · intro p k
    obtain ⟨i,g,t⟩ := enough l 13 k
    exact at_w d g p (j:=13) (by norm_num; omega) t
  · intro p k
    obtain ⟨i,g,t⟩ := enough l 13 k
    exact at_u d g p (j:=13) (by norm_num; omega) t
  intro p k
  obtain ⟨i,g,t⟩ := enough l (13+2) k
  exact at_c d g p (j:=13) (by norm_num; omega) t

/-- If the cheapest inverse period lies below the first failure,
    there is no need to appeal to either additional payment. -/
theorem first_price (p : Inv P) (f : First P m)
    (o : 0<K) (r : L≤3*K) (x : m=L*v)
    (c : 6*K*8^i ≤ L*9^i) (bad : ¬P (6*(K*v)+1)) :
    ¬9^i ∣ K*v+1 := by
  rintro ⟨z,e⟩
  have z₀ : 0<z := by
    by_contra! w
    rw [show z=0 by omega,mul_zero] at e
    omega
  have no : ¬P (6*(8^i*z-1)+1) := by
    rw [climb p z₀ i,← e,Nat.add_sub_cancel]
    exact bad
  have q : 6*8^i≤3*9^i := by
    apply Nat.le_of_mul_le_mul_left _ o
    calc
      K*(6*8^i) = 6*K*8^i := by ring
      _ ≤ L*9^i := c
      _ ≤ 3*K*9^i := Nat.mul_le_mul_right _ r
      _ = K*(3*9^i) := by ring
  have a : 6*(8^i*z) ≤ m+3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(9:ℕ)^i by positivity)
    calc
      9^i*(6*(8^i*z)) = 6*8^i*(9^i*z) := by ring
      _ = 6*K*8^i*v+6*8^i := by rw [← e]; ring
      _ ≤ L*9^i*v+3*9^i := Nat.add_le_add (Nat.mul_le_mul_right v c) q
      _ = 9^i*(m+3) := by rw [x]; ring
  have g : 0<8^i*z := by positivity
  exact no (f.earlier _ (by omega) (by omega))

private theorem divisors (l : 0<L) (p : Nat.Coprime L K)
    (a : L*9^i ∣ K*m+L) : ∃ v, m=L*v ∧ 9^i ∣ K*v+1 := by
  have h := dvd_trans (dvd_mul_right L (9^i)) a
  have b : L ∣ K*m := (Nat.dvd_add_iff_left (dvd_refl L)).mpr h
  obtain ⟨v,x⟩ := p.dvd_of_dvd_mul_left b
  refine ⟨v,x,?_⟩
  rw [x,show K*(L*v)+L=L*(K*v+1) by ring] at a
  exact Nat.dvd_of_mul_dvd_mul_left l a

private theorem upper_fold (p : Inv P) (f : First P m)
    (x : m=3^(l+1)*v) (d : ℕ) (b : d≤1) :
    ¬P (6*(2^(2*l+d)*v)+1) := by
  rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide,mul_assoc]
  rw [iterate p (2*l),fold]
  rw [pow_succ',mul_assoc] at x
  interval_cases d
  · have y := PowerSixTriple.double_bad p f
    rw [x,show 2*(3*(3^l*v))+1=6*(3^l*v)+1 by ring] at y
    simpa using y
  rw [pow_one,mul_left_comm (3^l) 2]
  have o := PowerSixShort.shape p f
  have v₀ : (3^l*v)%2=1 := by omega
  rw [show 6*(2*(3^l*v))+1=1+4^1*(3*(3^l*v)) by ring,
      PowerRayUniversal.transport p,pow_one,← PowerRayTernary.oddStep p
        (by omega : 3*(3^l*v)%2=1),← x]
  exact f.missing

/-- One trit restriction at every dyadic exponent, for every first
    failure of any invariant predicate. -/
theorem first_trits (p : Inv P) (f : First P m) (n i : ℕ)
    (cost : 6*2^n*8^i ≤ 3^(n/2+1)*9^i) :
    ¬3^(n/2+1+2*i) ∣ 2^n*m+3^(n/2+1) := by
  intro e
  rw [pow_add (3:ℕ) (n/2+1),pow_mul,show (3:ℕ)^2=9 by decide] at e
  have c : Nat.Coprime (3^(n/2+1)) (2^n) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨v,x,z⟩ := divisors (by positivity) c e
  have b : 3^(n/2+1) ≤ 3*2^n := by
    rw [pow_succ']
    have u := Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 2^2) (n/2)
    rw [← pow_mul] at u
    exact Nat.mul_le_mul_left 3 (u.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have bad := upper_fold p f x (n%2) (by omega)
  rw [show 2*(n/2)+n%2=n by omega] at bad
  exact first_price p f (by positivity) b x cost bad z

/-- At a low rejection no extra trits are needed for the two inputs. -/
theorem push_low (d : U s) (g : Bracket l i)
    (x : X=3^l*v) (low : X ≤ s.m) (bad : ¬s.P (6*X+1))
    (e : 9^(i+1) ∣ 4^l*v+1) : s.w < X := by
  obtain ⟨n,o,L,H,f⟩ := g.below d.frame.inv x (j:=0) (by simpa using e) bad
  have u := blocked d o (X:=X) (j:=0) (by simpa using low) L f
  have v₀ : s.w ≤ 8*(3^0*n)-1 := le_of_not_gt fun r => u (.inl r)
  norm_num at L v₀
  omega

/-- Break at the first trit, without assuming that the low price already
    comes before it. -/
theorem before_first (d : U s) (g : Bracket l i)
    (x : s.m=3^(l+1)*v) (e : 9^(i+1) ∣ 4^l*v+1) : 3*s.w<s.m := by
  have b := PowerSixTriple.double_bad d.frame.inv d.frame.first
  rw [pow_succ',mul_assoc] at x
  rw [x,show 2*(3*(3^l*v))+1=6*(3^l*v)+1 by ring] at b
  have c := push_low d g rfl (by omega) b e
  omega

/-- A single cut for the least missing price including prices above m. -/
theorem w_trits (d : U s) (x : s.w=3^l*v) :
    ¬3^(6*l+10) ∣ 4^l*v+1 := by
  intro e
  obtain ⟨i,g,z⟩ := enough l 8 e
  have a : Missing s.P s.w :=
    ⟨d.prices.odd, .start (.inl rfl),
      d.bad (.inr (.inr ⟨s.w,.inl rfl,rfl⟩)), .last (.inl rfl)⟩
  have h := PowerPairedThird.bound d.frame.inv d.frame.first PowerPairedThird.early a
  have k : 2^8*s.w ≤ 3^8*s.m := by
    by_cases l₀ : s.m ≤ 3*s.w
    · have u := PowerPairedUnit.large_seed d.frame.inv d.frame.first PowerPairedThird.early a l₀
      unfold PowerPairedClearance.Bound at h
      norm_num
      omega
    norm_num
    omega
  exact at_w d g x k z

#print axioms push_low
#print axioms before_first
#print axioms w_trits
#print axioms enough
#print axioms all_prices
#print axioms first_price
#print axioms first_trits
#print axioms bracket_exists
#print axioms Bracket.interval
#print axioms Bracket.below
#print axioms paid
#print axioms blocked
#print axioms Bracket.chosen
#print axioms at_w
#print axioms at_u
#print axioms at_c

end CollatzConjecture.PowerPairedPropagation.FoldSlide
