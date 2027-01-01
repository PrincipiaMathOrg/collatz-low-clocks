import Collatz.Community.Ledger.PairedChains
import Collatz.Community.Ledger.PairedDistortion

namespace CollatzConjecture.PairedStrip
open PairedPeriodic
-- Amplification and slope formulas as in PairedPeriodic.
variable {x L i : ℕ}
private theorem grow {a c : ℕ} (p : 0 < a) (l : a<c) (K M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ K*a^m < c^m := by
  have bound (r : ℕ) : (a+r)*a^r ≤ a*c^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        _ = (a+r)*a^r*a+a*a^r := by rw [pow_succ]; ring
        _ ≤ (a+r)*a^r*a+(a+r)*a^r := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by omega : a ≤ a+r)) _
        _ = (a+r)*a^r*(a+1) := by ring
        _ ≤ a*c^r*c := Nat.mul_le_mul ih l
        _ = _ := by rw [pow_succ,Nat.mul_assoc]
  let m := M+a*K
  refine ⟨m,by unfold m; omega,Nat.lt_of_mul_lt_mul_left (a:=a) ?_⟩
  rw [←Nat.mul_assoc]
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (by unfold m; omega : a*K < a+m) (pow_pos p _)) (bound m)

private theorem laps (h : shortcutStep^[L] (shortcutStep^[i] x)=shortcutStep^[i] x) (m : ℕ) :
    shortcutStep^[i+L*m] x=shortcutStep^[i] x ∧
    shortcutSlope (i+L*m) x=shortcutSlope i x*(shortcutSlope L (shortcutStep^[i] x))^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,shortcutSlope_add,ih.1,ih.2,pow_succ,Nat.mul_assoc]
    rw [Nat.add_comm (i+L*m) L,Function.iterate_add_apply,ih.1,h]
    exact ⟨rfl,rfl⟩



/-- On a repeating positive orbit the normalized slope eventually
    beats any fixed discount at every clock, including incomplete laps. -/
theorem periodic_rate {a : ℕ} (o : 0<a) (h : PairedPeriodic.Repeats a) (R : ℕ) :
    ∃ t : ℕ, ∀ q : ℕ, t≤q → R*shortcutSlope q a < 2^q := by
  obtain ⟨i,j,lt,e⟩ := h
  obtain ⟨L,l⟩ := Nat.exists_eq_add_of_le lt.le
  have p : 0<L := by omega
  have g : shortcutStep^[L] (shortcutStep^[i] a)=shortcutStep^[i] a := by
    rw [←Function.iterate_add_apply,Nat.add_comm,←l,e]
  let A := shortcutSlope L (shortcutStep^[i] a)
  have b : A<2^L := by
    have z := shortcutSlope_mul_le_shortcutIterate L (shortcutStep^[i] a)
    rw [g] at z
    have u : A≤2^L := Nat.le_of_mul_le_mul_right z (shortcutIterate_pos o i)
    have odd : A%2=1 := shortcutSlope_mod_two L _
    have even : 2 ∣ 2^L := Nat.pow_dvd_pow 2 p
    omega
  obtain ⟨m,_,u⟩ := grow (shortcutSlope_pos _ _) b (R*shortcutSlope i a*A) 0
  refine ⟨i+L*m,?_⟩
  intro q hq
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hq
  have split : i+L*m+d=i+L*(m+d/L)+d%L := by
    have := Nat.div_add_mod d L
    rw [Nat.mul_add]
    omega
  have r : shortcutSlope (d%L) (shortcutStep^[i] a) ≤ A := by
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (Nat.mod_lt d p).le
    unfold A
    conv => rhs; rw [hc,shortcutSlope_add]
    exact Nat.le_mul_of_pos_right _ (shortcutSlope_pos _ _)
  have v := Nat.mul_lt_mul_of_pos_right u
    (pow_pos (show 0<A from shortcutSlope_pos _ _) (d/L))
  have w := v.trans_le (Nat.mul_le_mul_left ((2^L)^m)
    (Nat.pow_le_pow_left b.le (d/L)))
  obtain ⟨z,s⟩ := laps g (m+d/L)
  rw [split,shortcutSlope_add,s,z]
  calc
    _ ≤ R*(shortcutSlope i a*A^(m+d/L)*A) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r)
    _ = R*shortcutSlope i a*A*A^m*A^(d/L) := by rw [pow_add]; ring
    _ < (2^L)^m*(2^L)^(d/L) := w
    _ = 2^(L*(m+d/L)) := by rw [pow_mul,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

#print axioms periodic_rate
end CollatzConjecture.PairedStrip

namespace CollatzConjecture.PairedStrip
open Function PairedPeriodic PairedDistortion
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
local notation "S" => shortcutSlope
variable {a q R D i k n x I j : ℕ}

theorem aperiodic_rate (o : 0<a) (h : ¬Repeats a) (R : ℕ) :
    ∃ t : ℕ, ∀ q : ℕ, t≤q → R*2^q < S q a := by
  obtain ⟨t,u⟩ := escapes o h (R*a*2^36)
  refine ⟨t,fun q e => ?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=a*2^36)
  calc
    _ = 2^q*(R*a*2^36) := by ring
    _ < 2^q*T^[q] a := Nat.mul_lt_mul_of_pos_left (u q e) (Nat.two_pow_pos q)
    _ ≤ _ := by rw [←Nat.mul_assoc (S q a)]; exact rigidity o h q

/-- No fixed positive start can have its normalized slope in any
fixed compact subinterval of (0,∞) at arbitrarily late clocks. -/
theorem dichotomy (o : 0<a) :
    (∀ R : ℕ, ∃ t : ℕ, ∀ q : ℕ, t≤q → R*S q a < 2^q) ∨
    (∀ R : ℕ, ∃ t : ℕ, ∀ q : ℕ, t≤q → R*2^q < S q a) := by
  by_cases e : Repeats a
  · exact .inl (periodic_rate o e)
  exact .inr (aperiodic_rate o e)

theorem uniform (H R : ℕ) :
    ∃ t : ℕ, ∀ a q : ℕ, 0<a → a≤H → t≤q →
      (R*S q a < 2^q ∨ R*2^q < S q a) := by
  induction H with
  | zero => exact ⟨0,by intros; omega⟩
  | succ H ih =>
    obtain ⟨t,e⟩ := ih
    have both : ∃ s, ∀ q, s≤q → (R*S q (H+1)<2^q ∨ R*2^q<S q (H+1)) := by
      rcases dichotomy (show 0<H+1 by omega) with f|f
      · obtain ⟨s,b⟩ := f R
        exact ⟨s,fun q k => .inl (b q k)⟩
      obtain ⟨s,b⟩ := f R
      exact ⟨s,fun q k => .inr (b q k)⟩
    obtain ⟨s,b⟩ := both
    refine ⟨s+t,?_⟩
    intro a q p u l
    rcases Nat.eq_or_lt_of_le u with h|h
    · exact h.symm ▸ b q (by omega)
    exact e a q p (by omega) (by omega)

/-- The first odd input of a terminal segment with exactly m+1
odd inputs can be chosen strictly after the visitor's start. -/
theorem cut {m : ℕ} (d : m+1 < O j x) :
    ∃ k l, k+l=j ∧ 0<k ∧ 0<l ∧ (T^[k] x)%2=1 ∧ O l (T^[k] x)=m+1 := by
  suffices ∀ j x, m+1≤O j x →
      ∃ k l, k+l=j ∧ 0<l ∧ (T^[k] x)%2=1 ∧ O l (T^[k] x)=m+1 by
    obtain ⟨k,l,e,p,u,r⟩ := this j x d.le
    refine ⟨k,l,e,?_,p,u,r⟩
    by_contra! a
    rw [show k=0 by omega,iterate_zero_apply,show l=j by omega] at r
    omega
  intro j
  induction j with
  | zero => intro x u; have := shortcutOddCount_le 0 x; omega
  | succ j ih =>
    intro x u
    rw [shortcutOddCount_succ_mod] at u
    by_cases a : m+1≤O j (T x)
    · obtain ⟨k,l,e,p,b,r⟩ := ih (T x) a
      exact ⟨k+1,l,by omega,p,by rw [iterate_succ_apply]; exact b,
        by rw [iterate_succ_apply]; exact r⟩
    exact ⟨0,j+1,by omega,by omega,by rw [iterate_zero_apply]; omega,
      by rw [iterate_zero_apply,shortcutOddCount_succ_mod]; omega⟩

#print axioms dichotomy
#print axioms cut
end CollatzConjecture.PairedStrip


/-!
# The odd count needed to enter a long odd run

Only divisibility by the slope of the approaching word is needed for
the remainder argument. Thus the obstruction holds with an odd-count
budget, even if arbitrarily many even steps intervene.
-/
namespace CollatzConjecture.PairedStrip
open PairedOrbitCover (B C)
open PairedGapTransfer (threshold band)
open Function
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
set_option maxHeartbeats 5000000

private theorem all_odd {n i : ℕ} (h : 2^i ∣ n+1) :
    2^i * (T^[i] n + 1) = 3^i * (n+1) := by
  obtain ⟨m,e⟩ := h
  have p : 0 < m := Nat.pos_of_mul_pos_left (show 0<2^i*m by omega)
  have f := shortcutIterate_two_pow_mul_sub_one_add_one i p
  rw [←e,Nat.add_sub_cancel] at f
  rw [f,e,Nat.mul_left_comm]

-- OrbitHorizon.block with the public affine bounds.
variable {x l r : ℕ}
private theorem block (i : ℕ) (h : x < 2^l * r) :
    2^i * (T^[i+l] x + 1) < S (i+l) x * r + 3^i := by
  induction l generalizing x r with
  | zero =>
    simp only [pow_zero,one_mul] at h
    simp only [Nat.add_zero]
    apply lt_of_le_of_lt (shortcutIterate_add_one_bounds i x).2
    have := Nat.mul_lt_mul_of_pos_left h (shortcutSlope_pos i x)
    omega
  | succ l ih =>
    have c : T x < 2^l * ((if Even x then 1 else 3)*r) := by
      rw [pow_succ',Nat.mul_assoc] at h
      rw [Nat.mul_left_comm]
      unfold shortcutStep
      simp only [Nat.even_iff]
      split <;> omega
    rw [Nat.add_succ i l, iterate_succ_apply,shortcutSlope,Nat.mul_comm (if Even x then 1 else 3),
      Nat.mul_assoc]
    exact ih c

/-- The length excess k and the ternary budget D are independent. -/
theorem strip {n x i k D : ℕ} (h : 2^i ∣ n+1) (d : 3^D ∣ n)
    (e : T^[i+k] x=T^[i] n) (o : shortcutOddCount (i+k) x ≤ i+D) :
    ∃ u a, x=2^k*u+a ∧ (a+1)*n ≤ 2^k*u ∧ 3^i*n=S (i+k) x*u := by
  have m : S (i+k) x ∣ 3^i*n := by
    rw [shortcutSlope_eq_three_pow]
    apply (Nat.pow_dvd_pow 3 o).trans
    rw [pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) d
  obtain ⟨u,f⟩ := m
  have lo : 2^k*u ≤ x := by
    by_contra! lt
    have b := block i lt
    rw [e,all_odd h,Nat.mul_add,f,Nat.mul_one] at b
    omega
  obtain ⟨a,m⟩ := Nat.exists_eq_add_of_le lo
  refine ⟨u,a,m,?_,f⟩
  have b := (shortcutIterate_add_one_bounds (i+k) x).1
  rw [e,pow_add,Nat.mul_comm (2^i),Nat.mul_assoc,all_odd h,Nat.mul_add (3^i),f,
    Nat.mul_one,Nat.mul_add (2^k),Nat.mul_left_comm (2^k) (S (i+k) x)] at b
  conv_lhs at b => arg 2; rw [m,Nat.add_assoc]
  rw [Nat.mul_add] at b
  have upper := Nat.le_of_add_le_add_left b
  apply Nat.le_of_mul_le_mul_left _ (shortcutSlope_pos (i+k) x)
  rw [← Nat.mul_assoc, Nat.mul_left_comm (S (i+k) x) (2^k),← f,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right n upper

/-- At equality the dyadic quotient is precisely the ternary cofactor. -/
theorem split {n x i k D : ℕ} (h : 2^i ∣ n+1) (d : 3^D ∣ n)
    (e : T^[i+k] x=T^[i] n) (o : shortcutOddCount (i+k) x=i+D) :
    ∃ u a, x=2^k*u+a ∧ (a+1)*n≤2^k*u ∧ n=3^D*u := by
  obtain ⟨u,a,r,t,g⟩ := strip h d e o.le
  rw [shortcutSlope_eq_three_pow,o,pow_add,Nat.mul_assoc] at g
  exact ⟨u,a,r,t,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) g⟩

/-- Every smaller start, affordable B, or schedule-priced C needs
    strictly more than i+D odd steps for a meeting at time i. -/
theorem excess {n x i j D : ℕ} (p : 0<n) (h : 2^(i+67) ∣ n+1)
    (l : 24 ≤ D) (d : 3^D ∣ n) (e : T^[j] x=T^[i] n)
    (bad : x<n ∨ (∃ u,0<u ∧ 2^40*u≤n ∧ x=B u) ∨
      (∃ v, 0<v ∧ 2^40*(threshold v-1)≤n ∧ x=C v)) :
    i+D < shortcutOddCount j x := by
  have a := (Nat.pow_dvd_pow 2 (by omega : i ≤ i+67)).trans h
  by_cases b : j ≤ i+D
  · exfalso
    rcases bad with lt | ⟨u,pu,price,rfl⟩ | ⟨v,pv,price,rfl⟩
    · exact (not_lt.mpr (OrbitHorizon.minimal a d b e)) lt
    · have z := (Nat.pow_dvd_pow 2 (by omega : i+63 ≤ i+67)).trans h
      exact OrbitHorizon.no_affordable z d b pu price e
    exact PairedChains.noC p h d b pv price e
  by_contra! no
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ j)
  obtain ⟨u,r,f,g,_⟩ := strip a d e no
  have z : 2^24 ∣ 2^k*u := (Nat.pow_dvd_pow 2 (by omega : 24 ≤ k)).trans
    (Nat.dvd_mul_right _ _)
  have low : n ≤ (r+1)*n := Nat.le_mul_of_pos_left n (Nat.succ_pos r)
  have small : r+1 ≤ 2^23 := by
    apply Nat.le_of_mul_le_mul_right _ p
    rcases bad with lt | ⟨w,pw,price,rfl⟩ | ⟨w,pw,price,rfl⟩
    · omega
    · unfold B at f; omega
    have := Nat.mul_le_mul_right w (band w).1
    unfold threshold at price
    rw [Nat.mul_assoc 4608] at price
    unfold C at f
    omega
  rcases bad with lt | ⟨w,pw,price,rfl⟩ | ⟨w,pw,price,rfl⟩
  · omega
  · unfold B at f; omega
  unfold C at f
  omega

#print axioms strip
#print axioms split
#print axioms excess
end CollatzConjecture.PairedStrip

/-!
# Height barrier for arbitrary visitor clocks

Cut immediately before the last i+D odd inputs. If the height there
is at most R times the primary source then that odd start has a
nonzero remainder a<R whose q-step normalized slope is trapped
between 1/R and 3^I. There are only finitely many such q for each a.
-/
namespace CollatzConjecture.PairedStrip
open Function PairedOrbitCover PairedGapTransfer
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
local notation "S" => shortcutSlope
set_option maxHeartbeats 4500000
variable {i j n x I D R k y t : ℕ}

def Target (x n : ℕ) := x<n ∨ (∃ u,0<u ∧ 2^40*u≤n ∧ x=B u) ∨
    (∃ v, 0<v ∧ 2^40*(threshold v-1)≤n ∧ x=C v)

private theorem crossing (p : 0<n) (h : 2^i ∣ n+1) (d : 3^D ∣ n)
    (f : i≤I) (a : y%2=1) (e : T^[i+k] y=T^[i] n)
    (o : O (i+k) y=i+D) (b : y≤R*n) (w : 24≤D) :
    D≤k ∧ ∃ r, 0<r ∧ r≤R ∧ 2^k≤R*S k r ∧ S k r≤3^I*2^k := by
  obtain ⟨u,r,s,c,g⟩ := PairedStrip.split h d e o
  have z : 0<u := Nat.pos_of_mul_pos_left (show 0<3^D*u by omega)
  have lower : (r+1)*3^D≤2^k := by
    apply Nat.le_of_mul_le_mul_right _ z
    rw [Nat.mul_assoc,←g]
    exact c
  have upper : 2^k≤R*3^D := by
    apply Nat.le_of_mul_le_mul_right _ z
    rw [Nat.mul_assoc R,←g]; omega
  have rp : r+1 ≤ R := Nat.le_of_mul_le_mul_right (lower.trans upper) (by positivity)
  have l : 3^D≤2^k := by rw [Nat.succ_mul] at lower; omega
  rw [Nat.add_comm,shortcutOddCount_iterate_add] at o
  have ct := shortcutOddCount_le i (T^[k] y)
  have dk := shortcutOddCount_le k y
  have gk : D≤k := by omega
  have even : 2 ∣ 2^k*u :=
    (show 2∣2^k from dvd_pow_self 2 (by omega)).trans (Nat.dvd_mul_right _ _)
  have eq : O k y=O k r := by rw [s,Nat.add_comm,shortcutOddCount_add_pow]
  refine ⟨gk,r,by omega,by omega,?_,?_⟩
  · rw [shortcutSlope_eq_three_pow]
    exact upper.trans (Nat.mul_le_mul_left R (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [shortcutSlope_eq_three_pow]
  apply le_trans _ (Nat.mul_le_mul_left (3^I) l)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For every primary horizon and every relative height cap, all
sufficiently deep initial trits force *every* prohibited visitor
above the cap strictly before the meeting, even with unbounded time. -/
theorem arbitrary (I R : ℕ) : ∃ L : ℕ, ∀ D n : ℕ, L≤D → 0<n →
    3^D ∣ n → 2^(I+67) ∣ n+1 →
    ∀ i j x, i≤I → Target x n → T^[j] x=T^[i] n →
      ∃ k, 0<k ∧ k<j ∧ R*n<T^[k] x := by
  obtain ⟨t,q⟩ := uniform R (R+3^I)
  refine ⟨t+24,?_⟩
  intro D n deep p d h i j x f bad e
  have a := (Nat.pow_dvd_pow 2 (show i+67≤I+67 by omega)).trans h
  have w := excess p a (by omega) d e bad
  obtain ⟨k,l,c,v,u,b,o⟩ := cut (m:=i+D-1) (x:=x) (j:=j) (by omega)
  rw [show i+D-1+1=i+D by omega] at o
  have g := shortcutOddCount_le l (T^[k] x)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show i≤l by omega)
  refine ⟨k,v,by omega,?_⟩
  by_contra! small
  have m : T^[i+r] (T^[k] x)=T^[i] n := by rw [←iterate_add_apply,Nat.add_comm, c,e]
  obtain ⟨z,s,p₁,p₂,p₃,p₄⟩ := crossing p
    ((Nat.pow_dvd_pow 2 (show i ≤ i+67 by omega)).trans a) d f b m o small (by omega)
  rcases q s r p₁ p₂ (by omega) with α|α <;> rw [Nat.add_mul] at α <;> omega

#print axioms arbitrary
end CollatzConjecture.PairedStrip

namespace CollatzConjecture.PairedStrip
open Function PairedOrbitCover PairedGapTransfer PairedChains
local notation "T" => shortcutStep

/-- The entire barrier holds on actual successes with arbitrary
prescribed finite lists of intervening, strictly cheaper right requests.
There is no bound on the clock j, and k is strictly internal. -/
theorem successes (I R N b : ℕ) (depths : List ℕ) :
    ∃ n v p r, N<n ∧ 1<n ∧ 2^40*threshold v<n ∧ n<C v ∧
      I<r ∧ r≤2*I+151 ∧ T^[r] n=C v ∧ Trace b p depths v ∧
      T^[clock b depths+r] n=B p ∧ 0<p ∧ 2^40*p≤n ∧
      Hit n (n/2^40+1) ∧ Hit (C v) (threshold v) ∧
      ∀ i j x, i≤I → Target x n → T^[j] x=T^[i] n →
        ∃ k, 0<k ∧ k<j ∧ R*n<T^[k] x := by
  obtain ⟨L,barrier⟩ := arbitrary I R
  obtain ⟨c,h,r,g⟩ := hc I L
  obtain ⟨v,p,m,t,e⟩ := realize b depths h c N
  have u := e.entry
  obtain ⟨n,lo,hi,a,o,rr,kk,k,_⟩ := g v u.pos u.fee t
  have w := lo
  rw [threshold,u.fee] at w
  have q := u.price
  have z : T^[clock b depths+r] n=B p := by rw [iterate_add_apply,k,e.run]
  exact ⟨n,v,p,r,by omega,by omega,lo,hi,rr,kk,k,e,z,q.1,by omega,
    .inr ⟨p,q.1,by omega,⟨_,0,z⟩⟩,u.paid,barrier L n le_rfl (by omega) a o⟩

#print axioms successes
end CollatzConjecture.PairedStrip
