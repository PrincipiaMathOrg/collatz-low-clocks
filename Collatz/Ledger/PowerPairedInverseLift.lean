import Collatz.Ledger.PowerPairedReturnMap

/-!
# Paying the inverse return at every earlier paired call

The forward return has an arbitrarily long initial fold. The old
price is paid at the odd inverse r itself. Only the first eight
denominators of the positive offset require a separate clock.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerSixBand (First)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (zero_line)
open PowerRayTernary (oddStep)
open PowerRayUniversal (transport)
open PowerSixShort (turn)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {P : ℕ → Prop} {s : Data} {u l r h z m b d c x n H : ℕ} {a : Bool}

/-- At each odd step cancel one factor of three from the denominator. -/
def offsetAccepts : ℕ → ℕ → ℕ → Bool
  | 0, d, c => decide (d = 1 ∧ c = 1)
  | n+1, d, c =>
    decide (d%2 = 1) &&
    (if c%2 = 0 then offsetAccepts n d (c/2)
     else decide (d%3 = 0) && offsetAccepts n (d/3) ((c+d/3)/2))

private theorem read_clock (i : Inv P) (w : offsetAccepts n d c = true)
    (p : d*z = 2^n*x+c) : P z ↔ P (x+1) := by
  induction n generalizing d c z with
  | zero =>
    simp only [offsetAccepts, decide_eq_true_eq] at w
    rw [w.1, w.2, pow_zero, one_mul, one_mul] at p
    rw [p]
  | succ n ih =>
    simp only [offsetAccepts, Bool.and_eq_true, decide_eq_true_eq] at w
    obtain ⟨od,w⟩ := w
    rw [pow_succ', mul_assoc] at p
    have parity : z%2 = c%2 := by
      have q := congrArg (fun v : ℕ => v%2) p
      rwa [Nat.mul_mod, od, one_mul, Nat.mod_mod, Nat.add_mod, Nat.mul_mod 2,
        show 2%2 = 0 by decide, zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at q
    split at w
    · rename_i e
      have f : 2*(z/2)=z := by omega
      have k : 2*(d*(z/2))=d*z := by rw [mul_left_comm, f]
      have j := halves i (z/2)
      rw [f] at j
      apply j.trans
      apply ih w
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      rw [k, p, mul_add, show 2*(c/2)=c by omega]
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at w
      have o : z%2=1 := by omega
      have k : 2*((d/3)*((3*z+1)/2)) = d*z+d/3 := by
        calc
          _ = (d/3)*(2*((3*z+1)/2)) := by ring
          _ = (d/3)*(3*z+1) := by rw [show 2*((3*z+1)/2)=3*z+1 by omega]
          _ = 3*(d/3)*z+d/3 := by ring
          _ = d*z+d/3 := by rw [show 3*(d/3)=d by omega]
      exact (turn i (y:=(3*z+1)/2) o (by omega)).trans (ih w.2 (by omega))

private def shifts : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 4
  | 6 => 5
  | _ => 7

private theorem phase_clocks (lo : 1≤H) (hi : H≤8) :
    shifts H ≤ H ∧ (2≤H → 0<shifts H) ∧ offsetAccepts (2*shifts H+1) (3^H) 1 = true := by
  interval_cases H <;> decide +kernel

private theorem short_height (q : 2≤H) (g : l<H) :
    3*(4^(l+1)*u) ≤ 3^H*(2*(3^l*u)) := by
  cases l with
  | zero =>
    have w := Nat.mul_le_mul_right (2*u) (Nat.pow_le_pow_right (by decide : 0<3) q)
    norm_num at w ⊢
    omega
  | succ k =>
    have w := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 4≤9) k)
    calc
      _ = 48*(4^k*u) := by ring
      _ ≤ 54*(9^k*u) := by omega
      _ = 3^(k.succ+1)*(2*(3^k.succ*u)) := by
        rw [show (9:ℕ)=3*3 by decide,mul_pow,Nat.succ_eq_add_one]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) g)

/-- The payment at height H can be replaced by an exact offset on u. -/
theorem lift_clock (i : Inv P) (e : 3^H*z=4^(l+1)*u+1)
    (g : b≤l) (w : offsetAccepts (2*b+1) (3^H) 1 = true) :
    P z ↔ P (2*(3^(l-b)*u)+1) := by
  have d : 4^(l+1)*u=2^(2*b+1)*(4^(l-b)*(2*u)) := by
    rw [pow_succ (2:ℕ) (2*b), pow_mul, show (2:ℕ)^2=4 by decide]
    calc
      _ = 4^(b+(l-b)+1)*u := by rw [show b+(l-b)=l by omega]
      _ = _ := by rw [pow_succ, pow_add]; ring
  rw [d] at e
  rw [read_clock i w e,add_comm,transport i,mul_left_comm (3^(l-b)),add_comm]

private theorem offset_pay (i : Inv P) (f : First P m)
    (cost : 2*(3^l*u)+3<3*m) (one : H=1 → P (2*(3^l*u)+1))
    (e : 3^H*z=4^(l+1)*u+1) (lo : 1≤H) (hi : H≤8) : P z := by
  obtain ⟨le,pos,c⟩ := phase_clocks lo hi
  by_cases single : H=1
  · subst H
    apply (lift_clock i e (b:=0) (by omega) (by decide +kernel)).mpr
    exact one rfl
  have p := pos (by omega)
  by_cases j : l<shifts H
  · have bound := short_height (u:=u) (show 2≤H by omega) (show l<H by omega)
    have a : 0<3^H := by positivity
    have k := Nat.mul_lt_mul_of_pos_left cost a
    rw [mul_add, mul_left_comm (3^H) 3 m] at k
    have y : z < m := by
      by_contra! no
      have w := Nat.mul_le_mul_left (3^H) no
      omega
    apply f.earlier _ _ y
    by_contra! no
    rw [show z=0 by omega,mul_zero] at e
    omega
  apply (lift_clock i e (le_of_not_gt j) c).mpr
  have v : 3^(l-shifts H+1)*u ≤ 3^l*u :=
    Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<3) (by omega))
  rw [pow_succ',mul_assoc] at v
  exact f.earlier _ (by omega) (by omega)

/-- The two equations on an odd inverse return above the fold at 4^l u. -/
structure InverseLift (u l r h z : ℕ) (a : Bool) : Prop where
  odd : r%2=1
  down : 3*r+1=2^(h+1)*z
  up : 3^(h+scale a)*z=4*(4^l*u)+1

theorem InverseLift.block (g : InverseLift u l r h z a) :
    Block r ((3*r-1)/2) (4^l*u) 0 r h z false a := by
  have j := g.down
  have o := g.odd
  rw [pow_succ',mul_assoc] at j
  exact ⟨o,by simp,by simp; omega,by omega,g.up⟩

theorem InverseLift.pay (g : InverseLift u l r h z a)
    (i : Inv P) (f : First P m) (o : u%2=1)
    (low : P (3^l*u)) (cost : 2*(3^l*u)+3<3*m)
    (one : h+scale a=1 → P (2*(3^l*u)+1)) (bound : 3*r+1<512*m) : P r := by
  have p := ((turn i (y:=2^h*z) g.odd
    (by rw [g.down,pow_succ',mul_assoc])).trans (zero_line i h z))
  apply p.mpr
  have e := g.up
  rw [← mul_assoc, ← pow_succ'] at e
  by_cases high : 9≤h+scale a
  · have b : 9≤h+1 := by cases a <;> simp [scale] at high <;> omega
    have c := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) b)
    have k := g.down
    norm_num at c
    have y : 0<z := by
      by_contra! no
      rw [show z=0 by omega,mul_zero] at k
      omega
    exact f.earlier z y (by omega)
  by_cases base : h+scale a=0
  · rw [base,pow_zero,one_mul] at e
    rw [e,add_comm,transport i,pow_succ',mul_assoc,← oddStep i (odd_three o l)]
    exact low
  exact offset_pay i f cost one e (by omega) (by omega)

/-- Both labels of the lift, including which rule can now close it. -/
theorem InverseLift.labels (g : InverseLift u l r h z a)
    (i : Inv P) (f : First P m) (o : u%2=1)
    (low : P (3^l*u)) (cost : 2*(3^l*u)+3<3*m)
    (one : h+scale a=1 → P (2*(3^l*u)+1)) (bound : 3*r+1<512*m)
    (bad : ¬P (6*(3^l*u)+1)) :
    Loss P r ∧ (P (3*r) ↔ a=true) := by
  have j := g.block.normal
  have k := g.block.upper
  simp only [pow_zero, one_mul] at j k
  have b : ¬P (9*(4^l*u)+2) := by
    rwa [iterate i (2*l),nine_fold,← nine,← i _]
  have p : P (4^l*u) := by
    rw [show 4^l=2^(2*l) by rw [pow_mul];rfl, zero_line i]
    cases l with
    | zero => simpa using low
    | succ l =>
      have v := Nat.le_mul_of_pos_left u (show 0<3^l by positivity)
      rw [pow_succ',mul_assoc] at cost
      exact f.earlier _ (by omega) (by omega)
  have w : ¬P (6*r+1) := by
    rw [i _,nine,iterate i (h+3),j]
    exact b
  refine ⟨⟨by have := g.odd;omega,g.pay i f o low cost one bound,w⟩,?_⟩
  rw [iterate i (h+3),k]
  cases a <;> simp [endpoint,p,b]

theorem InverseLift.exclude (g : InverseLift u l r h z a) (d : U s)
    (o : u%2=1) (low : s.P (3^l*u)) (cost : 2*(3^l*u)+3<3*s.m)
    (one : h+scale a=1 → s.P (2*(3^l*u)+1))
    (bad : ¬s.P (6*(3^l*u)+1)) :
    (a=true → ¬Earlier s.m s.w s.u s.c r) ∧
    (a=false → 3*r+1<512*s.m → ¬Grant s r) := by
  have i := d.frame.inv
  have f := d.frame.first
  constructor
  · intro e early
    have w := d.prices.upper
    have j := d.prices.rays.higher
    have k := d.prices.rays.upper
    have hi := d.hi
    have b : 3*r+1<512*s.m := by unfold Earlier at early; omega
    obtain ⟨x,y⟩ := g.labels i f o low cost one b bad
    exact x.high (.join g.odd early x.low (y.mpr e))
  intro e b grant
  obtain ⟨x,y⟩ := g.labels i f o low cost one b bad
  exact Bool.noConfusion (e.symm.trans (y.mp (grant.pay d g.odd x.low)))

theorem InverseLift.below (g : InverseLift u l r h z a) (d : U s)
    (o : u%2=1) (cost : 2*(3^l*u)+1 < s.m) (bad : ¬s.P (6*(3^l*u)+1)) :
    (a=true → ¬Earlier s.m s.w s.u s.c r) ∧
    (a=false → 3*r+1<512*s.m → ¬Grant s r) := by
  have v := odd_three o l
  have k := d.anchor.price.high
  have f := d.frame.first
  exact g.exclude d o (f.earlier _ (by omega) (by omega)) (by omega)
    (fun _ => f.earlier _ (by omega) cost) bad

/-- At m=3T the rejected upper endpoint is forced without any extra assumption. -/
theorem InverseLift.at_first (g : InverseLift u l r h z a) (d : U s)
    (o : u%2=1) (m₀ : s.m=3*(3^l*u)) :
    (a=true → ¬Earlier s.m s.w s.u s.c r) ∧
    (a=false → 3*r+1<512*s.m → ¬Grant s r) := by
  have b := PowerSixTriple.double_bad d.frame.inv d.frame.first
  rw [m₀,show 2*(3*(3^l*u))+1=6*(3^l*u)+1 by ring] at b
  have k := d.anchor.price.high
  exact g.below d o (by omega) b

theorem InverseLift.at_unit (g : InverseLift u l r h z a) (d : U s)
    (o : u%2=1) (m₀ : s.m=6*(3^l*u)+1) :
    (a=true → ¬Earlier s.m s.w s.u s.c r) ∧
    (a=false → 3*r+1<512*s.m → ¬Grant s r) := by
  have b := d.frame.first.missing
  rw [m₀] at b
  have k := d.anchor.price.high
  exact g.below d o (by omega) b

/-- The earliest high index cannot have an earlier inverse within the high band. -/
theorem InverseLift.at_high (g : InverseLift u l r h z true) (d : U s)
    (o : u%2=1) (eq : s.u=3^l*u) (cost : 2*s.u+3<3*s.m)
    (pos : 0<h) (low : s.m≤ r) : s.u≤ r := by
  have b : ¬s.P (6*s.u+1) := d.bad (.inr (.inr ⟨s.u,.inr (.inl rfl),rfl⟩))
  have p : s.P s.u := .start (.inr (.inl rfl))
  rw [eq] at p b cost
  have j := (g.exclude d o p cost (fun e => by simp [scale] at e; omega) b).1 rfl
  exact le_of_not_gt fun q => j (.inr ⟨low,.inl q⟩)

/-- Below 3m the only member of the first high ray which can block
    the second comparison is its base itself. -/
theorem InverseLift.pin (g : InverseLift u l r h z true) (d : U s)
    (o : u%2=1) (cost : 2*(3^l*u)+1 < s.m) (bad : ¬s.P (6*(3^l*u)+1))
    (lo : s.m ≤ r) (hi : r<3*s.m) : s.u = r ∨ s.c ≤ r := by
  have b := (g.below d o cost bad).1 rfl
  by_cases p : s.u=r
  · exact .inl p
  right
  apply le_of_not_gt
  intro small
  refine b (.inr ⟨lo,.inr ⟨?_,small⟩⟩)
  intro j
  cases j with
  | zero => simpa using p
  | succ j =>
    have a := Nat.le_mul_of_pos_left (3*s.u) (show 0<3^j by positivity)
    have c := d.prices.high.lower
    rw [pow_succ, mul_assoc]
    omega

/-- A family in which both r and its cofactor z are above m.
    The new index is 1 modulo 4, outside the previous Index grammar. -/
theorem pin_eight (d : U s) (n : ℕ) (eq : s.m=3^8*(27*n+5)) :
    s.u=262144*n+48545 ∨ s.c ≤ 262144*n+48545 := by
  have g : InverseLift (27*n+5) 7 (262144*n+48545) 1 (196608*n+36409) true := by
    constructor <;> norm_num [scale] <;> omega
  have b := PowerSixTriple.double_bad d.frame.inv d.frame.first
  rw [eq,show 2*(3^8*(27*n+5))+1=6*(3^7*(27*n+5))+1 by ring] at b
  have o := PowerSixShort.shape d.frame.inv d.frame.first
  apply g.pin d _ _ b <;> norm_num at eq ⊢ <;> omega

/-- Here the forced high predecessor is strictly before the high witness. -/
theorem exclude_high_band (d : U s) (n : ℕ) (eq : s.u=162*n+123)
    (cost : 2*s.u+3 < 3*s.m) (lo : s.m ≤ 128*n+97) : False := by
  have g : InverseLift (54*n+41) 1 (128*n+97) 1 (96*n+73) true := by
    constructor <;> norm_num [scale] <;> omega
  have h := g.at_high d (by omega) (by omega) cost (by decide) lo
  omega

#print axioms lift_clock
#print axioms InverseLift.block
#print axioms InverseLift.pay
#print axioms InverseLift.labels
#print axioms InverseLift.exclude
#print axioms InverseLift.below
#print axioms InverseLift.at_first
#print axioms InverseLift.at_unit
#print axioms InverseLift.at_high
#print axioms InverseLift.pin
#print axioms pin_eight
#print axioms exclude_high_band

end CollatzConjecture.PowerPairedPropagation
