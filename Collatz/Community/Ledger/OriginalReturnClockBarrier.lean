import Collatz.Ledger.MixedResiduesMore

/-!
# The two ordinary forward orbits near the physical parent −6

The shortcut orbits of −6 and −55 lie on distinct signed cycles. A common
dyadic perturbation preserves each parity up to its exact valuation. The
only original-pair relation seen on their signed orbits at the same time
is the starting pair. The clocks on the two positive arms are independent.
-/

namespace CollatzConjecture.OriginalReturnClockBarrier

open Function
local notation "T" => shortcutStep

/-- Magnitude of the signed shortcut of a nonpositive integer. -/
private def mag (a : ℕ) := if a%2=0 then a/2 else (3*a-1)/2
private def weight (a : ℕ) := if a%2=0 then 1 else 3
private def gain : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i+1, a => weight a * gain i (mag a)

private theorem gain_odd (i a : ℕ) : Odd (gain i a) := by
  induction i generalizing a with
  | zero => exact (by decide : Odd (1:ℕ))
  | succ i ih =>
    apply Odd.mul _ (ih _)
    unfold weight
    split <;> decide

private theorem gain_add (i j a : ℕ) :
    gain (i+j) a=gain i a*gain j (mag^[i] a) := by
  induction i generalizing a with
  | zero => simp [gain]
  | succ i ih => rw [Nat.succ_add,gain,gain,iterate_succ_apply,ih,Nat.mul_assoc]

private theorem one {x a m : ℕ} (eqn : x+a=2*m) :
    T x+mag a=weight a*m := by
  by_cases e : a%2=0
  · have ex : Even x := Nat.even_iff.mpr (by omega)
    simp only [shortcutStep,ite_eq_left ex,mag,weight,ite_eq_left e,one_mul]
    omega
  · have ex : ¬Even x := fun ev => by have := Nat.even_iff.mp ev; omega
    simp only [shortcutStep,ite_eq_right ex,mag,weight,ite_eq_right e]
    omega

private theorem shift {x a d w : ℕ} (eqn : x+a=2^d*w) (i : ℕ) (bound : i ≤ d) :
    T^[i] x+mag^[i] a=2^(d-i)*(gain i a*w) := by
  induction i generalizing x a d w with
  | zero => simpa [gain]
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      have nxt := one (m:=2^d*w) (x:=x) (a:=a) (by rw [eqn,pow_succ]; ring)
      rw [show weight a*(2^d*w)=2^d*(weight a*w) by ring] at nxt
      rw [iterate_succ_apply,iterate_succ_apply,Nat.succ_sub_succ,gain]
      rw [ih nxt (by omega)]
      ring

private def lows : List ℕ := [6,3,4,2,1]
private def highs : List ℕ := [55,82,41,61,91,136,68,34,17,25,37]

private theorem stays (s : List ℕ) (stable : s.all (fun a => decide (mag a∈s))=true)
    {a : ℕ} (mem : a∈s) (i : ℕ) : mag^[i] a∈s := by
  induction i with
  | zero => exact mem
  | succ i ih => rw [iterate_succ_apply']; exact of_decide_eq_true (List.all_eq_true.mp stable _ ih)

private theorem low_at (i : ℕ) : mag^[4+i] 6=1 := by
  rw [Nat.add_comm,iterate_add_apply,show mag^[4] 6=1 by decide]
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',ih]; decide

private theorem low_matching {i : ℕ} (hit : mag^[i] 6=6 ∨ mag^[i] 6=4) : i=0 ∨ i=2 := by
  by_cases small : i<4
  · interval_cases i <;> revert hit <;> decide
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    rw [low_at] at hit
    omega

private theorem cut (i j : ℕ) :
    let a:=mag^[i] 6; let b:=mag^[j] 55
    a%128≠b%128 ∧ a%128≠(9*b+1)%128 ∧
      (b%128=(9*a+1)%128 → b=9*a+1 ∧ (a=6 ∨ a=4)) := by
  let ok (a b : ℕ) := a%128≠b%128 ∧ a%128≠(9*b+1)%128 ∧
      (b%128=(9*a+1)%128 → b=9*a+1 ∧ (a=6 ∨ a=4))
  have table : lows.all (fun a => highs.all (fun b => decide (ok a b)))=true := by decide
  have lo := stays lows (by decide) (a:=6) (by decide) i
  have hi := stays highs (by decide) (a:=55) (by decide) j
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ lo) _ hi)

private theorem val {d p n : ℕ} (op : Odd p) (eqn : n=2^d*p) : n.factorization 2=d := by
  have pp : p≠0 := by rw [Nat.odd_iff] at op; omega
  have nd : ¬2∣p := Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp op)
  rw [eqn,Nat.factorization_mul (by positivity) pp,Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd nd,Nat.add_zero]

/-- The two independent forward windows have no intersection and no reversed
original-pair relation; a straight return must be the original pair at time zero. -/
structure Barrier (B H : ℕ) : Prop where
  apart : ∀ i ≤ H, ∀ j ≤ H, T^[i] B ≠ T^[j] (9*B-1)
  reversed : ∀ i ≤ H, ∀ j ≤ H, T^[i] B+1 ≠ 9*T^[j] (9*B-1)
  straight : ∀ i ≤ H, ∀ j ≤ H, T^[j] (9*B-1)+1=9*T^[i] B → i=0 ∧ j=0

private def Clear (B i j : ℕ) : Prop :=
  T^[i] B ≠ T^[j] (9*B-1) ∧ T^[i] B+1 ≠ 9*T^[j] (9*B-1) ∧
    (T^[j] (9*B-1)+1=9*T^[i] B → i=0 ∧ j=0)

private theorem early {B d w i j : ℕ} (bp : 0<B) (ow : Odd w)
    (row : B+6=2^d*w) (il : i+7 ≤ d) (jl : j+7 ≤ d) : Clear B i j := by
  let x:=T^[i] B
  let y:=T^[j] (9*B-1)
  let a:=mag^[i] 6
  let b:=mag^[j] 55
  have ub : 9*B-1+55=2^d*(9*w) := by rw [show 9*B-1+55=9*(B+6) by omega,row]; ring
  have l : x+a=2^(d-i)*(gain i 6*w) := shift row i (by omega)
  have h : y+b=2^(d-j)*(gain j 55*(9*w)) := shift ub j (by omega)
  have lc : 128∣x+a := by
    rw [l]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 7 ≤ d-i)) _
  have hc : 128∣y+b := by
    rw [h]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 7 ≤ d-j)) _
  obtain ⟨lq,lr⟩ := lc
  obtain ⟨hq,hr⟩ := hc
  obtain ⟨apart,rev,allowed⟩ := cut i j
  change a%128≠b%128 at apart
  change a%128≠(9*b+1)%128 at rev
  change b%128=(9*a+1)%128 → b=9*a+1 ∧ (a=6 ∨ a=4) at allowed
  change x≠y ∧ x+1≠9*y ∧ (y+1=9*x → _)
  refine ⟨fun eqn => apart (by omega),fun eqn => rev (by omega),?_⟩
  intro eqn
  obtain ⟨ab,small⟩ := allowed (by omega)
  have nine : y+b=2^(d-i)*(9*(gain i 6*w)) := by
    rw [show y+b=9*(x+a) by omega,l];ring
  have v1 := val ((show Odd (9:ℕ) by decide).mul ((gain_odd i 6).mul ow)) nine
  have v2 := val ((gain_odd j 55).mul ((show Odd (9:ℕ) by decide).mul ow)) h
  have same : i=j := by omega
  subst j
  rcases low_matching small with zero|two
  · exact ⟨zero,zero⟩
  · subst i
    change mag^[2] 55=9*mag^[2] 6+1 at ab
    exact False.elim (by revert ab; decide)

/-- Seven bits beyond any prescribed window suffice for every positive
parent in the same dyadic class, with arbitrary positive size. -/
theorem of_dvd {B H : ℕ} (bp : 0<B) (wall : 2^(H+7)∣B+6) : Barrier B H := by
  obtain ⟨q,hq⟩ := wall
  have nz : q≠0 := by rintro rfl; simp at hq
  obtain ⟨e,w,odd,eqn⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have row : B+6=2^(H+7+e)*w := by rw [hq,eqn,pow_add]; ring
  have all (i : ℕ) (hi : i ≤ H) (j : ℕ) (hj : j ≤ H) :=
    early (i:=i) (j:=j) bp odd row (by omega) (by omega)
  exact ⟨fun i hi j hj => (all i hi j hj).1,
    fun i hi j hj => (all i hi j hj).2.1, fun i hi j hj => (all i hi j hj).2.2⟩

/-- Every strict positive two-arm return in either orientation uses a clock
outside the indicated box. -/
theorem Barrier.no_strict {B H C i j : ℕ} (bar : Barrier B H) (hi : i ≤ H) (hj : j ≤ H)
    (cp : 0<C) (lt : C<B) :
    ¬((T^[i] B=C ∧ T^[j] (9*B-1)=9*C-1) ∨ (T^[i] B=9*C-1 ∧ T^[j] (9*B-1)=C)) := by
  rintro (⟨lo,up⟩|⟨lo,up⟩)
  · obtain ⟨rfl,_⟩ := bar.straight i hi j hj (by omega)
    change B=C at lo
    omega
  · exact bar.reversed i hi j hj (by omega)

private theorem factors {x a d w : ℕ} (eqn : x+a=2^d*w) (i : ℕ) (lim : i ≤ d) :
    ∃ k, x+a=2^i*k ∧ T^[i] x+mag^[i] a=gain i a*k := by
  refine ⟨2^(d-i)*w,?_,?_⟩
  · rw [eqn,←Nat.mul_assoc,←pow_add,show i+(d-i)=d by omega]
  · rw [shift eqn i lim];ring

private theorem high_block (k : ℕ) :
    mag^[11*k] 55=55 ∧ gain (11*k) 55=2187^k := by
  induction k with
  | zero => simp [gain]
  | succ k ih =>
    rw [Nat.mul_succ,gain_add,show 11*k+11=11+11*k by omega,
      iterate_add_apply,ih.1,ih.2,show mag^[11] 55=55 by decide,
      show gain 11 55=2187 by decide,pow_succ]
    exact ⟨rfl,rfl⟩

private theorem upper_expands {j : ℕ} (large : 231 ≤ j) : 9*2^j ≤ 8*gain j 55 := by
  let k:=j/11
  let r:=j%11
  have er : j=11*k+r := by dsimp [k,r];omega
  have rk : r<11 := Nat.mod_lt _ (by decide)
  have small : 81*2^r ≤ 256*gain r 55 := by interval_cases r <;> decide
  have grow (s : ℕ) : (9*256)*2048^(21+s) ≤ (8*81)*2187^(21+s) := by
    rw [pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have kbig : 21 ≤ k := by dsimp [k];omega
  obtain ⟨t,kt⟩ := Nat.exists_eq_add_of_le kbig
  have h := grow t
  rw [←kt] at h
  rw [er,gain_add,(high_block k).1,(high_block k).2,pow_add,pow_mul,
    show (2:ℕ)^11=2048 by decide]
  have scaled : 256*(9*(2048^k*2^r)) ≤ 256*(8*(2187^k*gain r 55)) := by
    calc
      256*(9*(2048^k*2^r)) = ((9*256)*2048^k)*2^r := by ring
      _ ≤ ((8*81)*2187^k)*2^r := Nat.mul_le_mul_right _ h
      _ = (8*2187^k)*(81*2^r) := by ring
      _ ≤ (8*2187^k)*(256*gain r 55) := Nat.mul_le_mul_left _ small
      _ = 256*(8*(2187^k*gain r 55)) := by ring
  omega

private theorem gain_one (i : ℕ) : gain i 1=3^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [gain,show mag 1=1 by decide,show weight 1=3 by decide,ih,pow_succ];ring

private theorem lower_expands {i : ℕ} (large : 30 ≤ i) : 256*2^i ≤ gain i 6 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [pow_add,gain_add,show mag^[30] 6=1 by decide,gain_one,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

private theorem center_bound {a : ℕ} (mem : a∈highs) : a ≤ 136 := by
  exact of_decide_eq_true (List.all_eq_true.mp (by decide : highs.all (fun b => decide (b ≤ 136))=true) _ mem)

private theorem ternary {B d w i j : ℕ} (bp : 0<B) (row : B+6=2^d*w)
    (il : i ≤ d) (jl : j ≤ d) (li : 8 ≤ i) (hi : 11 ≤ j) : Clear B i j := by
  have ub : 9*B-1+55=2^d*(9*w) := by rw [show 9*B-1+55=9*(B+6) by omega,row];ring
  have i4 : mag^[i] 6=1 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    exact low_at t
  have gd : 243∣gain i 6 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le li
    rw [gain_add,show gain 8 6=243 by decide]; exact dvd_mul_right _ _
  have hd : 243∣gain j 55 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [gain_add,show gain 11 55=2187 by decide]
    exact dvd_mul_of_dvd_left (by decide : 243∣2187) _
  obtain ⟨l,_,el⟩ := factors row i il
  obtain ⟨h,_,eh⟩ := factors ub j jl
  have ld : 243∣T^[i] B+1 := by rw [←i4,el];exact dvd_mul_of_dvd_left gd _
  have ud : 243∣T^[j] (9*B-1)+mag^[j] 55 := by rw [eh];exact dvd_mul_of_dvd_left hd _
  let b:=mag^[j] 55
  have member := stays highs (by decide) (a:=55) (by decide) j
  have phases : b%243≠1 ∧ b%243≠10 ∧ (9*b)%243≠0 :=
    of_decide_eq_true (List.all_eq_true.mp (by decide : highs.all (fun n =>
      decide (n%243≠1 ∧ n%243≠10 ∧ (9*n)%243≠0))=true) _ member)
  change 243∣T^[j] (9*B-1)+b at ud
  obtain ⟨p,hp⟩ := ld
  obtain ⟨q,hq⟩ := ud
  unfold Clear
  omega

/-- Through the exact valuation there is no successful pair of clocks.
Short prefixes are controlled dyadically. After the lower eight and upper
eleven steps the residual phases are incompatible modulo 243. -/
theorem full {B d w : ℕ} (bp : 0<B) (large : 244 ≤ d) (ow : Odd w)
    (row : B+6=2^d*w) : Barrier B d := by
  obtain ⟨r,er⟩ := ow
  have wp : 0<w := by omega
  have big : 256 ≤ B+6 := by
    have a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 8 ≤ d by omega)
    have b := Nat.le_mul_of_pos_right (2^d) wp
    change 256 ≤ 2^d at a
    omega
  have ub : 9*B-1+55=2^d*(9*w) := by rw [show 9*B-1+55=9*(B+6) by omega,row];ring
  have both (i j : ℕ) (il : i ≤ d) (jl : j ≤ d) : Clear B i j := by
    by_cases li : 8 ≤ i
    · by_cases hj : 11 ≤ j
      · exact ternary bp row il jl li hj
      · by_cases ie : i+7 ≤ d
        · exact early bp ⟨r,er⟩ row ie (by omega)
        · have low := lower_expands (i:=i) (by omega)
          have small : gain j 55 ≤ 3*2^j := by interval_cases j <;> decide
          obtain ⟨l,el,vl⟩ := factors row i il
          obtain ⟨h,eh,vh⟩ := factors ub j jl
          have la := Nat.mul_le_mul_right l low
          rw [Nat.mul_assoc,←el,←vl] at la
          have ha := Nat.mul_le_mul_right h small
          rw [Nat.mul_assoc,←eh,←vh] at ha
          have a : mag^[i] 6=1 := by
            obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
            exact low_at _
          unfold Clear
          omega
    · by_cases je : j+7 ≤ d
      · exact early bp ⟨r,er⟩ row (by omega) je
      · have rate := upper_expands (j:=j) (by omega)
        have small : gain i 6 ≤ 2^i := by interval_cases i <;> decide
        obtain ⟨l,el,vl⟩ := factors row i il
        obtain ⟨h,eh,vh⟩ := factors ub j jl
        have la := Nat.mul_le_mul_right l small
        rw [←el,←vl] at la
        have ha := Nat.mul_le_mul_right h rate
        rw [Nat.mul_assoc,Nat.mul_assoc,←eh,←vh] at ha
        have b := center_bound (stays highs (by decide) (a:=55) (by decide) j)
        unfold Clear
        omega
  exact ⟨fun i hi j hj => (both i j hi hj).1,fun i hi j hj => (both i j hi hj).2.1,
    fun i hi j hj => (both i j hi hj).2.2⟩

end CollatzConjecture.OriginalReturnClockBarrier
