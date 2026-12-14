import Collatz.Community.Ledger.HeavyLockUniversalRectangles
namespace CollatzConjecture.HeavyLockEighteenBlocks
open Function HeavyLockUpperRectangle
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

def dil (v : ℚ) (x : Row) : Row := (x.1,v*x.2)
private theorem commute (v : ℚ) (x : Row) : turn (dil v x)=dil v (turn x) := by
  apply Prod.ext
  · rfl
  · unfold turn dil;simp;ring
private theorem commute_iter (j : ℕ) (v : ℚ) (x : Row) : turn^[j] (dil v x)=dil v (turn^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih,commute,iterate_succ_apply']

private theorem eq_run (k : ℕ) (x : Row) : turn^[k] x=run k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply];exact ih _

private theorem many {x : Row} {f : ℚ} (lap : turn^[18] x=dil f x) (k : ℕ) :
    turn^[18*k] x=dil (f^k) x := by
  induction k with
  | zero => simp [dil]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,commute_iter,lap,pow_succ]
    apply Prod.ext
    · rfl
    · unfold dil;simp;ring

private theorem decompose {x : Row} {cut j : ℕ} {f : ℚ} (start : cut≤j)
    (lap : turn^[18] (turn^[cut] x)=dil f (turn^[cut] x)) :
    ∃ y∈outputs x cut 18, turn^[j] x=dil (f^((j-cut)/18)) y := by
  let k:=(j-cut)/18
  let r:=(j-cut)%18
  have h : j=r+18*k+cut := by dsimp [r,k];omega
  refine ⟨turn^[cut+r] x,listed (by dsimp [r];omega),?_⟩
  conv_lhs => rw [h]
  rw [iterate_add_apply,iterate_add_apply,many lap,commute_iter,show cut+r=r+cut by omega,iterate_add_apply]

def f : ℚ := (3/4)^9
def g : ℚ := (9/8)^6
private theorem left_lap : turn^[18] (turn^[18] firstL)=dil f (turn^[18] firstL) := by
  simp only [eq_run];decide +kernel
private theorem right_lap : turn^[18] (turn^[10] firstR)=dil g (turn^[10] firstR) := by
  simp only [eq_run];decide +kernel

private theorem left_early : (outputs firstL 0 18).all
    (fun x=>decide ((x.1:ℚ)≤19000 ∧ x.2≤616))=true := by decide +kernel
private theorem left_late : (outputs firstL 18 18).all
    (fun x=>decide ((x.1:ℚ)≤1458 ∧ 0≤x.2 ∧ x.2≤44))=true := by decide +kernel
private theorem right_early : (outputs firstR 0 10).all
    (fun x=>decide ((-7300:ℚ)≤x.1 ∧ 324≤x.2))=true := by decide +kernel
private theorem right_late : (outputs firstR 10 18).all
    (fun x=>decide ((-7300:ℚ)≤x.1 ∧ 900≤x.2))=true := by decide +kernel

private theorem contracts {p k : ℕ} (h : p≤k) : 0≤f^k ∧ (2:ℚ)^p*f^k≤1 := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le h
  have hp : 0≤f := by norm_num [f]
  have small : f≤1 := by norm_num [f]
  have half : 2*f≤1 := by norm_num [f]
  refine ⟨pow_nonneg hp _,?_⟩
  calc
    _ = (2*f)^p*f^r := by rw [mul_pow,pow_add];ring
    _ ≤ 1*1 := mul_le_mul (pow_le_one₀ (by positivity) half) (pow_le_one₀ hp small) (pow_nonneg hp r) (by norm_num)
    _ = 1 := by norm_num
private theorem expands {p k : ℕ} (h : p≤k) : (2:ℚ)^p≤g^k := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le h
  have pos : (1:ℚ)≤g := by norm_num [g]
  have twice : (2:ℚ)≤g := by norm_num [g]
  rw [pow_add]
  calc (2:ℚ)^p ≤ g^p := pow_le_pow_left₀ (by norm_num) twice _
       _ ≤ g^p*g^r := le_mul_of_one_le_right (pow_nonneg (by linarith) _) (one_le_pow₀ pos)

theorem prefix_bounds (j : ℕ) {E : ℚ} (big : 940≤E) :
    val (turn^[j] firstL) E≤640*E ∧ 300*E<val (turn^[j] firstR) E := by
  constructor
  · by_cases early : j<18
    · have m : turn^[j] firstL∈outputs firstL 0 18 := by simpa using listed (x:=firstL) (start:=0) early
      obtain ⟨a,b⟩:=of_decide_eq_true ((List.all_eq_true.mp left_early) _ m)
      unfold val; nlinarith [mul_le_mul_of_nonneg_right b (by linarith : 0≤E)]
    obtain ⟨y,m,h⟩:=decompose (by omega : 18≤j) left_lap
    obtain ⟨a,b,c⟩:=of_decide_eq_true ((List.all_eq_true.mp left_late) _ m)
    obtain ⟨fn,fh⟩:=contracts (p:=0) (Nat.zero_le ((j-18)/18))
    have f1 : f^((j-18)/18)≤1 := by simpa using fh
    rw [h];unfold val dil;simp only
    have small:=mul_le_mul_of_nonneg_right f1 b
    nlinarith [mul_le_mul_of_nonneg_right (show f^((j-18)/18)*y.2≤44 by linarith) (by linarith : 0≤E)]
  · by_cases early : j<10
    · have m : turn^[j] firstR∈outputs firstR 0 10 := by simpa using listed (x:=firstR) (start:=0) early
      obtain ⟨a,b⟩:=of_decide_eq_true ((List.all_eq_true.mp right_early) _ m)
      unfold val;nlinarith [mul_le_mul_of_nonneg_right b (by linarith : 0≤E)]
    obtain ⟨y,m,h⟩:=decompose (by omega : 10≤j) right_lap
    obtain ⟨a,b⟩:=of_decide_eq_true ((List.all_eq_true.mp right_late) _ m)
    have g1 : 1≤g^((j-10)/18) := by simpa using expands (p:=0) (Nat.zero_le ((j-10)/18))
    rw [h];unfold val dil;simp only
    have grow:=mul_le_mul_of_nonneg_right g1 (by linarith : (0:ℚ)≤y.2)
    nlinarith [mul_le_mul_of_nonneg_right (show 900≤g^((j-10)/18)*y.2 by linarith) (by linarith : 0≤E)]

theorem edge {H p : ℕ} {E : ℚ} (span : 18*p+12≤H) (price : 4096*(2:ℚ)^p≤E) :
    (2:ℚ)^p*(val (turn^[H+6] firstL) E+729)<300*E ∧
    (2:ℚ)^p*(640*E)<val (turn^[H+6] firstR) E := by
  have pp : (1:ℚ)≤2^p := one_le_pow₀ (by norm_num)
  have ep : 0≤E := by linarith
  constructor
  · obtain ⟨y,m,h⟩:=decompose (by omega : 18≤H+6) left_lap
    obtain ⟨a,b,c⟩:=of_decide_eq_true ((List.all_eq_true.mp left_late) _ m)
    obtain ⟨_,fac⟩:=contracts (show p≤(H+6-18)/18 by omega)
    have wa : (2:ℚ)^p*((y.1:ℚ)+729)≤2^p*2187 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have wb : 2^p*(f^((H+6-18)/18)*y.2)≤44 := by
      rw [←mul_assoc];exact (mul_le_mul_of_nonneg_right fac b).trans (by simpa using c)
    rw [h];unfold val dil;simp only
    nlinarith [mul_le_mul_of_nonneg_right wb ep]
  · obtain ⟨y,m,h⟩:=decompose (by omega : 10≤H+6) right_lap
    obtain ⟨a,b⟩:=of_decide_eq_true ((List.all_eq_true.mp right_late) _ m)
    have fac:=expands (show p≤(H+6-10)/18 by omega)
    have wb : 2^p*900≤g^((H+6-10)/18)*y.2 := mul_le_mul fac b (by norm_num) (pow_nonneg (by norm_num [g]) _)
    rw [h];unfold val dil;simp only
    nlinarith [mul_le_mul_of_nonneg_right wb ep,mul_le_mul_of_nonneg_right pp ep]

#print axioms edge
end CollatzConjecture.HeavyLockEighteenBlocks
