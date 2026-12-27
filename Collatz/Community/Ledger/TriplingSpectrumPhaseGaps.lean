import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic
import Collatz.Community.Ledger.TriplingSpectrumHeightBand
import Collatz.Community.Ledger.TriplingSparseTowerDecodingCore

/-! Economic spacing and completeness of finite upper-word spectra, Principia part lean-16654e8ada4f. The path and the phase propagation are due to @edwinhou. -/
namespace CollatzConjecture.TriplingSpectrumAudit

/-- Exact order lower bound for a difference of two funded phases.
The zero exponent also satisfies the divisibility conclusion. -/
private theorem period_of_one {s k : ℕ} (pos : 0 < s) (one : 2^k ≡ 1 [MOD 3^s]) :
    2 * 3^(s-1) ∣ k := by
  by_cases zero : k = 0
  · simp [zero]
  have mod3 := one.of_dvd (show 3^1 ∣ 3^s from Nat.pow_dvd_pow 3 pos)
  have even : Even k := by
    rcases Nat.even_or_odd k with even | ⟨j, eq⟩
    · exact even
    · have four := (show 4 ≡ 1 [MOD 3] by decide).pow j
      have two := four.mul_right 2
      have mod3' : (2^(2*j) * 2) ≡ 1 [MOD 3] := by
        simpa only [show k = 2*j+1 by omega, pow_succ (2:ℕ) (2*j), pow_one] using mod3
      rw [pow_mul, show (2:ℕ)^2=4 by decide] at mod3'
      simp only [one_pow, Nat.one_mul] at two
      exact False.elim ((by decide : ¬ (2 ≡ 1 [MOD 3])) (two.symm.trans mod3'))
  obtain ⟨j, hj⟩ := even
  have kj : k = 2*j := by omega
  have jp : j ≠ 0 := by omega
  have period : (1:ℕ) ≡ 4^j [MOD 3^s] := by
    simpa only [kj, pow_mul, show (2:ℕ)^2=4 by decide] using one.symm
  have growth : 1 < (4:ℕ)^j := Nat.one_lt_pow jp (by decide)
  have divisor := (Nat.modEq_iff_dvd' growth.le).mp period
  have lift := Nat.multiplicity_pow_sub_pow (p:=3) (x:=4) (y:=1)
    (by decide) (by decide) (by decide) (by decide) jp
  have mult3 : multiplicity (3:ℕ) 3 = 1 :=
    multiplicity_eq_of_emultiplicity_eq_some (Nat.Prime.emultiplicity_self (by decide : Nat.Prime 3))
  simp only [one_pow, show (4:ℕ)-1=3 by decide, mult3] at lift
  have fin : FiniteMultiplicity 3 ((4:ℕ)^j-1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, by omega⟩
  have lower := fin.le_multiplicity_of_pow_dvd divisor
  rw [kj]
  exact Nat.mul_dvd_mul_left 2 (pow_dvd_of_le_multiplicity (by omega))

/-- Two upper words on a common operand sharing s ternary digits force their
doubling counts to differ by a full multiplicative period. -/
theorem common_phase_period {Z d a s : ℕ} (da : d ≤ a) (pos : 0 < s)
    (first : 3^s ∣ 2^d*Z+1) (last : 3^s ∣ 2^a*Z+1) :
    2*3^(s-1) ∣ a-d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le da
  have modFirst := Nat.modEq_zero_iff_dvd.mpr first
  have modLast := Nat.modEq_zero_iff_dvd.mpr last
  have eq : 2^k ≡ 1 [MOD 3^s] := calc
    2^k ≡ (2^a*Z+1) + 2^k [MOD 3^s] := by simpa using (modLast.add_right (2^k)).symm
    _ = 2^k*(2^d*Z+1) + 1 := by rw [hk, pow_add]; ring
    _ ≡ 1 [MOD 3^s] := by simpa using ((modFirst.mul_left (2^k)).add_right 1)
  simpa [hk] using period_of_one pos eq

#print axioms common_phase_period

def Affordable (B a : ℕ) : Prop := ∃ H, Funded B a H

theorem height_gt_exponent {B a H : ℕ} (buy : Funded B a H) : a < H := by
  obtain ⟨u, y, up, yp, ter, dy, fee⟩ := buy
  by_contra! ha
  have four : 3^H ≤ (4:ℕ)^H := Nat.pow_le_pow_left (by decide) H
  have scaled : 3^H ≤ 2^a * 2^H := by
    calc
      _ ≤ 4^H := four
      _ = 2^H * 2^H := by rw [show (4:ℕ)=2*2 by decide, mul_pow]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)
  have bound : 3^H*u ≤ 2^a*(6*B-1) := calc
    _ ≤ (2^a*2^H)*u := Nat.mul_le_mul_right _ scaled
    _ = 2^a*(y+1) := by rw [Nat.mul_assoc, dy]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem phase_of_height {B a H s : ℕ} (buy : Funded B a H) (hs : s ≤ H) :
    3^s ∣ 2^a*(6*B-1)+1 := by
  obtain ⟨u, _, _, _, ter, _, _⟩ := buy
  exact (Nat.pow_dvd_pow 3 hs).trans ⟨u, ter.symm⟩

theorem affordable_gap {B d a : ℕ} (da : d < a) (first : Affordable B d)
    (last : Affordable B a) : d + 2*3^d ≤ a := by
  obtain ⟨D, hd⟩ := first
  obtain ⟨A, ha⟩ := last
  have dt := height_gt_exponent hd
  have at' := height_gt_exponent ha
  have period := common_phase_period da.le (by omega : 0 < d+1)
    (phase_of_height hd (by omega : d+1 ≤ D))
    (phase_of_height ha (by omega : d+1 ≤ A))
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt da) period
  simp only [Nat.add_sub_cancel] at gap
  omega

open TriplingSparseExponentTower in
theorem gap_after_prescribed_phase {B d a : ℕ} (hd : 4 ≤ d) (da : d < a)
    (pd : Affordable B d) (pa : Affordable B a)
    (phase : 3^(2*d+34) ∣ 2^d*(6*B-1)+1) : d + stride d ≤ a := by
  have initial := affordable_gap da pd pa
  have big (j : ℕ) (h : 4 ≤ j) : j+34 ≤ 2*3^j := by
    induction j, h using Nat.le_induction with
    | base => decide
    | succ j h ih => rw [pow_succ]; omega
  obtain ⟨A, hA⟩ := pa
  have ht := height_gt_exponent hA
  have enough := big d hd
  have period := common_phase_period da.le (by omega : 0 < 2*d+34) phase
    (phase_of_height hA (by omega : 2*d+34 ≤ A))
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt da) period
  rw [show 2*d+34-1=2*d+33 by omega] at gap
  unfold stride
  omega

open TriplingSparseExponentTower TriplingSparseBranchingTower in
theorem no_paid_between {B d a t : ℕ} (hd : 4 ≤ d) (choice : Choice d t)
    (left : Affordable B d) (right : Affordable B (jump d t))
    (phase : 3^(2*d+34) ∣ 2^d*(6*B-1)+1)
    (lo : d < a) (hi : a < jump d t) : ¬ Affordable B a := by
  intro middle
  have step := gap_after_prescribed_phase hd lo left middle phase
  have space := affordable_gap hi middle right
  have price := choice.2.2
  have monotone := Nat.pow_le_pow_right (by decide : 0 < 3) step
  unfold jump at space
  omega

#print axioms no_paid_between
open TriplingSparseExponentTower TriplingSparseBranchingTower

def maxHeight (d : ℕ) := 2*d+34

/-- Propagation of phases down the path, from @edwinhou's n-4cf304177c. -/
private theorem jump_phase {d t z : ℕ} (last : 3^(maxHeight (jump d t))∣2^(jump d t)*z+1) :
    3^(maxHeight d)∣2^d*z+1 := by
  have depth : maxHeight d ≤ maxHeight (jump d t) := by unfold maxHeight jump;omega
  have truncate := (pow_dvd_pow 3 depth).trans last
  have ord := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (maxHeight d))
  have phi : (3^(maxHeight d)).totient=stride d := by
    rw [maxHeight,show 2*d+34=2*d+33+1 by omega,Nat.totient_prime_pow_succ Nat.prime_three]
    simp [stride,Nat.mul_comm]
  rw [phi] at ord
  have lift := (((ord.pow t).mul_left (2^d)).mul_right z).add_right 1
  rw [one_pow,Nat.mul_one,←pow_mul,←pow_add,Nat.mul_comm (stride d) t] at lift
  exact Nat.modEq_zero_iff_dvd.mp (lift.symm.trans (Nat.modEq_zero_iff_dvd.mpr truncate))


private theorem gain_at_max {d : ℕ} (hd : 4 ≤ d) :
    6*196609*2^(d+maxHeight d) ≤ 3^(maxHeight d) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d h ih =>
    have h₂ : d+1+maxHeight (d+1) = (d+maxHeight d)+3 := by unfold maxHeight; omega
    have h₃ : maxHeight (d+1) = maxHeight d+2 := by unfold maxHeight; omega
    rw [h₂, h₃, pow_add (2:ℕ) (d+maxHeight d) 3, pow_add (3:ℕ) (maxHeight d) 2]
    norm_num only [show (2:ℕ)^3=8 by decide, show (3:ℕ)^2=9 by decide]
    nlinarith only [ih, Nat.zero_le (3^maxHeight d)]

private theorem path_mono {b n : ℕ} (f : ℕ → ℕ) (i : ℕ) (hi : i ≤ n) :
    path b f i ≤ path b f n :=
  (monotone_nat_of_le_succ (fun j => show path b f j ≤ path b f (j+1) from Nat.le_add_right ..)) hi

private theorem path_phases {b n Z : ℕ} {f : ℕ → ℕ}
    (terminal : 3^(maxHeight (path b f n)) ∣ 2^(path b f n)*Z+1) :
    ∀ i ≤ n, 3^(maxHeight (path b f i)) ∣ 2^(path b f i)*Z+1 := by
  induction n with
  | zero => intro i hi; simpa [Nat.eq_zero_of_le_zero hi] using terminal
  | succ n ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · simpa [eq] using terminal
    · exact ih (jump_phase terminal) i (by omega)

/-- On a physical upper operand, the terminal phase and shell size imply
that the only funded exponents in the full closed interval are the chosen
nodes. Only admissibility of the finite prefix is assumed. -/
theorem paid_on_path_iff {b n B : ℕ} (f : ℕ → ℕ) (hb : 4 ≤ b)
    (ok : ∀ i < n, Choice (path b f i) (f i))
    (phase : 3^(maxHeight (path b f n)) ∣ 2^(path b f n)*(6*B-1)+1)
    (shell : 196609*(3^(maxHeight (path b f n)) + 2^(path b f n + maxHeight (path b f n))) < B) :
    ∀ a, b ≤ a → a ≤ path b f n →
      (Affordable B a ↔ ∃ i ≤ n, a = path b f i) := by
  have earlier := path_phases phase
  have large (i : ℕ) : 4 ≤ path b f i :=
    hb.trans (path_mono (b:=b) f 0 (Nat.zero_le i))
  have pays (i : ℕ) (hi : i ≤ n) : Affordable B (path b f i) := by
    have le := path_mono (b:=b) f i hi
    have leH : maxHeight (path b f i) ≤ maxHeight (path b f n) := by
      unfold maxHeight
      omega
    have subShell := lt_of_le_of_lt (Nat.mul_le_mul_left 196609 (Nat.add_le_add
      (Nat.pow_le_pow_right (by decide : 0 < 3) leH)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add le leH)))) shell
    exact ⟨_, (funded_iff subShell).mpr ⟨earlier i hi, gain_at_max (large i)⟩⟩
  intro a lo hi
  constructor
  · intro paid
    have found : ∃ i, i ≤ n ∧ a ≤ path b f i := ⟨n, le_rfl, hi⟩
    obtain ⟨j, hj, minimal⟩ : ∃ j, (j ≤ n ∧ a ≤ path b f j) ∧
        ∀ i < j, ¬(i ≤ n ∧ a ≤ path b f i) :=
      ⟨Nat.find found, Nat.find_spec found, fun _ h => Nat.find_min found h⟩
    by_cases eq : a = path b f j
    · exact ⟨j, hj.1, eq⟩
    have pos : 0 < j := by
      by_contra! zero
      have j0 : j=0 := by omega
      simp only [j0, path] at hj eq
      omega
    have pre : j-1 < j := by omega
    have prev : path b f (j-1) < a := by
      by_contra! contrary
      exact minimal _ pre ⟨by omega, contrary⟩
    have link : path b f j = jump (path b f (j-1)) (f (j-1)) := calc
      _ = path b f ((j-1)+1) := congrArg (path b f) (show j=(j-1)+1 by omega)
      _ = _ := rfl
    have right := pays j hj.1
    rw [link] at right
    have beyond : a < jump (path b f (j-1)) (f (j-1)) := by rw [←link]; omega
    exact False.elim (no_paid_between (large _) (ok (j-1) (by omega))
      (pays _ (by omega)) right (earlier _ (by omega)) prev beyond paid)
  · rintro ⟨i, bounded, at_node⟩
    rw [at_node]
    exact pays i bounded

#print axioms paid_on_path_iff

/-- The original comparison price forces at least four inverse tripling steps. -/
theorem four_le_height {B a H : ℕ} (buy : Funded B a H) : 4 ≤ H := by
  obtain ⟨u, y, up, yp, ter, dy, fee⟩ := buy
  by_contra! small
  have small3 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : H ≤ 3)
  have u_le : u ≤ y+1 := by
    rw [dy]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have bound : 3^H*u ≤ 27*(y+1) := Nat.mul_le_mul small3 u_le
  have source : 6*B-1 ≤ 2^a*(6*B-1) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- Any funded exponent at a seed phase lies at or above the seed. -/
theorem seed_le_of_paid {r B b a : ℕ} (hr : 3 ≤ r) (seed : b+14 = 2*3^r)
    (phase : 3^(maxHeight b) ∣ 2^b*(6*B-1)+1) (paid : Affordable B a) : b ≤ a := by
  by_contra! before
  obtain ⟨H, buy⟩ := paid
  have gt := height_gt_exponent buy
  have four := four_le_height buy
  let s := min H (r+1)
  have small : s ≤ H := min_le_left .. 
  have smallR : s ≤ r+1 := min_le_right ..
  have pos : 0 < s := by dsimp [s]; omega
  have grow := Nat.lt_pow_self (n:=r) (by decide : 1<3)
  have fits : s ≤ maxHeight b := by unfold maxHeight; omega
  have period := common_phase_period before.le pos (phase_of_height buy small)
    ((Nat.pow_dvd_pow 3 fits).trans phase)
  have original : 2*3^(s-1) ∣ b+14 := by
    rw [seed]
    exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))
  have diff := Nat.dvd_sub original period
  rw [show b+14-(b-a)=a+14 by omega] at diff
  have floor := Nat.le_of_dvd (by omega : 0<a+14) diff
  by_cases cut : r+1 ≤ H
  · have eq : s-1=r := by dsimp [s]; omega
    rw [eq] at floor
    omega
  · have eq : s=H := by dsimp [s]; omega
    have room (h : ℕ) (hh : 4 ≤ h) : h+14 ≤ 2*3^(h-1) := by
      induction h,hh using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        rw [show j+1-1=(j-1)+1 by omega,pow_succ]
        omega
    rw [eq] at floor
    have := room H four
    omega

/-- With the bit bound of the physical shell, affordability on all natural
exponents is precisely membership in the prescribed finite path. -/
theorem complete_paid_spectrum {r b n B : ℕ} (f : ℕ → ℕ) (hr : 3 ≤ r)
    (seed : b+14 = 2*3^r)
    (ok : ∀ i < n, Choice (path b f i) (f i))
    (phase : 3^(maxHeight (path b f n)) ∣ 2^(path b f n)*(6*B-1)+1)
    (shell : 196609*(3^(maxHeight (path b f n)) + 2^(path b f n + maxHeight (path b f n))) < B)
    (bits : (B+1).log2 ≤ path b f n + 2*3^(path b f n)) (a : ℕ) :
    Affordable B a ↔ ∃ i ≤ n, a = path b f i := by
  have base : (3:ℕ)^3 ≤ 3^r := Nat.pow_le_pow_right (by decide) hr
  have large : 4 ≤ b := by norm_num at base; omega
  have within := paid_on_path_iff f large ok phase shell
  have increasing (i : ℕ) : b ≤ path b f i := path_mono (b:=b) f 0 (Nat.zero_le i)
  have seedPhase := path_phases phase 0 (Nat.zero_le n)
  constructor
  · intro paid
    have lower := seed_le_of_paid hr seed seedPhase paid
    have last := (within _ (increasing n) le_rfl).mpr ⟨n, le_rfl, rfl⟩
    have upper : a ≤ path b f n := by
      by_contra! beyond
      have space := affordable_gap beyond last paid
      obtain ⟨H, buy⟩ := paid
      have height := height_gt_exponent buy
      obtain ⟨u,y,up,yp,_,dy,fee⟩ := buy
      have small : 2^H ≤ y+1 := by rw [dy]; exact Nat.le_mul_of_pos_right _ up
      have cap : H ≤ (B+1).log2 := (Nat.le_log2 (by omega)).mpr (small.trans (by omega))
      omega
    exact (within a lower upper).mp paid
  · rintro ⟨i, bounded, eq⟩
    rw [eq]
    exact (within _ (increasing i) (path_mono f i bounded)).mpr ⟨i, bounded, rfl⟩

#print axioms complete_paid_spectrum

end CollatzConjecture.TriplingSpectrumAudit
