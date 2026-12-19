import Collatz.Community.Ledger.TriplingSpectrumPhaseGaps

/-! The ternary sieve for physical finite spectra. The proof of jump stability
is the one in @edwinhou's published TriplingSparseBranchingTower. -/
namespace CollatzConjecture.TriplingSpectrumAudit
open TriplingSparseExponentTower TriplingSparseBranchingTower
open private period_of_one path_phases path_mono from Collatz.Community.Ledger.TriplingSpectrumPhaseGaps

def GoodPhase (d : ℕ) := ∀ a < d, ¬ 3^(2*a+34) ∣ d-a

def phaseShift (d : ℕ) := stride d - d

private theorem seed_good {r b : ℕ} (seed : b+14=2*3^r) : GoodPhase b := by
  intro a before bad
  have gp := Nat.lt_pow_self (n:=a+14) (by decide : 1<3)
  have less := Nat.pow_le_pow_right (by decide : 0<3) (by omega : a+14 ≤ 2*a+34)
  by_cases small : 2*a+34 ≤ r
  · have div : 3^(2*a+34) ∣ b+14 := by
      rw [seed]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 small) 2
    have sub := Nat.dvd_sub div bad
    rw [show b+14-(b-a)=a+14 by omega] at sub
    have := Nat.le_of_dvd (by omega : 0<a+14) sub
    omega
  · have high := Nat.pow_le_pow_right (by decide : 0<3) (by omega : r+1 ≤ 2*a+34)
    rw [pow_succ] at high
    have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt before) bad
    omega

private theorem jump_good {d t : ℕ} (g : GoodPhase d) (ch : Choice d t) : GoodPhase (jump d t) := by
  let q:=3^(2*d+33)
  have qp : 0<q := by dsimp [q];positivity
  have stride_eq : stride d=2*q := rfl
  have scaled : q∣t*stride d := ⟨2*t,by rw [stride_eq];ring⟩
  obtain ⟨_,unit,cap⟩ := ch
  intro a low bad
  by_cases lt : a<d
  · have piv : 3^(2*a+34)∣q := pow_dvd_pow 3 (by omega)
    have divisibility : 3^(2*a+34)∣t*stride d := piv.trans scaled
    have sub : jump d t-a=(d-a)+t*stride d := by unfold jump;omega
    rw [sub] at bad
    exact g a lt ((Nat.dvd_add_iff_left divisibility).mpr bad)
  by_cases eq : a=d
  · subst a
    rw [jump,Nat.add_sub_cancel_left,show 2*d+34=(2*d+33)+1 by omega,pow_succ] at bad
    change q*3∣t*stride d at bad
    rw [show t*stride d=q*(2*t) by rw [stride_eq];ring,Nat.mul_dvd_mul_iff_left qp] at bad
    rcases Nat.prime_three.dvd_mul.mp bad with impossible|div
    · exact (by decide : ¬3∣2) impossible
    · exact unit div
  have after : d<a := by omega
  have local_divisor : q∣jump d t-a := (pow_dvd_pow 3 (by omega : 2*d+33≤2*a+34)).trans bad
  have dif := Nat.dvd_sub scaled local_divisor
  have diff : t*stride d-(jump d t-a)=a-d := by unfold jump at *;omega
  rw [diff] at dif
  have near := Nat.le_of_dvd (Nat.sub_pos_of_lt after) dif
  have exp : d+stride d+1≤2*a+34 := by rw [stride_eq];omega
  have huge := Nat.pow_le_pow_right (by decide : 0<3) exp
  rw [pow_succ] at huge
  have pos : 0<(3:ℕ)^(d+stride d) := by positivity
  have size := Nat.le_of_dvd (Nat.sub_pos_of_lt low) bad
  unfold jump at size low
  omega

private theorem jump_mod (d t : ℕ) : jump d t ≡ d [MOD 18] := by
  have stride18 : 18∣stride d := Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega : 2≤2*d+33))
  simpa only [jump,Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right stride18 t)).add_left d


private theorem shift_id (d : ℕ) : d + phaseShift d = stride d := by
  have big := Nat.lt_pow_self (n:=2*d+33) (by decide : 1<3)
  dsimp [stride,phaseShift] at *
  omega

private theorem seed_mod {b r : ℕ} (hr : 3 ≤ r) (seed : b+14=2*3^r) : b % 18 = 4 := by
  obtain ⟨x,hx⟩ := (Nat.pow_dvd_pow 3 (by omega : 2≤r))
  change 3^r = 9*x at hx
  omega

theorem terminal_data {b r n : ℕ} (f : ℕ → ℕ) (hr : 3 ≤ r) (seed : b+14=2*3^r)
    (ok : ∀ i<n, Choice (path b f i) (f i)) :
    GoodPhase (path b f n) ∧ path b f n % 18 = 4 := by
  induction n with
  | zero => exact ⟨seed_good seed,seed_mod hr seed⟩
  | succ n ih =>
    obtain ⟨good,mod⟩ := ih (fun i hi => ok i (by omega))
    have same : jump (path b f n) (f n) % 18 = path b f n % 18 := jump_mod _ _
    exact ⟨jump_good good (ok n (by omega)),same.trans mod⟩

theorem compatible_terminal {d : ℕ} (mod : d%18=4) : 27 ∣ 59+2^(phaseShift d) := by
  have mul : 18 ∣ stride d := Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega : 2≤2*d+33))
  have eq := shift_id d
  obtain ⟨v,hv⟩ := mul
  have rem : phaseShift d=14+18*(phaseShift d/18) := by omega
  have mod := ((by decide : (2:ℕ)^18 ≡ 1 [MOD 27]).pow (phaseShift d/18)).mul_left (2^14)
  rw [←pow_mul,←pow_add,←rem,one_pow,Nat.mul_one] at mod
  exact Nat.modEq_zero_iff_dvd.mp ((mod.add_left 59).trans (by decide : (59+2^14:ℕ)≡0 [MOD 27]))

private theorem product_phase {Z c d h : ℕ} (ter : 3^h ∣ Z+2^c)
    (ph : 3^h ∣ 2^d*Z+1) : 2^(d+c) ≡ 1 [MOD 3^h] := by
  have eq := (Nat.modEq_zero_iff_dvd.mpr ter).mul_left (2^d)
  have hit := Nat.modEq_zero_iff_dvd.mpr ph
  have one : 2^(d+c) ≡ 2^(d+c)+(2^d*Z+1) [MOD 3^h] := by
    simpa using (hit.add_left (2^(d+c))).symm
  have identity : 2^(d+c)+(2^d*Z+1) = 2^d*(Z+2^c)+1 := by rw [pow_add]; ring
  exact one.trans (identity ▸ (by simpa using eq.add_right 1))

theorem terminal_phase {Z d s : ℕ} (eq : s=2*d+43)
    (ter : 3^(s+3) ∣ Z+2^(phaseShift d)) : 3^(maxHeight d) ∣ 2^d*Z+1 := by
  have fits : maxHeight d ≤ s+3 := by unfold maxHeight; omega
  have root := Nat.modEq_zero_iff_dvd.mpr ((Nat.pow_dvd_pow 3 fits).trans ter)
  have ord := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (maxHeight d))
  have phi : (3^(maxHeight d)).totient = stride d := by
    rw [maxHeight,show 2*d+34=2*d+33+1 by omega,Nat.totient_prime_pow_succ Nat.prime_three]
    simp [stride,Nat.mul_comm]
  rw [phi,←shift_id d] at ord
  have swap := (ord.add_left (2^d*Z)).symm
  have identity : 2^d*Z+2^(d+phaseShift d) = 2^d*(Z+2^(phaseShift d)) := by rw [pow_add]; ring
  exact Nat.modEq_zero_iff_dvd.mp (swap.trans (by rw [identity]; simpa using root.mul_left (2^d)))

/-- The exact bounded single-word test of the hosted project fails. -/
theorem no_legacy_word {Z d s : ℕ} (good : GoodPhase d)
    (ter : 3^(s+3) ∣ Z+2^(phaseShift d))
    (cap : (Z+1).log2 + phaseShift d < 2*3^(s+2)) :
    ¬ ∃ a ≤ (Z+1).log2, 3^(2*a+35) ∣ 2^a*Z+1 := by
  rintro ⟨a,ha,word⟩
  let j := min (s+3) (2*a+35)
  have jp : 0<j := by dsimp [j]; omega
  have per := period_of_one jp (product_phase
    ((Nat.pow_dvd_pow 3 (min_le_left (s+3) (2*a+35))).trans ter)
    ((Nat.pow_dvd_pow 3 (min_le_right (s+3) (2*a+35))).trans word))
  have shift := shift_id d
  have grow := Nat.lt_pow_self (n:=2*d+33) (by decide : 1<3)
  have shiftBig : 0 < phaseShift d := by dsimp [stride] at shift; omega
  have limit := Nat.le_of_dvd (by omega : 0<a+phaseShift d) per
  by_cases shallow : s+3 ≤ 2*a+35
  · have eq : j-1=s+2 := by dsimp [j]; omega
    rw [eq] at limit
    omega
  · have eq : j-1=2*a+34 := by dsimp [j]; omega
    rw [eq] at per limit
    by_cases earlier : a<d
    · have q : 3^(2*a+34) ∣ stride d := dvd_mul_of_dvd_right
        (Nat.pow_dvd_pow 3 (by omega : 2*a+34 ≤ 2*d+33)) 2
      have residual := Nat.dvd_sub q ((dvd_mul_left (3^(2*a+34)) 2).trans per)
      have diff : stride d-(a+phaseShift d)=d-a := by omega
      exact good a earlier (diff ▸ residual)
    · have cmp := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2*d+33 ≤ 2*a+33)
      have exp := Nat.lt_pow_self (n:=2*a+33) (by decide : 1<3)
      rw [show 2*a+34=(2*a+33)+1 by omega,pow_succ] at limit
      dsimp [stride] at shift
      omega

theorem shell_blocks_legacy {s d B : ℕ} (eq : s=2*d+43)
    (good : GoodPhase d) (ter : 3^(s+3) ∣ (6*B-1)+2^(phaseShift d))
    (bp : 0<B) (bits : (6*B).log2 < 6*s+140) :
    ¬ ∃ a ≤ ((6*B-1)+1).log2, 3^(2*a+35) ∣ 2^a*(6*B-1)+1 := by
  apply no_legacy_word good ter
  have root := shift_id d
  have cmp := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2*d+33 ≤ s)
  have grow (k : ℕ) (hk : 43≤k) : 6*k+140 ≤ 3^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have enough := grow s (by omega)
  rw [show 6*B-1+1=6*B by omega,show s+2=s+1+1 by omega,pow_succ,pow_succ]
  dsimp [stride] at root
  omega

#print axioms terminal_data
#print axioms terminal_phase
#print axioms shell_blocks_legacy

/-- Failure of the hosted bounded word test makes the ternary order at
each affordable node exact, including the last permitted doubling count. -/
theorem path_height_spectra {B b n : ℕ} (f : ℕ → ℕ)
    (phase : 3^(maxHeight (path b f n)) ∣ 2^(path b f n)*(6*B-1)+1)
    (shell : 196609*(3^(maxHeight (path b f n)) + 2^(path b f n + maxHeight (path b f n))) < B)
    (noWord : ¬ ∃ a ≤ ((6*B-1)+1).log2, 3^(2*a+35) ∣ 2^a*(6*B-1)+1)
    (i : ℕ) (hi : i≤n) (H : ℕ) :
    Funded B (path b f i) H ↔ minHeight (path b f i) ≤ H ∧ H ≤ maxHeight (path b f i) := by
  let a := path b f i
  let d := path b f n
  have le : a≤d := path_mono f i hi
  have ht : maxHeight a ≤ maxHeight d := by unfold maxHeight; omega
  have small := Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0<3) ht)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add le ht))
  have localSize := (Nat.mul_le_mul_left 196609 small).trans_lt shell
  have exp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : a ≤ d+maxHeight d)
  have cost : 196609*(3^(maxHeight d)+2^(d+maxHeight d)) < B := shell
  have cheap : 2^a < B := lt_of_le_of_lt
    (exp.trans ((Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<196609)))) cost
  have digits : a ≤ ((6*B-1)+1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  apply exact_height_interval localSize (path_phases phase i hi)
  intro more
  exact noWord ⟨a,digits,by simpa only [maxHeight,Nat.add_assoc] using more⟩

#print axioms path_height_spectra
end CollatzConjecture.TriplingSpectrumAudit
