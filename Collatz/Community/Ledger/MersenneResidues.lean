import Collatz.Ledger.MixedResiduesMore

/-!
# Sharp meeting clocks for the base-nine repunits in S52a

For X m = (9^m-1)/8, any h initial halvings prevent even an asynchronous
meeting with an earlier repunit inside that window. At ten exact valuations
of m, the very next step yields a synchronous meeting. The offset computation
checks the full class, with no bound on the odd part. The last lemma applies
to any invariant predicate which first fails on this repunit sequence.
-/
namespace CollatzConjecture.MersenneResidues

/-- The base-nine repunit of length `n`. -/
def X : ℕ → ℕ
  | 0 => 0
  | n + 1 => 9 * X n + 1

theorem X_eq (n : ℕ) : 9 ^ n = 8 * X n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, X]; ring

theorem X_add (a b : ℕ) : X (a + b) = X a + (8 * X a + 1) * X b := by
  induction b with
  | zero => simp [X]
  | succ b ih =>
    change 9 * X (a + b) + 1 = X a + (8 * X a + 1) * (9 * X b + 1)
    rw [ih]
    ring

theorem X_double (a : ℕ) : X (2 * a) = 2 * ((4 * X a + 1) * X a) := by
  rw [two_mul, X_add]
  ring

private theorem dvd_odd_mul (h u b : ℕ) : 2 ^ h ∣ (2 * u + 1) * b ↔ 2 ^ h ∣ b := by
  have cop : Nat.Coprime 2 (2 * u + 1) := by
    change Nat.gcd 2 (2 * u + 1) = 1
    rw [Nat.gcd_rec, show (2 * u + 1) % 2 = 1 by omega]
    decide
  exact ⟨(cop.pow_left h).dvd_of_dvd_mul_left, fun d => dvd_mul_of_dvd_right d _⟩

/-- Doubling the index adds exactly one factor of two. -/
theorem X_dvd_iff (h b : ℕ) : 2 ^ h ∣ X b ↔ 2 ^ h ∣ b := by
  induction h generalizing b with
  | zero => simp
  | succ h ih =>
    rw [pow_succ']
    let c := b / 2
    have hc : b = 2 * c ∨ b = 2 * c + 1 := by dsimp [c]; omega
    rcases hc with e | e
    · rw [e, X_double, Nat.mul_dvd_mul_iff_left (by decide),
        Nat.mul_dvd_mul_iff_left (by decide), show 4 * X c + 1 = 2 * (2 * X c) + 1 by omega,
        dvd_odd_mul, ih]
    · rw [e, X, X_double]
      constructor <;> rintro ⟨k, hk⟩ <;> rw [Nat.mul_assoc 2 (2 ^ h)] at hk <;> omega

private theorem shift_mod (d a t : ℕ) : a % d = (a + t) % d ↔ d ∣ t := by
  constructor
  · intro e
    refine ⟨(a + t) / d - a / d, ?_⟩
    have h₁ := Nat.mod_add_div a d
    have h₂ := Nat.mod_add_div (a + t) d
    rw [Nat.mul_sub]
    omega
  · rintro ⟨k, hk⟩
    rw [hk, Nat.add_mul_mod_self_left]

/-- Equal low bits of the repunits correspond to equal low bits of their indices. -/
theorem X_mod_iff (h a b : ℕ) : X a % 2 ^ h = X b % 2 ^ h ↔ a % 2 ^ h = b % 2 ^ h := by
  have step (m n : ℕ) :
      X m % 2 ^ h = X (m + n) % 2 ^ h ↔ m % 2 ^ h = (m + n) % 2 ^ h := by
    rw [X_add, shift_mod, shift_mod, show 8 * X m + 1 = 2 * (4 * X m) + 1 by omega,
      dvd_odd_mul, X_dvd_iff]
  rcases Nat.le_total a b with hle | hle
  · simpa only [Nat.add_sub_of_le hle] using step a (b - a)
  · have rev := step b (a - b)
    rw [Nat.add_sub_of_le hle] at rev
    exact ⟨fun e => (rev.mp e.symm).symm, fun e => (rev.mpr e.symm).symm⟩

def X_residue (h : ℕ) (m : Fin (2 ^ h)) : Fin (2 ^ h) :=
  ⟨X m.val % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

theorem X_bijective (h : ℕ) : Function.Bijective (X_residue h) := by
  have inj : Function.Injective (X_residue h) := by
    intro a b e
    apply Fin.ext
    have ha := (X_mod_iff h a.val b.val).mp (congrArg Fin.val e)
    simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using ha
  exact ⟨inj, Finite.surjective_of_injective inj⟩

theorem X_exists (h r : ℕ) : ∃ m < 2 ^ h, X m % 2 ^ h = r % 2 ^ h := by
  obtain ⟨m, hm⟩ := (X_bijective h).2 ⟨r % 2 ^ h, Nat.mod_lt _ (by positivity)⟩
  exact ⟨m.val, m.isLt, congrArg Fin.val hm⟩

end CollatzConjecture.MersenneResidues

namespace CollatzConjecture.MersenneResidues
open Function
local notation "T" => shortcutStep

/- Every odd step introduces a positive constant. Starting with the first
   such step, the coefficient is at most three times that constant. -/
private theorem barrier_affine (a n : ℕ) :
    ∃ p c : ℕ, 2^a * (T^[a]) n = p*n + c ∧
      p ≤ 3^a ∧ c + 2^a ≤ 3^a ∧ ((p = 1 ∧ c = 0) ∨ p ≤ 3*c) := by
  induction a with
  | zero => exact ⟨1, 0, by simp⟩
  | succ a ih =>
    obtain ⟨p, c, heq, hp, hc, hd⟩ := ih
    rw [iterate_succ_apply', pow_succ, pow_succ, mul_assoc]
    by_cases h : Even ((T^[a]) n)
    · have hs : 2 * T ((T^[a]) n) = (T^[a]) n := by
        rw [shortcutStep, ite_eq_left h]
        rw [Nat.even_iff] at h
        omega
      exact ⟨p, c, by rw [hs, heq], by omega, by omega, hd⟩
    · have hs : 2 * T ((T^[a]) n) = 3 * (T^[a]) n + 1 := by
        rw [shortcutStep, ite_eq_right h]
        rw [Nat.even_iff] at h
        omega
      refine ⟨3*p, 3*c + 2^a, ?_, by omega, by omega, Or.inr ?_⟩
      · rw [hs, mul_add, mul_one, mul_left_comm (2^a) 3, heq]
        ring
      · have : 0 < (2:ℕ)^a := Nat.pow_pos (by decide)
        omega

private theorem barrier_halves (b u : ℕ) : (T^[b]) (2^b*u) = u := by
  induction b with
  | zero => simp
  | succ b ih =>
    have halve (v : ℕ) : T (2*v) = v := by
      have hv : Even (2*v) := ⟨v, by omega⟩
      rw [shortcutStep, ite_eq_left hv]
      omega
    rw [iterate_succ_apply, pow_succ', mul_assoc, halve, ih]

/- The size estimate forces j > L. At this scale the two remainders
   modulo 9^j are already in the interval [0, 9^j). -/
private theorem barrier_remainders {L m j a P R : ℕ}
    (hm : 2*L + 1 ≤ m) (hj : j < m)
    (heq : 2^a * 9^m + P = P * 9^j + R)
    (hP : P ≤ 9^L) (hR : R < 8*9^L) : P = R := by
  have hsize : 9^m < (9:ℕ)^(L+j+1) := by
    calc
      9^m ≤ 2^a * 9^m + P :=
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans (Nat.le_add_right _ _)
      _ = P * 9^j + R := heq
      _ < 9^L * 9^j + 8 * 9^L :=
        Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hP) hR
      _ ≤ 9^L * 9^j + 8 * (9^L * 9^j) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 8
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) _
      _ = 9^(L+j+1) := by rw [pow_succ, pow_add]; ring
  have hgap := (Nat.pow_lt_pow_iff_right (by decide : 1 < 9)).mp hsize
  have hbound := Nat.pow_le_pow_right (by decide : 0 < 9) (by omega : L+1 ≤ j)
  rw [pow_succ] at hbound
  have hPj : P < 9^j := by omega
  have hRj : R < 9^j := by omega
  have hpow : 9^(m-j) * 9^j = (9:ℕ)^m := by
    rw [← pow_add, Nat.sub_add_cancel hj.le]
  have hmod := congrArg (fun z => z % 9^j) heq
  rw [← hpow, ← mul_assoc, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hPj, Nat.mod_eq_of_lt hRj] at hmod
  exact hmod

/-- If the later repunit starts with L halvings, its first L steps,
    including time zero, avoid the same window of every earlier repunit
    whenever the later index is greater than twice the horizon. -/
theorem X_bounded_separation_of_lt {L m : ℕ} (hdiv : 2^L ∣ X m) (hm : 2*L < m)
    {j a b : ℕ} (hj : j < m) (ha : a ≤ L) (hb : b ≤ L) :
    (T^[a]) (X j) ≠ (T^[b]) (X m) := by
  intro hit
  have hhalf : 2^b * (T^[b]) (X m) = X m := by
    obtain ⟨u, hu⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 hb) hdiv
    rw [hu, barrier_halves]
  obtain ⟨p, c, heq, hp, hc, hd⟩ := barrier_affine a (X j)
  have scaled : 2^b * (p * X j + c) = 2^a * X m := by
    rw [← heq, hit, mul_left_comm, hhalf]
  have hid : 2^a * 9^m + 2^b*p = 2^b*p * 9^j + (8*(2^b*c) + 2^a) := by
    rw [X_eq m, X_eq j]
    calc
      _ = 8*(2^a * X m) + 2^a + 2^b*p := by ring
      _ = _ := by rw [← scaled]; ring
  have bound (u : ℕ) (hu : u ≤ 3^a) : 2^b*u ≤ 9^L := by
    calc
      _ ≤ 2^L * 3^L := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb)
        (hu.trans (Nat.pow_le_pow_right (by decide) ha))
      _ ≤ 9^L := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  have ha0 : 0 < (2:ℕ)^a := Nat.pow_pos (by decide)
  have hsmall : 8*(2^b*c) + 2^a < 8*9^L := by
    have h := bound _ hc
    rw [mul_add] at h
    have := Nat.le_mul_of_pos_left (2^a) (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^b)
    omega
  have rem := barrier_remainders hm hj hid (bound _ hp) hsmall
  rcases hd with ⟨_, hzero⟩ | hpc
  · have same : 2^b*p = 2^a := by simpa [hzero] using rem
    rw [same] at hid rem
    have := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1 < 9) hj) ha0
    omega
  · have h := Nat.mul_le_mul_left (2^b) hpc
    rw [mul_left_comm (2^b) 3] at h
    omega

/-- The entire window from time zero through the L initial halvings of
    X m is disjoint from the first L+1 values of each earlier repunit.
    Divisibility of the index leaves only two short cases to check. -/
theorem X_bounded_separation {L m : ℕ} (hdiv : 2^L ∣ X m)
    {j a b : ℕ} (hj : j < m) (ha : a ≤ L) (hb : b ≤ L) :
    (T^[a]) (X j) ≠ (T^[b]) (X m) := by
  by_cases hm : 2*L < m
  · exact X_bounded_separation_of_lt hdiv hm hj ha hb
  have hl := Nat.le_of_dvd (by omega : 0 < m) ((X_dvd_iff L m).mp hdiv)
  have exp (k : ℕ) : 2*(k+3) < 2^(k+3) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k.succ + 3 = k + 3 + 1 by omega, pow_succ]
      omega
  have hL : L < 3 := by
    by_contra! h
    have he := exp (L-3)
    rw [Nat.sub_add_cancel h] at he
    omega
  have cases : (m = 2 ∧ L = 1) ∨ (m = 4 ∧ L = 2) := by
    have : L = 0 ∨ L = 1 ∨ L = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hl <;> omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h : ∀ j : Fin 2, ∀ a b : Fin 2, (T^[a.val]) (X j.val) ≠ (T^[b.val]) (X 2) := by
      decide +kernel
    exact h ⟨j, hj⟩ ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩
  · have h : ∀ j : Fin 4, ∀ a b : Fin 3, (T^[a.val]) (X j.val) ≠ (T^[b.val]) (X 4) := by
      decide +kernel
    exact h ⟨j, hj⟩ ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩

end CollatzConjecture.MersenneResidues

namespace CollatzConjecture.MersenneResidues
open Function
local notation "T" => shortcutStep
set_option maxRecDepth 12500
set_option maxHeartbeats 2600000

/-- At each clock, 3^r times the present state is 2^s*z+c.
An odd departure spends one factor of three. -/
def offset : ℕ → ℕ → ℤ → Option ℤ
  | 0, r, c => if r=0 then some c else none
  | s+1, r, c =>
    if c%2=0 then offset s r (c/2)
    else match r with
    | 0 => none
    | j+1 => offset s j ((c+3^j)/2)

private theorem three_odd (r : ℕ) : ∃ a : ℤ, (3:ℤ)^r=2*a+1 := by
  induction r with
  | zero => exact ⟨0,by decide⟩
  | succ r ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨3*a+1,by rw [pow_succ,h];ring⟩

theorem offset_sound {s r : ℕ} {c : ℤ} {z y t : ℕ}
    (hz : (3:ℤ)^r*y=(2:ℤ)^s*z+c) (h : offset s r c=some (t:ℤ)) :
    T^[s] y = z+t := by
  induction s generalizing r c y with
  | zero =>
    simp only [offset] at h
    split at h
    · subst r
      simp only [Option.some.injEq] at h
      simp only [pow_zero,one_mul] at hz
      change y=z+t
      omega
    · contradiction
  | succ s ih =>
    rw [iterate_succ_apply]
    rw [pow_succ',mul_assoc] at hz
    obtain ⟨a,ha⟩ := three_odd r
    have par : (y:ℤ)%2=c%2 := by
      rw [ha,add_mul,mul_assoc] at hz
      omega
    rw [offset.eq_def] at h
    simp only at h
    split at h
    · have step : 2*(T y:ℤ)=y := by
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      have eq : 2*((3:ℤ)^r*T y) = 3^r*y := by rw [mul_left_comm,step]
      exact ih (by omega : (3:ℤ)^r*T y=(2:ℤ)^s*z+c/2) h
    · cases r with
      | zero => contradiction
      | succ j =>
        have step : 2*(T y:ℤ)=3*y+1 := by
          unfold shortcutStep
          simp only [Nat.even_iff]
          split <;> omega
        have eq : 2*((3:ℤ)^j*T y) = 3^(j+1)*y+3^j := by
          rw [mul_left_comm,step,pow_succ]
          ring
        exact ih (by omega : (3:ℤ)^j*T y=(2:ℤ)^s*z+(c+3^j)/2) h

theorem offset_X {s r j z t : ℕ} (e : X (j+r)=2^s*z)
    (h : offset s (2*r) (-(X r:ℤ))=some (t:ℤ)) : T^[s] (X j) = z+t := by
  apply offset_sound _ h
  have p : (3:ℕ)^(2*r)*X j+X r=2^s*z := by
    rw [pow_mul,show (3:ℕ)^2=9 by decide,X_eq,add_comm,←X_add,add_comm r j,e]
  have q : (3:ℤ)^(2*r)*X j+X r=2^s*z := by exact_mod_cast p
  omega

theorem offset_join {D q u : ℕ} (p : 0<q) (e : 3*D+1=2^q) (odd : u%2=1) :
    T^[q+1] (2^q*u+D) = T^[q+1] (2^q*u) := by
  have ev : ∃ l : ℕ, 2^q=2*l := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact ⟨2^a,pow_succ' _ _⟩
  have step : T (2^q*u+D) = 2^q*T u := by
    have left : 2*T (2^q*u+D) = 3*(2^q*u+D)+1 := by
      obtain ⟨l,el⟩ := ev
      rw [el,mul_assoc]
      unfold shortcutStep
      simp only [Nat.even_iff]
      split <;> omega
    have right : 2*T u = 3*u+1 := by
      unfold shortcutStep
      simp only [Nat.even_iff]
      split <;> omega
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [left,mul_left_comm 2 (2^q),right,← e]
    ring
  rw [iterate_succ_apply,step,barrier_halves,iterate_succ_apply',barrier_halves]

def ExactTwos (n h : ℕ) := 2^h ∣ n ∧ ¬2^(h+1) ∣ n

/-- A checked integer offset implies a uniform synchronous merger on the
    whole valuation class, independently of the remaining odd part. -/
theorem valuation_merge {r s e q D m : ℕ} (p : 0<q) (rep : 3*D+1=2^q)
    (cert : offset s (2*r) (-(X r:ℤ))=some (↑(2^e*D : ℕ) : ℤ))
    (hr : r ≤ m) (hm : ExactTwos m (s+e+q)) :
    T^[s+e+q+1] (X (m-r)) = T^[s+e+q+1] (X m) := by
  obtain ⟨u,hu⟩ := (X_dvd_iff _ _).mpr hm.1
  have odd : u%2=1 := by
    by_contra! a
    obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero (show u%2=0 by omega)
    exact hm.2 ((X_dvd_iff _ _).mp ⟨w,by rw [hu,hw,pow_succ,mul_assoc]⟩)
  rw [pow_add,pow_add,mul_assoc,mul_assoc] at hu
  have v : T^[s] (X (m-r)) = 2^e*(2^q*u)+2^e*D :=
    offset_X (by rwa [Nat.sub_add_cancel hr]) cert
  rw [← mul_add] at v
  rw [show s+e+q+1=(q+1)+(e+s) by omega,iterate_add_apply,iterate_add_apply T e s,v,
    barrier_halves,iterate_add_apply T (q+1) (e+s),iterate_add_apply T e s,hu,
    barrier_halves,barrier_halves]
  exact offset_join p rep odd

/-- The clock h describes the exact two-adic valuation of the later index. -/
def Certified (h : ℕ) : Prop :=
  ∃ r s e q D : ℕ, 0<r ∧ r<2^h ∧ 0<q ∧ 3*D+1=2^q ∧
    h=s+e+q ∧ offset s (2*r) (-(X r:ℤ))=some (↑(2^e*D : ℕ) : ℤ)

def Clocks (h : ℕ) : Prop := h=4 ∨ h=10 ∨ h=14 ∨ h=18 ∨ h=25 ∨ h=28 ∨ h=46 ∨ h=62 ∨ h=67 ∨ h=88

theorem clocks_certified {h : ℕ} (c : Clocks h) : Certified h := by
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,2,0,2,1,by decide +kernel⟩
  · exact ⟨2,8,0,2,1,by decide +kernel⟩
  · exact ⟨3,10,2,2,1,by decide +kernel⟩
  · exact ⟨4,14,2,2,1,by decide +kernel⟩
  · exact ⟨6,20,1,4,5,by decide +kernel⟩
  · exact ⟨5,26,0,2,1,by decide +kernel⟩
  · exact ⟨11,44,0,2,1,by decide +kernel⟩
  · exact ⟨12,60,0,2,1,by decide +kernel⟩
  · exact ⟨18,62,1,4,5,by decide +kernel⟩
  · exact ⟨20,86,0,2,1,by decide +kernel⟩

theorem sharp_meeting {m h : ℕ} (val : ExactTwos m h) (c : Certified h) :
    (∀ j a b : ℕ, j < m → a ≤ h → b ≤ h → T^[a] (X j) ≠ T^[b] (X m)) ∧
    ∃ j : ℕ, 0 < j ∧ j < m ∧ T^[h+1] (X j) = T^[h+1] (X m) := by
  refine ⟨fun _ _ _ x y z => X_bounded_separation ((X_dvd_iff _ _).mpr val.1) x y z,?_⟩
  have pos : 0 < m := by
    by_contra! a
    exact val.2 (by rw [show m=0 by omega]; exact dvd_zero _)
  have bound := Nat.le_of_dvd pos val.1
  obtain ⟨r,s,e,q,D,pr,lr,p,rep,rfl,cert⟩ := c
  exact ⟨m-r,by omega,by omega,valuation_merge p rep cert (by omega) val⟩

theorem first_avoids {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) {m h : ℕ}
    (prev : ∀ j : ℕ, 0 < j → j < m → P (X j)) (bad : ¬P (X m))
    (val : ExactTwos m h) (c : Certified h) : False := by
  have iter (a n : ℕ) : P n ↔ P (T^[a] n) := by
    induction a generalizing n with
    | zero => rfl
    | succ a ih =>
      rw [iterate_succ_apply]
      exact (inv n).trans (ih _)
  obtain ⟨j,p,lt,meet⟩ := (sharp_meeting val c).2
  have good := (iter (h+1) _).mp (prev j p lt)
  rw [meet] at good
  exact bad ((iter (h+1) _).mpr good)

#print axioms X_bijective
#print axioms X_bounded_separation
#print axioms offset_sound
#print axioms valuation_merge
#print axioms clocks_certified
#print axioms sharp_meeting
#print axioms first_avoids
end CollatzConjecture.MersenneResidues
