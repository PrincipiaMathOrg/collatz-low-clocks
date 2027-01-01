import Collatz.Community.Ledger.B09M9Digits

/-! Replace a run of ones by repeated blocks of eleven shortcut steps. -/
namespace CollatzConjecture.B09M9Block
open B09BottomDescent AdjacentSmoothTransport B09ShiftRank B09M9Access
open B09NestedFork (nf scale)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem triple {j : ℕ} (paid : Below P (b9 j)) :
    P (48341+59049*j) ↔ P (3*(48341+59049*j)-1) := by
  have p : Below P (b9 (0+1*j)) := by simpa using paid
  have h := B09M9Descent.prior inv (a:=0) (d:=1) (t:=j) (c:=203707) (k:=10) (l:=5)
    p (by decide +kernel)
  rw [show nf 10 203707 (3^5)=(48341,59049) by decide +kernel,
    show nf 10 (9*203707-1) (9*3^5)=(145022,177147) by decide +kernel] at h
  rw [show 3*(48341+59049*j)-1=145022+177147*j by omega]
  exact h

theorem transfer {j t : ℕ} (paid : Below P (b9 j)) (eq : 48341+59049*j=32*t) :
    P (16*t-1) ↔ P (324*t-17) := by
  have ht : 0<t := by omega
  have big : b9 j ≤ rank (b9 j) := by unfold rank;split <;> omega
  have bd : 128*t < b9 j := by unfold b9;omega
  have ar := B09M9Descent.low (x:=46) (y:=144) ((48*t-2)/144) (by decide)
  rw [show 46+144*((48*t-2)/144)=48*t-2 by omega] at ar
  have br := B09M9Descent.low (x:=91) (y:=144) ((96*t-5)/144) (by decide)
  rw [show 91+144*((96*t-5)/144)=96*t-5 by omega] at br
  have A := paid (48*t-2) (by omega) (by omega) (by omega)
  have B := paid (96*t-5) (by omega) (by omega) (by omega)
  unfold Q at A B
  have aa := scale inv 3 413 54 (t-1)
  have bb := scale inv 4 91 6 (t-1)
  have cc := scale inv 3 818 108 (t-1)
  rw [show 413+2^3*54*(t-1)=9*(48*t-2)-1 by omega,
    show nf 3 413 54=(155,162) by decide +kernel] at aa
  rw [show 91+2^4*6*(t-1)=96*t-5 by omega,
    show nf 4 91 6=(155,162) by decide +kernel] at bb
  rw [show 818+2^3*108*(t-1)=9*(96*t-5)-1 by omega,
    show nf 3 818 108=(307,324) by decide +kernel] at cc
  have first := odd_label inv (x:=16*t-1) (y:=24*t-1) (by omega) (by omega)
  have step := double_label inv (24*t-1)
  rw [show 2*(24*t-1)=48*t-2 by omega] at step
  rw [show 324*t-17=value (307,324) (t-1) by simp only [value];omega]
  exact first.trans (step.symm.trans (A.trans (aa.trans (bb.symm.trans (B.trans cc)))))

theorem reduce {j t : ℕ} (paid : Below P (b9 j)) (eq : 48341+59049*j=32*t) :
    (P (48340+59049*j) ↔ P (48341+59049*j)) ∨
    (P (48340+59049*j) ↔ P (324*t-17)) := by
  have f := B09M9Digits.between inv (u:=16*t) (by omega)
  have r := odd_label inv (x:=48340+59049*j) (y:=3*(16*t)-1) (by omega) (by omega)
  rcases f with f|f
  · exact Or.inr (r.trans (f.trans (transfer inv paid eq)))
  have h := odd_label inv (x:=3*(48341+59049*j)-1) (y:=9*(16*t)-1) (by omega) (by omega)
  exact Or.inl (r.trans (f.trans ((triple inv paid).trans h).symm))

theorem eleven {u : ℕ} (pos : 0<u) : P (2048*u-17) ↔ P (2187*u-17) := by
  have s := scale inv 11 2031 1 (u-1)
  rw [show nf 11 2031 1=(2170,2187) by decide +kernel,
    show 2031+2^11*1*(u-1)=2048*u-17 by omega,
    show value (2170,2187) (u-1)=2187*u-17 by simp only [value];omega] at s
  exact s

theorem blocks (n : ℕ) {u : ℕ} (pos : 0<u) : P (2048^n*u-17) ↔ P (2187^n*u-17) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [show 2048^(n+1)*u=2048*(2048^n*u) by ring,eleven inv (by positivity),
      show 2187*(2048^n*u)=2048^n*(2187*u) by ring,
      ih (by positivity),show 2187^n*(2187*u)=2187^(n+1)*u by ring]

/- The cost of each ten consecutive blocks is under one extra bit. -/
omit inv in
theorem ratio {n k : ℕ} (kn : n ≤ 10*k) : 2187^n ≤ 2^k*2048^n := by
  have h : (2187^n:ℕ)^10 ≤ (2^k*2048^n)^10 := by
    calc
      _ = ((2187:ℕ)^10)^n := by rw [←pow_mul,←pow_mul,mul_comm n]
      _ ≤ (2*2048^10)^n := Nat.pow_le_pow_left (by decide +kernel) n
      _ = 2^n*(2048^n)^10 := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm 10 n]
      _ ≤ (2^k)^10*(2048^n)^10 := by
        rw [←pow_mul 2 k 10,mul_comm k]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) kn)
      _ = (2^k*2048^n)^10 := by rw [mul_pow]
  by_contra! he
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_left he (by decide))

theorem exit {j n k a q : ℕ} (iv : Interval P (b9 j)) (kn : n ≤ 10*k)
    (eq : 48341+59049*j=8*2048^n*a)
    (co : 243*2187^n*a=49+2^(9+k)*q) : P (81*2187^n*a-17) ↔ P 1 := by
  have bound : 32*(2048^n*a) < b9 j := by
    rw [mul_assoc 8] at eq
    unfold b9
    omega
  have g := Nat.mul_le_mul_right a (ratio kn)
  rw [mul_assoc] at g
  have pq : 0<q := by
    by_contra! h
    rw [show q=0 by omega,mul_zero,add_zero,mul_assoc] at co
    omega
  have fee : 48*q<b9 j := by
    have eq1 : 243*(2187^n*a)=49+512*(2^k*q) := by
      rw [pow_add,mul_assoc 243,mul_assoc (2^9)] at co
      exact co
    have gt := Nat.mul_lt_mul_of_pos_left bound (show 0<2^k by positivity)
    rw [show 2^k*(32*(2048^n*a))=32*(2^k*(2048^n*a)) by ring] at gt
    have lt : 2^k*(48*q)<2^k*b9 j := by
      rw [show 2^k*(48*q)=48*(2^k*q) by ring]
      omega
    exact Nat.lt_of_mul_lt_mul_left lt
  have h := shortcutLabel_two_pow_mul inv (9+k) q
  have r : 243*(2187^n*a)=49+512*(2^k*q) := by
    rw [pow_add,mul_assoc 243,mul_assoc (2^9)] at co
    exact co
  let z := 81*2187^n*a-17
  have e : 2^(9+k)*q=4*(128*(2^k*q)) := by rw [pow_add]; ring
  rw [e,show 4=2^2 by decide,shortcutLabel_two_pow_mul inv] at h
  have h1 := double_label inv (z/2)
  rw [show 2*(z/2)=z by unfold z; rw [mul_assoc 81];omega] at h1
  have h2 := odd_label inv (x:=z/2) (y:=128*(2^k*q))
    (by unfold z;rw [mul_assoc 81];omega) (by unfold z;rw [mul_assoc 81];omega)
  exact h1.trans (h2.trans (h.trans (iv q pq fee)))

theorem endpoint {j n k a q : ℕ} (paid : Below P (b9 j)) (iv : Interval P (b9 j))
    (pn : 0<n) (kn : n ≤ 10*k) (eq : 48341+59049*j=8*2048^n*a)
    (co : 243*2187^n*a=49+2^(9+k)*q) :
    (P (48340+59049*j) ↔ P 1) ∧ (P (48341+59049*j) ↔ P 1) := by
  have pa : 0<a := by
    by_contra! h
    rw [show a=0 by omega,mul_zero] at eq
    omega
  have u : ∃ t : ℕ, 2048^n*a=4*t := by
    cases n with
    | zero => omega
    | succ n => exact ⟨512*2048^n*a,by ring⟩
  obtain ⟨t,e⟩ := u
  have et : 48341+59049*j=32*t := by rw [mul_assoc 8,e] at eq;omega
  have w : P (48341+59049*j) ↔ P 1 := by
    rw [et,show 32=2^5 by decide,shortcutLabel_two_pow_mul inv]
    apply iv _ (by omega)
    unfold b9
    omega
  refine ⟨?_,w⟩
  rcases reduce inv paid et with f|f
  · exact f.trans w
  have b := blocks inv n (u:=81*a) (by positivity)
  rw [show 2048^n*(81*a)=81*(2048^n*a) by ring,e,
    show 81*(4*t)=324*t by ring,show 2187^n*(81*a)=81*2187^n*a by ring] at b
  exact f.trans (b.trans (exit inv iv kn eq co))

end CollatzConjecture.B09M9Block
