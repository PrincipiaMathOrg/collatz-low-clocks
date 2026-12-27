import Collatz.Community.Ledger.ClockSevenTwelve

/-!
# The four unit classes in the clock-seven comparison
Fabian Franz with Astra (ChatGPT), 23 December 2026.

The finite certificate works for any shortcut-invariant label.
For the project application, unitComparison obtains both comparisons
and the initial interval from agreement below the original R6 rank.
No comparison is requested at the reduced parameters. The density
of certificates is a separate counting question.

The gate paths follow ClockSevenTwelve by Fabian Franz with Astra,
using the reduction by Shakov, Kolpakov, Kudeba, Ullrich, Hou and the
other Principia Collatz contributors. https://principia-math.com/watch/collatz
-/
namespace CollatzConjecture.ClockSevenUnitMatch
set_option maxHeartbeats 2000000

def T (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2

def run : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => run n (T x)

theorem run_add (n m x : Nat) : run (n+m) x = run m (run n x) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add, run, ih, run]

theorem oddRun (p v : Nat) (hv : 0 < v) :
    run p (2^p*v-1) = 3^p*v-1 := by
  induction p generalizing v with
  | zero => simp [run]
  | succ p ih =>
    have pos : 0 < 2^p*v := Nat.mul_pos (Nat.two_pow_pos p) hv
    have one : T (2^(p+1)*v-1) = 2^p*(3*v)-1 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (2^p) 2,
          Nat.mul_left_comm (2^p) 3]
      unfold T
      split <;> omega
    rw [run, one, ih _ (by omega), Nat.pow_succ, Nat.mul_assoc]

/-- The two unit classes with a direct meeting. -/
def inner (v : Nat) : Prop := v % 12 = 5 ∨ v % 12 = 7

/-- On units modulo 12, the sign reverses once per factor in 5 or 7. -/
theorem factorRule {v w : Nat} (hv : v%2=1 ∧ v%3≠0) (hw : w%2=1 ∧ w%3≠0) :
    inner (v*w) ↔ ((inner v ∧ ¬inner w) ∨ (¬inner v ∧ inner w)) := by
  have a : v%12=1 ∨ v%12=5 ∨ v%12=7 ∨ v%12=11 := by omega
  have b : w%12=1 ∨ w%12=5 ∨ w%12=7 ∨ w%12=11 := by omega
  unfold inner
  rw [Nat.mul_mod v w 12]
  rcases a with h|h|h|h <;> rcases b with k|k|k|k <;> rw [h,k] <;> decide

theorem unitTable {p v U : Nat} (shape : U = 2^p*v) (u3 : U%3=2) (odd : v%2=1) :
    ((inner v ∧ (3^p*(3*v))%4=3) ∨
     ((v%12=1 ∨ v%12=11) ∧ (3^p*(3*v))%4=1)) := by
  have powers : (2^p%3=1 ∧ 3^p%4=1) ∨ (2^p%3=2 ∧ 3^p%4=3) := by
    clear shape
    induction p with
    | zero => decide
    | succ p ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod _ 2 3, Nat.mul_mod _ 3 4]
      omega
  rw [shape, Nat.mul_mod] at u3
  rw [Nat.mul_mod (3^p) (3*v) 4]
  unfold inner
  rcases powers with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha] at u3 <;> rw [hb] <;> omega

/-- The actual pair at the common date p+2, with its original order retained. -/
theorem fourClasses {p v U : Nat} (shape : U = 2^p*v) (u3 : U%3=2) (odd : v%2=1) :
    let Y := 3^p*(3*v)
    (inner v ∧ run (p+2) (3*U-1) = (3*Y-1)/4 ∧ run (p+2) (9*U-1) = (3*Y-1)/4) ∨
    ((v%12=1 ∨ v%12=11) ∧ run (p+2) (3*U-1) = (Y-1)/4 ∧
      run (p+2) (9*U-1) = 9*((Y-1)/4)+2) := by
  let Y := 3^p*(3*v)
  have l : run p (3*U-1) = Y-1 := by
    rw [shape, Nat.mul_left_comm, oddRun _ _ (by omega)]
  have r : run p (9*U-1) = 3*Y-1 := by
    rw [shape, Nat.mul_left_comm, oddRun _ _ (by omega)]
    unfold Y
    rw [Nat.mul_left_comm 3 (3^p), ← Nat.mul_assoc 3 3 v]
  dsimp only
  rw [run_add, run_add p, l, r]
  rcases unitTable shape u3 odd with ⟨cl,hy⟩ | ⟨cl,hy⟩
  · refine Or.inl ⟨cl, ?_, ?_⟩ <;> simp only [run, T] <;> (repeat' split) <;> omega
  · refine Or.inr ⟨cl, ?_, ?_⟩ <;> simp only [run, T] <;> (repeat' split) <;> omega

/-- The triple, including both outside labels, repeats at an explicit date. -/
theorem triple (j d : Nat) :
    let M := 1 + 4^j*d
    let H := 1 + 3^j*d
    run (2*j) M = H ∧ run (2*j) (3*M-1) = 3*H-1 ∧ run (2*j) (3*M-2) = 3*H-2 := by
  induction j generalizing d with
  | zero => simp [run]
  | succ j ih =>
    dsimp only
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc (4^j), Nat.mul_assoc (3^j),
        Nat.mul_left_comm (4^j) 4, Nat.mul_succ, Nat.add_comm (2*j)]
    have f (x : Nat) : run 2 (1+4*x) = 1+3*x ∧
        run 2 (3*(1+4*x)-1) = 3*(1+3*x)-1 ∧
        run 2 (3*(1+4*x)-2) = 3*(1+3*x)-2 := by
      refine ⟨?_,?_,?_⟩ <;> simp only [run, T] <;> (repeat' split) <;> omega
    obtain ⟨a,b,c⟩ := f (4^j*d)
    rw [run_add, run_add 2, run_add 2, a, b, c, Nat.mul_left_comm 3 (4^j)]
    exact ih (3*d)

/-- The next step (even H) or two steps (H = 3 mod 4) swap the roles. -/
theorem exchange (U : Nat) (pos : 0<U) :
    T (3*(2*U)-2) = 3*U-1 ∧ T (3*(2*U)-1) = 9*U-1 ∧
    run 2 (4*U-1) = 9*U-1 ∧ run 2 (3*(4*U-1)-1) = 3*U-1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [run, T] <;> (repeat' split) <;> omega

variable {P : Nat → Prop}

theorem along (step : ∀ x, P x ↔ P (T x)) (n x : Nat) : P x ↔ P (run n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (step x).trans (ih (T x))

/-- Two parity patterns send a residual pair to (X,3X-1). -/
def Entry (s X : Nat) : Prop :=
  (s%4=2 ∧ 4*X=3*s+2) ∨ (s%8=3 ∧ 8*X=9*s+5)

/-- A finite arithmetic return through the X = 1 mod 4 repetitions.
If 2*L = 3*U, one simultaneous shortcut normalizes the new pair. -/
def Reentry (s U : Nat) : Prop :=
  ∃ X j d L, Entry s X ∧ X=1+4^j*d ∧ 1+3^j*d=4*L-1 ∧
    (L=U ∨ 2*L=3*U)

theorem reentryDates {s U : Nat} (ret : Reentry s U) :
    ∃ n i, i≤1 ∧ run n s = run i (9*U-1) ∧ run n (9*s+2) = run i (3*U-1) := by
  obtain ⟨X,j,d,L,ent,xx,h,orient⟩ := ret
  have first : ∃ k, run k s=X ∧ run k (9*s+2)=3*X-1 := by
    rcases ent with ⟨e,f⟩ | ⟨e,f⟩
    · refine ⟨2,?_,?_⟩ <;> simp only [run,T] <;> (repeat' split) <;> omega
    · refine ⟨3,?_,?_⟩ <;> simp only [run,T] <;> (repeat' split) <;> omega
  obtain ⟨k,e,f⟩ := first
  obtain ⟨a,b,_⟩ := triple j d
  obtain ⟨_,_,r,t⟩ := exchange L (by omega)
  have pair : run (k+2*j+2) s = 9*L-1 ∧ run (k+2*j+2) (9*s+2) = 3*L-1 := by
    constructor
    · rw [run_add, run_add k, e, xx, a, h, r]
    · rw [run_add, run_add k, f, xx, b, h, t]
  rcases orient with eq | eq
  · subst L
    exact ⟨k+2*j+2, 0, by decide, pair⟩
  · refine ⟨k+2*j+2, 1, by decide, ?_, ?_⟩
    · rw [pair.1]
      simp only [run,T]
      split <;> omega
    · rw [pair.2]
      simp only [run,T]
      split <;> omega

/-- Finite certificates only. The second constructor requires an actual
certificate for the new pair and cannot certify an infinite loop. -/
inductive Matches : Nat → Prop
  | direct {U p v : Nat} (shape : U=2^p*v) (cl : inner v) : Matches U
  | again {U p v D : Nat} (shape : U=2^p*v) (cl : v%12=1 ∨ v%12=11)
      (ret : Reentry ((3^p*(3*v)-1)/4) D) (unitD : D%3=2)
      (tail : Matches D) : Matches U

/-- Each certificate supplies a finite equal-time meeting of this pair. -/
theorem meeting {U : Nat} (cert : Matches U) (u3 : U%3=2) :
    ∃ h, run h (3*U-1) = run h (9*U-1) := by
  induction cert with
  | @direct U p v shape cl =>
    have odd : v%2=1 := by unfold inner at cl; omega
    rcases fourClasses shape u3 odd with ⟨_,e,f⟩ | ⟨bad,_⟩
    · exact ⟨p+2, e.trans f.symm⟩
    · unfold inner at cl
      omega
  | @again U p v D shape cl ret unitD _ ih =>
    rcases fourClasses shape u3 (by omega) with ⟨bad,_⟩ | ⟨_,e,f⟩
    · clear ih
      unfold inner at bad
      omega
    · obtain ⟨n,i,_,g,h⟩ := reentryDates ret
      obtain ⟨k,hk⟩ := ih unitD
      refine ⟨(p+2)+(n+k), ?_⟩
      rw [run_add (p+2), run_add (p+2), e, f, run_add n, run_add n, g, h,
          ← run_add i, ← run_add i, Nat.add_comm i k, run_add k, run_add k, hk]

theorem matched (step : ∀ x, P x ↔ P (T x)) {U : Nat} (cert : Matches U)
    (u3 : U%3=2) : P (3*U-1) ↔ P (9*U-1) := by
  obtain ⟨h,e⟩ := meeting cert u3
  rw [along step h (3*U-1), along step h (9*U-1), e]

/-- The arithmetic family at the original parent. -/
def Family (M : Nat) : Prop :=
  ∃ j d U : Nat, M = 1 + 4^j*d ∧ (1+3^j*d=2*U ∨ 1+3^j*d=4*U-1) ∧ Matches U

theorem selected (step : ∀ x, P x ↔ P (T x)) {M : Nat} (res : M%3=1)
    (family : Family M) (left : P M) (right : P (3*M-2)) :
    P (3*M-1) := by
  obtain ⟨j,d,U,rfl,br,cert⟩ := family
  have hd : d%3=0 := by
    rw [Nat.add_mod,Nat.mul_mod, Nat.pow_mod, show 4%3=1 by decide, Nat.one_pow] at res
    omega
  have hh : (1+3^j*d)%3=1 := by
    rw [Nat.add_mod, Nat.mul_mod,hd]
    simp
  have u3 : U%3=2 := by omega
  have pos : 0 < U := by omega
  have matchP := matched step cert u3
  obtain ⟨a,b,c⟩ := triple j d
  rw [along step (2*j), a] at left
  rw [along step (2*j), c] at right
  rw [along step (2*j), b]
  obtain ⟨d1,d2,d3,d4⟩ := exchange U pos
  rcases br with h | h
  · rw [h, step, d1] at right
    rw [h, step, d2]
    exact matchP.mp right
  · rw [h, along step 2, d3] at left
    rw [h, along step 2, d4]
    exact matchP.mpr left

/- Applying the match at the original clock. All comparisons are explicit. -/
def W (t : Nat) := 6496+6561*t
def b (t : Nat) := 36496+36864*t
def q (t : Nat) := 23095+23328*t
def x (t : Nat) := 4330+4374*t
def Gate (P : Nat → Prop) (y : Nat) := P y ↔ P (9*y-1)

private theorem move (step : ∀ x, P x ↔ P (T x)) {a b : Nat} (h : T a = b) : P a ↔ P b := by
  rw [← h]
  exact step a

private theorem tiles {d : Nat} (tile : ∀ u, 0<u → (P (8*u-d) ↔ P (9*u-d)))
    (m u : Nat) (pos : 0<u) : P (8^m*u-d) ↔ P (9^m*u-d) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ', Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    refine (tile _ (Nat.mul_pos (Nat.pow_pos (by decide)) pos)).trans ?_
    rw [Nat.mul_left_comm 9 (8^m)]
    exact ih (9*u) (by omega)

private theorem five (step : ∀ x, P x ↔ P (T x)) (u : Nat) (hu : 0<u) :
    P (8*u-5) ↔ P (9*u-5) := by
  calc
    _ ↔ P (12*u-7) := move step (by unfold T; split <;> omega)
    _ ↔ P (18*u-10) := move step (by unfold T; split <;> omega)
    _ ↔ _ := move step (by unfold T; split <;> omega)

private theorem ten (step : ∀ x, P x ↔ P (T x)) (u : Nat) (hu : 0<u) :
    P (8*u-10) ↔ P (9*u-10) := by
  calc
    _ ↔ P (4*u-5) := move step (by unfold T; split <;> omega)
    _ ↔ P (6*u-7) := move step (by unfold T; split <;> omega)
    _ ↔ _ := move step (by unfold T; split <;> omega)

private theorem firstGate (step : ∀ x, P x ↔ P (T x)) {t : Nat} (g : Gate P (q t)) :
    P (2*W t-1) ↔ P (54*W t-28) := by
  unfold Gate q at g
  unfold W
  calc
    _ ↔ P (19487+19683*t) := move step (by unfold T; split <;> omega)
    _ ↔ P (38974+39366*t) := (move step (by unfold T; split <;> omega)).symm
    _ ↔ P (77948+78732*t) := (move step (by unfold T; split <;> omega)).symm
    _ ↔ P (51965+52488*t) := (move step (by unfold T; split <;> omega)).symm
    _ ↔ P (34643+34992*t) := (move step (by unfold T; split <;> omega)).symm
    _ ↔ P (23095+23328*t) := (move step (by unfold T; split <;> omega)).symm
    _ ↔ P (9*(23095+23328*t)-1) := g
    _ ↔ P (103927+104976*t) := move step (by unfold T; split <;> omega)
    _ ↔ P (155891+157464*t) := move step (by unfold T; split <;> omega)
    _ ↔ P (233837+236196*t) := move step (by unfold T; split <;> omega)
    _ ↔ _ := move step (by unfold T; split <;> omega)

private theorem secondGate (step : ∀ x, P x ↔ P (T x)) {t u : Nat}
    (g : Gate P (x t)) (hw : W t = 8*u) : P u ↔ P (9*W t-10) := by
  unfold Gate x at g
  unfold W at *
  have a : P (4330+4374*t) ↔ P u := by
    calc
      _ ↔ P (2165+2187*t) := move step (by unfold T; split <;> omega)
      _ ↔ P (4*u) := move step (by unfold T; split <;> omega)
      _ ↔ P (2*u) := move step (by unfold T; split <;> omega)
      _ ↔ _ := move step (by unfold T; split <;> omega)
  exact a.symm.trans (g.trans (move step (by unfold T; split <;> omega)))

private theorem targetLabel (step : ∀ x, P x ↔ P (T x)) {t m w M : Nat}
    (pos : 0<w) (shape : W t = 8^(m+1)*w) (lev : 9^(m+1+1)*w+1=16*M)
    (g : Gate P (q t)) : P (2*W t-1) ↔ P (3*M-1) := by
  let u := 8^m*w
  have hp : 0<u := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have eq : W t = 8*u := by rw [shape,Nat.pow_succ',Nat.mul_assoc]
  have main : P (81*u-5) ↔ P (16*M-6) := by
    have a := tiles (five step) m (81*w) (by omega)
    have b : 9^m*(81*w)+1 = 16*M := by
      rw [Nat.pow_add _ m 2, Nat.mul_assoc] at lev
      exact lev
    rw [show 81*u=8^m*(81*w) by unfold u; rw [Nat.mul_left_comm]]
    exact a.trans (by rw [show 9^m*(81*w)-5=16*M-6 by omega])
  calc
    _ ↔ P (54*W t-28) := firstGate step g
    _ ↔ P (216*u-14) := move step (by unfold T; split <;> omega)
    _ ↔ P (108*u-7) := move step (by unfold T; split <;> omega)
    _ ↔ P (162*u-10) := move step (by unfold T; split <;> omega)
    _ ↔ P (81*u-5) := move step (by unfold T; split <;> omega)
    _ ↔ P (16*M-6) := main
    _ ↔ P (8*M-3) := move step (by unfold T; split <;> omega)
    _ ↔ P (12*M-4) := move step (by unfold T; split <;> omega)
    _ ↔ P (6*M-2) := move step (by unfold T; split <;> omega)
    _ ↔ _ := move step (by unfold T; split <;> omega)

private theorem rightLabel (step : ∀ x, P x ↔ P (T x)) {t m w M u : Nat}
    (pos : 0<w) (shape : W t=8^m*w) (lev : 9^(m+1)*w+1=16*M)
    (g : Gate P (x t)) (hu : W t=8*u) (paid : P u) : P (3*M-2) := by
  have c := tiles (ten step) m (9*w) (by omega)
  rw [Nat.pow_succ, Nat.mul_assoc] at lev
  rw [← Nat.mul_left_comm 9 (8^m), ← shape, show 9^m*(9*w)-10=16*M-11 by omega] at c
  have d : P (16*M-11) ↔ P (3*M-2) := by
    calc
      _ ↔ P (24*M-16) := move step (by unfold T; split <;> omega)
      _ ↔ P (12*M-8) := move step (by unfold T; split <;> omega)
      _ ↔ P (6*M-4) := move step (by unfold T; split <;> omega)
      _ ↔ _ := move step (by unfold T; split <;> omega)
  exact d.mp (c.mp ((secondGate step g hu).mp paid))

private theorem leftLabel (step : ∀ x, P x ↔ P (T x)) {m w M : Nat} (pos : 0<w)
    (lev : 9^(m+1)*w+1=16*M) (paid : P (2^(2*m+1)*w-1)) : P M := by
  have key : 3*(3^(2*m+1)*w)+1=16*M := by
    rw [Nat.pow_succ',Nat.pow_mul,← Nat.mul_assoc,← Nat.mul_assoc]
    rw [Nat.pow_succ'] at lev
    exact lev
  have l : P (3^(2*m+1)*w-1) ↔ P M := by
    let A := 3^(2*m+1)*w
    let D := (A-1)/4
    change 3*A+1=16*M at key
    change P (A-1) ↔ P M
    calc
      _ ↔ P (2*D) := move step (by unfold D T; split <;> omega)
      _ ↔ P D := move step (by unfold T; split <;> omega)
      _ ↔ P (2*M) := move step (by unfold D T; split <;> omega)
      _ ↔ _ := move step (by unfold T; split <;> omega)
  rw [along step (2*m+1), oddRun _ _ pos] at paid
  exact l.mp paid

/-- For clock seven the caller may use precisely the two gates and the
factor-38 interval proved below the same R6 parent in ClockSevenTwelve. -/
theorem clockSevenReturn (step : ∀ x, P x ↔ P (T x)) {t m w M : Nat}
    (gm : 5 ≤ m) (pos : 0<w) (shape : W t=8^m*w) (lev : 9^(m+1)*w+1=16*M)
    (gq : Gate P (q t)) (gx : Gate P (x t))
    (interval : ∀ i, 0 < i → 38*i < b t → P i)
    (family : Family M) : P (2*W t-1) := by
  have res : M%3=1 := by
    have L := lev
    rw [Nat.pow_succ',Nat.mul_assoc] at L
    omega
  have small : 0<2^(2*m+1)*w-1 ∧ 38*(2^(2*m+1)*w-1)<b t := by
    have hi : 8*(2^(2*m+1)*w) ≤ W t := by
      have hp := Nat.mul_le_mul_right w
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3+(2*m+1) ≤ 3*m by omega))
      rw [Nat.pow_add _ 3, Nat.pow_mul 2 3, Nat.mul_assoc] at hp
      rw [shape]
      exact hp
    have lo : 2 ≤ 2^(2*m+1)*w :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤2*m+1 by omega))
        (Nat.le_mul_of_pos_right _ pos)
    unfold W at hi
    unfold b
    omega
  have left := leftLabel step pos lev (interval _ small.1 small.2)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have hw : W t = 8*(8^j*w) := by rw [shape,Nat.pow_succ',Nat.mul_assoc]
  have r : P (8^j*w) := by
    apply interval
    · exact Nat.mul_pos (Nat.pow_pos (by decide)) pos
    · unfold W at hw
      unfold b
      omega
  have right := rightLabel step pos shape lev gx hw r
  exact (targetLabel step pos shape lev gq).mpr (selected step res family left right)


/-- A chain in the synchronized exception. Its successive odd cores are
1, 11 and 5 modulo 12. Both orientations occur before the merge. -/
theorem twoReturnsExample : Family ((9^45*84494455+1)/16) := by
  let M : Nat := (9^45*84494455+1)/16
  let d := (M-1)/4
  let A := (1+3*d)/2
  let s := (9*(A/2)-1)/4
  let X := (3*s+2)/4
  let L := (X+1)/4
  let B := (2*L)/3
  let t := (27*(B/4)-1)/4
  let Z := (9*t+5)/8
  let C := (Z+1)/4
  refine ⟨1,d,A,by decide,by decide,?_⟩
  apply Matches.again (p:=1) (v:=A/2) (D:=B) (by decide) (by decide) _ (by decide)
  · apply Matches.again (p:=2) (v:=B/4) (D:=C) (by decide) (by decide) _ (by decide)
    · exact Matches.direct (p:=2) (v:=C/4) (by decide) (by unfold inner; decide)
    · exact ⟨Z,0,Z-1,C,by unfold Entry; decide,by decide,by decide,by decide⟩
  · exact ⟨X,0,X-1,L,by unfold Entry; decide,by decide,by decide,by decide⟩


/- The two opposite-phase examples in ClockMeeting have a different
partner in the triple. Dates here start at the triple, before the
parameter reduction. They do not refer to the pair (r, 9*r+2). -/

/-- On the lower example the new partner is M. -/
theorem alternatePartnerLower :
    let M : Nat := (9^45*7022167+1)/16
    Family M ∧ run 4 (3*M-1) = run 4 M := by
  let M : Nat := (9^45*7022167+1)/16
  let U := (M+1)/4
  refine ⟨⟨0, M-1, U, by decide, Or.inr (by decide), ?_⟩, by decide +kernel⟩
  exact Matches.direct (p:=0) (v:=U) (by decide) (by unfold inner; decide)

/-- On the upper example the new partner is 3M-2. -/
theorem alternatePartnerUpper :
    let M : Nat := (9^45*1353463+1)/16
    Family M ∧ run 5 (3*M-1) = run 5 (3*M-2) := by
  let M : Nat := (9^45*1353463+1)/16
  let d := (M-1)/4
  let U := (1+3*d)/2
  refine ⟨⟨1, d, U, by decide, Or.inl (by decide), ?_⟩, by decide +kernel⟩
  exact Matches.direct (p:=0) (v:=U) (by decide) (by unfold inner; decide)

/-- The two exchanges in twoReturnsExample give a meeting at date 22. -/
theorem twoReturnsDate :
    let M : Nat := (9^45*84494455+1)/16
    run 22 (3*M-1) = run 22 (3*M-2) := by decide +kernel
end CollatzConjecture.ClockSevenUnitMatch


namespace CollatzConjecture.ClockSevenUnitMatch
open TriplingClockSevenPair (R6 u v)
open SquareTriplingDepthSevenPriceBank

/-- A finite unit certificate closes both arms under the original rank
hypothesis. The q and x comparisons are charged separately to the same parent. -/
theorem unitComparison {t m w M : Nat}
    (gm : 5 ≤ m) (pos : 0 < w) (shape : W t = 8^m*w)
    (lev : 9^(m+1)*w+1 = 16*M)
    (below : TriplingAgreementBelowWith R6 ReachesOne (TriplingClockSevenPair.b t))
    (family : Family M) : ReachesOne (u t) ↔ ReachesOne (v t) := by
  have nextStep (a : Nat) : ReachesOne a ↔ ReachesOne (shortcutStep a) := by
    rw [reachesOne_iff_shortcut a, reachesOne_iff_shortcut (shortcutStep a)]
    exact (shortcutReachesOne_step_iff a).symm
  have step (a : Nat) : ReachesOne a ↔ ReachesOne (T a) := by
    simpa only [T, shortcutStep, Nat.even_iff] using nextStep a
  have compat : TriplingRaisedWeightCompatible extendedTriplingWeight := by
    refine ⟨fun _ => le_rfl, ?_, fun _ he _ _ => he.le⟩
    intro n
    unfold extendedTriplingWeight
    split_ifs <;> omega
  have small : ∀ i, 0 < i → 38*i < b t → ReachesOne i := by
    intro i hi cost
    exact (initial_interval nextStep (prices compat) below hi
      (Nat.lt_of_lt_of_le cost ((extendedTriplingWeight_ge _).trans (bounds compat _).1))).mpr ⟨0,rfl⟩
  have gq : Gate ReachesOne (q t) := by
    have gap := (TriplingClockSevenPair.budgets t).2.2.1
    change 13401+13536*t ≤ R6 (TriplingClockSevenPair.b t) - R6 (q t) at gap
    exact below (q t) (by unfold q; omega) (by unfold q; omega) (by omega)
  have gx : Gate ReachesOne (x t) := by
    have D : 8^2 ∣ 8^m*w := dvd_mul_of_dvd_left (pow_dvd_pow 8 (by omega : 2 ≤ m)) _
    have dt : 16 ∣ t := by unfold W at shape; omega
    have gap := (ClockSevenTwelve.secondMargin dt).2
    change 32166+32490*t ≤ R6 (TriplingClockSevenPair.b t) - R6 (x t) at gap
    exact below (x t) (by unfold x; omega) (by unfold x; omega) (by omega)
  have right := clockSevenReturn step gm pos shape lev gq gx small family
  rw [show 2*W t-1 = v t by unfold W v; omega] at right
  refine ⟨fun _ => right, fun _ => ?_⟩
  have h := TriplingClockSevenPair.profile t
  rw [h.1] at below
  exact (TriplingClockSevenLeft.all_left nextStep compat
    (d:=4) (D:=6) (v:=v t) (by decide) (Or.inl rfl)
    (by unfold u; omega) h.2.2.2.2.1
    (by rw [show (3:Nat)^6 = 729 by decide, Nat.add_comm 1]; exact h.2.1) below).mpr ⟨0,rfl⟩


/-- The two opposite-phase witnesses and the two-return example are
actual inputs of the same rank comparison. Each keeps its own parent. -/
theorem examples44 {w : Nat} (hw : w = 7022167 ∨ w = 1353463 ∨ w = 84494455) :
    let t := (8^44*w-6496)/6561
    TriplingAgreementBelowWith R6 ReachesOne (TriplingClockSevenPair.b t) →
      (ReachesOne (u t) ↔ ReachesOne (v t)) := by
  intro t below
  have hc : 0 < w ∧ W t = 8^44*w ∧ 9^(44+1)*w+1 = 16*((9^45*w+1)/16) := by
    unfold t
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  apply unitComparison (by decide : 5 ≤ 44) hc.1 hc.2.1 hc.2.2 below
  rcases hw with rfl | rfl | rfl
  · exact alternatePartnerLower.1
  · exact alternatePartnerUpper.1
  · exact twoReturnsExample

end CollatzConjecture.ClockSevenUnitMatch
