import Collatz.Community.Ledger.TriplingDepthOneClockFour

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace CollatzConjecture.TriplingClockFourCofactors
open Function

abbrev Form := ℕ × ℕ

def value (x : Form) (k : ℕ) := x.1+x.2*k

private def fits (A S C fee : ℕ) (x : Form) : Bool :=
  decide (fee*x.1 ≤ C*A ∧ fee*x.2 ≤ C*S)

private def move (afford : Form → Bool) (x : Form) : ℕ → Option Form
  | 0 => some (2*x.1, 2*x.2)
  | 1 => if x.1%2=0 ∧ x.2%2=0 then some (x.1/2, x.2/2) else none
  | 2 => if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2, 3*x.2/2) else none
  | 3 => if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3, 2*x.2/3) else none
  | 4 => if x.1%9=1 ∧ x.2%9=0 ∧ afford x=true then some (9*x.1-1, 9*x.2) else none
  | 5 => let y : Form := ((x.1+1)/9,x.2/9)
         if x.1%81=8 ∧ x.2%81=0 ∧ afford y=true then some y else none
  | _+6 => none

private def walk (afford : Form → Bool) (x : Form) : List ℕ → Option Form
  | [] => some x
  | op :: rest => (move afford x op).bind (fun y => walk afford y rest)

private def checked (afford : Form → Bool) (a s : ℕ) (word : List ℕ) : Bool :=
  match walk afford (a,s) word with
  | none => false
  | some y => decide (0 < y.1 ∧ y.1 < a ∧ y.2 ≤ s)

/-- Check that the positive endpoint is strictly smaller throughout the
progression and that every paid gate starts at c ≤ C*n. -/
def checkRoute (a s C : ℕ) (word : List ℕ) : Bool :=
  checked (fits a s C 1) a s word

private theorem linear (k b t a s J L e f : ℕ) (h : J*b+e=L*a+f) (h' : J*t=L*s) :
    J*(b+t*k)+e=L*(a+s*k)+f := by
  nlinarith only [h,congrArg (fun v:ℕ => v*k) h']

private theorem test_mod (a s k m r : ℕ) (ha : a%m=r) (hs : s%m=0) :
    (a+s*k)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

private theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have e : Even (2*n) := by rw [Nat.even_iff];omega
  simpa [shortcutStep,e] using hp (2*n)

private theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hm : x%2=1) (eqn : 2*y=3*x+1) : P x ↔ P y := by
  have odd : ¬Even x := by rw [Nat.even_iff]; omega
  have step : shortcutStep x=y := by rw [shortcutStep,ite_eq_right odd];omega
  simpa [step] using hp x

private theorem move_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (x : Form) (op : ℕ) (y : Form) (hm : move afford x op=some y) :
    P (value x k) ↔ P (value y k) := by
  obtain ⟨a,s⟩ := x
  rcases op with _|_|_|_|_|_|op
  · simp [move] at hm; subst y
    simpa [value,Nat.mul_add,Nat.mul_assoc] using (double_label hp (a+s*k)).symm
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k (a/2) (s/2) a s 2 1 0 0 (by omega) (by omega)
      simp only [Nat.add_zero,Nat.one_mul] at eqn
      change P (a+s*k) ↔ P (a/2+s/2*k)
      nth_rw 1 [←eqn];exact double_label hp _
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      apply odd_label hp (test_mod _ _ _ 2 1 h.1 h.2)
      exact linear k ((3*a+1)/2) (3*s/2) a s 2 3 0 1 (by omega) (by omega)
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k ((2*a-1)/3) (2*s/3) a s 3 2 1 0 (by omega) (by omega)
      simp only [Nat.add_zero] at eqn
      exact (odd_label hp (by omega) eqn.symm).symm
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k (9*a-1) (9*s) a s 1 9 1 0 (by omega) (by omega)
      have mod := test_mod _ _ k _ _ h.1 h.2.1
      have pos : 0 < a+s*k := by omega
      have g := gate (a,s) pos mod h.2.2
      dsimp [value] at g ⊢
      apply g.trans; rw [show 9*(a+s*k)-1=(9*a-1)+9*s*k by omega]
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k ((a+1)/9) (s/9) a s 9 1 0 1 (by omega) (by omega)
      have mod := test_mod ((a+1)/9) (s/9) k 9 1 (by omega) (by omega)
      have pos : 0 < (a+1)/9+s/9*k := by omega
      have g := gate ((a+1)/9,s/9) pos mod h.2.2
      dsimp [value] at g ⊢
      apply Iff.trans _ g.symm
      rw [show 9*((a+1)/9+s/9*k)-1=a+s*k by omega]
    · contradiction
  · simp [move] at hm

private theorem walk_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (word : List ℕ) (x y : Form) (hw : walk afford x word=some y) :
    P (value x k) ↔ P (value y k) := by
  induction word generalizing x with
  | nil => simpa [walk] using congrArg (fun t => P (value t k)) (Option.some.inj hw) |> Iff.of_eq
  | cons op rest ih =>
    simp only [walk] at hw
    cases e : move afford x op with
    | none => simp [e] at hw
    | some z =>
      rw [e] at hw
      exact (move_label hp gate x op z e).trans (ih z hw)

/-- Check a route starting on one affine ray against the actual rank of another.
Every gate is light and strictly below the parent. The terminal test allows a fixed fee. -/
def checkRelativeRoute (parent start : Form) (fee : ℕ) (w : List ℕ) : Bool :=
  let small (n : ℕ) (x : Form) := decide (n*x.1 < parent.1 ∧ n*x.2 ≤ parent.2)
  match walk (fun c => TriplingAffineRoute.light c && small 1 c) start w with
  | none => false
  | some y => decide (0<y.1) && small fee y

theorem relative_route_sound {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {parent start : Form}
    {fee : ℕ} {w : List ℕ} (pass : checkRelativeRoute parent start fee w=true) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (value parent k)) :
    ∃ y, 0<y ∧ fee*y<value parent k ∧ (P (value start k) ↔ P y) := by
  let small (n : ℕ) (x : Form) := decide (n*x.1 < parent.1 ∧ n*x.2 ≤ parent.2)
  have bound {n : ℕ} {x : Form} (h : small n x=true) : n*value x k < value parent k := by
    obtain ⟨ha,hb⟩ := of_decide_eq_true h
    dsimp [value]; nlinarith only [ha,Nat.mul_le_mul_right k hb]
  let pay (c : Form) := TriplingAffineRoute.light c && small 1 c
  change (match walk pay start w with | none => false | some y => decide (0<y.1) && small fee y)=true at pass
  cases path : walk pay start w with
  | none => simp [path] at pass
  | some y =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨value y k,by dsimp [value]; have := pass.1; omega,bound pass.2,?_⟩
    apply walk_label hp _ w start y path
    intro c hc hm paid
    obtain ⟨hl,hs⟩ := Bool.and_eq_true_iff.mp paid
    exact below _ hc hm ((TriplingAffineRoute.light_sound hw hl k).trans_lt ((show value c k<value parent k by
      simpa using bound hs).trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))


structure Row where
  residue : ℕ
  stride : ℕ
  word : List ℕ

def parent (d : ℕ) : Form :=
  if d=2 then (22294,73728) else if d=3 then (59158,147456) else (132886,294912)
def start (d : ℕ) : Form :=
  if d=2 then (3527,11664) else if d=3 then (9359,23328) else (21023,46656)
def lift (x : Form) (r : Row) : Form := (x.1+x.2*r.residue,x.2*r.stride)

def rows (d : ℕ) : List Row :=
  if d=2 then
    [⟨3,9,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨1,9,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨8,9,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨0,27,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨9,27,[3,3,0,3,0,0,0,3,3,3,4,1,2,2,2,1,2,1,1,2,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨6,27,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨15,27,[3,3,0,3,0,3,0,5,2,2,1,2,1]⟩,
     ⟨24,27,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨4,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨13,27,[3,3,0,3,0,3,0,3,3,0,0,0,4,2,2,2,1,1,1,1,2,1,1,1,1,1,1,3,3]⟩,
     ⟨22,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨16,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨25,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨11,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨20,27,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨5,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨14,27,[3,3,0,3,0,0,0,3,5,1,3]⟩,
     ⟨23,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨18,81,[3,3,0,0,0,0,0,0,0,3,0,3,5,1,2,1,2,1,1,1,2,1,2,1,1]⟩,
     ⟨45,81,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨72,81,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨7,81,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨34,81,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨61,81,[3,3,4,3,0,0,3,0,3,3,3,5,1,1]⟩,
     ⟨2,81,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨56,81,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨29,243,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨191,243,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨110,729,[3,3,0,3,0,3,0,3,3,0,3,3,3,3,3,3]⟩,
     ⟨353,729,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨596,729,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩]
  else if d=3 then
    [⟨6,9,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨7,9,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨8,9,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨0,27,[3,3,0,3,0,0,0,3,5,1,3]⟩,
     ⟨9,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨18,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨3,27,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨12,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨1,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨19,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨4,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨13,27,[3,3,0,3,0,3,0,3,3,0,0,0,4,2,2,2,1,1,1,1,2,1,1,1,1,1,1,3,3]⟩,
     ⟨22,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨11,27,[3,3,0,3,0,0,0,3,3,3,4,1,2,2,2,1,2,1,1,2,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨20,27,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨5,27,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨14,27,[3,3,0,3,0,3,0,5,2,2,1,2,1]⟩,
     ⟨23,27,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨21,81,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨48,81,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨10,81,[3,3,4,3,0,0,3,0,3,3,3,5,1,1]⟩,
     ⟨37,81,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨64,81,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨2,81,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨29,81,[3,3,0,0,0,0,0,0,0,3,0,3,5,1,2,1,2,1,1,1,2,1,2,1,1]⟩,
     ⟨56,81,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨75,243,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨156,243,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨237,729,[3,3,0,3,0,3,0,3,3,0,3,3,3,3,3,3]⟩,
     ⟨480,729,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨723,729,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩]
  else
    [⟨6,9,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨1,9,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨5,9,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨0,27,[3,3,0,3,0,3,0,5,2,2,1,2,1]⟩,
     ⟨9,27,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨18,27,[3,3,0,3,0,3,0,3,0,4,2,1,2,1,1,2,1,1,2,1,2,0,0,3,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨3,27,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨12,27,[3,3,0,3,0,0,0,3,3,3,4,1,2,2,2,1,2,1,1,2,5,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨4,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨13,27,[3,3,0,3,0,3,0,3,3,0,0,0,4,2,2,2,1,1,1,1,2,1,1,1,1,1,1,3,3]⟩,
     ⟨22,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨7,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨16,27,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨2,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨11,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨20,27,[3,3,0,3,0,0,0,3,5,1,3]⟩,
     ⟨8,27,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨26,27,[3,3,0,3,0,0,0,3,3,0,4,2,1,1,1,1,2,1,1,1,1,2,0,0,0,0,0,0,3,3,5,1,1,2,1,2,1,1]⟩,
     ⟨21,81,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨48,81,[3,3,4,3,0,0,3,0,3,3,5,1,1,2,2,1,2,1]⟩,
     ⟨75,81,[3,3,0,0,0,0,0,0,0,3,0,3,5,1,2,1,2,1,1,1,2,1,2,1,1]⟩,
     ⟨25,81,[3,3,4,3,0,0,3,0,3,3,3,5,1,1]⟩,
     ⟨52,81,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨79,81,[3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1]⟩,
     ⟨44,81,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨71,81,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨17,243,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨98,243,[3,3,4,3,0,0,0,0,3,3,3,5,1,1,1,3]⟩,
     ⟨179,243,[3,3,0,3,0,3,0,3,3,0,3,3,0,0,0,4,2,2,2,1,1,1,1,1,1,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,4,1,2,2,1,2,2,1,2,1,1,1,2,1,1,2,0,0,0,0,0,0,3,5,1,2,2,1,1,3,0,3,3,0,3,3,3,3,0,4,2,1,1,3,0,3,3,0,3,0,3,0,4,2,1,2,1,1,2,5,1,1,1,3,3]⟩]

private theorem table_valid (d : ℕ) (hd : d=2 ∨ d=3 ∨ d=4) :
    (rows d).all (fun r => decide (0<r.stride ∧ r.stride ∣ 729) &&
      checkRelativeRoute (lift (parent d) r) (lift (start d) r) 38 r.word) = true := by
  rcases hd with rfl|rfl|rfl <;> decide

private theorem table_cover (d : ℕ) (hd : d=2 ∨ d=3 ∨ d=4) :
    ∀ z : Fin 729, (rows d).any (fun r => decide (z.val%r.stride=r.residue))=true := by
  rcases hd with rfl|rfl|rfl <;> decide

/-- Each of the three exact binary depths is funded for every cofactor. -/
theorem lower_small {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (d j : ℕ) (hd : d=2 ∨ d=3 ∨ d=4)
    (below : TriplingAgreementBelowWith W P (value (parent d) j)) :
    P (value (start d) j) ↔ P 1 := by
  have hit := table_cover d hd ⟨j%729,Nat.mod_lt _ (by decide)⟩
  obtain ⟨r,mem,found⟩ := List.any_eq_true.mp hit
  have valid := List.all_eq_true.mp (table_valid d hd) r mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  have rem : j%r.stride=r.residue := by
    have e := of_decide_eq_true found
    simpa only [Nat.mod_mod_of_dvd _ valid.1.2] using e
  let n := j/r.stride
  have ej : j=r.residue+r.stride*n := by
    have e := Nat.mod_add_div j r.stride
    rw [rem] at e
    exact e.symm
  have ep : value (lift (parent d) r) n=value (parent d) j := by
    dsimp [value,lift]
    rw [ej]
    ring
  have es : value (lift (start d) r) n=value (start d) j := by
    dsimp [value,lift]
    rw [ej]
    ring
  have below' : TriplingAgreementBelowWith W P (value (lift (parent d) r) n) := by
    rw [ep]; exact below
  obtain ⟨y,pos,small,lab⟩ := relative_route_sound hp hw valid.2 n below'
  rw [ep] at small
  rw [es] at lab
  exact lab.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (small.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

private theorem cheap {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) {B n : ℕ}
    (below : TriplingAgreementBelowWith W P B) (pos : 0<n) (bound : 64*n<B) : P n ↔ P 1 :=
  TriplingInitialInterval38.initial_interval hp hw below pos
    (lt_of_lt_of_le (by omega : 38*n<B) ((extendedTriplingWeight_ge _).trans (hw.1 _)))

theorem upper_funded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (h : 4 ∣ 34+81*k)
    (hmax : ¬274877906944 ∣ 34+81*k)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (1223+2916*k) ↔ P 1 := by
  let X := 34+81*k
  let c := 4*X
  have price : W c ≤ c := by
    have h4 : c%4≠1 := by dsimp [c,X]; omega
    apply hw.2.2 _ _ (Or.inl h4) (by dsimp [c,X]; omega)
    have e0 : c%8192 ≠ 2031 := by dsimp [c,X]; omega
    have e1 : c%16 ≠ 1 := by dsimp [c,X]; omega
    have e2 : c%4782969 ≠ 1 := by dsimp [c,X]; omega
    have e3 : c%4782969 ≠ 4782952 := by dsimp [c,X]; omega
    have e4 : c%1099511627776 ≠ 1099511627759 := by dsimp [c,X]; omega
    have e5 : c%1099511627776 ≠ 1099511627768 := by dsimp [c,X]; omega
    have e6 : c%1099511627776 ≠ 1099511627775 := by dsimp [c,X]; omega
    have e7 : c%1099511627776 ≠ 0 := by
      intro he
      obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero he
      apply hmax
      exact ⟨z, Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
        (show 4*(34+81*k)=4*(274877906944*z) by simpa only [← Nat.mul_assoc] using hz)⟩
    simp [extendedTriplingWeight,e0,e1,e2,e3,e4,e5,e6,e7]
  have gate := below c (by dsimp [c,X]; omega) (by dsimp [c,X]; omega) (price.trans_lt
    ((show c<3862+9216*k by dsimp [c,X]; omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have halved : P c ↔ P X := by
    rw [show c=2*(2*X) by dsimp [c]; ring]
    exact (double_label hp (2*X)).trans (double_label hp X)
  rw [show 1223+2916*k=9*c-1 by dsimp [c,X]; omega]
  exact gate.symm.trans (halved.trans (cheap hp hw below (by omega) (by omega)))


/-- The lower label is funded on every index 2 modulo four, including arbitrary depth. -/
theorem lower_two {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (hk : k%4=2)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (611+1458*k) ↔ P 1 := by
  by_cases h32 : 32 ∣ 34+81*k
  · exact TriplingDepthOneClockFour.lower_deep hp hw k h32 below
  by_cases h8 : 8 ∣ 34+81*k
  · by_cases h16 : 16 ∣ 34+81*k
    · let j := k/32
      have ek : k=14+32*j := by dsimp [j]; omega
      have ep : value (parent 4) j=3862+9216*k := by dsimp [value,parent]; omega
      have h := lower_small hp hw 4 j (Or.inr (Or.inr rfl)) (by rw [ep]; exact below)
      have es : value (start 4) j=611+1458*k := by dsimp [value,start]; omega
      rwa [es] at h
    · let j := k/16
      have ek : k=6+16*j := by dsimp [j]; omega
      have ep : value (parent 3) j=3862+9216*k := by dsimp [value,parent]; omega
      have h := lower_small hp hw 3 j (Or.inr (Or.inl rfl)) (by rw [ep]; exact below)
      have es : value (start 3) j=611+1458*k := by dsimp [value,start]; omega
      rwa [es] at h
  · let j := k/8
    have ek : k=2+8*j := by dsimp [j]; omega
    have ep : value (parent 2) j=3862+9216*k := by dsimp [value,parent]; omega
    have h := lower_small hp hw 2 j (Or.inl rfl) (by rw [ep]; exact below)
    have es : value (start 2) j=611+1458*k := by dsimp [value,start]; omega
    rwa [es] at h

private theorem parent_iff {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (3862+9216*k) ↔ P (9*(3862+9216*k)-1)) ↔
    (P (1223+2916*k) ↔ P (611+1458*k)) := by
  have hv : Odd (6517+15552*k) := ⟨3258+7776*k,by omega⟩
  have h := triplingAgreement_iff_lowClockSecondaryWidthOne hp
    (d:=1) (δ:=0) (g:=3) (s:=4) (u:=1931+4608*k) (v:=6517+15552*k) (w:=611+1458*k)
    (by decide) (by decide) (by decide) (by decide) hv (by omega) (by omega) (by decide) (by decide)
  simpa only [show 2^1*(1931+4608*k)=3862+9216*k by omega,
    show 1+2*(611+1458*k)=1223+2916*k by omega] using h

/-- Every parent outside the single deepest dyadic progression agrees. -/
theorem agreement {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (hmax : ¬274877906944 ∣ 34+81*k)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  by_cases hk : k%4=2
  · apply (parent_iff hp k).mpr
    have h4 : 4 ∣ 34+81*k := by omega
    exact (upper_funded hp hw k h4 hmax below).trans (lower_two hp hw k hk below).symm
  · exact TriplingDepthOneClockFour.agreement hp hw k (Or.inl hk) below

/-- On the remaining deepest progression the lower arm is already funded. -/
theorem deep_iff_upper {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (deep : 274877906944 ∣ 34+81*k)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    (P (3862+9216*k) ↔ P (9*(3862+9216*k)-1)) ↔ (P (1223+2916*k) ↔ P 1) := by
  rw [parent_iff hp k]
  exact iff_congr Iff.rfl (TriplingDepthOneClockFour.lower_deep hp hw k
    ((by decide : 32 ∣ 274877906944).trans deep) below)

#print axioms agreement
#print axioms deep_iff_upper
end CollatzConjecture.TriplingClockFourCofactors
