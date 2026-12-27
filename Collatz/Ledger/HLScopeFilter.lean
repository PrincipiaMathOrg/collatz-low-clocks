import Collatz.Ledger.HLScopePrice

/-!
# Signed linear combinations at odd visits

A polynomial in the forward shift has integer coefficients divided by
a common odd denominator. The value at 3 must be positive. If it sends
the powers of two at the old odd dates to powers of two at strictly
increasing dates, the same linear combination transfers unboundedness.
Only the initial price and one divisibility test are needed. Negative
coefficients have no individual size restriction.

The last theorem uses weights (1024, -32, 1) at lags (0, 3, 6).
Its source is an infinite language with odd gaps 1 or 2.
-/

namespace CollatzConjecture.HLScopeFilter

open Function HLScopePrice

/-- Successive odd shortcut visits, with their positive spacings. -/
structure Marks (x e : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < e i
  step : ∀ i, 2^(e i) * x (i+1) = 3*x i+1

def date (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => date e i + e i

def power (e : ℕ → ℕ) (i : ℕ) := 2^(date e i)

def scaled (x e : ℕ → ℕ) (i : ℕ) := power e i * x i

variable {x e : ℕ → ℕ}

theorem Marks.inc (h : Marks x e) : StrictMono (date e) :=
  strictMono_nat_of_lt_succ fun i => by
    rw [date]
    exact Nat.lt_add_of_pos_right (h.pos i)

theorem Marks.grow (h : Marks x e) {i j : ℕ} (hij : i ≤ j) :
    power e i ≤ power e j :=
  Nat.pow_le_pow_right (by decide) (h.inc.monotone hij)

theorem Marks.update (h : Marks x e) (i : ℕ) :
    scaled x e (i+1) = 3*scaled x e i + power e i := by
  unfold scaled power
  rw [date, pow_add, mul_assoc, h.step]
  ring

private theorem halve (a n : ℕ) : shortcutStep^[n] (2^n * a) = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ', mul_assoc]
    simpa [shortcutStep, Nat.even_iff] using ih

private theorem odd_run {a b n : ℕ} (hn : 0 < n) (he : 2^n * b = 3*a+1) :
    shortcutStep^[n] a = b := by
  obtain _|n := n
  · omega
  rw [pow_succ', mul_assoc] at he
  have ha : ¬Even a := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply, shortcutStep, ite_eq_right ha,
      show (3*a+1)/2=2^n*b by omega]
  exact halve b n

theorem Marks.hit (h : Marks x e) (i : ℕ) :
    shortcutStep^[date e i] (x 0) = x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [date, Nat.add_comm, iterate_add_apply, ih]
    exact odd_run (h.pos i) (h.step i)

theorem Marks.large (h : Marks x e) (hu : HasUnboundedOrbit (x 0)) (d B : ℕ) :
    ∃ i, B < x (i+d) := by
  have esc : ∀ N, ∃ k, N < shortcutStep^[k] (x 0) := by
    by_contra! bad
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hu)
      ((hasBoundedOrbit_iff_shortcutBound _).mpr bad)
  obtain ⟨j,_,hj⟩ := exists_last_visit_of_unbounded (le_max_left (x 0) B) esc
  have lo : j < date e (j+1+d) := lt_of_lt_of_le (by omega : j < j+1+d)
    (h.inc.id_le (j+1+d))
  have hi := hj _ lo
  rw [h.hit] at hi
  exact ⟨j+1,lt_of_le_of_lt (le_max_right _ _) hi⟩

/-- Each term is a lag and its natural weight. Signed expressions use
a pair of lists. Repeated lags are allowed. -/
abbrev Terms := List (ℕ × ℕ)

def dot : Terms → (ℕ → ℕ) → ℕ → ℕ
  | [],_,_ => 0
  | (j,c)::u,f,i => c*f (i+j) + dot u f i

def mass : Terms → ℕ
  | [] => 0
  | (_,c)::u => c + mass u

def leading : Terms → ℕ
  | [] => 0
  | (j,c)::u => c*3^j + leading u

def Fits (u : Terms) (d : ℕ) : Prop := ∀ t ∈ u, t.1 ≤ d

variable {p q : Terms} {d : ℕ}

private theorem dot_step (h : Marks x e) (p : Terms) (i : ℕ) :
    dot p (scaled x e) (i+1) =
      3 * dot p (scaled x e) i + dot p (power e) i := by
  induction p with
  | nil => simp [dot]
  | cons t u ih =>
    obtain ⟨j,c⟩ := t
    rw [dot, dot, dot, show i+1+j=i+j+1 by omega, h.update, ih]
    ring

private theorem dot_dvd (h : Marks x e) (p : Terms) (i : ℕ) :
    power e i ∣ dot p (scaled x e) i := by
  induction p with
  | nil => exact dvd_zero _
  | cons t u ih =>
    obtain ⟨j,c⟩ := t
    rw [dot]
    have d : power e i ∣ power e (i+j) :=
      pow_dvd_pow _ (h.inc.monotone (by omega : i ≤ i+j))
    exact Nat.dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _) ih

private theorem power_bound (h : Marks x e) (hf : Fits p d) (i : ℕ) :
    dot p (power e) i ≤ mass p * power e (i+d) := by
  induction p with
  | nil => simp [dot,mass]
  | cons t u ih =>
    obtain ⟨j,c⟩ := t
    have jl : j ≤ d := hf (j,c) (by simp)
    have tl : Fits u d := fun t ht => hf t (List.mem_cons_of_mem _ ht)
    rw [dot, mass, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.grow (by omega))) (ih tl)

/-- Comparison at any fixed horizon. The error is measured in the
power of two at that horizon, independent of all earlier gaps. -/
private theorem envelope (h : Marks x e) (i n B : ℕ) (hb : power e (i+n) ≤ B) :
    3^n * scaled x e i ≤ scaled x e (i+n) ∧
    scaled x e (i+n) + B ≤ 3^n * (scaled x e i+B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := (h.grow (by omega : i+n ≤ i+(n+1))).trans hb
    obtain ⟨a,b⟩ := ih hl
    rw [show i+(n+1)=i+n+1 by omega, h.update, pow_succ', mul_assoc, mul_assoc]
    omega

private theorem dot_bound (h : Marks x e) (hf : Fits p d) (i : ℕ) :
    3^d * dot p (scaled x e) i ≤ leading p * scaled x e (i+d) ∧
    leading p * scaled x e (i+d) ≤
      3^d * (dot p (scaled x e) i + mass p * power e (i+d)) := by
  induction p with
  | nil => simp [dot,leading,mass]
  | cons t u ih =>
    obtain ⟨j,c⟩ := t
    have jl : j ≤ d := hf (j,c) (by simp)
    have tl : Fits u d := fun t ht => hf t (List.mem_cons_of_mem _ ht)
    obtain ⟨a,b⟩ := ih tl
    have e0 := envelope h (i+j) (d-j) (power e (i+d))
      (by rw [show i+j+(d-j)=i+d by omega])
    rw [show i+j+(d-j)=i+d by omega] at e0
    have l := Nat.mul_le_mul_left (c*3^j) e0.1
    have r := Nat.mul_le_mul_left (c*3^j)
      ((Nat.le_add_right _ _).trans e0.2)
    have pw : 3^j * 3^(d-j) = (3:ℕ)^d := by
      rw [← pow_add, show j+(d-j)=d by omega]
    rw [← mul_assoc, mul_assoc c, pw] at l
    rw [← mul_assoc, mul_assoc c (3^j) (3^(d-j)), pw] at r
    rw [dot, leading, mass]
    constructor
    · nlinarith only [l,a]
    · nlinarith only [r,b]

#print axioms Marks.large

/-- A signed filter sends the known clock to the requested new one.
For a rational linear combination, put the odd denominator in D and
add its removed power of two to every w i. -/
structure Admissible (x e : ℕ → ℕ) (p q : Terms) (d D : ℕ) (w : ℕ → ℕ) : Prop where
  marks : Marks x e
  fitsP : Fits p d
  fitsQ : Fits q d
  slope : leading q < leading p
  oddD : Nat.Coprime D 2
  inc : StrictMono w
  dates : ∀ i, dot p (power e) i = dot q (power e) i + D*2^(w i)
  positive : dot q (scaled x e) 0 < dot p (scaled x e) 0
  clears : D ∣ dot p (scaled x e) 0 - dot q (scaled x e) 0

def numerator (x e : ℕ → ℕ) (p q : Terms) (i : ℕ) :=
  dot p (scaled x e) i - dot q (scaled x e) i

def value (x e : ℕ → ℕ) (p q : Terms) (D : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  numerator x e p q i / (D * 2^(w i))

variable {D : ℕ} {w : ℕ → ℕ} (a : Admissible x e p q d D w)

include a

theorem Admissible.den_pos : 0 < D := by
  by_contra! bad
  have z := a.oddD
  rw [show D=0 by omega] at z
  exact (by decide : ¬Nat.Coprime 0 2) z

theorem Admissible.strict (i : ℕ) :
    dot q (scaled x e) i < dot p (scaled x e) i := by
  induction i with
  | zero => exact a.positive
  | succ i ih =>
    rw [dot_step a.marks p, dot_step a.marks q, a.dates]
    omega

theorem Admissible.balance (i : ℕ) :
    dot p (scaled x e) i = dot q (scaled x e) i + numerator x e p q i := by
  have h := a.strict i
  unfold numerator
  omega

theorem Admissible.advance (i : ℕ) :
    numerator x e p q (i+1) = 3 * numerator x e p q i + D * 2^(w i) := by
  have h := a.balance (i+1)
  rw [dot_step a.marks p, dot_step a.marks q, a.dates, a.balance i] at h
  omega

theorem Admissible.cleared (i : ℕ) : D ∣ numerator x e p q i := by
  induction i with
  | zero => exact a.clears
  | succ i ih =>
    rw [a.advance]
    exact Nat.dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

/-- The power at a new date need not divide the current old power.
Go far enough in the future and work backwards with the recurrence. -/
theorem Admissible.future (i : ℕ) : 2^(w i) ∣ numerator x e p q i := by
  let k := i+w i
  have e0 : 2^(w i) ∣ power e k :=
    pow_dvd_pow _ (le_trans (by dsimp [k]; omega : w i ≤ k) (a.marks.inc.id_le k))
  have base : 2^(w i) ∣ numerator x e p q k :=
    dvd_trans e0 (Nat.dvd_sub (dot_dvd a.marks p k) (dot_dvd a.marks q k))
  have back : ∀ r j, j+r=k → i ≤ j → 2^(w i) ∣ numerator x e p q j := by
    intro r
    induction r with
    | zero =>
      intro j hj _
      rw [show j=k by omega]
      exact base
    | succ r ih =>
      intro j hj lo
      have z := ih (j+1) (by omega) (by omega)
      rw [a.advance] at z
      have u : 2^(w i) ∣ D * 2^(w j) :=
        dvd_mul_of_dvd_right (pow_dvd_pow _ (a.inc.monotone lo)) _
      exact ((show Nat.Coprime 2 3 by decide).pow_left (w i)).dvd_of_dvd_mul_left
        ((Nat.dvd_add_iff_left u).mpr z)
  exact back (w i) i rfl le_rfl

theorem Admissible.exact_value (i : ℕ) :
    (D*2^(w i)) * value x e p q D w i = numerator x e p q i :=
  Nat.mul_div_cancel' ((a.oddD.pow_right _).mul_dvd_of_dvd_of_dvd
    (a.cleared i) (a.future i))

theorem Admissible.output :
    Marks (value x e p q D w) (fun i => w (i+1) - w i) := by
  refine ⟨fun i => Nat.sub_pos_of_lt (a.inc (Nat.lt_succ_self i)), ?_⟩
  intro i
  have hi := a.inc (Nat.lt_succ_self i)
  have ht : 2^(w i) * 2^(w (i+1)-w i) = (2:ℕ)^(w (i+1)) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  have hd := a.den_pos
  apply Nat.eq_of_mul_eq_mul_left (show 0 < D*2^(w i) by positivity)
  rw [← mul_assoc, mul_assoc D (2^(w i)) (2^(w (i+1)-w i)), ht, a.exact_value, a.advance,
    ← a.exact_value i]
  ring

theorem Admissible.compare (i : ℕ) :
    x (i+d) ≤ 3^d * mass p * (value x e p q D w i + 1) := by
  have hp := (dot_bound a.marks a.fitsP i).2
  have hq := (dot_bound a.marks a.fitsQ i).1
  have ls := Nat.mul_le_mul_right (scaled x e (i+d)) a.slope
  have am : D * 2^(w i) ≤ mass p * power e (i+d) := by
    have z := power_bound a.marks a.fitsP i
    rw [a.dates] at z
    exact (Nat.le_add_left _ _).trans z
  rw [a.balance, ← a.exact_value] at hp
  have b := Nat.mul_le_mul_left (3^d)
    (Nat.mul_le_mul_right (value x e p q D w i) am)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < power e (i+d) by unfold power; positivity)
  change scaled x e (i+d) ≤ _
  nlinarith only [hp,hq,ls,b]

theorem Admissible.unbounded (hu : HasUnboundedOrbit (x 0)) :
    HasUnboundedOrbit (value x e p q D w 0) := by
  intro B
  obtain ⟨i,hi⟩ := a.marks.large hu d (3^d * mass p * (B+1))
  have hz : B < value x e p q D w i := by
    by_contra! bad
    exact (not_lt_of_ge ((a.compare i).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right bad 1)))) hi
  obtain ⟨t,ht⟩ := exists_collatzIterate_eq_shortcutIterate
    (date (fun j => w (j+1)-w j) i) (value x e p q D w 0)
  exact ⟨t,by rw [ht,a.output.hit]; exact hz⟩

theorem Admissible.descent (hu : HasUnboundedOrbit (x 0))
    (hc : 28*numerator x e p q 0 < 27*x 0*(D*2^(w 0))) :
    ∃ y, 0 < y ∧ price y < price (x 0) ∧ HasUnboundedOrbit y := by
  let y := value x e p q D w 0
  have h0 : 0 < numerator x e p q 0 := Nat.sub_pos_of_lt a.positive
  rw [← a.exact_value] at h0 hc
  have hy : 0 < y := Nat.pos_of_mul_pos_left h0
  have hs : 28*y < 27*x 0 := Nat.lt_of_mul_lt_mul_right
    (calc
      28*y*(D*2^(w 0)) = 28*(D*2^(w 0)*y) := by ring
      _ < _ := hc)
  have h1 := price_bounds y
  have h2 := price_bounds (x 0)
  exact ⟨y,hy,by omega,a.unbounded hu⟩

omit a

#print axioms Admissible.future
#print axioms Admissible.descent

/-! ## A family on the other side of the three-lag sign restriction -/

def triple (e : ℕ → ℕ) (i : ℕ) := e i + e (i+1) + e (i+2)

def shifted (e : ℕ → ℕ) (i : ℕ) := date e i + 5 + triple e (i+3)

def plusTerms : Terms := [(6,1),(0,1024)]
def minusTerms : Terms := [(3,32)]

/-- No bound on individual gaps is imposed here. -/
def Alternates (e : ℕ → ℕ) : Prop :=
  ∀ i, (triple e i = 5 ∨ triple e (i+3) = 5) ∧ e (i+3) < e i + e (i+6)

def Opens (e : ℕ → ℕ) : Prop :=
  e 0=1 ∧ e 1=1 ∧ e 2=2 ∧ e 3=2 ∧ e 4=1 ∧ e 5=2

private theorem add_three (e : ℕ → ℕ) (i : ℕ) :
    date e (i+3) = date e i + triple e i := by
  rw [date,date,date]
  unfold triple
  omega

theorem Alternates.clock (h : Alternates e) : StrictMono (shifted e) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have lt := (h i).2
  unfold shifted triple
  rw [date]
  simp only [Nat.add_assoc] at *
  norm_num at *
  omega

theorem Alternates.transform (h : Alternates e) (i : ℕ) :
    dot plusTerms (power e) i = dot minusTerms (power e) i + 1*2^(shifted e i) := by
  simp only [plusTerms, minusTerms, dot, power, Nat.add_zero, one_mul]
  rw [show i+6=i+3+3 by omega, add_three e (i+3)]
  unfold shifted
  rcases (h i).1 with left|right
  · rw [add_three e i,left,pow_add (2:ℕ) (date e i) 5]
    ring
  · rw [right,pow_add (2:ℕ) (date e (i+3)) 5,
      pow_add (2:ℕ) (date e i+5) 5,pow_add (2:ℕ) (date e i) 5]
    ring

theorem opening (hx : Marks x e) (o : Opens e) :
    shifted e 0 = 10 ∧ dot plusTerms (scaled x e) 0 =
      dot minusTerms (scaled x e) 0 + (889*x 0+369) := by
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := o
  constructor
  · norm_num [shifted,triple,date,e3,e4,e5]
  · have u0 := hx.update 0
    have u1 := hx.update 1
    have u2 := hx.update 2
    have u3 := hx.update 3
    have u4 := hx.update 4
    have u5 := hx.update 5
    have s0 : scaled x e 0 = x 0 := by simp [scaled,power,date]
    norm_num [power,date,e0,e1,e2,e3,e4] at u0 u1 u2 u3 u4 u5
    norm_num [dot,plusTerms,minusTerms]
    omega

theorem admissible_shift (hx : Marks x e) (h : Alternates e) (o : Opens e) :
    Admissible x e plusTerms minusTerms 6 1 (shifted e) := by
  refine ⟨hx,?_,?_,by decide,by decide,h.clock,h.transform,?_,one_dvd _⟩
  · simp [Fits,plusTerms]
  · simp [Fits,minusTerms]
  · rw [(opening hx o).2]
    omega

theorem alternating_descent (hx : Marks x e) (hu : HasUnboundedOrbit (x 0))
    (hm : 4 ≤ x 0) (h : Alternates e) (o : Opens e) :
    ∃ y, 0 < y ∧ price y < price (x 0) ∧ HasUnboundedOrbit y := by
  apply (admissible_shift hx h o).descent hu
  unfold numerator
  rw [(opening hx o).1, (opening hx o).2]
  norm_num
  omega

#print axioms alternating_descent

/-! ## A stream with free choices between 122, 1122 122 and 11122 122

States 0,1,2 read A = 122. States 4 through 7 read B = 1122, while
states 3 through 7 read C = 11122. The start at 4 forces BA. After
each A one may choose A, BA or CA independently.
-/

def digit (s : Fin 8) : ℕ :=
  if s = 1 ∨ s = 2 ∨ s = 6 ∨ s = 7 then 2 else 1

def moves (s : Fin 8) : List (Fin 8) :=
  match s.val with
  | 0 => [1]
  | 1 => [2]
  | 2 => [0,4,3]
  | 3 => [4]
  | 4 => [5]
  | 5 => [6]
  | 6 => [7]
  | _ => [0]

def Stream (e : ℕ → ℕ) : Prop :=
  ∃ s : ℕ → Fin 8, s 0 = 4 ∧
    (∀ i, s (i+1) ∈ moves (s i)) ∧ (∀ i, e i = digit (s i))

private def words : ℕ → Fin 8 → List (List ℕ)
  | 0,_ => [[]]
  | n+1,s => (moves s).flatMap fun t => (words n t).map (digit s :: ·)

private def prefixAt (e : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | i,n+1 => e i :: prefixAt e (i+1) n

private theorem prefix_mem {s : ℕ → Fin 8} (hs : ∀ i, s (i+1) ∈ moves (s i))
    (hd : ∀ i, e i = digit (s i)) (i n : ℕ) :
    prefixAt e i n ∈ words n (s i) := by
  induction n generalizing i with
  | zero => simp [prefixAt,words]
  | succ n ih =>
    rw [prefixAt, hd, words]
    exact List.mem_flatMap.mpr ⟨_,hs i,List.mem_map.mpr ⟨_,ih (i+1),rfl⟩⟩

private def good : List ℕ → Bool
  | [a,b,c,d,r,f,g] => decide ((a+b+c=5 ∨ d+r+f=5) ∧ d<a+g)
  | _ => false

private theorem all_good : ∀ s : Fin 8, (words 7 s).all good = true := by decide

private theorem all_open : (words 6 4).all (· == [1,1,2,2,1,2]) = true := by decide

theorem Stream.alternates (he : Stream e) : Alternates e := by
  obtain ⟨s,_,hs,hd⟩ := he
  intro i
  have t := List.all_eq_true.mp (all_good (s i)) _ (prefix_mem hs hd i 7)
  change decide ((triple e i = 5 ∨ triple e (i+3) = 5) ∧ e (i+3) < e i + e (i+6)) = true at t
  exact of_decide_eq_true t

theorem Stream.opens (he : Stream e) : Opens e := by
  obtain ⟨s,h0,hs,hd⟩ := he
  have t := prefix_mem hs hd 0 6
  rw [h0] at t
  have h := List.all_eq_true.mp all_open _ t
  simpa [prefixAt,Opens] using h

theorem stream_descent (hx : Marks x e) (hu : HasUnboundedOrbit (x 0))
    (hm : 4 ≤ x 0) (he : Stream e) :
    ∃ y, 0 < y ∧ price y < price (x 0) ∧ HasUnboundedOrbit y :=
  alternating_descent hx hu hm he.alternates he.opens

#print axioms Stream.alternates
#print axioms Stream.opens
#print axioms stream_descent

end CollatzConjecture.HLScopeFilter
