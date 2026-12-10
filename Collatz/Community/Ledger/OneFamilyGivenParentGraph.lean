import Collatz.Community.Ledger.NativeTernaryReceipt

/-! A finite-clock graph for a ternary whole-ball certificate at a given parent.

A node records a scalar endpoint and an integer exponent relative to the
ternary radius. The clock and the finitely many allowed scalar sources
index the transition schemas. Their signed counter is not bounded.

The budget at a gate is the inequality on its affine slope required by
the checker. Affordability at the actual parent is recorded separately
using the original rank. A wallet edge represents two scalar labels
whose constant and slope are each funded at the corresponding cut point.
-/

namespace CollatzConjecture.OneFamilyGivenParentGraph

open Function
open OneFamilyTernaryGateReturn

abbrev Form := ℕ × ℕ

-- Use definitional unfoldings here so the ledger does not attribute lazily
-- generated checker equations to a second file.
private theorem stepF_view (x : Form) :
    stepF x = if x.2%2=0 then
      (if x.1%2=0 then some (x.1/2,x.2/2) else some ((3*x.1+1)/2,3*(x.2/2)))
      else none := rfl

private theorem val_view (x : Form) (t : ℕ) : val x t = x.1+x.2*t := rfl

private theorem gateLo_view (j : Form) : gateLo j = (10+144*j.1,144*j.2) := rfl
private theorem gateHi_view (j : Form) : gateHi j = (89+1296*j.1,1296*j.2) := rfl

private theorem stepM_view (k x : Form) (m : Move) :
    stepM k x m =
      match m with
      | .fwd p y => if walk p x = some y then some y else none
      | .back p y => if walk p y = some x then some y else none
      | .down j => if x=gateHi j ∧ j.1<k.1 ∧ j.2≤k.2 then some (gateLo j) else none
      | .up j => if x=gateLo j ∧ j.1<k.1 ∧ j.2≤k.2 then some (gateHi j) else none
      | .paid y => if isPaid k x ∧ isPaid k y then some y else none := by
  cases m <;> rfl


def parent (a : ℕ) : ℕ := 10 + 144 * a
def upper (a : ℕ) : ℕ := 89 + 1296 * a

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p+1, x => oddCount p (shortcutStep x) + x % 2

theorem oddCount_le (p x : ℕ) : oddCount p x ≤ p := by
  induction p generalizing x with
  | zero => simp [oddCount]
  | succ p ih =>
    simp only [oddCount]
    have hm := Nat.mod_lt x (by decide : 0 < 2)
    have hi := ih (shortcutStep x)
    omega

private theorem stepF_evenSlope (x s : ℕ) :
    stepF (x, 2*s) = some (shortcutStep x, 3^(x%2)*s) := by
  let z := if x%2 = 0 then x/2 else (3*x+1)/2
  have hm : (2*s)%2 = 0 := by omega
  have hd : (2*s)/2 = s := by omega
  have h : stepF (x, 2*s) = some (z, 3^(x%2)*s) := by
    rw [stepF_view]
    unfold z
    simp only [hm, hd, ite_true]
    by_cases he : x%2 = 0
    · simp [he]
    · have ho : x%2 = 1 := by omega
      simp [ho]
  have hz : shortcutStep x = z := by simpa [val_view] using stepF_sound h 0
  rwa [hz]

theorem walk_pow (p x s : ℕ) :
    walk p (x, 2^p*s) = some ((shortcutStep^[p]) x, 3^(oddCount p x)*s) := by
  induction p generalizing x s with
  | zero => simp [walk, oddCount]
  | succ p ih =>
    have hf : 2^(p+1)*s = 2*(2^p*s) := by rw [pow_succ]; ring
    simp only [hf, walk, stepF_evenSlope, Option.bind_some]
    have hscale : 3^(x%2)*(2^p*s) = 2^p*(3^(x%2)*s) := by ring
    rw [hscale, ih, Function.iterate_succ_apply, oddCount, pow_add]
    congr 2; ring

def scaledLE (m c : ℕ) (e : ℤ) : Prop :=
  m*3^e.toNat ≤ c*3^(-e).toNat

/-- Clear the fixed radius from a comparison of normalized slopes. -/
theorem scaledLE_iff {n m c : ℕ} {e : ℤ} (hs : 0 ≤ (n : ℤ)+e) :
    scaledLE m c e ↔ m*3^((n : ℤ)+e).toNat ≤ c*3^n := by
  have he : ((n : ℤ)+e).toNat+(-e).toNat = n+e.toNat := by
    cases e <;> omega
  have hpow : (3:ℕ)^((n : ℤ)+e).toNat * 3^(-e).toNat = 3^n * 3^e.toNat := by
    rw [← pow_add, ← pow_add, he]
  have h1 : (m*3^((n : ℤ)+e).toNat)*3^(-e).toNat = (m*3^e.toNat)*3^n := by
    rw [Nat.mul_assoc, hpow]
    ring
  have h2 : (c*3^n)*3^(-e).toNat = (c*3^(-e).toNat)*3^n := by ring
  unfold scaledLE
  constructor
  · intro h
    apply Nat.le_of_mul_le_mul_right (c := 3^(-e).toNat) _ (by positivity)
    rw [h1, h2]
    exact Nat.mul_le_mul_right _ h
  · intro h
    apply Nat.le_of_mul_le_mul_right (c := 3^n) _ (by positivity)
    rw [← h1, ← h2]
    exact Nat.mul_le_mul_right _ h

structure Node where
  state : ℕ
  counter : ℤ
  deriving DecidableEq

def encode (n : ℕ) (x : Node) : Form :=
  (x.state, 3^((n : ℤ)+x.counter).toNat)

def Affordable (a j : ℕ) : Prop :=
  j < a ∧ OneFamilyChainEndToEnd.V (parent j) < parent a

structure Gate (a J : ℕ) where
  j : ℕ
  clock : ℕ
  counter : ℤ
  four_le : 4 ≤ clock
  clock_le : clock ≤ J
  affordable : Affordable a j
  fits : scaledLE (2^clock) 144 (counter - oddCount clock (parent j))

def Gate.low {a J : ℕ} (g : Gate a J) : Node :=
  ⟨shortcutStep^[g.clock] (parent g.j), g.counter⟩

def Gate.high {a J : ℕ} (g : Gate a J) : Node :=
  ⟨shortcutStep^[g.clock] (upper g.j),
    g.counter+2+oddCount g.clock (upper g.j)-oddCount g.clock (parent g.j)⟩

structure Label (a J : ℕ) where
  y : ℕ
  clock : ℕ
  counter : ℤ
  clock_le : clock ≤ J
  positive : 0 < y
  wallet : 196609*y ≤ parent a
  fits : scaledLE (196609 * 2^clock) 144 (counter - oddCount clock y)

def Label.mark {a J : ℕ} (l : Label a J) : Node :=
  ⟨shortcutStep^[l.clock] l.y, l.counter⟩

inductive Edge (a J : ℕ) : Node → Node → Prop
  | up (g : Gate a J) : Edge a J g.low g.high
  | down (g : Gate a J) : Edge a J g.high g.low
  | paid (l r : Label a J) : Edge a J l.mark r.mark

inductive Path (a J : ℕ) : Node → Node → Prop
  | nil (x) : Path a J x x
  | cons {x y z} : Edge a J x y → Path a J y z → Path a J x z

def lowerMark (a : ℕ) : Node := ⟨shortcutStep^[4] (parent a), 3⟩
def upperMark (a : ℕ) : Node := ⟨shortcutStep^[4] (upper a), 7⟩

def affordableMove (a : ℕ) : Move → Prop
  | .up j | .down j => Affordable a j.1
  | _ => True

def Cert (a n : ℕ) (x z : Form) : Prop :=
  ∃ ms : List Move, (∀ m ∈ ms, affordableMove a m) ∧
    run (a,3^n) ms x = some z

private theorem run_append {k x y z : Form} (ms ns : List Move)
    (h : run k ms x = some y) (h' : run k ns y = some z) :
    run k (ms++ns) x = some z := by
  induction ms generalizing x with
  | nil =>
    have e : x = y := by simpa [run] using h
    simpa [e] using h'
  | cons m ms ih =>
    cases hm : stepM k x m with
    | none => simp [run, hm] at h
    | some w =>
      have tail : run k ms w = some y := by simpa [run, hm] using h
      simpa [run, hm] using ih tail

theorem Cert.trans {a n : ℕ} {x y z : Form} (h : Cert a n x y) (h' : Cert a n y z) :
    Cert a n x z := by
  obtain ⟨ms, hm, hr⟩ := h
  obtain ⟨ns, hn, ht⟩ := h'
  refine ⟨ms++ns, ?_, run_append ms ns hr ht⟩
  intro m mem
  rcases List.mem_append.mp mem with h | h
  · exact hm m h
  · exact hn m h

private theorem cert_one {a n : ℕ} {x z : Form} {m : Move}
    (hp : affordableMove a m) (hr : stepM (a,3^n) x m = some z) : Cert a n x z :=
  ⟨[m], by simpa using hp, by simp [run, hr]⟩

private theorem cert_fwd {a n p : ℕ} {x z : Form} (h : walk p x = some z) :
    Cert a n x z :=
  cert_one (m := .fwd p z) trivial (by simp [stepM_view, h])

private theorem cert_back {a n p : ℕ} {x z : Form} (h : walk p x = some z) :
    Cert a n z x :=
  cert_one (m := .back p x) trivial (by simp [stepM_view, h])

private theorem cert_up {a n : ℕ} {j : Form} (ha : Affordable a j.1)
    (hs : j.2 ≤ 3^n) : Cert a n (gateLo j) (gateHi j) :=
  cert_one (m := .up j) ha (by simp [stepM_view, ha.1, hs])

private theorem cert_down {a n : ℕ} {j : Form} (ha : Affordable a j.1)
    (hs : j.2 ≤ 3^n) : Cert a n (gateHi j) (gateLo j) :=
  cert_one (m := .down j) ha (by simp [stepM_view, ha.1, hs])

private theorem cert_paid {a n : ℕ} {x z : Form} (hx : isPaid (a,3^n) x)
    (hz : isPaid (a,3^n) z) : Cert a n x z :=
  cert_one (m := .paid z) trivial (by simp [stepM_view, hx, hz])

private theorem eventual_nonnegative (e : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (n : ℤ)+e := by
  refine ⟨(-e).toNat, ?_⟩
  intro n hn
  omega

private theorem gate_lift {a J : ℕ} (g : Gate a J) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Cert a n (encode n g.low) (encode n g.high) ∧
      Cert a n (encode n g.high) (encode n g.low) := by
  let oL := oddCount g.clock (parent g.j)
  let oH := oddCount g.clock (upper g.j)
  obtain ⟨N, hN⟩ := eventual_nonnegative (g.counter - oL - 2)
  refine ⟨N, ?_⟩
  intro n hn
  have hbase : 0 ≤ (n : ℤ)+g.counter-oL-2 := by
    have h := hN n hn
    omega
  let b := ((n : ℤ)+g.counter-oL-2).toNat
  have hb : (b : ℤ) = (n : ℤ)+g.counter-oL-2 := Int.toNat_of_nonneg hbase
  let j : Form := (g.j, 2^(g.clock-4)*3^b)
  have hp : (2:ℕ)^g.clock = 16*2^(g.clock-4) := by
    calc
      _ = (2:ℕ)^(4+(g.clock-4)) := by
        congr 1
        have h := g.four_le
        omega
      _ = _ := by rw [pow_add]; norm_num
  have hlo : gateLo j = (parent g.j, 2^g.clock*3^(b+2)) := by
    simp only [gateLo_view, j, parent, hp, pow_add]
    congr 1
    ring
  have hhi : gateHi j = (upper g.j, 2^g.clock*3^(b+4)) := by
    simp only [gateHi_view, j, upper, hp, pow_add]
    congr 1
    ring
  have hle : b+2+oL = ((n : ℤ)+g.low.counter).toNat := by
    change b+2+oL = ((n : ℤ)+g.counter).toNat
    omega
  have hhe : b+4+oH = ((n : ℤ)+g.high.counter).toNat := by
    change b+4+oH = ((n : ℤ)+(g.counter+2+oH-oL)).toNat
    omega
  have wl : walk g.clock (gateLo j) = some (encode n g.low) := by
    rw [hlo, walk_pow, ← pow_add]
    change some (g.low.state, 3^(oL+(b+2))) = some (encode n g.low)
    rw [show oL+(b+2) = ((n : ℤ)+g.low.counter).toNat by omega]
    rfl
  have wh : walk g.clock (gateHi j) = some (encode n g.high) := by
    rw [hhi, walk_pow, ← pow_add]
    change some (g.high.state, 3^(oH+(b+4))) = some (encode n g.high)
    rw [show oH+(b+4) = ((n : ℤ)+g.high.counter).toNat by omega]
    rfl
  have hbudgetexp : ((n : ℤ)+(g.counter-oL)).toNat = b+2 := by omega
  have hbudget := (scaledLE_iff (n := n) (e := g.counter-oL)
    (by omega : 0 ≤ (n : ℤ)+(g.counter-oL))).mp g.fits
  have hproj : 144*j.2 = 2^g.clock*3^(b+2) := congrArg Prod.snd hlo
  rw [hbudgetexp, ← hproj] at hbudget
  have hstride : j.2 ≤ 3^n :=
    Nat.le_of_mul_le_mul_left hbudget (by decide)
  have ha : Affordable a j.1 := g.affordable
  exact ⟨(cert_back wl).trans ((cert_up ha hstride).trans (cert_fwd wh)),
    (cert_back wh).trans ((cert_down ha hstride).trans (cert_fwd wl))⟩

private theorem label_lift {a J : ℕ} (l : Label a J) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ f : Form, isPaid (a,3^n) f ∧ walk l.clock f = some (encode n l.mark) := by
  let o := oddCount l.clock l.y
  obtain ⟨N, hN⟩ := eventual_nonnegative (l.counter-o)
  refine ⟨N, ?_⟩
  intro n hn
  let b := ((n : ℤ)+(l.counter-o)).toNat
  have hb : (b : ℤ) = (n : ℤ)+(l.counter-o) := Int.toNat_of_nonneg (hN n hn)
  let f : Form := (l.y, 2^l.clock*3^b)
  refine ⟨f, ?_, ?_⟩
  · refine ⟨l.positive, l.wallet, ?_⟩
    have hbudget := (scaledLE_iff (n := n) (e := l.counter-o) (hN n hn)).mp l.fits
    change (196609*2^l.clock)*3^b ≤ 144*3^n at hbudget
    change 196609*(2^l.clock*3^b) ≤ 144*3^n
    simpa [Nat.mul_assoc] using hbudget
  · change walk l.clock (l.y, 2^l.clock*3^b) = some (encode n l.mark)
    rw [walk_pow, ← pow_add]
    have hex : b+o = ((n : ℤ)+l.mark.counter).toNat := by
      change b+o = ((n : ℤ)+l.counter).toNat
      omega
    change some (l.mark.state, 3^(o+b)) = some (encode n l.mark)
    rw [show o+b = ((n : ℤ)+l.mark.counter).toNat by omega]
    rfl

theorem edge_extract {a J : ℕ} {x z : Node} (h : Edge a J x z) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Cert a n (encode n x) (encode n z) := by
  cases h with
  | up g =>
    obtain ⟨N, hN⟩ := gate_lift g
    exact ⟨N, fun n hn => (hN n hn).1⟩
  | down g =>
    obtain ⟨N, hN⟩ := gate_lift g
    exact ⟨N, fun n hn => (hN n hn).2⟩
  | paid l r =>
    obtain ⟨N₁, h₁⟩ := label_lift l
    obtain ⟨N₂, h₂⟩ := label_lift r
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn
    obtain ⟨x, hx, wx⟩ := h₁ n ((le_max_left _ _).trans hn)
    obtain ⟨z, hz, wz⟩ := h₂ n ((le_max_right _ _).trans hn)
    exact (cert_back wx).trans ((cert_paid hx hz).trans (cert_fwd wz))

theorem path_extract {a J : ℕ} {x z : Node} (h : Path a J x z) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Cert a n (encode n x) (encode n z) := by
  induction h with
  | nil x =>
    exact ⟨0, fun _ _ => ⟨[], by simp, rfl⟩⟩
  | cons h₁ _ ih =>
    obtain ⟨N₁, hn₁⟩ := edge_extract h₁
    obtain ⟨N₂, hn₂⟩ := ih
    exact ⟨max N₁ N₂, fun n hn =>
      (hn₁ n ((le_max_left _ _).trans hn)).trans (hn₂ n ((le_max_right _ _).trans hn))⟩

theorem Path.trans {a J : ℕ} {x y z : Node} (h₁ : Path a J x y) (h₂ : Path a J y z) :
    Path a J x z := by
  induction h₁ with
  | nil _ => exact h₂
  | cons head _ ih => exact .cons head (ih h₂)

theorem Edge.symm {a J : ℕ} {x y : Node} (h : Edge a J x y) : Edge a J y x := by
  cases h with
  | up g => exact .down g
  | down g => exact .up g
  | paid l r => exact .paid r l

theorem Path.symm {a J : ℕ} {x y : Node} (h : Path a J x y) : Path a J y x := by
  induction h with
  | nil x => exact .nil x
  | cons head _ ih => exact ih.trans (.cons head.symm (.nil _))

theorem path_through_paid {a J : ℕ} {x z : Node} {l r : Label a J}
    (hl : Path a J x l.mark) (hr : Path a J z r.mark) : Path a J x z :=
  hl.trans (.cons (.paid l r) hr.symm)

private theorem shortcut_eq_mod (x : ℕ) :
    shortcutStep x = if x%2 = 0 then x/2 else (3*x+1)/2 := by
  simp only [shortcutStep, Nat.even_iff]

private theorem lower_odds (a : ℕ) : oddCount 4 (parent a) = 1 := by
  have h₀ : shortcutStep (10+144*a) = 5+72*a := by
    rw [shortcut_eq_mod, ite_eq_left (by omega)]
    omega
  have h₁ : shortcutStep (5+72*a) = 8+108*a := by
    rw [shortcut_eq_mod, ite_eq_right (by omega)]
    omega
  have h₂ : shortcutStep (8+108*a) = 4+54*a := by
    rw [shortcut_eq_mod, ite_eq_left (by omega)]
    omega
  simp only [parent, oddCount, h₀, h₁, h₂]
  omega

private theorem upper_odds (a : ℕ) : oddCount 4 (upper a) = 3 := by
  have h₀ : shortcutStep (89+1296*a) = 134+1944*a := by
    rw [shortcut_eq_mod, ite_eq_right (by omega)]
    omega
  have h₁ : shortcutStep (134+1944*a) = 67+972*a := by
    rw [shortcut_eq_mod, ite_eq_left (by omega)]
    omega
  have h₂ : shortcutStep (67+972*a) = 101+1458*a := by
    rw [shortcut_eq_mod, ite_eq_right (by omega)]
    omega
  simp only [upper, oddCount, h₀, h₁, h₂]
  omega

theorem lower_mark_walk (a n : ℕ) :
    walk 4 (gateLo (a,3^n)) = some (encode n (lowerMark a)) := by
  have ha : gateLo (a,3^n) = (parent a, 2^4*3^(n+2)) := by
    simp only [gateLo_view, parent, pow_add]
    congr 1
    ring
  rw [ha, walk_pow, lower_odds, ← pow_add]
  change some ((shortcutStep^[4]) (parent a), 3^(1+(n+2))) =
    some ((shortcutStep^[4]) (parent a), 3^((n : ℤ)+3).toNat)
  rw [show 1+(n+2) = ((n : ℤ)+3).toNat by omega]

theorem upper_mark_walk (a n : ℕ) :
    walk 4 (gateHi (a,3^n)) = some (encode n (upperMark a)) := by
  have ha : gateHi (a,3^n) = (upper a, 2^4*3^(n+4)) := by
    simp only [gateHi_view, upper, pow_add]
    congr 1
    ring
  rw [ha, walk_pow, upper_odds, ← pow_add]
  change some ((shortcutStep^[4]) (upper a), 3^(3+(n+4))) =
    some ((shortcutStep^[4]) (upper a), 3^((n : ℤ)+7).toNat)
  rw [show 3+(n+4) = ((n : ℤ)+7).toNat by omega]

/-- A graph witness lifts at every sufficiently refined ternary radius. -/
theorem extract {a J : ℕ} (h : Path a J (lowerMark a) (upperMark a)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Cert a n (gateLo (a,3^n)) (gateHi (a,3^n)) := by
  obtain ⟨N, hN⟩ := path_extract h
  exact ⟨N, fun n hn => (cert_fwd (lower_mark_walk a n)).trans
    ((hN n hn).trans (cert_back (upper_mark_walk a n)))⟩

theorem extract_through_paid {a J : ℕ} {l r : Label a J}
    (hl : Path a J (lowerMark a) l.mark) (hr : Path a J (upperMark a) r.mark) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Cert a n (gateLo (a,3^n)) (gateHi (a,3^n)) :=
  extract (path_through_paid hl hr)

/-- A raw form and the first odd-slope form reached by uniform forward steps. -/
structure Normal (f : Form) where
  clock : ℕ
  state : ℕ
  exponent : ℕ
  walk_eq : walk clock f = some (state,3^exponent)

def Normal.node {f : Form} (w : Normal f) (n : ℕ) : Node :=
  ⟨w.state, (w.exponent : ℤ)-n⟩

private theorem walk_add (p q : ℕ) (x : Form) :
    walk (p+q) x = (walk p x).bind (walk q) := by
  induction p generalizing x with
  | zero => simp [walk]
  | succ p ih =>
    rw [Nat.succ_add]
    cases h : stepF x with
    | none => simp [walk, h]
    | some z => simpa [walk, h] using ih z

private theorem pow_three_odd (e : ℕ) : (3^e : ℕ)%2 = 1 := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem walk_odd_none {x s p : ℕ} (h : s%2 = 1) :
    walk (p+1) (x,s) = none := by simp [walk, stepF_view, h]

private theorem walk_short_of_terminal {f : Form} (w : Normal f) {p : ℕ} {y : Form}
    (h : walk p f = some y) : p ≤ w.clock := by
  by_contra no
  have hp : p = w.clock+(p-w.clock) := by omega
  have hpos : p-w.clock = (p-w.clock-1)+1 := by omega
  rw [hp, walk_add, w.walk_eq, Option.bind_some, hpos,
    walk_odd_none (pow_three_odd _)] at h
  cases h

private theorem Normal.unique {f : Form} (w₁ w₂ : Normal f) :
    w₁.clock = w₂.clock ∧ w₁.state = w₂.state ∧ w₁.exponent = w₂.exponent := by
  have h₁ := walk_short_of_terminal w₁ w₂.walk_eq
  have h₂ := walk_short_of_terminal w₂ w₁.walk_eq
  have h := le_antisymm h₂ h₁
  have he := w₁.walk_eq
  rw [h, w₂.walk_eq] at he
  have hp := Option.some.inj he
  have hs := congrArg Prod.fst hp
  have ht := congrArg Prod.snd hp
  exact ⟨h, hs.symm, (pow_right_injective₀ (by decide : 0 < (3:ℕ)) (by decide : (3:ℕ) ≠ 1)) ht.symm⟩

private theorem Normal.same_node {f : Form} (w₁ w₂ : Normal f) (n : ℕ) :
    w₁.node n = w₂.node n := by
  obtain ⟨_, hs, he⟩ := w₁.unique w₂
  simp [Normal.node, hs, he]

private def Normal.forward {f y : Form} (w : Normal f) {p : ℕ}
    (h : walk p f = some y) : Normal y where
  clock := w.clock-p
  state := w.state
  exponent := w.exponent
  walk_eq := by
    have hp := walk_short_of_terminal w h
    have he : w.clock = p+(w.clock-p) := by omega
    have hw := w.walk_eq
    rwa [he, walk_add, h, Option.bind_some] at hw

private def Normal.backward {f y : Form} (w : Normal y) {p : ℕ}
    (h : walk p f = some y) : Normal f where
  clock := p+w.clock
  state := w.state
  exponent := w.exponent
  walk_eq := by rw [walk_add, h, Option.bind_some, w.walk_eq]

private theorem walk_shape {p x s : ℕ} {r : Form} (h : walk p (x,s) = some r) :
    ∃ u : ℕ, s=2^p*u ∧ r=((shortcutStep^[p]) x, 3^(oddCount p x)*u) := by
  induction p generalizing x s r with
  | zero =>
    refine ⟨s, by simp, ?_⟩
    simpa [walk, oddCount] using (Option.some.inj h).symm
  | succ p ih =>
    have hs : s%2=0 := by
      by_contra no
      have ho : s%2=1 := by omega
      rw [walk_odd_none ho] at h
      cases h
    have he : s=2*(s/2) := by omega
    have hstep : stepF (x,s) = some (shortcutStep x, 3^(x%2)*(s/2)) := by
      conv_lhs => rw [he]
      exact stepF_evenSlope x (s/2)
    simp only [walk, hstep, Option.bind_some] at h
    obtain ⟨v, hscale, hr⟩ := ih h
    have cop : Nat.Coprime (3^(x%2)) (2^p) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    have div : 2^p ∣ s/2 := cop.symm.dvd_of_dvd_mul_left ⟨v,hscale⟩
    obtain ⟨u, hu⟩ := div
    have hv : v=3^(x%2)*u := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^p)
      rw [← hscale, hu]
      ring
    refine ⟨u, ?_, ?_⟩
    · calc
        s = 2*(s/2) := he
        _ = 2^(p+1)*u := by rw [hu, pow_succ]; ring
    · rw [hr, hv, oddCount, pow_add, Function.iterate_succ_apply]
      congr 1
      ring

private theorem Normal.shape {f : Form} (w : Normal f) :
    ∃ b : ℕ, f.2 = 2^w.clock*3^b ∧
      w.state = shortcutStep^[w.clock] f.1 ∧
      w.exponent = b+oddCount w.clock f.1 := by
  obtain ⟨x,s⟩ := f
  obtain ⟨u, hs, he⟩ := walk_shape w.walk_eq
  have ht : (3:ℕ)^w.exponent = 3^(oddCount w.clock x)*u := congrArg Prod.snd he
  have hb : oddCount w.clock x ≤ w.exponent :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (3:ℕ))).mp ⟨u,ht⟩
  let b := w.exponent-oddCount w.clock x
  have heq : w.exponent = oddCount w.clock x+b := by dsimp [b]; omega
  have hu : u=3^b := by
    rw [heq, pow_add] at ht
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) ht).symm
  have hx := congrArg Prod.fst he
  refine ⟨b, hs.trans ?_, hx, ?_⟩
  · rw [hu]
  · change w.exponent = b+oddCount w.clock x
    omega

/-- The extra clock condition concerns only a raw form's first odd-slope end. -/
def Capped (J : ℕ) (f : Form) : Prop := ∀ w : Normal f, w.clock ≤ J

private theorem project_gate {a J n p b : ℕ} {j : Form} (ha : Affordable a j.1)
    (hslot : j.2 ≤ 3^n) (hp : p ≤ J) (hs : 144*j.2 = 2^p*3^b) :
    ∃ (g : Gate a J) (lo : Normal (gateLo j)) (hi : Normal (gateHi j)),
      g.low = lo.node n ∧ g.high = hi.node n := by
  have hd : (2:ℕ)^4 ∣ 144*j.2 := ⟨9*j.2, by norm_num; ring⟩
  rw [hs] at hd
  have cop : Nat.Coprime (3^b) ((2:ℕ)^4) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have hf : 4 ≤ p := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp
    (cop.symm.dvd_of_dvd_mul_right hd)
  let oL := oddCount p (parent j.1)
  let oH := oddCount p (upper j.1)
  let e : ℤ := (b : ℤ)+oL-n
  have hex : (n : ℤ)+(e-oL)=b := by dsimp [e]; omega
  have hfit : scaledLE (2^p) 144 (e-oL) := by
    apply (scaledLE_iff (n := n) (by omega : 0 ≤ (n : ℤ)+(e-oL))).mpr
    rw [hex, Int.toNat_natCast, ← hs]
    exact Nat.mul_le_mul_left _ hslot
  let g : Gate a J := ⟨j.1,p,e,hf,hp,ha,hfit⟩
  have hl : gateLo j = (parent j.1, 2^p*3^b) := by
    simp only [gateLo_view, parent, hs]
  have hh : gateHi j = (upper j.1, 2^p*3^(b+2)) := by
    simp only [gateHi_view, upper]
    congr 1
    calc
      1296*j.2 = 9*(144*j.2) := by ring
      _ = 2^p*3^(b+2) := by rw [hs, pow_add]; ring
  let lo : Normal (gateLo j) :=
    ⟨p, (shortcutStep^[p]) (parent j.1), b+oL,
      by rw [hl, walk_pow, ← pow_add]; rw [Nat.add_comm b oL]⟩
  let hi : Normal (gateHi j) :=
    ⟨p, (shortcutStep^[p]) (upper j.1), b+2+oH,
      by rw [hh, walk_pow, ← pow_add]; rw [Nat.add_comm (b+2) oH]⟩
  refine ⟨g,lo,hi,?_⟩
  constructor
  · simp [Gate.low, Normal.node, g, lo, e]
  · simp only [Gate.high, Normal.node, g, hi, e, Nat.cast_add, Nat.cast_ofNat]
    change (⟨shortcutStep^[p] (upper j.1), (b : ℤ)+oL-n+2+oH-oL⟩ : Node) =
      ⟨shortcutStep^[p] (upper j.1), (b : ℤ)+2+oH-n⟩
    congr 1
    omega

private theorem project_up {a J n : ℕ} {j : Form} (ha : Affordable a j.1)
    (hs : j.2 ≤ 3^n) (hc : Capped J (gateLo j)) (w : Normal (gateLo j)) :
    ∃ v : Normal (gateHi j), Edge a J (w.node n) (v.node n) := by
  obtain ⟨b,hb,_,_⟩ := w.shape
  have hshape : 144*j.2 = 2^w.clock*3^b := hb
  obtain ⟨g,lo,hi,hlo,hhi⟩ := project_gate (n := n) ha hs (hc w) hshape
  exact ⟨hi, (w.same_node lo n).symm ▸ hlo ▸ hhi ▸ Edge.up g⟩

private theorem project_down {a J n : ℕ} {j : Form} (ha : Affordable a j.1)
    (hs : j.2 ≤ 3^n) (hc : Capped J (gateHi j)) (w : Normal (gateHi j)) :
    ∃ v : Normal (gateLo j), Edge a J (w.node n) (v.node n) := by
  obtain ⟨b,hb,_,_⟩ := w.shape
  have hshape : 1296*j.2 = 2^w.clock*3^b := hb
  have hd : (3:ℕ)^2 ∣ 1296*j.2 := ⟨144*j.2, by norm_num; ring⟩
  rw [hshape] at hd
  have cop : Nat.Coprime (2^w.clock) ((3:ℕ)^2) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have htwo : 2 ≤ b := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (3:ℕ))).mp
    (cop.symm.dvd_of_dvd_mul_left hd)
  have hsub : b = b-2+2 := by omega
  have hlow : 144*j.2 = 2^w.clock*3^(b-2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
    calc
      9*(144*j.2) = 1296*j.2 := by ring
      _ = 2^w.clock*3^b := hshape
      _ = 2^w.clock*3^(b-2+2) := congrArg (fun k => 2^w.clock*3^k) hsub
      _ = _ := by rw [pow_add]; ring
  obtain ⟨g,lo,hi,hlo,hhi⟩ := project_gate (n := n) ha hs (hc w) hlow
  exact ⟨lo, (w.same_node hi n).symm ▸ hhi ▸ hlo ▸ Edge.down g⟩

private theorem project_label {a J n : ℕ} {f : Form} (paid : isPaid (a,3^n) f)
    (hc : Capped J f) (w : Normal f) : ∃ l : Label a J, l.mark = w.node n := by
  obtain ⟨b,hb,hw,he⟩ := w.shape
  let e : ℤ := (w.exponent : ℤ)-n
  have hex : (n : ℤ)+(e-oddCount w.clock f.1)=b := by dsimp [e]; omega
  have hfit : scaledLE (196609*2^w.clock) 144 (e-oddCount w.clock f.1) := by
    apply (scaledLE_iff (n := n) (by omega : 0 ≤ (n : ℤ)+(e-oddCount w.clock f.1))).mpr
    rw [hex, Int.toNat_natCast, Nat.mul_assoc, ← hb]
    exact paid.2.2
  exact ⟨⟨f.1,w.clock,e,hc w,paid.1,paid.2.1,hfit⟩,
    by simp [Label.mark, Normal.node, e, hw]⟩

def BoundedMove (J : ℕ) (x z : Form) : Move → Prop
  | .fwd _ _ | .back _ _ => True
  | .up _ | .down _ | .paid _ => Capped J x ∧ Capped J z

/-- Record the primitive-clock caps at precisely the gate and paid cut points. -/
def ClockBounds (k : Form) (J : ℕ) : List Move → Form → Prop
  | [], _ => True
  | m::ms, x => ∃ y, stepM k x m = some y ∧ BoundedMove J x y m ∧ ClockBounds k J ms y

private inductive Trace (a n J : ℕ) : Form → Form → Prop
  | nil (x) : Trace a n J x x
  | cons {x y z : Form} {m : Move} :
    stepM (a,3^n) x m = some y → affordableMove a m → BoundedMove J x y m →
    Trace a n J y z → Trace a n J x z

private theorem trace_of_run {a n J : ℕ} {x z : Form} (ms : List Move)
    (ha : ∀ m ∈ ms, affordableMove a m) (hc : ClockBounds (a,3^n) J ms x)
    (hr : run (a,3^n) ms x = some z) : Trace a n J x z := by
  induction ms generalizing x with
  | nil =>
    have h : x=z := by simpa [run] using hr
    subst z
    exact .nil _
  | cons m ms ih =>
    obtain ⟨y,hs,hc₁,hc₂⟩ := hc
    have ht : run (a,3^n) ms y = some z := by simpa [run, hs] using hr
    exact .cons hs (ha m (by simp)) hc₁
      (ih (fun m hm => ha m (List.mem_cons_of_mem _ hm)) hc₂ ht)

private def reverseMove (x : Form) : Move → Move
  | .fwd p _ => .back p x
  | .back p _ => .fwd p x
  | .up j => .down j
  | .down j => .up j
  | .paid _ => .paid x

private theorem reverse_step {k x y : Form} {m : Move}
    (h : stepM k x m = some y) : stepM k y (reverseMove x m) = some x := by
  cases m with
  | fwd p f =>
    simp only [stepM_view] at h
    split at h
    · next hw =>
      cases h
      simp [reverseMove, stepM_view, hw]
    · contradiction
  | back p f =>
    simp only [stepM_view] at h
    split at h
    · next hw =>
      cases h
      simp [reverseMove, stepM_view, hw]
    · contradiction
  | up j =>
    simp only [stepM_view] at h
    split at h
    · next hg =>
      obtain ⟨hx,hj,hs⟩ := hg
      subst x
      cases h
      simp [reverseMove, stepM_view, hj, hs]
    · contradiction
  | down j =>
    simp only [stepM_view] at h
    split at h
    · next hg =>
      obtain ⟨hx,hj,hs⟩ := hg
      subst x
      cases h
      simp [reverseMove, stepM_view, hj, hs]
    · contradiction
  | paid f =>
    simp only [stepM_view] at h
    split at h
    · next hw =>
      cases h
      simp [reverseMove, stepM_view, hw.1, hw.2]
    · contradiction

private theorem reverse_affordable {a : ℕ} {x : Form} {m : Move} (ha : affordableMove a m) :
    affordableMove a (reverseMove x m) := by
  cases m <;> exact ha

private theorem reverse_capped {J : ℕ} {x y : Form} {m : Move} (hc : BoundedMove J x y m) :
    BoundedMove J y x (reverseMove x m) := by
  cases m with
  | fwd _ _ | back _ _ => trivial
  | up _ | down _ | paid _ => exact hc.symm

private theorem Trace.trans {a n J : ℕ} {x y z : Form}
    (h₁ : Trace a n J x y) (h₂ : Trace a n J y z) : Trace a n J x z := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs ha hc _ ih => exact .cons hs ha hc (ih h₂)

private theorem Trace.symm {a n J : ℕ} {x z : Form} (h : Trace a n J x z) : Trace a n J z x := by
  induction h with
  | nil _ => exact .nil _
  | cons hs ha hc _ ih =>
    exact ih.trans (.cons (reverse_step hs) (reverse_affordable ha) (reverse_capped hc) (.nil _))

private inductive Projection (a n J : ℕ) (root : Node) (endForm : Form) : Prop
  | finish (w : Normal endForm) : Path a J root (w.node n) → Projection a n J root endForm
  | wallet (l : Label a J) : Path a J root l.mark → Projection a n J root endForm

private theorem Projection.prepend {a n J : ℕ} {x y : Node} {z : Form}
    (h : Projection a n J y z) (e : Edge a J x y) : Projection a n J x z := by
  cases h with
  | finish w p => exact .finish w (.cons e p)
  | wallet l p => exact .wallet l (.cons e p)

private theorem Trace.project {a n J : ℕ} {x z : Form}
    (h : Trace a n J x z) (w : Normal x) : Projection a n J (w.node n) z := by
  induction h with
  | nil _ => exact .finish w (.nil _)
  | @cons f y z m hs ha hc tail ih =>
    cases m with
    | fwd p dest =>
      simp only [stepM_view] at hs
      split at hs
      · next hw =>
        cases hs
        exact ih (w.forward hw)
      · contradiction
    | back p dest =>
      simp only [stepM_view] at hs
      split at hs
      · next hw =>
        cases hs
        exact ih (w.backward hw)
      · contradiction
    | up j =>
      simp only [stepM_view] at hs
      split at hs
      · next hg =>
        obtain ⟨hf,_,hj⟩ := hg
        subst f
        cases hs
        obtain ⟨v,he⟩ := project_up ha hj hc.1 w
        exact (ih v).prepend he
      · contradiction
    | down j =>
      simp only [stepM_view] at hs
      split at hs
      · next hg =>
        obtain ⟨hf,_,hj⟩ := hg
        subst f
        cases hs
        obtain ⟨v,he⟩ := project_down ha hj hc.1 w
        exact (ih v).prepend he
      · contradiction
    | paid dest =>
      simp only [stepM_view] at hs
      split at hs
      · next hd =>
        obtain ⟨l,hl⟩ := project_label hd.1 hc.1 w
        exact .wallet l (hl ▸ .nil _)
      · contradiction

private theorem Trace.connected {a n J : ℕ} {x z : Form} (h : Trace a n J x z)
    (lo : Normal x) (hi : Normal z) : Path a J (lo.node n) (hi.node n) := by
  cases h.project lo with
  | finish w p => exact (w.same_node hi n) ▸ p
  | wallet l p =>
    cases h.symm.project hi with
    | finish w q => exact ((w.same_node lo n) ▸ q).symm
    | wallet r q => exact path_through_paid p q

/-- The converse holds for any checker radius. At paid moves one can truncate from
both marks, so the intervening raw paid segment requires no slope normalization. -/
theorem project {a n J : ℕ} {ms : List Move}
    (ha : ∀ m ∈ ms, affordableMove a m)
    (hc : ClockBounds (a,3^n) J ms (gateLo (a,3^n)))
    (hr : run (a,3^n) ms (gateLo (a,3^n)) = some (gateHi (a,3^n))) :
    Path a J (lowerMark a) (upperMark a) := by
  have wl := lower_mark_walk a n
  have wh := upper_mark_walk a n
  let lo : Normal (gateLo (a,3^n)) := ⟨4,(lowerMark a).state,n+3,by
    have hex : ((n : ℤ)+(lowerMark a).counter).toNat = n+3 := by
      change ((n : ℤ)+3).toNat = n+3
      omega
    simpa only [encode, hex] using wl⟩
  let hi : Normal (gateHi (a,3^n)) := ⟨4,(upperMark a).state,n+7,by
    have hex : ((n : ℤ)+(upperMark a).counter).toNat = n+7 := by
      change ((n : ℤ)+7).toNat = n+7
      omega
    simpa only [encode, hex] using wh⟩
  have hlo : lo.node n = lowerMark a := by
    simp only [lo, Normal.node, Nat.cast_add, Nat.cast_ofNat]
    change (⟨(shortcutStep^[4]) (parent a), (n : ℤ)+3-n⟩ : Node) =
      ⟨(shortcutStep^[4]) (parent a), 3⟩
    congr 1
    omega
  have hhi : hi.node n = upperMark a := by
    simp only [hi, Normal.node, Nat.cast_add, Nat.cast_ofNat]
    change (⟨(shortcutStep^[4]) (upper a), (n : ℤ)+7-n⟩ : Node) =
      ⟨(shortcutStep^[4]) (upper a), 7⟩
    congr 1
    omega
  exact hlo ▸ hhi ▸ (trace_of_run ms ha hc hr).connected lo hi

def InSeed (x : ℕ) : Prop := x = 1 ∨ x = 2

private theorem seed_step {x : ℕ} (h : InSeed x) : InSeed (shortcutStep x) := by
  rcases h with h | h <;> subst x <;> unfold InSeed <;> decide

private theorem seed_stays {x p : ℕ} (h : InSeed (shortcutStep^[p] x)) {q : ℕ}
    (hpq : p ≤ q) : InSeed (shortcutStep^[q] x) := by
  have hs : ∀ k : ℕ, InSeed (shortcutStep^[k] (shortcutStep^[p] x)) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact seed_step ih
  have hq : (q-p)+p=q := by omega
  simpa only [← Function.iterate_add_apply, hq] using hs (q-p)

private theorem oddCount_add (p q x : ℕ) :
    oddCount (p+q) x = oddCount p x + oddCount q (shortcutStep^[p] x) := by
  induction p generalizing x with
  | zero => simp [oddCount]
  | succ p ih =>
    rw [Nat.succ_add, oddCount, oddCount, Function.iterate_succ_apply, ih]
    omega

private theorem cycle_lap {x p : ℕ} (h : InSeed (shortcutStep^[p] x)) :
    shortcutStep^[p+2] x = shortcutStep^[p] x ∧
      oddCount (p+2) x = oddCount p x+1 := by
  have hT {z : ℕ} (hz : InSeed z) : shortcutStep^[2] z = z ∧ oddCount 2 z=1 := by
    rcases hz with h₁ | h₂ <;> subst z <;> decide
  obtain ⟨ht,ho⟩ := hT h
  constructor
  · rw [Nat.add_comm p 2, Function.iterate_add_apply, ht]
  · rw [oddCount_add, ho]

private theorem scaledLE_fold {m c : ℕ} {e : ℤ}
    (h : scaledLE (m*4) c (e-1)) : scaledLE m c e := by
  obtain ⟨n, hn⟩ := eventual_nonnegative (e-1)
  have h₁ : 0 ≤ (n : ℤ)+(e-1) := hn n le_rfl
  have h₂ : 0 ≤ (n : ℤ)+e := by omega
  have hm := (scaledLE_iff (n := n) h₁).mp h
  apply (scaledLE_iff (n := n) h₂).mpr
  have he : ((n : ℤ)+e).toNat = ((n : ℤ)+(e-1)).toNat+1 := by omega
  rw [he, pow_add]
  have hle : 3*(m*3^((n : ℤ)+(e-1)).toNat) ≤ (m*4)*3^((n : ℤ)+(e-1)).toNat := by
    have h43 : 3 ≤ (4:ℕ) := by decide
    convert Nat.mul_le_mul_right (m*3^((n : ℤ)+(e-1)).toNat) h43 using 1; ring
  calc
    _ = 3*(m*3^((n : ℤ)+(e-1)).toNat) := by ring
    _ ≤ _ := hle.trans hm

structure SeedAt (a C : ℕ) : Prop where
  gateLow : ∀ j, Affordable a j → InSeed (shortcutStep^[C] (parent j))
  gateHigh : ∀ j, Affordable a j → InSeed (shortcutStep^[C] (upper j))
  wallet : ∀ y, 0 < y → 196609*y ≤ parent a → InSeed (shortcutStep^[C] y)

private theorem gate_fold_once {a J : ℕ} (g : Gate a J) (d : ℕ)
    (hp : g.clock = d+2) (h4 : 4 ≤ d)
    (hl : InSeed (shortcutStep^[d] (parent g.j)))
    (hh : InSeed (shortcutStep^[d] (upper g.j))) :
    ∃ k : Gate a J, k.clock=d ∧ k.low=g.low ∧ k.high=g.high := by
  obtain ⟨hL,oL⟩ := cycle_lap hl
  obtain ⟨hH,oH⟩ := cycle_lap hh
  have hfit : scaledLE (2^d) 144 (g.counter-oddCount d (parent g.j)) := by
    apply scaledLE_fold
    have hb := g.fits
    rw [hp, oL, pow_add] at hb
    convert hb using 1
    omega
  let k : Gate a J := ⟨g.j,d,g.counter,h4,by have := g.clock_le; omega,g.affordable,hfit⟩
  refine ⟨k,rfl,?_,?_⟩
  · simp only [Gate.low, k, hp, hL]
  · simp only [Gate.high, k, hp, hH, oL, oH, Nat.cast_add, Nat.cast_one]
    congr 1
    omega

private theorem label_fold_once {a J : ℕ} (l : Label a J) (d : ℕ)
    (hp : l.clock = d+2) (h : InSeed (shortcutStep^[d] l.y)) :
    ∃ k : Label a J, k.clock=d ∧ k.mark=l.mark := by
  obtain ⟨ht,ho⟩ := cycle_lap h
  have hfit : scaledLE (196609*2^d) 144 (l.counter-oddCount d l.y) := by
    apply scaledLE_fold
    have hb := l.fits
    rw [hp, ho, pow_add] at hb
    convert hb using 1
    · ring
    · omega
  let k : Label a J := ⟨l.y,d,l.counter,by have := l.clock_le; omega,l.positive,l.wallet,hfit⟩
  exact ⟨k,rfl,by simp only [Label.mark, k, hp, ht]⟩

def foldedCap (C : ℕ) : ℕ := max 5 (C+1)

private theorem gate_fold {a C J : ℕ} (seed : SeedAt a C) (g : Gate a J) :
    ∃ g' : Gate a (foldedCap C), g'.low=g.low ∧ g'.high=g.high := by
  have main (p : ℕ) : ∀ g : Gate a J, g.clock=p →
      ∃ g' : Gate a (foldedCap C), g'.low=g.low ∧ g'.high=g.high := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro g hp
      by_cases hle : p ≤ foldedCap C
      · exact ⟨⟨g.j,g.clock,g.counter,g.four_le,hp.symm ▸ hle,g.affordable,g.fits⟩,rfl,rfl⟩
      · let d := p-2
        have hC : C ≤ d := by
          have hh : C+1 ≤ foldedCap C := le_max_right _ _
          dsimp [d]
          omega
        have h4 : 4 ≤ d := by
          have hh : 5 ≤ foldedCap C := le_max_left _ _
          dsimp [d]
          omega
        obtain ⟨k,hk,hlo,hhi⟩ :=
          gate_fold_once g d (by dsimp [d]; omega) h4
            (seed_stays (seed.gateLow _ g.affordable) hC)
            (seed_stays (seed.gateHigh _ g.affordable) hC)
        obtain ⟨g',hglo,hghi⟩ := ih d (by omega) k hk
        exact ⟨g',hglo.trans hlo,hghi.trans hhi⟩
  exact main g.clock g rfl

private theorem label_fold {a C J : ℕ} (seed : SeedAt a C) (l : Label a J) :
    ∃ l' : Label a (foldedCap C), l'.mark=l.mark := by
  have main (p : ℕ) : ∀ l : Label a J, l.clock=p →
      ∃ l' : Label a (foldedCap C), l'.mark=l.mark := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro l hp
      by_cases hle : p ≤ foldedCap C
      · exact ⟨⟨l.y,l.clock,l.counter,hp.symm ▸ hle,l.positive,l.wallet,l.fits⟩,rfl⟩
      · let d := p-2
        have hC : C ≤ d := by
          have hh : C+1 ≤ foldedCap C := le_max_right _ _
          dsimp [d]
          omega
        have h2 : 2 ≤ p := by
          have hm : 5 ≤ foldedCap C := le_max_left _ _
          omega
        obtain ⟨k,hk,hm⟩ := label_fold_once l d (by dsimp [d]; omega)
          (seed_stays (seed.wallet _ l.positive l.wallet) hC)
        obtain ⟨l',hl⟩ := ih d (by omega) k hk
        exact ⟨l',hl.trans hm⟩
  exact main l.clock l rfl

theorem edge_fold {a C J : ℕ} {x y : Node} (seed : SeedAt a C) (h : Edge a J x y) :
    Edge a (foldedCap C) x y := by
  cases h with
  | up g =>
    obtain ⟨g',hl,hh⟩ := gate_fold seed g
    exact hl ▸ hh ▸ Edge.up g'
  | down g =>
    obtain ⟨g',hl,hh⟩ := gate_fold seed g
    exact hl ▸ hh ▸ Edge.down g'
  | paid l r =>
    obtain ⟨l',hl⟩ := label_fold seed l
    obtain ⟨r',hr⟩ := label_fold seed r
    exact hl ▸ hr ▸ Edge.paid l' r'

theorem path_fold {a C J : ℕ} {x y : Node} (seed : SeedAt a C) (h : Path a J x y) :
    Path a (foldedCap C) x y := by
  induction h with
  | nil x => exact .nil x
  | cons h _ ih => exact .cons (edge_fold seed h) ih

private theorem finite_seed_cutoff (N : ℕ) (f : ℕ → ℕ) (valid : ℕ → Prop)
    (receipts : ∀ j < N, valid j → ∃ p : ℕ, InSeed (shortcutStep^[p] (f j))) :
    ∃ C : ℕ, ∀ j < N, valid j → InSeed (shortcutStep^[C] (f j)) := by
  classical
  induction N with
  | zero => exact ⟨0, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ N ih =>
    obtain ⟨C,hC⟩ := ih (fun j hj => receipts j (by omega))
    by_cases v : valid N
    · obtain ⟨p,hp⟩ := receipts N (by omega) v
      refine ⟨max C p, ?_⟩
      intro j hj hv
      by_cases e : j=N
      · subst j
        exact seed_stays hp (le_max_right _ _)
      · exact seed_stays (hC j (by omega) hv) (le_max_left _ _)
    · exact ⟨C, fun j hj hv => hC j (by by_contra hh; have : j=N := by omega
                                        exact v (this ▸ hv)) hv⟩

/-- Individual scalar receipts suffice to choose a single finite clock cap. -/
theorem seedAt_of_receipts (a : ℕ)
    (gates : ∀ j, Affordable a j →
      (∃ p : ℕ, InSeed (shortcutStep^[p] (parent j))) ∧
      (∃ p : ℕ, InSeed (shortcutStep^[p] (upper j))))
    (wallet : ∀ y, 0 < y → 196609*y ≤ parent a →
      ∃ p : ℕ, InSeed (shortcutStep^[p] y)) : ∃ C, SeedAt a C := by
  obtain ⟨C₁,h₁⟩ := finite_seed_cutoff a parent (Affordable a)
    (fun j _ hj => (gates j hj).1)
  obtain ⟨C₂,h₂⟩ := finite_seed_cutoff a upper (Affordable a)
    (fun j _ hj => (gates j hj).2)
  obtain ⟨C₃,h₃⟩ := finite_seed_cutoff (parent a+1) id
    (fun y => 0 < y ∧ 196609*y ≤ parent a) (fun y _ hy => wallet y hy.1 hy.2)
  refine ⟨max (max C₁ C₂) C₃, ?_⟩
  constructor
  · intro j hj
    exact seed_stays (h₁ j hj.1 hj) ((le_max_left _ _).trans (le_max_left _ _))
  · intro j hj
    exact seed_stays (h₂ j hj.1 hj) ((le_max_right _ _).trans (le_max_left _ _))
  · intro y hy hpay
    have hle : y < parent a+1 := by omega
    exact seed_stays (h₃ y hle ⟨hy,hpay⟩) (le_max_right _ _)

private theorem capped_monotone {c d : ℕ} {x : Form} (h : c ≤ d) (hx : Capped c x) :
    Capped d x := fun w => (hx w).trans h

private theorem any_clock_bound (x : Form) : ∃ J, Capped J x := by
  classical
  by_cases h : Nonempty (Normal x)
  · obtain ⟨w⟩ := h
    exact ⟨w.clock, fun v => (v.unique w).1.le⟩
  · exact ⟨0, fun w => False.elim (h ⟨w⟩)⟩

private theorem clockBounds_monotone {k : Form} {c d : ℕ} {ms : List Move} {x : Form}
    (h : c ≤ d) (hb : ClockBounds k c ms x) : ClockBounds k d ms x := by
  induction ms generalizing x with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨y,hs,hc,ht⟩ := hb
    refine ⟨y,hs,?_,ih ht⟩
    cases m <;> simp only [BoundedMove] at hc ⊢
    all_goals exact ⟨capped_monotone h hc.1,capped_monotone h hc.2⟩

private theorem run_has_clock_bounds {k x y : Form} (ms : List Move)
    (hr : run k ms x = some y) : ∃ J, ClockBounds k J ms x := by
  induction ms generalizing x with
  | nil => exact ⟨0,trivial⟩
  | cons m ms ih =>
    cases h : stepM k x m with
    | none => simp [run, h] at hr
    | some z =>
      have hr' : run k ms z = some y := by simpa [run, h] using hr
      obtain ⟨J,hJ⟩ := ih hr'
      obtain ⟨c,hc⟩ := any_clock_bound x
      obtain ⟨d,hd⟩ := any_clock_bound z
      refine ⟨max J (max c d),z,h,?_,clockBounds_monotone (le_max_left _ _) hJ⟩
      cases m <;> simp only [BoundedMove]
      all_goals exact
        ⟨capped_monotone ((le_max_left _ _).trans (le_max_right _ _)) hc,
          capped_monotone ((le_max_right _ _).trans (le_max_right _ _)) hd⟩

theorem project_at_some_cap {a n : ℕ} (h : Cert a n (gateLo (a,3^n)) (gateHi (a,3^n))) :
    ∃ J, Path a J (lowerMark a) (upperMark a) := by
  obtain ⟨ms,ha,hr⟩ := h
  obtain ⟨J,hJ⟩ := run_has_clock_bounds ms hr
  exact ⟨J,project ha hJ hr⟩

theorem extract_large {a J : ℕ} (h : Path a J (lowerMark a) (upperMark a)) :
    ∃ n, a < 3^n ∧ Cert a n (gateLo (a,3^n)) (gateHi (a,3^n)) := by
  obtain ⟨N,hN⟩ := extract h
  have hpow (m : ℕ) : m < (3:ℕ)^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      have hp : 0 < (3:ℕ)^m := by positivity
      omega
  exact ⟨max N a, (le_max_right _ _).trans_lt (hpow _), hN _ (le_max_left _ _)⟩

/-- The scalar receipts suffice for an exact, finite-clock characterization of
acceptance at some sufficiently refined radius, at the same actual-parent rank. -/
theorem certificate_iff_folded {a C : ℕ} (seed : SeedAt a C) :
    (∃ n, a < 3^n ∧ Cert a n (gateLo (a,3^n)) (gateHi (a,3^n))) ↔
    Path a (foldedCap C) (lowerMark a) (upperMark a) := by
  constructor
  · rintro ⟨n,_,hn⟩
    obtain ⟨_,h⟩ := project_at_some_cap hn
    exact path_fold seed h
  · exact extract_large


/-- The graph lands in the existing actual-parent wallet interface. -/
theorem nativeReceipt_of_path {a J : ℕ} (sparse : TriplingMersenneSupport.S (parent a))
    (h : Path a J (lowerMark a) (upperMark a)) :
    NativeTernaryReceipt.Receipted (parent a) := by
  obtain ⟨n,hn,ms,ha,hr⟩ := extract_large h
  have hm := Nat.mod_eq_of_lt hn
  have hd := Nat.div_eq_of_lt hn
  have hV : OneFamilyChainEndToEnd.V (parent a) = parent a :=
    TriplingOneFamilySparseRequests.rank_at_sparse sparse
  refine ⟨a,n,ms,rfl,by simpa only [hm] using hr,?_⟩
  intro move mem
  have hmove := ha move mem
  cases move with
  | fwd _ _ | back _ _ | paid _ => trivial
  | up j | down j =>
    have hj := hmove.2
    rw [hd]
    change OneFamilyChainEndToEnd.V (10+144*val j 0) < OneFamilyChainEndToEnd.V (parent a)
    rwa [val_view, Nat.mul_zero, Nat.add_zero, hV]

#print axioms extract
#print axioms extract_through_paid
#print axioms project
#print axioms seedAt_of_receipts
#print axioms certificate_iff_folded
#print axioms nativeReceipt_of_path

end CollatzConjecture.OneFamilyGivenParentGraph
