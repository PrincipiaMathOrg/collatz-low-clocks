import Mathlib
import Collatz.Community.Ledger.BankExitWords
import Collatz.Community.Ledger.WalletFivePolePurchases

namespace CollatzConjecture.BankWordTransport
open BankExitWords
set_option maxHeartbeats 5000000

def Sound (h n a : ℕ) : Prop :=
  ∀ b d : ℕ, 2^h*b = 3^n*d+a → shortcutStep^[h] d = b

theorem join {h n a j m c : ℕ} (f : Sound h n a) (g : Sound j m c) :
    Sound (h+j) (n+m) (2^j*a+3^n*c) := by
  intro b d eq
  have E : 2^j*(2^h*b) = 2^j*a + 3^n*(3^m*d+c) := by
    rw [pow_add,pow_add] at eq
    linear_combination eq
  have dv : 2^j ∣ 3^n*(3^m*d+c) := by
    have H := Nat.dvd_sub (dvd_mul_right (2^j) (2^h*b)) (dvd_mul_right (2^j) a)
    rwa [E,Nat.add_sub_cancel_left] at H
  have co : Nat.Coprime (2^j) (3^n) := (show Nat.Coprime 2 3 by decide).pow _ _
  obtain ⟨x,hx⟩ := co.dvd_of_dvd_mul_left dv
  rw [Function.iterate_add_apply,g x d hx.symm]
  apply f
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^j by positivity)
  rw [E,hx]
  ring

theorem evenStep : Sound 1 0 0 := by
  intro b d eq
  change shortcutStep d = b
  norm_num at eq
  simp only [shortcutStep, Nat.even_iff]
  split <;> omega

theorem oddStep : Sound 1 1 1 := by
  intro b d eq
  change shortcutStep d = b
  norm_num at eq
  simp only [shortcutStep, Nat.even_iff]
  split <;> omega

theorem sound {h n a : ℕ} (ok : peel h n a = true) : Sound h n a := by
  induction h generalizing n a with
  | zero =>
    simp [peel] at ok
    obtain ⟨rfl,rfl⟩ := ok
    intro b d e
    simpa using e.symm
  | succ h ih =>
    rw [peel] at ok
    split at ok
    · have e := join (ih ok) evenStep
      rw [show 2^1*(a/2)+3^n*0=a by norm_num; omega] at e
      exact e
    · split at ok
      · contradiction
      split at ok
      · contradiction
      have odd : 3^(n-1)%2=1 := by rw [Nat.pow_mod]; simp
      have e := join (ih ok) oddStep
      rw [show 2^1*((a-3^(n-1))/2)+3^(n-1)*1=a by norm_num; omega,
        show n-1+1=n by omega] at e
      exact e

theorem scan_sound {n low a : ℕ} {xs : List ℕ}
    (ok : scan n low xs = true) (mem : a ∈ xs) :
    a ≤ 4000000000 ∧ Sound 23 n a ∧ Sound 23 (n-1) (2^24 + 3*a + 3^(n-1)) := by
  induction xs generalizing low with
  | nil => simp at mem
  | cons b xs ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, test] at ok
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨ok.1.1.2,sound ok.1.2.1,sound ok.1.2.2⟩
    exact ih ok.2 m

theorem exits {n a : ℕ} (mem : (n=15 ∧ a ∈ words15) ∨ (n=14 ∧ a ∈ words14)) :
    a ≤ 4000000000 ∧ Sound 23 n a ∧ Sound 23 (n-1) (2^24 + 3*a + 3^(n-1)) := by
  rcases mem with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact scan_sound checked15.2 h
  · exact scan_sound checked14.2 h

#print axioms exits
end CollatzConjecture.BankWordTransport

namespace CollatzConjecture.BankLinearCRT

/-- An invertible linear coefficient determines a unique residue, including
the case where the initial intercept is larger than the target. -/
theorem linear {m p : ℕ} (hm : 0 < m) (hp : Nat.Coprime p m) (u v : ℕ) :
    ∃ r : ℕ, r < m ∧ ∀ z : ℕ, (u+p*z ≡ v [MOD m] ↔ z%m = r) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let a := ZMod.unitOfCoprime p hp
  let t : ZMod m := ↑(a⁻¹) * ((v : ZMod m) - u)
  have atT : (p : ZMod m)*t = (v : ZMod m) - u := by
    change (↑a : ZMod m) * (↑(a⁻¹) * _) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨t.val,ZMod.val_lt t,?_⟩
  intro z
  have E : (z : ZMod m) = t ↔ z%m = t.val := by
    constructor
    · intro h
      rw [← h, ZMod.val_natCast]
    · intro h
      have hh := congrArg (fun x : ℕ => (x : ZMod m)) h
      simpa using hh
  rw [← E, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  constructor
  · intro h
    have hz : (p : ZMod m)*z = (v : ZMod m)-u := by rw [← h]; ring
    change (↑a : ZMod m) * z = _ at hz
    unfold t
    rw [← hz, ← mul_assoc, Units.inv_mul, one_mul]
  · intro h
    rw [h, atT]
    ring

/-- Cancel the common residual intercept and scale before solving. -/
theorem scaled {g m p : ℕ} (hg : 0 < g) (hm : 0 < m) (hp : Nat.Coprime p m)
    (u v r : ℕ) :
    ∃ x : ℕ, x < m ∧ ∀ z : ℕ,
      (r + g*(u+p*z) ≡ r + g*v [MOD g*m] ↔ z%m = x) := by
  obtain ⟨x,hx,H⟩ := linear hm hp u v
  refine ⟨x,hx,fun z => ?_⟩
  rw [← H z]
  have E : (r + g*(u+p*z) ≡ r + g*v [MOD g*m]) ↔
      (g*(u+p*z) ≡ g*v [MOD g*m]) := by
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add, add_right_inj]
  rw [E]
  unfold Nat.ModEq
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left hg,congrArg (g * ·)⟩

theorem extract {N B A Q C M : ℕ} (hq : 0<Q) (hc : C<M) (ha : A ≤ N*B)
    (eq : N*B ≡ A+Q*C [MOD Q*M]) :
    ∃ t : ℕ, N*B = Q*(C+M*t)+A := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le ha
  have h : x ≡ Q*C [MOD Q*M] := by
    rw [hx, ← ZMod.natCast_eq_natCast_iff] at eq
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_add,add_right_inj] using eq
  unfold Nat.ModEq at h
  have me := h.trans (Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hc hq))
  refine ⟨x/(Q*M),?_⟩
  have dv := Nat.mod_add_div x (Q*M)
  rw [me] at dv
  rw [hx,mul_add,← mul_assoc Q M, dv, add_comm]

#print axioms scaled
#print axioms extract
end CollatzConjecture.BankLinearCRT
namespace CollatzConjecture.BankOriginalPurchases
open BankExitWords BankWordTransport WalletFivePolePurchases
open Row314PrepaidFrontier (old)
open OriginalMarkedOwner (tariff)
set_option maxHeartbeats 16000000
set_option maxRecDepth 80000

structure Family where
  h : ℕ
  w : ℕ
  a : ℕ
  c : ℕ
  b : ℕ
  s : ℕ
  v : ℕ
  base : ℕ
  gap : ℕ

def families : Fin 5 → Family := ![
  ⟨42,19,833133184876,3093178583978,7892904754,14693280768,15,30,3⟩,
  ⟨46,20,15302745067588,67335040724222,301043708722,396718580736,18,34,3⟩,
  ⟨51,24,488177087928452,2140099400451934,338618999602,1190155742208,19,32,2⟩,
  ⟨49,21,127726538124044,586526127575866,560751906610,1190155742208,19,36,3⟩,
  ⟨50,23,226328406738988,910490894735306,7306363146034,10711401679872,21,33,2⟩]

def C : ℕ := 7892904754
def M : ℕ := 14693280768
def buyer (f : Family) (z : ℕ) := f.b+f.s*z
def clock (f : Family) (k : ℕ) := f.h+k+23+14
def num (f : Family) (k : ℕ) : ℕ := 2^clock f k
def den (f : Family) (k n : ℕ) : ℕ := 3^(f.w+k+n+5)
def period (f : Family) (k n : ℕ) : ℕ := 3^(f.w-f.v+k+n+20)
def phase (f : Family) (n t : ℕ) := f.base+(15-n)*f.gap+t

def offset (w a k n x y : ℕ) : ℕ :=
  2^14*(2^23*(2^k*a+3^w*(3^k-2^k))+3^(w+k)*x)+3^(w+k+n)*y
def lo (f : Family) (k n x : ℕ) := offset f.w f.a k n x 1930
def hi (f : Family) (k n x : ℕ) :=
  offset (f.w+1) f.c k (n-1) (2^24+3*x+3^(n-1)) 1229
def slope (f : Family) (k : ℕ) : ℕ := 2^14*3^(f.w+k)
theorem lo_eq (f : Family) (k n x : ℕ) :
    lo f k n x = lo f k n 0 + slope f k*x := by
  unfold lo offset slope
  ring
theorem hi_eq (f : Family) (k n x : ℕ) :
    hi f k n x = hi f k n 0 + 9*slope f k*x := by
  unfold hi offset slope
  rw [show f.w+1+k=f.w+k+1 by omega, pow_succ 3 (f.w+k)]
  ring

def G (f : Family) : ℕ := 1024*3^f.v
def U (f : Family) (k : ℕ) := num f k*f.b / G f
def R (f : Family) (k : ℕ) := num f k*f.b % G f
def P (f : Family) (k : ℕ) := num f k*f.s / G f
def V (f : Family) (k n : ℕ) := (lo f k n 0 + den f k n*C)/G f
def W (f : Family) (k : ℕ) := slope f k / G f

structure Cert (f : Family) (k n : ℕ) : Prop where
  warm : peel f.h f.w f.a = true
  warmUpper : peel f.h (f.w+1) f.c = true
  run : peel k k (3^k-2^k) = true
  upperOdds : f.w+1+k+(n-1)+5=f.w+k+n+5
  relation : hi f k n 0 + num f k = 9*lo f k n 0 + den f k n
  price : num f k ≤ den f k n
  start : lo f k n 0 + slope f k*4000000000 ≤ num f k*f.b
  nonzero : 0 < lo f k n 0
  modulus : den f k n*M = G f*period f k n
  step : num f k*f.s = G f*P f k
  off : lo f k n 0 + den f k n*C = R f k + G f*V f k n
  coeff : slope f k = G f*W f k
  unit : Nat.Coprime (P f k) (period f k n)

def testCert (f : Family) (k n : ℕ) : Bool :=
  decide (peel f.h f.w f.a = true ∧ peel f.h (f.w+1) f.c = true ∧
    peel k k (3^k-2^k) = true ∧ f.w+1+k+(n-1)+5=f.w+k+n+5 ∧
    hi f k n 0 + num f k = 9*lo f k n 0 + den f k n ∧ num f k ≤ den f k n ∧
    lo f k n 0 + slope f k*4000000000 ≤ num f k*f.b ∧ 0 < lo f k n 0 ∧
    den f k n*M = G f*period f k n ∧ num f k*f.s = G f*P f k ∧
    lo f k n 0 + den f k n*C = R f k + G f*V f k n ∧
    slope f k = G f*W f k ∧ Nat.Coprime (P f k) (period f k n))

theorem allCerts (i : Fin 5) (t : Fin 3) (n : ℕ) (hn : n=15 ∨ n=14) :
    Cert (families i) (phase (families i) n t.val) n := by
  have check : ∀ i : Fin 5, ∀ t : Fin 3, ∀ n : Fin 2,
      testCert (families i) (phase (families i) (14+n.val) t.val) (14+n.val) = true := by
    decide +kernel
  have ok : testCert (families i) (phase (families i) n t.val) n = true := by
    rcases hn with rfl | rfl
    · exact check i t 1
    · exact check i t 0
  unfold testCert at ok
  obtain ⟨a,b,c,d,e,f,g,h,j,k,l,m,o⟩ := of_decide_eq_true ok
  exact ⟨a,b,c,d,e,f,g,h,j,k,l,m,o⟩

theorem buyer_native (i : Fin 5) (z : ℕ) :
    old (buyer (families i) z) = Row314CostedPointed.K * buyer (families i) z := by
  apply native
  · fin_cases i <;> norm_num [buyer,families] <;> omega
  · fin_cases i
    · exact WalletActualPolePrices.unit_237093 z
    · exact WalletActualPolePrices.unit_1521168 z
    · exact WalletActualPolePrices.unit_17829888 z
    · exact WalletActualPolePrices.unit_114241740 z
    · exact WalletActualPolePrices.unit_846641625 z

def CRT (f : Family) (k n a z : ℕ) : Prop :=
  num f k * buyer f z ≡ lo f k n a + den f k n*C [MOD den f k n*M]

theorem residue {f : Family} {k n : ℕ} (h : Cert f k n) (a : ℕ) :
    ∃ r : ℕ, r < period f k n ∧ ∀ z, CRT f k n a z ↔ z % period f k n = r := by
  obtain ⟨r,hr,sol⟩ := BankLinearCRT.scaled (show 0<G f by unfold G; positivity)
    (show 0<period f k n by unfold period; positivity) h.unit (U f k)
    (V f k n + W f k*a) (R f k)
  refine ⟨r,hr,fun z => ?_⟩
  have E : num f k * buyer f z = R f k + G f * (U f k + P f k*z) := by
    have H : R f k + G f * U f k = num f k*f.b := Nat.mod_add_div _ _
    unfold buyer
    rw [mul_add,mul_add (G f),← add_assoc,H,← mul_assoc (G f) (P f k) z,← h.step,mul_assoc (num f k) f.s z]
  have F : lo f k n a + den f k n*C = R f k + G f * (V f k n + W f k*a) := by
    rw [lo_eq,add_right_comm, h.off,h.coeff]
    ring
  unfold CRT
  rw [E,F,h.modulus]
  exact sol z

theorem transport {i : Fin 5} {k n a z : ℕ}
    (h : Cert (families i) k n)
    (mem : (n=15 ∧ a ∈ words15) ∨ (n=14 ∧ a ∈ words14))
    (ok : CRT (families i) k n a z) :
    ∃ u : ℕ, let D := C+M*u
             let B := buyer (families i) z
             let J := clock (families i) k
             old D < old B ∧ shortcutStep^[J] D = B ∧
             shortcutStep^[J] (9*D-1) = 9*B-1 ∧
             ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  let f := families i
  let B := buyer f z
  change Cert f k n at h
  obtain ⟨bound,low,high⟩ := exits mem
  have pa : 0 < lo f k n a := by
    rw [lo_eq]
    exact Nat.add_pos_left h.nonzero _
  have small : lo f k n a ≤ num f k*B := by
    rw [lo_eq]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _).trans
      (h.start.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  have hq : 0 < den f k n := by unfold den; positivity
  obtain ⟨u,eq⟩ := BankLinearCRT.extract hq (show C<M by decide) small ok
  let D := C+M*u
  change num f k*B = den f k n*D + lo f k n a at eq
  have db : D < B := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (den f k n))
    exact (show den f k n*D < num f k*B by omega).trans_le (Nat.mul_le_mul_right B h.price)
  have pd : 0<D := by unfold D C; omega
  have cheap : old D < old B := by
    have oldD : old D = Row314CostedPointed.K*D :=
      native (by unfold D C M; omega) (WalletActualPolePrices.unit_237093 u)
    have oldB : old B = Row314CostedPointed.K*B := buyer_native i z
    rw [oldD,oldB]
    exact Nat.mul_lt_mul_of_pos_left db (Nat.succ_pos _)
  have mid := sound h.run
  have l : Sound (clock f k) (f.w+k+n+5) (lo f k n a) :=
    join (join (join (sound h.warm) mid) low) (sound (show peel 14 5 1930 = true by decide))
  have r : Sound (clock f k) (f.w+k+n+5) (hi f k n a) := by
    have R := join (join (join (sound h.warmUpper) mid) high)
      (sound (show peel 14 5 1229 = true by decide))
    unfold Sound at R
    rw [h.upperOdds] at R
    exact R
  have left : shortcutStep^[clock f k] D = B := l B D eq
  have right : shortcutStep^[clock f k] (9*D-1) = 9*B-1 := by
    apply r
    change num f k*(9*B-1) = den f k n*(9*D-1)+hi f k n a
    have A : hi f k n a + num f k = 9*lo f k n a + den f k n := by
      rw [hi_eq,lo_eq]
      linear_combination h.relation
    have eB : 9*B-1+1=9*B := by omega
    have eD : 9*D-1+1=9*D := by omega
    have e1 := congrArg (fun x => num f k*x) eB
    have e2 := congrArg (fun x => den f k n*x) eD
    nlinarith only [e1,e2,A,eq]
  exact ⟨u,cheap,left,right,fun _ loc => paid pd (by unfold D C M; omega) cheap left right loc⟩

theorem purchase (i : Fin 5) (t : Fin 3) {n a : ℕ}
    (mem : (n=15 ∧ a ∈ words15) ∨ (n=14 ∧ a ∈ words14)) :
    let f := families i
    let k := phase f n t.val
    ∃ r : ℕ, r < period f k n ∧ (∀ z, CRT f k n a z ↔ z % period f k n = r) ∧
      ∀ z, z % period f k n = r →
        ∃ u : ℕ, let D := C+M*u
                 let B := buyer f z
                 let J := clock f k
                 old D < old B ∧ shortcutStep^[J] D = B ∧
                 shortcutStep^[J] (9*D-1) = 9*B-1 ∧
                 ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  have cert := allCerts i t n (mem.imp And.left And.left)
  obtain ⟨r,hr,H⟩ := residue cert a
  exact ⟨r,hr,H,fun z hz => transport cert mem ((H z).mpr hz)⟩

#print axioms purchase
end CollatzConjecture.BankOriginalPurchases
